/-
  Zero-runtime-axiom proofs for `Hasher::new` (`src/incremental.rs`) and
  `OutputReader::{position, set_position, fill}` (`src/lib.rs`), including the
  BLAKE3 #423 `2^64 - 1` overflow guard and full XOF stream equivalence across
  partial-block cache, vectorized `xof_many` full blocks, and trailing partial block.

  Compiles against BOTH `dev` and `release` extractions with strictly
  `[propext, Classical.choice, Quot.sound]`.
-/
import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error core_api Checked

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false

namespace CoreVerify

abbrev Block64 := Array U8 64#usize
abbrev Bytes32 := Array U8 32#usize
abbrev CV := Array U32 8#usize

/-! ### Reusable dual-profile (`dev` checked + `release` wrapping) scalar lemmas -/

theorem lt_pow_of_le_max {ty : UScalarTy} {n : Nat} (h : n ≤ UScalar.max ty) :
    n < 2 ^ ty.numBits := by
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  have hm : UScalar.max ty = 2 ^ ty.numBits - 1 := by
    cases ty <;> simp [UScalar.max, UScalar.cMax, UScalarTy.numBits,
      U8.max, U16.max, U32.max, U64.max, U128.max,
      U8.numBits, U16.numBits, U32.numBits, U64.numBits, U128.numBits, Usize.numBits]
  omega

theorem usize_lt_pow64 {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ 64 := by
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalar.max, UScalar.cMax, UScalarTy.numBits, Usize.numBits]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [hm, h32] at h; omega
  · rw [hm, h64] at h; omega

theorem uscalar_add_ok {ty : UScalarTy} (a b : UScalar ty) (h : a.val + b.val ≤ UScalar.max ty) :
    a + b = ok (UScalar.ofNatCore (a.val + b.val) (lt_pow_of_le_max h)) := by
  change UScalar.add a b = _
  have hc : UScalar.check_bounds ty (a.val + b.val) = true := by
    simp [UScalar.check_bounds, lt_pow_of_le_max h]
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hc, ↓reduceDIte]

theorem uscalar_wadd_eq {ty : UScalarTy} (a b : UScalar ty) (h : a.val + b.val ≤ UScalar.max ty) :
    UScalar.wrapping_add a b = UScalar.ofNatCore (a.val + b.val) (lt_pow_of_le_max h) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt (lt_pow_of_le_max h)

theorem uscalar_sub_ok {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    a - b = ok (UScalar.ofNatCore (a.val - b.val) (by have := a.hBounds; omega)) := by
  change UScalar.sub a b = _
  unfold UScalar.sub
  simp only [show ¬ (a.val < b.val) by omega, ↓reduceIte]
  congr 1; apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  change (BitVec.ofNat ty.numBits (a.val - b.val)).toNat = a.val - b.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.hBounds; omega)

theorem uscalar_wsub_eq {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    UScalar.wrapping_sub a b = UScalar.ofNatCore (a.val - b.val) (by have := a.hBounds; omega) :=
  Checked.wrapSub a b (UScalar.ofNatCore (a.val - b.val) (by have := a.hBounds; omega)) h rfl

theorem uscalar_mul_ok {ty : UScalarTy} (a b : UScalar ty) (h : a.val * b.val ≤ UScalar.max ty) :
    a * b = ok (UScalar.ofNatCore (a.val * b.val) (lt_pow_of_le_max h)) := by
  change UScalar.mul a b = _
  have hc : UScalar.check_bounds ty (a.val * b.val) = true := by
    simp [UScalar.check_bounds, lt_pow_of_le_max h]
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hc, ↓reduceDIte]

theorem uscalar_wmul_eq {ty : UScalarTy} (a b : UScalar ty) (h : a.val * b.val ≤ UScalar.max ty) :
    UScalar.wrapping_mul a b = UScalar.ofNatCore (a.val * b.val) (lt_pow_of_le_max h) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt (lt_pow_of_le_max h)

theorem uscalar_div_ok {ty : UScalarTy} (a b : UScalar ty) (hb : b.val ≠ 0) :
    a / b = ok (UScalar.ofNatCore (a.val / b.val) (by
      have hle := Nat.div_le_self a.val b.val; have := a.hBounds; omega)) := by
  change UScalar.div a b = _
  unfold UScalar.div
  split
  · congr 1
  · next h0 =>
    exfalso; apply hb
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0
    change b.bv.toNat = 0; rw [h0]; simp

theorem uscalar_rem_ok {ty : UScalarTy} (a b : UScalar ty) (hb : b.val ≠ 0) :
    a % b = ok (UScalar.ofNatCore (a.val % b.val) (by
      have hlt := Nat.mod_lt a.val (Nat.pos_of_ne_zero hb); have := b.hBounds; omega)) := by
  change UScalar.rem a b = _
  unfold UScalar.rem
  split
  · congr 1
  · next h0 =>
    exfalso; apply hb
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0; exact h0

theorem copy_slice_ok (dst src : Slice U8) (h : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
  have h1 : dst.len = src.len := UScalar.eq_of_val_eq (by simp [Slice.len, h])
  unfold core.slice.Slice.copy_from_slice
  simp only [h1, ↓reduceIte]

theorem split_at_mut_ok {T : Type _} (s : Slice T) (n : Usize) (hn : n.val ≤ s.val.length) :
    ∃ s0 s1 back,
      core.slice.Slice.split_at_mut s n = ok ((s0, s1), back) ∧
      s0.val = s.val.take n.val ∧
      s1.val = s.val.drop n.val ∧
      ∀ (a b : Slice T), a.val.length = n.val → b.val.length = s.val.length - n.val →
        (back (a, b)).val = a.val ++ b.val := by
  unfold core.slice.Slice.split_at_mut
  have hle : n.val ≤ s.length := by simpa using hn
  simp only [hle, ↓reduceDIte]
  refine ⟨_, _, _, rfl, by simp [List.splitAt_eq], by simp [List.splitAt_eq], fun a b ha hb => ?_⟩
  have hlen1 : a.length = (List.splitAt n.val s.val).1.length := by simp [List.splitAt_eq, ha, hn]
  have hlen2 : b.length = (List.splitAt n.val s.val).2.length := by simp [List.splitAt_eq, hb]
  simp only [hlen1, hlen2, and_self, ↓reduceDIte, Slice.from_val]

theorem u64_max_val : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by decide
theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max, UScalar.cMax, U64.max, U64.numBits]
theorem u8_max_eq : UScalar.max .U8 = 255 := by simp [UScalar.max, UScalar.cMax, U8.max, U8.numBits]
theorem root_flag_eq : ROOT = ok 8#u8 := by unfold ROOT; rfl
theorem block_len_eq : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl

/-- Byte `idx` of the XOF stream defined by 64-byte root output blocks `xofBlock`. -/
def xofByte (xofBlock : Nat → Block64) (idx : Nat) : U8 :=
  (xofBlock (idx / 64)).val[idx % 64]'(by
    have h := (xofBlock (idx / 64)).property
    have h64 : (64#usize).val = 64 := rfl
    omega)

/-- Valid `OutputReader` state invariant relative to `xofBlock`:
    `position_within_block < 64`, byte offset `≤ u64::MAX`, and a valid cached
    block exists only while partway through a block (`0 < position_within_block`)
    and matches `xofBlock counter`. -/
def ReaderInv (xofBlock : Nat → Block64) (r : OutputReader) : Prop :=
  r.position_within_block.val < 64 ∧
  r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1 ∧
  (r.cache_valid = true → 0 < r.position_within_block.val ∧ r.cached_block = xofBlock r.inner.counter.val)

/-! ### `Hasher::new` -/

/-- **Theorem (`hasher_new_exact`):** `Hasher::new` initializes the complete concrete
    `Hasher` structure: `domain = dom`, `ChunkState` (`buf = [0; 64]`, `cv = dom.key`,
    `chunk_counter = 0`, `buf_len = 0`, `blocks_compressed = 0`, `flags = dom.flags`,
    `platform = plat`), `CvStack` (`cvs = [none; DEPTH]`, `len = 0`, `wide = 0`,
    `widths = [0; ROWS]`, `ready = 0`, `rows = [[none; ROW]; ROWS]`), and `Stage`
    (`len = 0`, `buf = [none; STAGE_LEN]`). -/
theorem hasher_new_exact [host : CoreHost] (mode : Mode)
    (dom : domain.Domain) (plat : platform.Platform)
    (hdom : host.domain_from_mode mode = ok dom)
    (hdet : host.detect = ok plat) :
    incremental.Hasher.new mode = ok
      { core :=
          { chunk_state :=
              { buf := Array.repeat 64#usize 0#u8, cv := dom.key, chunk_counter := 0#u64,
                buf_len := 0#u8, blocks_compressed := 0#u8, flags := dom.flags, platform := plat },
            cv_stack :=
              { cvs := Array.repeat 55#usize none,
                len := 0#usize, wide := 0#u64,
                widths := Array.repeat 8#usize 0#u8,
                ready := 0#u64,
                rows := Array.repeat 8#usize (Array.repeat 32#usize none) },
            domain := dom },
        stage :=
          { len := 0#usize,
            buf := Array.repeat 16384#usize none } } := by
  unfold incremental.Hasher.new domain.Domain.from_mode platform.Platform.detect
    domain.Domain.impl.key domain.Domain.impl.flags
    hasher.ChunkState.new hasher.CvStack.new incremental.stage.Stage.new
    core.mem.maybe_uninit.MaybeUninit.uninit
  simp only [hdom, hdet, bind_ok]

/-! ### `OutputReader::{position, remaining, set_position}` -/

/-- **Theorem (`output_reader_position_exact`):** When `counter * 64 + pos_in_blk ≤ 2^64 - 1`,
    `OutputReader::position` succeeds and equals `counter * 64 + pos_in_blk`. -/
theorem output_reader_position_exact (r : OutputReader)
    (hbound : r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1) :
    OutputReader.position r =
      ok (UScalar.ofNatCore (r.inner.counter.val * 64 + r.position_within_block.val)
        (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)) := by
  have h64 : UScalar.cast .U64 BLOCK_LEN = 64#u64 := by
    rw [block_len_eq]; apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have hpb_cast : (UScalar.cast .U64 r.position_within_block).val = r.position_within_block.val := by
    rw [UScalar.cast_val_eq]; have : r.position_within_block.val < 2 ^ 64 := by scalar_tac
    exact Nat.mod_eq_of_lt this
  have hmul_le : r.inner.counter.val * (64#u64).val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; change r.inner.counter.val * 64 ≤ _; omega
  have hm := uscalar_mul_ok r.inner.counter 64#u64 hmul_le
  have hwm := uscalar_wmul_eq r.inner.counter 64#u64 hmul_le
  let m : U64 := UScalar.ofNatCore (r.inner.counter.val * (64#u64).val) (lt_pow_of_le_max hmul_le)
  have hadd_le : m.val + (UScalar.cast .U64 r.position_within_block).val ≤ UScalar.max .U64 := by
    rw [u64_max_eq, hpb_cast]; simp [m]; exact hbound
  have ha := uscalar_add_ok m (UScalar.cast .U64 r.position_within_block) hadd_le
  have hwa := uscalar_wadd_eq m (UScalar.cast .U64 r.position_within_block) hadd_le
  unfold OutputReader.position
  simp only [Std.lift, bind_ok, h64, hm, hwm, ha, hwa,
             show U64.wrapping_mul = UScalar.wrapping_mul (ty := .U64) from rfl,
             show U64.wrapping_add = UScalar.wrapping_add (ty := .U64) from rfl]
  congr 1

private theorem output_reader_remaining_exact (r : OutputReader)
    (hbound : r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1) :
    OutputReader.remaining r =
      ok (UScalar.ofNatCore (2 ^ 64 - 1 - (r.inner.counter.val * 64 + r.position_within_block.val))
        (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)) := by
  let p : U64 := UScalar.ofNatCore (r.inner.counter.val * 64 + r.position_within_block.val)
    (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)
  have hp : OutputReader.position r = ok p := output_reader_position_exact r hbound
  have hle : p.val ≤ (core.num.U64.MAX).val := by rw [u64_max_val]; simp [p]; omega
  have hs := uscalar_sub_ok core.num.U64.MAX p hle
  have hws := uscalar_wsub_eq core.num.U64.MAX p hle
  unfold OutputReader.remaining
  simp only [hp, bind_ok, hs, hws,
             show U64.wrapping_sub = UScalar.wrapping_sub (ty := .U64) from rfl]
  congr 1

/-- **Theorem (`output_reader_set_position_exact`):** `OutputReader::set_position`
    succeeds for EVERY `pos : U64`, sets `counter = pos / 64`,
    `position_within_block = pos % 64`, and clears `cache_valid`. -/
theorem output_reader_set_position_exact (r : OutputReader) (pos : U64) :
    OutputReader.set_position r pos = ok { r with
      inner := { r.inner with counter := UScalar.ofNatCore (pos.val / 64) (by scalar_tac) },
      position_within_block := UScalar.ofNatCore (pos.val % 64) (by
        have : pos.val % 64 < 64 := Nat.mod_lt _ (by decide); scalar_tac),
      cache_valid := false } := by
  have h64 : UScalar.cast .U64 BLOCK_LEN = 64#u64 := by
    rw [block_len_eq]; apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have hrem := uscalar_rem_ok pos 64#u64 (by decide)
  have hdiv := uscalar_div_ok pos 64#u64 (by decide)
  have htry : U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from
      (UScalar.ofNatCore (pos.val % (64#u64).val) (by
        have hlt := Nat.mod_lt pos.val (by decide : 0 < (64#u64).val); scalar_tac)) =
      ok (.Ok (UScalar.ofNatCore (pos.val % 64) (by
        have : pos.val % 64 < 64 := Nat.mod_lt _ (by decide); scalar_tac))) := by
    unfold U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
    have hle : (UScalar.ofNatCore (pos.val % (64#u64).val) (by
        have hlt := Nat.mod_lt pos.val (by decide : 0 < (64#u64).val); scalar_tac) : U64).val ≤ UScalar.max .U8 := by
      rw [u8_max_eq]; simp; omega
    simp only [hle, ↓reduceIte]
    congr 2; apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; simp; omega
  unfold OutputReader.set_position
  simp only [Std.lift, bind_ok, h64, hrem, htry, core.result.Result.expect, hdiv]
  rfl

/-- **Round-trip (`output_reader_set_then_position`):** Seeking to any `pos : U64` and
    reading `position` always returns `ok pos`. -/
theorem output_reader_set_then_position (r : OutputReader) (pos : U64) :
    (do let r' ← OutputReader.set_position r pos; OutputReader.position r') = ok pos := by
  rw [output_reader_set_position_exact r pos, bind_ok]
  have hbd : (pos.val / 64) * 64 + pos.val % 64 ≤ 2 ^ 64 - 1 := by
    have := pos.hBounds; have h64 : UScalarTy.U64.numBits = 64 := rfl; rw [h64] at this; omega
  rw [output_reader_position_exact _ (by simpa using hbd)]
  congr 1; apply UScalar.eq_of_val_eq; simp; omega

/-! ### `OutputReader::fill` (`#423` guard + full XOF stream equivalence) -/

/-- **Theorem (`output_reader_fill_empty`):** Filling an empty slice returns `ok (r, buf)`
    unchanged without invoking any host hook. -/
theorem output_reader_fill_empty [host : CoreHost] (r : OutputReader) (buf : Slice U8)
    (hemp : buf.val.length = 0) :
    OutputReader.fill r buf = ok (r, buf) := by
  have hb : core.slice.Slice.is_empty buf = ok true := by
    unfold core.slice.Slice.is_empty; simp [hemp]
  unfold OutputReader.fill
  simp only [hb, bind_ok, ↓reduceIte]

/-- **Theorem (`output_reader_fill_refuses_past_end` — BLAKE3 #423):** For any valid
    `OutputReader` state and non-empty `buf` requesting bytes past `2^64 - 1`,
    `OutputReader::fill` fails with `.assertionFailure` in BOTH `dev` and `release`. -/
theorem output_reader_fill_refuses_past_end [host : CoreHost] (r : OutputReader) (buf : Slice U8)
    (hbound : r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1)
    (hne : 0 < buf.val.length)
    (hpast : 2 ^ 64 - 1 < r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length) :
    OutputReader.fill r buf = fail .assertionFailure := by
  have hb : core.slice.Slice.is_empty buf = ok false := by
    unfold core.slice.Slice.is_empty; simp [show buf.val.length ≠ 0 by omega]
  have hrem := output_reader_remaining_exact r hbound
  have hblt : buf.val.length < 2 ^ 64 := usize_lt_pow64 buf.property
  have hcast : (UScalar.cast .U64 buf.len).val = buf.val.length := by
    rw [UScalar.cast_val_eq]; simp only [Slice.len]
    exact Nat.mod_eq_of_lt (by simpa using hblt)
  have hnotle : ¬ (UScalar.cast .U64 buf.len ≤
      UScalar.ofNatCore (2 ^ 64 - 1 - (r.inner.counter.val * 64 + r.position_within_block.val))
        (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)) := by
    intro hle
    have hv : (UScalar.cast .U64 buf.len).val ≤ _ := hle
    simp only [UScalar.ofNatCore_val_eq, hcast] at hv; omega
  unfold OutputReader.fill
  simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, Std.lift, hrem, massert, hnotle, bind_fail]

private theorem fill_one_block_exact [host : CoreHost]
    (xofBlock : Nat → Block64) (r : OutputReader) (buf : Slice U8)
    (hinv : ReaderInv xofBlock r) (hne : 0 < buf.val.length)
    (hroom : r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length ≤ 2 ^ 64 - 1)
    (hroot : host.root_output_block r.inner = ok (xofBlock r.inner.counter.val)) :
    let pos := r.inner.counter.val * 64 + r.position_within_block.val
    let take := min buf.val.length (64 - r.position_within_block.val)
    ∃ tail back r',
      OutputReader.fill_one_block r buf = ok (tail, back, r') ∧
      tail.val.length = buf.val.length - take ∧
      (∀ (s1 : Slice U8), s1.val.length = tail.val.length →
        ∃ outS, back s1 = outS ∧
          outS.val.length = buf.val.length ∧
          (∀ k (_hk : k < take) (hk' : k < outS.val.length),
            outS.val[k]'hk' = xofByte xofBlock (pos + k)) ∧
          (∀ k (_hk : take ≤ k) (hk' : k < outS.val.length) (hks : k - take < s1.val.length),
            outS.val[k]'hk' = s1.val[k - take]'hks)) ∧
      r'.inner.input_chaining_value = r.inner.input_chaining_value ∧
      r'.inner.block = r.inner.block ∧
      r'.inner.block_len = r.inner.block_len ∧
      r'.inner.flags = r.inner.flags ∧
      r'.inner.platform = r.inner.platform ∧
      r'.inner.counter.val * 64 + r'.position_within_block.val = pos + take ∧
      (take = 64 - r.position_within_block.val → r'.position_within_block = 0#u8) ∧
      (0 < r'.position_within_block.val →
        r'.cache_valid = true ∧ r'.cached_block = xofBlock r'.inner.counter.val) ∧
      ReaderInv xofBlock r' := by
  intro pos take
  obtain ⟨hpb64, hbd, hcache⟩ := hinv
  have hblk_step : (if r.cache_valid then ok (r.cached_block, r.cache_valid)
      else do let a1 ← hasher.Output.root_output_block r.inner; ok (a1, true)) =
      ok (xofBlock r.inner.counter.val, true) := by
    cases hcv : r.cache_valid with
    | true => simp [(hcache hcv).2]
    | false => simp [hasher.Output.root_output_block, hroot, bind_ok]
  let blk := xofBlock r.inner.counter.val
  have hblk64 : blk.val.length = 64 := by have := blk.property; exact this
  have hcast_pb : (UScalar.cast .Usize r.position_within_block).val = r.position_within_block.val := by
    rw [UScalar.cast_val_eq]; have : r.position_within_block.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt this
  let outBytes : Slice U8 := Slice.from (blk.val.drop r.position_within_block.val) (by
    rw [List.length_drop, hblk64]; scalar_tac)
  have hout_len : outBytes.val.length = 64 - r.position_within_block.val := by
    simp [outBytes, hblk64]
  have hidx_from : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) blk
      { start := UScalar.cast .Usize r.position_within_block } = ok outBytes := by
    unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
      core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.index
    dsimp only
    simp only [show (UScalar.cast .Usize r.position_within_block).val ≤ blk.to_slice.length by
                 simp [Array.to_slice, hblk64, hcast_pb]; omega, ↓reduceIte]
    congr 1; apply Slice.ext
    simp [outBytes, Array.to_slice, List.slice, hcast_pb, hblk64, List.take_of_length_le (Nat.le_refl _)]
  let takeU : Usize := core.cmp.impls.OrdUsize.min buf.len outBytes.len
  have htake_val : takeU.val = take := by
    have hmin : takeU.val = min buf.val.length outBytes.val.length := by
      unfold takeU core.cmp.impls.OrdUsize.min
      by_cases hlt : outBytes.val.length < buf.val.length
      · have hlt' : outBytes.len < buf.len := by simpa [Slice.len] using hlt
        simp [hlt', Slice.len, Nat.min_eq_right (Nat.le_of_lt hlt)]
      · have hle : buf.val.length ≤ outBytes.val.length := Nat.le_of_not_lt hlt
        have hnotlt : ¬ (outBytes.len < buf.len) := by simpa [Slice.len] using hlt
        simp [hnotlt, Slice.len, Nat.min_eq_left hle]
    rw [hmin, hout_len]
  have hmin_ok : core.cmp.min core.cmp.OrdUsize buf.len outBytes.len = ok takeU := rfl
  have htake_le_buf : takeU.val ≤ buf.val.length := by rw [htake_val]; exact Nat.min_le_left _ _
  obtain ⟨headSl, tailSl, splitBack, hsplit, hhead_val, htail_val, hsplit_back⟩ :=
    split_at_mut_ok buf takeU htake_le_buf
  let srcSlice : Slice U8 := Slice.from (outBytes.val.take takeU.val) (by simp)
  have hidx_to : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      outBytes { «end» := takeU } = ok srcSlice := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index
    have hle_out : takeU.val ≤ outBytes.length := by simp [hout_len, htake_val]; exact Nat.min_le_right _ _
    dsimp only; simp only [hle_out, ↓reduceIte]
    congr 1
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 headSl srcSlice = ok srcSlice := by
    have h1 : headSl.val.length = take := by
      rw [hhead_val, List.length_take, htake_val]; exact Nat.min_eq_left (Nat.min_le_left _ _)
    have h2 : srcSlice.val.length = take := by
      simp only [srcSlice, Slice.from_val, List.length_take, hout_len, htake_val]
      exact Nat.min_eq_left (Nat.min_le_right _ _)
    exact copy_slice_ok headSl srcSlice (h1.trans h2.symm)
  let take8 : U8 := UScalar.ofNatCore take (by
    have : take ≤ 64 := Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega)
  have htry : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from takeU = ok (.Ok take8) := by
    unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
    have hle : takeU.val ≤ UScalar.max .U8 := by
      rw [u8_max_eq, htake_val]; have := Nat.min_le_right buf.val.length (64 - r.position_within_block.val); omega
    simp only [hle, ↓reduceIte]
    congr 2; apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, htake_val]
    have hlt256 : take < 2 ^ UScalarTy.U8.numBits := by
      have : take ≤ 64 := Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
      have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
    exact Nat.mod_eq_of_lt hlt256
  have hadd_pb_le : r.position_within_block.val + take8.val ≤ UScalar.max .U8 := by
    rw [u8_max_eq]; simp [take8]; omega
  have hpb_add := uscalar_add_ok r.position_within_block take8 hadd_pb_le
  have hpb_wadd := uscalar_wadd_eq r.position_within_block take8 hadd_pb_le
  let pb1 : U8 := UScalar.ofNatCore (r.position_within_block.val + take8.val) (lt_pow_of_le_max hadd_pb_le)
  have hpb1_eq : pb1.val = r.position_within_block.val + take := by simp [pb1, take8]
  have hfrom_pb : (core.convert.num.FromUsizeU8.from pb1).val = pb1.val := by
    unfold core.convert.num.FromUsizeU8.from
    change (BitVec.setWidth UScalarTy.Usize.numBits pb1.bv).toNat = pb1.bv.toNat
    rw [BitVec.toNat_setWidth]
    have : pb1.bv.toNat < 2 ^ UScalarTy.Usize.numBits := by have := pb1.hBounds; scalar_tac
    exact Nat.mod_eq_of_lt this
  have htailSl_len : tailSl.val.length = buf.val.length - take := by simp [htail_val, htake_val]
  have hback_props : ∀ (s1 : Slice U8), s1.val.length = tailSl.val.length →
      ∃ outS, splitBack (srcSlice, s1) = outS ∧
        outS.val.length = buf.val.length ∧
        (∀ k (hk : k < take) (hk' : k < outS.val.length),
          outS.val[k]'hk' = xofByte xofBlock (pos + k)) ∧
        (∀ k (hk : take ≤ k) (hk' : k < outS.val.length) (hks : k - take < s1.val.length),
          outS.val[k]'hk' = s1.val[k - take]'hks) := by
    intro s1 hs1
    have hsl : srcSlice.val.length = take := by simp [srcSlice, hout_len, htake_val]; omega
    have hbv : (splitBack (srcSlice, s1)).val = srcSlice.val ++ s1.val :=
      hsplit_back srcSlice s1 (by omega) (by omega)
    refine ⟨splitBack (srcSlice, s1), rfl, by rw [hbv]; simp [hsl, hs1, htailSl_len]; omega, ?_, ?_⟩
    · intro k hk hk'
      simp only [hbv, List.getElem_append_left (show k < srcSlice.val.length by omega)]
      have hdiv : (pos + k) / 64 = r.inner.counter.val := by omega
      have hmod : (pos + k) % 64 = r.position_within_block.val + k := by omega
      simp only [srcSlice, outBytes, Slice.from_val, List.getElem_take, List.getElem_drop,
                 xofByte, hdiv, hmod, blk]
    · intro k hk hk' hks
      simp only [hbv, List.getElem_append_right (show srcSlice.val.length ≤ k by omega), hsl]
  by_cases hwrap : pb1.val = 64
  · have hcond : core.convert.num.FromUsizeU8.from pb1 = BLOCK_LEN := by
      apply UScalar.eq_of_val_eq; rw [hfrom_pb, hwrap, block_len_eq]; rfl
    have hctr_le : r.inner.counter.val + (1#u64).val ≤ UScalar.max .U64 := by
      rw [u64_max_eq]; change r.inner.counter.val + 1 ≤ _; omega
    have hctr_add := uscalar_add_ok r.inner.counter 1#u64 hctr_le
    have hctr_wadd := uscalar_wadd_eq r.inner.counter 1#u64 hctr_le
    let ctr1 : U64 := UScalar.ofNatCore (r.inner.counter.val + (1#u64).val) (by scalar_tac)
    refine ⟨tailSl, fun s1 => splitBack (srcSlice, s1),
            { inner := { r.inner with counter := ctr1 }, position_within_block := 0#u8,
              cached_block := blk, cache_valid := false }, ?_,
            htailSl_len, hback_props, rfl, rfl, rfl, rfl, rfl,
            by simp [ctr1]; omega, fun _ => rfl, fun h0 => by simp at h0,
            ⟨by simp, by simp [ctr1]; omega, fun hf => by cases hf⟩⟩
    unfold OutputReader.fill_one_block
    simp only [hblk_step, bind_ok, Std.lift, hidx_from, hmin_ok, hsplit, uncurry_apply_pair,
               hidx_to, hcp, htry, core.result.Result.expect, hpb_add, hpb_wadd,
               show U8.wrapping_add = UScalar.wrapping_add (ty := .U8) from rfl,
               show U64.wrapping_add = UScalar.wrapping_add (ty := .U64) from rfl,
               show UScalar.ofNatCore (r.position_within_block.val + take8.val) _ = pb1 from rfl,
               hcond, ↓reduceIte, hctr_add, hctr_wadd, blk, ctr1]
  · have hcond : core.convert.num.FromUsizeU8.from pb1 ≠ BLOCK_LEN := by
      intro heq; apply hwrap; have := congrArg UScalar.val heq; rw [hfrom_pb, block_len_eq] at this; exact this
    refine ⟨tailSl, fun s1 => splitBack (srcSlice, s1),
            { r with position_within_block := pb1, cached_block := blk, cache_valid := true }, ?_,
            htailSl_len, hback_props, rfl, rfl, rfl, rfl, rfl,
            by simp [hpb1_eq, pos]; omega, fun hfull => by omega,
            fun _ => ⟨rfl, rfl⟩,
            ⟨by simp [hpb1_eq]; omega, by simp [hpb1_eq]; omega, fun _ => ⟨by simp [hpb1_eq]; omega, rfl⟩⟩⟩
    unfold OutputReader.fill_one_block
    simp only [hblk_step, bind_ok, Std.lift, hidx_from, hmin_ok, hsplit, uncurry_apply_pair,
               hidx_to, hcp, htry, core.result.Result.expect, hpb_add, hpb_wadd,
               show U8.wrapping_add = UScalar.wrapping_add (ty := .U8) from rfl,
               show UScalar.ofNatCore (r.position_within_block.val + take8.val) _ = pb1 from rfl,
               hcond, ↓reduceIte, blk]

/-- **Theorem (`output_reader_fill_exact`):** For any valid `OutputReader` state
    satisfying `ReaderInv xofBlock r` and any buffer fitting within `2^64 - 1`
    bytes, `OutputReader::fill` writes the exact XOF bytes `[pos .. pos + buf.len)`
    across partial-block cache, `xof_many` full blocks, and trailing partial block,
    advances the position by `buf.len`, and preserves `ReaderInv xofBlock`. -/
theorem output_reader_fill_exact [host : CoreHost]
    (xofBlock : Nat → Block64) (r : OutputReader) (buf : Slice U8)
    (hinv : ReaderInv xofBlock r)
    (hroom : r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length ≤ 2 ^ 64 - 1)
    (hroot : ∀ ctr : U64,
      host.root_output_block { r.inner with counter := ctr } = ok (xofBlock ctr.val))
    (hxof : ∀ (ctr : U64) (s : Slice U8),
      s.val.length % 64 = 0 →
      ∃ s', host.xof_many r.inner.platform r.inner.input_chaining_value r.inner.block
              r.inner.block_len ctr (r.inner.flags ||| 8#u8) s = ok s' ∧
            s'.val.length = s.val.length ∧
            ∀ k (_hk : k < s.val.length) (hk' : k < s'.val.length),
              s'.val[k]'hk' = xofByte xofBlock (ctr.val * 64 + k)) :
    ∃ (r' : OutputReader) (buf' : Slice U8),
      OutputReader.fill r buf = ok (r', buf') ∧
      buf'.val.length = buf.val.length ∧
      (∀ k (_hk : k < buf.val.length) (hk' : k < buf'.val.length),
        buf'.val[k]'hk' = xofByte xofBlock (r.inner.counter.val * 64 + r.position_within_block.val + k)) ∧
      r'.inner.counter.val * 64 + r'.position_within_block.val =
        r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length ∧
      r'.inner = { r.inner with counter := r'.inner.counter } ∧
      (0 < buf.val.length → 0 < r'.position_within_block.val →
        r'.cache_valid = true ∧ r'.cached_block = xofBlock r'.inner.counter.val) ∧
      ReaderInv xofBlock r' := by
  by_cases hemp : buf.val.length = 0
  · refine ⟨r, buf, output_reader_fill_empty r buf hemp, rfl, fun k hk _ => by omega, by omega,
            by cases r.inner; rfl, fun hpos => by omega, hinv⟩
  have hne : 0 < buf.val.length := by omega
  have hb0 : core.slice.Slice.is_empty buf = ok false := by
    unfold core.slice.Slice.is_empty; simp [hemp]
  have hrem := output_reader_remaining_exact r hinv.2.1
  have hblt : buf.val.length < 2 ^ 64 := usize_lt_pow64 buf.property
  have hcast_len : (UScalar.cast .U64 buf.len).val = buf.val.length := by
    rw [UScalar.cast_val_eq]; simp only [Slice.len]; exact Nat.mod_eq_of_lt (by simpa using hblt)
  have hle_rem : UScalar.cast .U64 buf.len ≤
      UScalar.ofNatCore (2 ^ 64 - 1 - (r.inner.counter.val * 64 + r.position_within_block.val))
        (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega) := by
    change (UScalar.cast .U64 buf.len).val ≤ _; simp only [UScalar.ofNatCore_val_eq, hcast_len]; omega
  -- Shared aligned-tail step for a block-aligned reader (`rA.position_within_block = 0#u8`).
  have aligned_step : ∀ (rA : OutputReader) (bA : Slice U8),
      ReaderInv xofBlock rA → rA.position_within_block = 0#u8 →
      rA.inner.counter.val * 64 + bA.val.length ≤ 2 ^ 64 - 1 →
      rA.inner.input_chaining_value = r.inner.input_chaining_value →
      rA.inner.block = r.inner.block → rA.inner.block_len = r.inner.block_len →
      rA.inner.flags = r.inner.flags → rA.inner.platform = r.inner.platform →
      ∃ (fbU flU : Usize) (ctr1 : U64) (fullSl restSl full1 : Slice U8)
        (splitBack : Slice U8 × Slice U8 → Slice U8)
        (rOut : OutputReader) (bOut : Slice U8),
        bA.len / BLOCK_LEN = ok fbU ∧
        fbU * BLOCK_LEN = ok flU ∧
        UScalar.wrapping_mul fbU BLOCK_LEN = flU ∧
        fbU.val = bA.val.length / 64 ∧ flU.val = (bA.val.length / 64) * 64 ∧
        core.slice.Slice.split_at_mut bA flU = ok ((fullSl, restSl), splitBack) ∧
        fullSl.val.length = flU.val ∧ restSl.val.length = bA.val.length - flU.val ∧
        host.xof_many rA.inner.platform rA.inner.input_chaining_value rA.inner.block
          rA.inner.block_len rA.inner.counter (rA.inner.flags ||| 8#u8) fullSl = ok full1 ∧
        rA.inner.counter + UScalar.cast .U64 fbU = ok ctr1 ∧
        UScalar.wrapping_add rA.inner.counter (UScalar.cast .U64 fbU) = ctr1 ∧
        ctr1.val = rA.inner.counter.val + fbU.val ∧
        ((restSl.val.length = 0 ∧ rOut = { rA with inner := { rA.inner with counter := ctr1 } } ∧
          bOut = splitBack (full1, restSl)) ∨
         (0 < restSl.val.length ∧ ∃ tail backT,
          OutputReader.fill_one_block { rA with inner := { rA.inner with counter := ctr1 } } restSl =
            ok (tail, backT, rOut) ∧
          tail.val.length = 0 ∧
          bOut = splitBack (full1, backT tail))) ∧
        bOut.val.length = bA.val.length ∧
        (∀ k (hk : k < bA.val.length) (hk' : k < bOut.val.length),
          bOut.val[k]'hk' = xofByte xofBlock (rA.inner.counter.val * 64 + k)) ∧
        rOut.inner.counter.val * 64 + rOut.position_within_block.val = rA.inner.counter.val * 64 + bA.val.length ∧
        rOut.inner = { r.inner with counter := rOut.inner.counter } ∧
        (0 < rOut.position_within_block.val →
          rOut.cache_valid = true ∧ rOut.cached_block = xofBlock rOut.inner.counter.val) ∧
        ReaderInv xofBlock rOut := by
    intro rA bA hinvA hpbA hroomA h1 h2 h3 h4 h5
    have hdiv := uscalar_div_ok bA.len 64#usize (by decide)
    let fbU : Usize := UScalar.ofNatCore (bA.len.val / (64#usize).val) (by
      have := Nat.div_le_self bA.len.val 64; scalar_tac)
    have hfb_val : fbU.val = bA.val.length / 64 := by simp [fbU, Slice.len]
    have hmul_le : fbU.val * (64#usize).val ≤ UScalar.max .Usize := by
      have := bA.property; rw [hfb_val]; change (bA.val.length / 64) * 64 ≤ _; scalar_tac
    have hmul := uscalar_mul_ok fbU 64#usize hmul_le
    have hwmul := uscalar_wmul_eq fbU 64#usize hmul_le
    let flU : Usize := UScalar.ofNatCore (fbU.val * (64#usize).val) (by scalar_tac)
    have hfl_val : flU.val = (bA.val.length / 64) * 64 := by simp [flU, hfb_val]
    obtain ⟨fullSl, restSl, splitBack, hsplit, hfull_v, hrest_v, hsplit_back⟩ :=
      split_at_mut_ok bA flU (by omega)
    have hfull_len : fullSl.val.length = flU.val := by rw [hfull_v]; simp; omega
    have hrest_len : restSl.val.length = bA.val.length - flU.val := by rw [hrest_v]; simp
    have hxofA : ∃ full1, host.xof_many rA.inner.platform rA.inner.input_chaining_value rA.inner.block
        rA.inner.block_len rA.inner.counter (rA.inner.flags ||| 8#u8) fullSl = ok full1 ∧
        full1.val.length = fullSl.val.length ∧
        ∀ k (hk : k < fullSl.val.length) (hk' : k < full1.val.length),
          full1.val[k]'hk' = xofByte xofBlock (rA.inner.counter.val * 64 + k) := by
      rw [h1, h2, h3, h4, h5]; exact hxof rA.inner.counter fullSl (by rw [hfull_len, hfl_val]; exact Nat.mul_mod_left _ 64)
    obtain ⟨full1, hfull1, hfull1_len, hfull1_at⟩ := hxofA
    have hfblt : fbU.val < 2 ^ 64 := by
      have h1' : fbU.val ≤ Usize.max := by have := bA.property; rw [hfb_val]; omega
      exact usize_lt_pow64 h1'
    have hcast_fb : (UScalar.cast .U64 fbU).val = fbU.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hfblt
    have hctr_le : rA.inner.counter.val + (UScalar.cast .U64 fbU).val ≤ UScalar.max .U64 := by
      rw [u64_max_eq, hcast_fb, hfb_val]; omega
    have hctr_add := uscalar_add_ok rA.inner.counter (UScalar.cast .U64 fbU) hctr_le
    have hctr_wadd := uscalar_wadd_eq rA.inner.counter (UScalar.cast .U64 fbU) hctr_le
    let ctr1 : U64 := UScalar.ofNatCore (rA.inner.counter.val + (UScalar.cast .U64 fbU).val) (by scalar_tac)
    have hctr1_val : ctr1.val = rA.inner.counter.val + fbU.val := by simp [ctr1, hcast_fb]
    by_cases hrem0 : restSl.val.length = 0
    · have hbv : (splitBack (full1, restSl)).val = full1.val ++ restSl.val :=
        hsplit_back full1 restSl (by omega) hrest_len
      refine ⟨fbU, flU, ctr1, fullSl, restSl, full1, splitBack,
              { rA with inner := { rA.inner with counter := ctr1 } },
              splitBack (full1, restSl),
              by rw [block_len_eq]; exact hdiv, by rw [block_len_eq]; exact hmul,
              by rw [block_len_eq]; exact hwmul, hfb_val, hfl_val, hsplit, hfull_len, hrest_len,
              hfull1, hctr_add, hctr_wadd, hctr1_val, Or.inl ⟨hrem0, rfl, rfl⟩,
              by rw [hbv]; simp [hfull1_len, hfull_len, hrem0]; omega, ?_,
              by simp [hpbA, hctr1_val, hfb_val]; omega,
              by cases hA : rA.inner; cases hR : r.inner
                 simp [hA, hR] at h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5],
              fun h0 => by simp [hpbA] at h0,
              ⟨by simp [hpbA], by simp [hpbA, hctr1_val, hfb_val]; omega,
               fun hcv => by have ⟨hp, _⟩ := hinvA.2.2 hcv; simp [hpbA] at hp⟩⟩
      intro k hk hk'
      simp only [hbv, List.getElem_append_left (show k < full1.val.length by omega)]
      exact hfull1_at k (by omega) (by omega)
    · have hrest_pos : 0 < restSl.val.length := by omega
      let rMid : OutputReader := { rA with inner := { rA.inner with counter := ctr1 } }
      have hrMid_inv : ReaderInv xofBlock rMid :=
        ⟨by simp [rMid, hpbA], by simp [rMid, hpbA, hctr1_val, hfb_val]; omega,
         fun hcv => by have ⟨hp, _⟩ := hinvA.2.2 hcv; simp [hpbA] at hp⟩
      have hrootA : host.root_output_block rMid.inner = ok (xofBlock ctr1.val) := by
        have heq : rMid.inner = { r.inner with counter := ctr1 } := by
          cases hA : rA.inner; cases hR : r.inner
          simp [hA, hR] at h1 h2 h3 h4 h5; simp [rMid, hA, h1, h2, h3, h4, h5]
        rw [heq]; exact hroot ctr1
      obtain ⟨tail, backT, rOut, ht, ht_len, ht_back, ho1, ho2, ho3, ho4, ho5, hrOut_pos, _, hrOut_cache, hrOut_inv⟩ :=
        fill_one_block_exact xofBlock rMid restSl hrMid_inv hrest_pos
          (by simp [rMid, hpbA, hctr1_val, hfb_val, hrest_len, hfl_val]; omega) hrootA
      have ht0 : tail.val.length = 0 := by simp [ht_len, rMid, hpbA, hrest_len, hfl_val]; omega
      obtain ⟨bT, hbT_eq, hbT_len, hbT_pfx, _⟩ := ht_back tail rfl
      have hbv : (splitBack (full1, bT)).val = full1.val ++ bT.val :=
        hsplit_back full1 bT (by omega) (by omega)
      refine ⟨fbU, flU, ctr1, fullSl, restSl, full1, splitBack, rOut,
              splitBack (full1, bT),
              by rw [block_len_eq]; exact hdiv, by rw [block_len_eq]; exact hmul,
              by rw [block_len_eq]; exact hwmul, hfb_val, hfl_val, hsplit, hfull_len, hrest_len,
              hfull1, hctr_add, hctr_wadd, hctr1_val, Or.inr ⟨hrest_pos, tail, backT, ht, ht0, by rw [hbT_eq]⟩,
              by rw [hbv]; simp [hfull1_len, hfull_len, hbT_len, hrest_len]; omega, ?_,
              by simp [rMid, hpbA, hctr1_val, hfb_val, hrest_len, hfl_val] at hrOut_pos
                 have hmin : min (bA.val.length - bA.val.length / 64 * 64) 64 = bA.val.length - bA.val.length / 64 * 64 := by omega
                 rw [hmin] at hrOut_pos; omega,
              by cases hO : rOut.inner; cases hR : r.inner
                 simp [rMid, hO, hR] at ho1 ho2 ho3 ho4 ho5 h1 h2 h3 h4 h5
                 simp [ho1, ho2, ho3, ho4, ho5, h1, h2, h3, h4, h5],
              hrOut_cache, hrOut_inv⟩
      intro k hk hk'
      by_cases hkf : k < flU.val
      · simp only [hbv, List.getElem_append_left (show k < full1.val.length by omega)]
        exact hfull1_at k (by omega) (by omega)
      · simp only [hbv, List.getElem_append_right (show full1.val.length ≤ k by omega), hfull1_len, hfull_len]
        have hk'2 : k - flU.val < min restSl.val.length (64 - rMid.position_within_block.val) := by
          simp [rMid, hpbA, hrest_len, hfl_val]; omega
        have h := hbT_pfx (k - flU.val) hk'2 (by omega)
        simpa [rMid, hpbA, hctr1_val, hfb_val, hfl_val,
               show (rA.inner.counter.val + bA.val.length / 64) * 64 + (k - bA.val.length / 64 * 64) =
                    rA.inner.counter.val * 64 + k by omega] using h
  by_cases hpb0 : r.position_within_block = 0#u8
  · obtain ⟨fbU, flU, ctr1, fullSl, restSl, full1, splitBack, rOut, bOut,
            hdiv, hmul, hwmul, hfb, hfl, hsplit, hfl_len, hrest_len, hfull1,
            hctr_add, hctr_wadd, hctr1_val, hcases, hbOut_len, hbOut_at, hrOut_pos, hrOut_in, hrOut_cache, hrOut_inv⟩ :=
      aligned_step r buf hinv hpb0 (by simp [hpb0] at hroom; exact hroom) rfl rfl rfl rfl rfl
    refine ⟨rOut, bOut, ?_, hbOut_len, by simpa [hpb0] using hbOut_at, by simpa [hpb0] using hrOut_pos,
            hrOut_in, fun _ => hrOut_cache, hrOut_inv⟩
    have hrest_lt : restSl.len < BLOCK_LEN := by
      rw [block_len_eq]; change restSl.val.length < 64
      exact (by intro a b h; omega : ∀ a b, b = a - (a / 64) * 64 → b < 64) _ _ (by rw [hrest_len, hfl])
    unfold OutputReader.fill
    simp only [hb0, bind_ok, Bool.false_eq_true, ↓reduceIte, Std.lift, hrem, massert, hle_rem]
    simp only [hpb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, bind_ok, hmul, hwmul,
               show Usize.wrapping_mul = UScalar.wrapping_mul (ty := .Usize) from rfl,
               show U64.wrapping_add = UScalar.wrapping_add (ty := .U64) from rfl,
               decide_true, Bool.or_true, hsplit, uncurry_apply_pair, root_flag_eq,
               platform.Platform.xof_many, hfull1, hctr_add, hctr_wadd, hrest_lt, Std.lift]
    rcases hcases with ⟨hrem0, rfl, rfl⟩ | ⟨hrem_pos, tail, backT, ht, ht0, rfl⟩
    · have hb1 : core.slice.Slice.is_empty restSl = ok true := by unfold core.slice.Slice.is_empty; simp [hrem0]
      simp only [hb1, bind_ok, ↓reduceIte, hpb0]
    · have hb1 : core.slice.Slice.is_empty restSl = ok false := by unfold core.slice.Slice.is_empty; simp [show restSl.val.length ≠ 0 by omega]
      have ht_emp : core.slice.Slice.is_empty tail = ok true := by unfold core.slice.Slice.is_empty; simp [ht0]
      simp only [hpb0] at ht
      simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.or_true, ht]
      simp [ht_emp, bind_ok, massert, List.eq_nil_of_length_eq_zero ht0]
  · have hpb_ne : (r.position_within_block != 0#u8) = true := by simp [bne_iff_ne, hpb0]
    obtain ⟨buf1, back1, r1, hf1, hb1_len, hback1, hi1, hi2, hi3, hi4, hi5, hr1_pos, hr1_pb0, hr1_cache, hr1_inv⟩ :=
      fill_one_block_exact xofBlock r buf hinv hne hroom (by simpa using hroot r.inner.counter)
    by_cases hbuf1_0 : buf1.val.length = 0
    · have hbe1 : core.slice.Slice.is_empty buf1 = ok true := by unfold core.slice.Slice.is_empty; simp [hbuf1_0]
      have htake_all : min buf.val.length (64 - r.position_within_block.val) = buf.val.length := by omega
      obtain ⟨outS, houtS_eq, hb_len, hb_pfx, _⟩ := hback1 buf1 rfl
      refine ⟨r1, outS, ?_, hb_len, fun k hk hk' => hb_pfx k (by omega) hk',
              by rw [hr1_pos, htake_all],
              by cases h1' : r1.inner; cases hR : r.inner
                 simp [h1', hR] at hi1 hi2 hi3 hi4 hi5; simp [hi1, hi2, hi3, hi4, hi5],
              fun _ => hr1_cache, hr1_inv⟩
      unfold OutputReader.fill
      simp only [hb0, bind_ok, Bool.false_eq_true, ↓reduceIte, Std.lift, hrem, massert, hle_rem,
                 hpb_ne, hf1]
      simp [hbe1, bind_ok, houtS_eq, List.eq_nil_of_length_eq_zero hbuf1_0]
    · have hbe1 : core.slice.Slice.is_empty buf1 = ok false := by unfold core.slice.Slice.is_empty; simp [hbuf1_0]
      have htake_full : min buf.val.length (64 - r.position_within_block.val) = 64 - r.position_within_block.val := by omega
      have hr1_pb_eq : r1.position_within_block = 0#u8 := hr1_pb0 htake_full
      obtain ⟨fbU, flU, ctr1, fullSl, restSl, full1, splitBack, rOut, bOut,
              hdiv, hmul, hwmul, hfb, hfl, hsplit, hfl_len, hrest_len, hfull1,
              hctr_add, hctr_wadd, hctr1_val, hcases, hbOut_len, hbOut_at, hrOut_pos, hrOut_in, hrOut_cache, hrOut_inv⟩ :=
        aligned_step r1 buf1 hr1_inv hr1_pb_eq
          (by rw [hr1_pb_eq] at hr1_pos; simp at hr1_pos; omega) hi1 hi2 hi3 hi4 hi5
      obtain ⟨outS, houtS_eq, hout_len, hout_pfx, hout_sfx⟩ := hback1 bOut hbOut_len
      refine ⟨rOut, outS, ?_, hout_len, ?_, ?_, hrOut_in, fun _ => hrOut_cache, hrOut_inv⟩
      · have hrest_lt : restSl.len < BLOCK_LEN := by
          rw [block_len_eq]; change restSl.val.length < 64
          exact (by intro a b h; omega : ∀ a b, b = a - (a / 64) * 64 → b < 64) _ _ (by rw [hrest_len, hfl])
        unfold OutputReader.fill
        simp only [hb0, bind_ok, Bool.false_eq_true, ↓reduceIte, Std.lift, hrem, massert, hle_rem]
        simp only [hpb_ne, ↓reduceIte, hf1, bind_ok]
        simp only [hbe1, bind_ok, Bool.false_eq_true, ↓reduceIte,
                   hdiv, hmul, hwmul, hr1_pb_eq,
                   show Usize.wrapping_mul = UScalar.wrapping_mul (ty := .Usize) from rfl,
                   show U64.wrapping_add = UScalar.wrapping_add (ty := .U64) from rfl,
                   decide_true, Bool.or_true, ite_self, hsplit, uncurry_apply_pair, root_flag_eq, Std.lift,
                   platform.Platform.xof_many, hfull1, hctr_add, hctr_wadd, hrest_lt]
        rcases hcases with ⟨hrem0, rfl, rfl⟩ | ⟨hrem_pos, tail, backT, ht, ht0, rfl⟩
        · have hb2 : core.slice.Slice.is_empty restSl = ok true := by unfold core.slice.Slice.is_empty; simp [hrem0]
          simp only [hb2, bind_ok, ↓reduceIte, decide_true, Bool.or_true, houtS_eq, hr1_pb_eq]
        · have hb2 : core.slice.Slice.is_empty restSl = ok false := by unfold core.slice.Slice.is_empty; simp [show restSl.val.length ≠ 0 by omega]
          have ht_emp : core.slice.Slice.is_empty tail = ok true := by unfold core.slice.Slice.is_empty; simp [ht0]
          simp only [hr1_pb_eq] at ht
          simp only [hb2, bind_ok, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.or_true, ht]
          simp [ht_emp, bind_ok, massert, houtS_eq, List.eq_nil_of_length_eq_zero ht0]
      · intro k hk hk'
        let take := min buf.val.length (64 - r.position_within_block.val)
        by_cases hkt : k < take
        · exact hout_pfx k hkt hk'
        · have hsub : k - take < buf1.val.length := by rw [hb1_len]; exact Nat.sub_lt_sub_right (by omega) hk
          have hsub' : k - take < bOut.val.length := by rw [hbOut_len]; exact hsub
          rw [hout_sfx k (by omega) hk' hsub']
          have h := hbOut_at (k - take) hsub hsub'
          rw [hr1_pb_eq] at hr1_pos; simp at hr1_pos
          simpa [show r1.inner.counter.val * 64 + (k - take) =
                 r.inner.counter.val * 64 + r.position_within_block.val + k by omega] using h
      · rw [hrOut_pos, hb1_len, htake_full]; rw [hr1_pb_eq, htake_full] at hr1_pos; simp at hr1_pos
        rw [hr1_pos]
        exact (by intro a b c h; omega : ∀ a b c, b ≤ c → a + b + (c - b) = a + c) _ _ _
          (by rw [← htake_full]; exact Nat.min_le_left ..)

/-- **Theorem (`output_reader_fill_compose`):** Two consecutive legal `OutputReader::fill`
    calls preserve stream identity (`r2.inner = { r.inner with counter := r2.inner.counter }`),
    produce the exact concatenated XOF stream `[pos0 .. pos0 + buf1.len + buf2.len)`,
    advance the byte position by `buf1.len + buf2.len`, and preserve `ReaderInv xofBlock`. -/
theorem output_reader_fill_compose [host : CoreHost]
    (xofBlock : Nat → Block64) (r : OutputReader) (buf1 buf2 : Slice U8)
    (hinv : ReaderInv xofBlock r)
    (hroom : r.inner.counter.val * 64 + r.position_within_block.val + buf1.val.length + buf2.val.length ≤ 2 ^ 64 - 1)
    (hroot : ∀ ctr : U64,
      host.root_output_block { r.inner with counter := ctr } = ok (xofBlock ctr.val))
    (hxof : ∀ (ctr : U64) (s : Slice U8),
      s.val.length % 64 = 0 →
      ∃ s', host.xof_many r.inner.platform r.inner.input_chaining_value r.inner.block
              r.inner.block_len ctr (r.inner.flags ||| 8#u8) s = ok s' ∧
            s'.val.length = s.val.length ∧
            ∀ k (_hk : k < s.val.length) (hk' : k < s'.val.length),
              s'.val[k]'hk' = xofByte xofBlock (ctr.val * 64 + k)) :
    ∃ (r1 r2 : OutputReader) (out1 out2 : Slice U8),
      OutputReader.fill r buf1 = ok (r1, out1) ∧
      OutputReader.fill r1 buf2 = ok (r2, out2) ∧
      (out1.val ++ out2.val).length = buf1.val.length + buf2.val.length ∧
      (∀ k (_hk : k < buf1.val.length + buf2.val.length) (hk' : k < (out1.val ++ out2.val).length),
        (out1.val ++ out2.val)[k]'hk' =
          xofByte xofBlock (r.inner.counter.val * 64 + r.position_within_block.val + k)) ∧
      r2.inner.counter.val * 64 + r2.position_within_block.val =
        r.inner.counter.val * 64 + r.position_within_block.val + buf1.val.length + buf2.val.length ∧
      r2.inner = { r.inner with counter := r2.inner.counter } ∧
      ReaderInv xofBlock r2 := by
  obtain ⟨r1, out1, hf1, ho1_len, ho1_at, hr1_pos, hr1_in, _, hr1_inv⟩ :=
    output_reader_fill_exact xofBlock r buf1 hinv (by omega) hroot hxof
  have hroot1 : ∀ ctr : U64, host.root_output_block { r1.inner with counter := ctr } = ok (xofBlock ctr.val) := by
    intro ctr
    have heq : { r1.inner with counter := ctr } = { r.inner with counter := ctr } := by
      rw [hr1_in]
    rw [heq]; exact hroot ctr
  have hxof1 : ∀ (ctr : U64) (s : Slice U8), s.val.length % 64 = 0 →
      ∃ s', host.xof_many r1.inner.platform r1.inner.input_chaining_value r1.inner.block
              r1.inner.block_len ctr (r1.inner.flags ||| 8#u8) s = ok s' ∧
            s'.val.length = s.val.length ∧
            ∀ k (_hk : k < s.val.length) (hk' : k < s'.val.length),
              s'.val[k]'hk' = xofByte xofBlock (ctr.val * 64 + k) := by
    rw [hr1_in]; exact hxof
  obtain ⟨r2, out2, hf2, ho2_len, ho2_at, hr2_pos, hr2_in, _, hr2_inv⟩ :=
    output_reader_fill_exact xofBlock r1 buf2 hr1_inv (by omega) hroot1 hxof1
  refine ⟨r1, r2, out1, out2, hf1, hf2, by simp [ho1_len, ho2_len], ?_,
          by omega, by rw [hr2_in, hr1_in], hr2_inv⟩
  intro k hk hk'
  by_cases h1 : k < buf1.val.length
  · simp only [List.getElem_append_left (show k < out1.val.length by omega)]
    exact ho1_at k h1 (by omega)
  · simp only [List.getElem_append_right (show out1.val.length ≤ k by omega), ho1_len]
    have h2 := ho2_at (k - buf1.val.length) (by omega) (by omega)
    simpa [hr1_pos, show r.inner.counter.val * 64 + r.position_within_block.val + buf1.val.length + (k - buf1.val.length) =
           r.inner.counter.val * 64 + r.position_within_block.val + k by omega] using h2

end CoreVerify
