-- Formal verification of `Block`, `Blocks`, `Part`, `Prepared::part`, and `Batch`
-- in `blake3-servil-core` (`dev` and `release` profiles, zero axioms).
import Aeneas
import Api.Funs
import XofAndHasher

open Aeneas Aeneas.Std Result ControlFlow Error core_api

set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.concreteInstances false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace CoreVerify
open Classical

/-- Helper: `BLOCK_LEN = 64#usize` and basic `Usize` bounds. -/
theorem core_block_len_eq : block.Block.ZERO.val.length = 64 := by
  simp [block.Block.ZERO]

theorem block_len_64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
theorem block_len_val : BLOCK_LEN.val = 64 := by rw [block_len_64]; rfl
theorem block_len_ne0 : BLOCK_LEN.val ≠ 0 := by rw [block_len_val]; omega

private theorem res_ok_bind {α β : Type _} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := by simp [Bind.bind, bind_ok]
private theorem res_fail_bind {α β : Type _} (e : Error) (f : α → Result β) :
    (do let y ← fail e; f y) = fail e := by simp [Bind.bind, bind_fail]

theorem sixtyfour_lt_usize_pow : 64 < 2 ^ UScalarTy.Usize.numBits := by
  have hb := (64#usize : Usize).hBounds
  simpa using hb

theorem slice_len_le_max {T : Type _} (s : Slice T) : s.val.length ≤ UScalar.max .Usize := by
  have hb : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have h := s.len.hBounds; simp [Slice.len] at h; exact h
  have hm : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by
    simp [UScalar.max, UScalar.cMax, Usize.numBits]
  omega

theorem div_ceil_64_ok (n : Usize) :
    core.num.Usize.div_ceil n BLOCK_LEN =
      ok (UScalar.ofNatCore ((n.val + 63) / 64) (by
        have hb := n.hBounds
        have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
        by_cases h0 : n.val = 0
        · rw [h0]; exact hpos
        · omega)) := by
  unfold core.num.Usize.div_ceil UScalar.div_ceil
  rw [block_len_64]
  have hne : ¬ ((64#usize : Usize).val = 0) := by decide
  simp only [hne, ↓reduceDIte]
  congr 1

/-- Mathematical `blocks_per(n) = max(ceil(n / 64), 1)`. -/
def blocksPerNat (n : Nat) : Nat := max ((n + 63) / 64) 1

theorem ord_usize_max_val (a b : Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdUsize.max
  by_cases h : b < a
  · have hlt : b.val < a.val := h
    simp only [h, ↓reduceIte]; omega
  · have hle : a.val ≤ b.val := by
      have : ¬ (b.val < a.val) := h; omega
    simp only [h, ↓reduceIte]; omega

theorem blocks_per_exact (message_len : Usize) :
    block.blocks_per message_len =
      ok (UScalar.ofNatCore (blocksPerNat message_len.val) (by
        unfold blocksPerNat
        have hb := message_len.hBounds
        have h64 := sixtyfour_lt_usize_pow
        omega)) := by
  unfold block.blocks_per
  rw [div_ceil_64_ok]
  simp only [bind_ok]
  congr 1; apply UScalar.eq_of_val_eq
  rw [ord_usize_max_val, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
  rfl

/-! ### 64-byte block ↔ byte bijection lemmas -/

theorem length_flattenBlocks (bs : List (Array U8 64#usize)) :
    (flattenBlocks bs).length = bs.length * 64 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [flattenBlocks, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have hb : b.val.length = 64 := b.property
    have ih' : (tl.map fun a => a.val).flatten.length = tl.length * 64 := ih
    omega

theorem unflattenBlocksAux_flattenBlocks (bs : List (Array U8 64#usize)) :
    unflattenBlocksAux bs.length (flattenBlocks bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hb : b.val.length = 64 := b.property
    have hlen : 64 ≤ (flattenBlocks (b :: tl)).length := by
      rw [length_flattenBlocks]; simp
    have htake : (flattenBlocks (b :: tl)).take 64 = b.val := by
      simp [flattenBlocks, hb]
    have hdrop : (flattenBlocks (b :: tl)).drop 64 = flattenBlocks tl := by
      simp [flattenBlocks, hb]
    have hblk : Array.from ((flattenBlocks (b :: tl)).take 64)
        (by rw [List.length_take]; simp; omega) = b := by
      apply Aeneas.Std.Array.ext
      simp only [Array.from_val, htake]
    simp only [List.length_cons, unflattenBlocksAux, hlen, ↓reduceDIte, hdrop, ih, hblk]

theorem unflattenBlocks_flattenBlocks (bs : List (Array U8 64#usize)) :
    unflattenBlocks (flattenBlocks bs) = some bs := by
  unfold unflattenBlocks
  have hlen := length_flattenBlocks bs
  have hmod : (flattenBlocks bs).length % 64 = 0 := by rw [hlen]; exact Nat.mul_mod_left _ 64
  have hdiv : (flattenBlocks bs).length / 64 = bs.length := by rw [hlen]; exact Nat.mul_div_cancel _ (by decide)
  simp only [hmod, ↓reduceIte, hdiv, unflattenBlocksAux_flattenBlocks]

theorem unflattenBlocksAux_sound : ∀ (n : Nat) (bytes : List U8) (bs : List (Array U8 64#usize)),
    unflattenBlocksAux n bytes = some bs → flattenBlocks bs = bytes ∧ bs.length = n
  | 0, [], bs, h => by simp [unflattenBlocksAux] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, _ :: _, _, h => by simp [unflattenBlocksAux] at h
  | n + 1, bytes, bs, h => by
    unfold unflattenBlocksAux at h
    split at h
    · rename_i h64
      cases hrec : unflattenBlocksAux n (bytes.drop 64) with
      | none => simp [hrec] at h
      | some rest =>
        simp [hrec] at h; subst h
        obtain ⟨hfl, hlen⟩ := unflattenBlocksAux_sound n (bytes.drop 64) rest hrec
        refine ⟨?_, by simp [hlen]⟩
        simp only [flattenBlocks, List.map_cons, List.flatten_cons, Array.from_val]
        rw [show (rest.map fun a => a.val).flatten = bytes.drop 64 from hfl]
        exact List.take_append_drop 64 bytes
    · simp at h

theorem unflattenBlocksAux_exists : ∀ (n : Nat) (bytes : List U8),
    bytes.length = n * 64 →
    ∃ bs, unflattenBlocksAux n bytes = some bs ∧ flattenBlocks bs = bytes ∧ bs.length = n
  | 0, bytes, h => by
    cases bytes with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons _ _ => simp at h
  | n + 1, bytes, h => by
    have h64 : 64 ≤ bytes.length := by omega
    have hdrop : (bytes.drop 64).length = n * 64 := by rw [List.length_drop]; omega
    obtain ⟨rest, hrec, hfl, hlen⟩ := unflattenBlocksAux_exists n (bytes.drop 64) hdrop
    let blk : Array U8 64#usize := Array.from (bytes.take 64) (by rw [List.length_take]; simp; omega)
    refine ⟨blk :: rest, ?_, ?_, by simp [hlen]⟩
    · simp only [unflattenBlocksAux, h64, ↓reduceDIte, hrec, blk]
    · simp only [flattenBlocks, List.map_cons, List.flatten_cons, blk, Array.from_val]
      rw [show (rest.map fun a => a.val).flatten = bytes.drop 64 from hfl]
      exact List.take_append_drop 64 bytes

theorem unflattenBlocks_eq_some (bytes : List U8) (hmod : bytes.length % 64 = 0) :
    ∃ bs, unflattenBlocks bytes = some bs ∧ flattenBlocks bs = bytes ∧ bs.length = bytes.length / 64 := by
  have hmul : bytes.length = (bytes.length / 64) * 64 := by omega
  obtain ⟨bs, haux, hfl, hlen⟩ := unflattenBlocksAux_exists (bytes.length / 64) bytes hmul
  exact ⟨bs, by simp only [unflattenBlocks, hmod, ↓reduceIte, haux], hfl, hlen⟩

/-- **Theorem (`block_bytes_exact`):** `Block::bytes` returns the exact contiguous
    byte flattening `flattenBlocks blocks.val` of length `blocks.len * 64`. -/
theorem block_bytes_exact (blocks : Slice block.Block)
    (hfit : blocks.val.length * 64 ≤ UScalar.max .Usize) :
    ∃ out : Slice U8,
      block.Block.bytes blocks = ok out ∧
      out.val = flattenBlocks blocks.val ∧
      out.val.length = blocks.val.length * 64 := by
  have hlen : (flattenBlocks blocks.val).length = blocks.val.length * 64 := length_flattenBlocks blocks.val
  have hle : (flattenBlocks blocks.val).length ≤ Usize.max := by rw [hlen]; scalar_tac
  refine ⟨Slice.from (flattenBlocks blocks.val) hle, ?_, by simp [Slice.from_val], by simp [Slice.from_val, hlen]⟩
  unfold block.Block.bytes block.Block.blocks_as_bytes_raw
  simp only [hle, ↓reduceDIte]

/-- **Theorem (`block_bytes_mut_exact`):** `Block::bytes_mut` returns the exact byte
    flattening `flattenBlocks blocks.val` together with a faithful backward reconstruction
    satisfying `flattenBlocks (back s').val = s'.val`, `(back s').val.length = blocks.val.length`,
    and exact round-trip `back out = blocks`. -/
theorem block_bytes_mut_exact (blocks : Slice block.Block)
    (hfit : blocks.val.length * 64 ≤ UScalar.max .Usize) :
    ∃ (out : Slice U8) (back : Slice U8 → Slice block.Block),
      block.Block.bytes_mut blocks = ok (out, back) ∧
      out.val = flattenBlocks blocks.val ∧
      out.val.length = blocks.val.length * 64 ∧
      back out = blocks ∧
      ∀ (s' : Slice U8), s'.val.length = blocks.val.length * 64 →
        flattenBlocks (back s').val = s'.val ∧
        (back s').val.length = blocks.val.length := by
  have hlen : (flattenBlocks blocks.val).length = blocks.val.length * 64 := length_flattenBlocks blocks.val
  have hle : (flattenBlocks blocks.val).length ≤ Usize.max := by rw [hlen]; scalar_tac
  let out : Slice U8 := Slice.from (flattenBlocks blocks.val) hle
  let back : Slice U8 → Slice block.Block := fun s' =>
    match unflattenBlocks s'.val with
    | some bs' => if hbl : bs'.length ≤ Usize.max then Slice.from bs' hbl else blocks
    | none => blocks
  refine ⟨out, back, ?_, by simp [out, Slice.from_val], by simp [out, Slice.from_val, hlen], ?_, ?_⟩
  · unfold block.Block.bytes_mut block.Block.blocks_as_bytes_mut_raw
    simp only [hle, ↓reduceDIte]
    rfl
  · simp only [back, out, Slice.from_val]
    rw [unflattenBlocks_flattenBlocks]
    simp only [blocks.property, ↓reduceDIte]
    apply Slice.ext; simp [Slice.from_val]
  · intro s' hs'
    have hmod : s'.val.length % 64 = 0 := by rw [hs']; exact Nat.mul_mod_left _ 64
    obtain ⟨bs', hunf, hfl', hblen'⟩ := unflattenBlocks_eq_some s'.val hmod
    have hbl_eq : bs'.length = blocks.val.length := by
      rw [hblen', hs']; exact Nat.mul_div_cancel _ (by decide)
    have hbl_le : bs'.length ≤ Usize.max := by rw [hbl_eq]; exact blocks.property
    dsimp only [back]
    rw [hunf]; simp only [hbl_le, ↓reduceDIte, Slice.from_val]
    exact ⟨hfl', hbl_eq⟩

/-- **Theorem (`block_from_bytes_empty`):** `Block::from_bytes` accepts any empty
    byte slice regardless of alignment and returns an empty `Slice Block`. -/
theorem block_from_bytes_empty [host : CoreHost] (bytes : Slice U8)
    (hemp : bytes.val.length = 0) :
    block.Block.from_bytes bytes = ok (some (Array.to_slice (Std.Array.empty block.Block))) := by
  unfold block.Block.from_bytes core.slice.Slice.is_empty
  simp [hemp, Std.lift]

/-- **Theorem (`block_from_bytes_misaligned`):** `Block::from_bytes` rejects any
    non-empty slice whose pointer is not 64-byte aligned (`bytes_align_offset ≠ 0`). -/
theorem block_from_bytes_misaligned [host : CoreHost]
    (bytes : Slice U8) (off : Usize)
    (hne : 0 < bytes.val.length)
    (hoff : host.bytes_align_offset bytes = ok off)
    (hbad : off.val ≠ 0) :
    block.Block.from_bytes bytes = ok none := by
  unfold block.Block.from_bytes core.slice.Slice.is_empty
  have hne0 : bytes.val.length ≠ 0 := by omega
  have hne_u : (off != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]; intro heq; exact hbad (by simpa using congrArg UScalar.val heq)
  simp only [block.Block.bytes_align_offset, hne0, decide_false, bind_ok,
             Bool.false_eq_true, ↓reduceIte, hoff, hne_u]

/-- **Theorem (`block_from_bytes_partial`):** `Block::from_bytes` rejects any
    aligned non-empty slice whose length is not a multiple of 64. -/
theorem block_from_bytes_partial [host : CoreHost]
    (bytes : Slice U8)
    (hne : 0 < bytes.val.length)
    (hrem : bytes.val.length % 64 ≠ 0)
    (hoff : host.bytes_align_offset bytes = ok 0#usize) :
    block.Block.from_bytes bytes = ok none := by
  have hrem_ok := uscalar_rem_ok bytes.len BLOCK_LEN block_len_ne0
  have hne0 : bytes.val.length ≠ 0 := by omega
  unfold block.Block.from_bytes core.slice.Slice.is_empty
  simp only [block.Block.bytes_align_offset, hne0, decide_false, bind_ok,
             Bool.false_eq_true, ↓reduceIte, hoff, bne_self_eq_false, hrem_ok]
  have hrem_ne : (UScalar.ofNatCore (bytes.len.val % BLOCK_LEN.val)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero block_len_ne0)) BLOCK_LEN.hBounds) != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    intro heq
    have := congrArg UScalar.val heq
    simp only [UScalar.ofNatCore_val_eq, Slice.len, block_len_val] at this
    exact hrem (by simpa using this)
  simp only [hrem_ne, ↓reduceIte]

/-- **Theorem (`block_from_bytes_aligned_multiple`):** `Block::from_bytes` accepts
    any 64-byte-aligned slice whose length is a multiple of 64 and reconstructs exact
    blocks satisfying `flattenBlocks out.val = bytes.val` and `out.val.length = bytes.len / 64`. -/
theorem block_from_bytes_aligned_multiple [host : CoreHost]
    (bytes : Slice U8)
    (hne : 0 < bytes.val.length)
    (hmult : bytes.val.length % 64 = 0)
    (hoff : host.bytes_align_offset bytes = ok 0#usize) :
    ∃ out : Slice block.Block,
      block.Block.from_bytes bytes = ok (some out) ∧
      flattenBlocks out.val = bytes.val ∧
      out.val.length = bytes.val.length / 64 := by
  have hrem_ok := uscalar_rem_ok bytes.len BLOCK_LEN block_len_ne0
  have hne0 : bytes.val.length ≠ 0 := by omega
  have hrem_eq0 : UScalar.ofNatCore (bytes.len.val % BLOCK_LEN.val)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero block_len_ne0)) BLOCK_LEN.hBounds) = 0#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len, block_len_val] using hmult
  obtain ⟨bs, hunf, hfl, hblen⟩ := unflattenBlocks_eq_some bytes.val hmult
  have hble : bs.length ≤ Usize.max := by
    rw [hblen]; exact Nat.le_trans (Nat.div_le_self _ _) bytes.property
  refine ⟨Slice.from bs hble, ?_, by simp [Slice.from_val, hfl], by simp [Slice.from_val, hblen]⟩
  unfold block.Block.from_bytes core.slice.Slice.is_empty block.Block.bytes_as_blocks_raw
  simp only [block.Block.bytes_align_offset, hne0, decide_false, bind_ok,
             Bool.false_eq_true, ↓reduceIte, hoff, bne_self_eq_false,
             hrem_ok, hrem_eq0, hunf, hble, ↓reduceDIte]

/-- Helper: `sliceIterAnyAux` for `b != 0#u8` returns `true` iff some remaining byte is nonzero. -/
private theorem slice_iter_any_nonzero_aux (s : Slice U8) :
    ∀ (fuel idx : Nat), idx + fuel = s.val.length →
      ∃ it', sliceIterAnyAux (T := U8) (F := block.Blocks.from_zero_padded.closure) rfl
        block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
        s fuel () idx =
      ok (decide (∃ j, idx ≤ j ∧ ∃ hj : j < s.val.length, s.val[j]'hj ≠ 0#u8), it')
  | 0, idx, hlen => by
    refine ⟨⟨s, idx⟩, ?_⟩
    unfold sliceIterAnyAux
    have hno : ¬ (∃ j, idx ≤ j ∧ ∃ hj : j < s.val.length, s.val[j]'hj ≠ 0#u8) := by
      rintro ⟨j, hge, hj, _⟩; omega
    rw [decide_eq_false hno]
  | fuel + 1, idx, hlen => by
    have hlt : idx < s.val.length := by omega
    unfold sliceIterAnyAux
    simp only [hlt, ↓reduceDIte,
      block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool,
      block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,
      bind_ok, cast_eq]
    by_cases hnz : s.val[idx]'hlt ≠ 0#u8
    · refine ⟨⟨s, idx + 1⟩, ?_⟩
      have hne : (s.val[idx]'hlt != 0#u8) = true := by simp [bne_iff_ne, hnz]
      have hex : ∃ j, idx ≤ j ∧ ∃ hj : j < s.val.length, s.val[j]'hj ≠ 0#u8 :=
        ⟨idx, Nat.le_refl _, hlt, hnz⟩
      rw [hne, decide_eq_true hex]; rfl
    · have hz : s.val[idx]'hlt = 0#u8 := Classical.not_not.mp hnz
      have hne : (s.val[idx]'hlt != 0#u8) = false := by simp [hz]
      obtain ⟨it', hrec⟩ := slice_iter_any_nonzero_aux s fuel (idx + 1) (by omega)
      refine ⟨it', ?_⟩
      simp only [hne]
      change (if false = true then _ else _) = _
      simp only [Bool.false_eq_true, ↓reduceIte, hrec]
      congr 2; apply decide_eq_decide.mpr; constructor
      · rintro ⟨j, hge, hj, hne'⟩; exact ⟨j, by omega, hj, hne'⟩
      · rintro ⟨j, hge, hj, hne'⟩
        by_cases heq : j = idx
        · subst heq; exact absurd hz hne'
        · exact ⟨j, by omega, hj, hne'⟩

/-- **Theorem (`blocks_from_bytes_zero_padded_empty`):** `Blocks::from_bytes_zero_padded`
    accepts `len = 0` for ANY byte slice (aligned or not) and returns empty `Blocks`. -/
theorem blocks_from_bytes_zero_padded_empty [host : CoreHost] (bytes : Slice U8) :
    block.Blocks.from_bytes_zero_padded bytes 0#usize =
      ok (some { ptr := .mkDangling, len := 0#usize, _borrow := () }) := by
  unfold block.Blocks.from_bytes_zero_padded block.Blocks.from_parts
  rw [div_ceil_64_ok]
  simp [Std.lift, massert, core.ptr.non_null.NonNull.dangling]

/-- **Theorem (`blocks_from_bytes_zero_padded_overflow`):** refuses `len > 0`
    whose next multiple of 64 overflows `usize::MAX`. -/
theorem blocks_from_bytes_zero_padded_overflow [host : CoreHost]
    (bytes : Slice U8) (len : Usize)
    (hpos : 0 < len.val)
    (hov : UScalar.max .Usize < (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64))) :
    block.Blocks.from_bytes_zero_padded bytes len = ok none := by
  have hne0 : len ≠ 0#usize := by intro h; rw [h] at hpos; simp at hpos
  have hcm : core.num.Usize.checked_next_multiple_of len BLOCK_LEN = ok none := by
    unfold core.num.Usize.checked_next_multiple_of
    rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hnot : ¬ ((if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize) := by omega
    simpa using hnot
  unfold block.Blocks.from_bytes_zero_padded
  simp [hne0, hcm, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- **Theorem (`blocks_from_bytes_zero_padded_short`):** refuses `len > 0` when
    `bytes.len < nextMultipleOf(len, 64)`. -/
theorem blocks_from_bytes_zero_padded_short [host : CoreHost]
    (bytes : Slice U8) (len : Usize)
    (hpos : 0 < len.val)
    (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
    (hshort : bytes.val.length < (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64))) :
    block.Blocks.from_bytes_zero_padded bytes len = ok none := by
  let next := if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)
  have hne0 : len ≠ 0#usize := by intro h; rw [h] at hpos; simp at hpos
  have hcm : core.num.Usize.checked_next_multiple_of len BLOCK_LEN =
      ok (some (UScalar.ofNatCore next (lt_pow_of_le_max hfit))) := by
    unfold core.num.Usize.checked_next_multiple_of
    rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hle : (if len.val % (64#usize : Usize).val = 0 then len.val else len.val + ((64#usize : Usize).val - len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize := hfit
    simp only [hle, ↓reduceDIte]
    rfl
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := UScalar.ofNatCore next (lt_pow_of_le_max hfit) } = ok none := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.get
    dsimp only
    have hnot : ¬ (next ≤ bytes.val.length) := by omega
    simp [hnot]
  unfold block.Blocks.from_bytes_zero_padded
  simp [hne0, hcm, hget, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]


/-- **Theorem (`blocks_from_bytes_zero_padded_misaligned`):** refuses `len > 0`
    when the covered prefix `[..nextMultipleOf(len, 64)]` fits in `bytes` but is
    not 64-byte aligned (`bytes_align_offset ≠ 0`). -/
theorem blocks_from_bytes_zero_padded_misaligned [host : CoreHost]
    (bytes : Slice U8) (len off : Usize)
    (hpos : 0 < len.val)
    (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
    (hlen_ok : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ bytes.val.length)
    (hoff : host.bytes_align_offset (Slice.from (bytes.val.take
      (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)))
      (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)) = ok off)
    (hbad : off.val ≠ 0) :
    block.Blocks.from_bytes_zero_padded bytes len = ok none := by
  let next := if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)
  have hnext_pos : 0 < next := by dsimp [next]; split <;> omega
  have hne0 : len ≠ 0#usize := by intro h; rw [h] at hpos; simp at hpos
  let nextU : Usize := UScalar.ofNatCore next (lt_pow_of_le_max hfit)
  have hcm : core.num.Usize.checked_next_multiple_of len BLOCK_LEN = ok (some nextU) := by
    unfold core.num.Usize.checked_next_multiple_of; rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    simp only [show (if len.val % (64#usize : Usize).val = 0 then len.val else len.val + ((64#usize : Usize).val - len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize from hfit, ↓reduceDIte]
    rfl
  let pfx : Slice U8 := Slice.from (bytes.val.take next)
    (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)
  have hpfx_len : pfx.val.length = next := by
    simp only [pfx, Slice.from_val, List.length_take]; exact Nat.min_eq_left hlen_ok
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := nextU } = ok (some pfx) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.get
    dsimp only
    have hle : nextU.val ≤ bytes.val.length := hlen_ok
    simp only [hle, ↓reduceIte]; congr 2
  have hfb : block.Block.from_bytes pfx = ok none :=
    block_from_bytes_misaligned pfx off (by omega) hoff hbad
  unfold block.Blocks.from_bytes_zero_padded
  simp [hne0, hcm, hget, hfb, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- **Theorem (`blocks_from_bytes_zero_padded_aligned`):**
    For `len > 0` with `next = nextMultipleOf(len, 64) ≤ bytes.len` and aligned prefix:
    reconstructs exact `blocks` (`flattenBlocks blocks.val = bytes.val.take next`,
    `blocks.len = (len + 63) / 64`) and checks trailing padding bytes `[len % 64 .. 64)`
    for any nonzero byte, returning `ok none` iff a padding byte is nonzero and
    `ok (some { ptr := .mkBlocks blocks, len, _borrow := () })` otherwise. -/
theorem blocks_from_bytes_zero_padded_aligned [host : CoreHost]
    (bytes : Slice U8) (len : Usize)
    (hpos : 0 < len.val)
    (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
    (hlen_ok : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ bytes.val.length)
    (hoff : host.bytes_align_offset (Slice.from (bytes.val.take
      (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)))
      (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)) = ok 0#usize) :
    ∃ (blocks : Slice block.Block) (hblen : blocks.val.length = (len.val + 63) / 64),
      flattenBlocks blocks.val = bytes.val.take (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ∧
      block.Blocks.from_bytes_zero_padded bytes len =
        if hrem : len.val % 64 = 0 then
          ok (some { ptr := .mkBlocks blocks, len, _borrow := () })
        else
          have hlt : (len.val + 63) / 64 - 1 < blocks.val.length := by rw [hblen]; omega
          if ∃ j, len.val % 64 ≤ j ∧ ∃ hj : j < 64, (blocks.val[(len.val + 63) / 64 - 1]'hlt).val[j]'(by simp; exact hj) ≠ 0#u8 then
            ok none
          else
            ok (some { ptr := .mkBlocks blocks, len, _borrow := () }) := by
  let next := if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)
  have hnext_pos : 0 < next := by dsimp [next]; split <;> omega
  have hnext_mult : next % 64 = 0 := by dsimp [next]; split <;> omega
  have hnext_div : next / 64 = (len.val + 63) / 64 := by dsimp [next]; split <;> omega
  have hne0 : len ≠ 0#usize := by intro h; rw [h] at hpos; simp at hpos
  let nextU : Usize := UScalar.ofNatCore next (lt_pow_of_le_max hfit)
  have hcm : core.num.Usize.checked_next_multiple_of len BLOCK_LEN = ok (some nextU) := by
    unfold core.num.Usize.checked_next_multiple_of; rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hle : next ≤ UScalar.max .Usize := hfit
    simp only [show (if len.val % (64#usize : Usize).val = 0 then len.val else len.val + ((64#usize : Usize).val - len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize from hfit, ↓reduceDIte]
    rfl
  let pfx : Slice U8 := Slice.from (bytes.val.take next) (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)
  have hpfx_len : pfx.val.length = next := by
    simp only [pfx, Slice.from_val, List.length_take]; exact Nat.min_eq_left hlen_ok
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := nextU } = ok (some pfx) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.get
    dsimp only
    have hle : nextU.val ≤ bytes.val.length := hlen_ok
    simp only [hle, ↓reduceIte]
    congr 2
  obtain ⟨blocks, hfb, hfl_blocks, hblen_raw⟩ :=
    block_from_bytes_aligned_multiple pfx (by omega) (by rw [hpfx_len]; exact hnext_mult) hoff
  have hblen : blocks.val.length = (len.val + 63) / 64 := by
    rw [hblen_raw, hpfx_len, hnext_div]
  refine ⟨blocks, hblen, by simpa [pfx, Slice.from_val] using hfl_blocks, ?_⟩
  unfold block.Blocks.from_bytes_zero_padded
  simp only [hne0, ↓reduceIte, hcm, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
             hget, hfb]
  -- Now reduce `block.Blocks.from_zero_padded blocks len`
  unfold block.Blocks.from_zero_padded
  have hsat : core.num.Usize.saturating_mul blocks.len BLOCK_LEN =
      ok (UScalar.ofNatCore next (lt_pow_of_le_max hfit)) := by
    unfold core.num.Usize.saturating_mul
    congr 1; apply UScalar.eq_of_val_eq
    have hmul : blocks.val.length * 64 = next := by rw [hblen, ← hnext_div]; omega
    have hbl : blocks.len.val * BLOCK_LEN.val = next := by
      simp [Slice.len, block_len_val, hmul]
    rw [UScalar.ofNatCore_val_eq]
    change (BitVec.ofNat UScalarTy.Usize.numBits (min (blocks.len.val * BLOCK_LEN.val) (UScalar.max .Usize))).toNat = next
    rw [hbl, Nat.min_eq_left hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow_of_le_max hfit)]
  have hle_next : len.val ≤ next := by dsimp [next]; split <;> omega
  have hnot_gt : ¬ (len > UScalar.ofNatCore next (lt_pow_of_le_max hfit)) := by
    intro hgt
    have hlt' : next < len.val := by simpa using hgt
    omega
  have hrem_ok := uscalar_rem_ok len BLOCK_LEN block_len_ne0
  have hused_pos : 0 < (len.val + 63) / 64 := by omega
  let usedU : Usize := UScalar.ofNatCore ((len.val + 63) / 64) (by rw [← hblen]; exact blocks.len.hBounds)
  have hidx_blocks : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice block.Block)
      blocks { «end» := usedU } = ok blocks := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index
    dsimp only
    have hle : usedU.val ≤ blocks.length := by simp [usedU, hblen]
    simp only [hle, ↓reduceIte]
    congr 1; apply Slice.ext
    simp [Slice.from_val, List.slice, usedU, hblen]
  have hfp : block.Blocks.from_parts blocks len = ok { ptr := .mkBlocks blocks, len, _borrow := () } := by
    unfold block.Blocks.from_parts
    rw [div_ceil_64_ok]
    have hused_eq : UScalar.ofNatCore ((len.val + 63) / 64) (by
        have hb := len.hBounds; have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
        by_cases h0 : len.val = 0
        · rw [h0]; exact hpos
        · omega) = usedU := rfl
    rw [hused_eq]
    have hne_u : ¬ (usedU = 0#usize) := by
      intro h; have := congrArg UScalar.val h; simp [usedU] at this; omega
    have hle_u : usedU ≤ blocks.len := by change usedU.val ≤ blocks.val.length; simp [usedU]; omega
    simp only [Bind.bind, bind_ok, SeqRight.seqRight, massert, hle_u, ↓reduceIte, hne_u, hidx_blocks,
               core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from,
               PackNonNull.pack, core.ptr.non_null.NonNull.cast]
  have hused_eq : UScalar.ofNatCore ((len.val + 63) / 64) (by
      have hb := len.hBounds; have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
      by_cases h0 : len.val = 0
      · rw [h0]; exact hpos
      · omega) = usedU := rfl
  let remU : Usize := UScalar.ofNatCore (len.val % BLOCK_LEN.val)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero block_len_ne0)) BLOCK_LEN.hBounds)
  simp only [hsat, Bind.bind, bind_ok, hnot_gt, ↓reduceIte, div_ceil_64_ok, hused_eq, hrem_ok]
  by_cases hrem : len.val % 64 = 0
  · have hr0 : (remU != 0#usize) = false := by
      have heq : remU = 0#usize := UScalar.eq_of_val_eq (by simpa [remU, block_len_val] using hrem)
      rw [heq]; rfl
    simp only [show (UScalar.ofNatCore (len.val % BLOCK_LEN.val) _ != 0#usize) = false from hr0,
               Bool.false_eq_true, ↓reduceIte, hrem, ↓reduceDIte, hidx_blocks, Bind.bind, bind_ok, hfp]
  · have hr_ne : (remU != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      intro h; have := congrArg UScalar.val h; simp [remU, block_len_val] at this; exact hrem this
    simp only [show (UScalar.ofNatCore (len.val % BLOCK_LEN.val) _ != 0#usize) = true from hr_ne,
               ↓reduceIte, hrem, ↓reduceDIte]
    have hsub_le : (1#usize : Usize).val ≤ usedU.val := by change 1 ≤ (len.val + 63) / 64; omega
    have hsub := uscalar_sub_ok usedU 1#usize hsub_le
    have hwsub := uscalar_wsub_eq usedU 1#usize hsub_le
    have hlt_blk : (len.val + 63) / 64 - 1 < blocks.val.length := by rw [hblen]; omega
    let lastB := blocks.val[(len.val + 63) / 64 - 1]'hlt_blk
    have hidx_last : Slice.index_usize blocks (UScalar.ofNatCore (usedU.val - (1#usize : Usize).val) (by
        have := usedU.hBounds; omega)) = ok lastB := by
      unfold Slice.index_usize
      have hlt' : (usedU.val - 1) < blocks.val.length := by simpa [usedU] using hlt_blk
      simp only [Slice.getElem?_Usize_eq, UScalar.ofNatCore_val_eq,
                 show (1#usize : Usize).val = 1 from rfl, List.getElem?_eq_getElem hlt']
      rfl
    let tailSl : Slice U8 := Slice.from (lastB.val.drop (len.val % 64)) (by
      have hle64 : (lastB.val.drop (len.val % 64)).length ≤ 64 := by simp [List.length_drop, lastB.property]
      have h64max : 64 ≤ Usize.max := by
        have := sixtyfour_lt_usize_pow
        have hm : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
          simp [Usize.max, UScalar.cMax, Usize.numBits]
        omega
      exact Nat.le_trans hle64 h64max)
    have hidx_tail : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) lastB
        { start := UScalar.ofNatCore (len.val % BLOCK_LEN.val)
            (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero block_len_ne0)) BLOCK_LEN.hBounds) } = ok tailSl := by
      unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
        core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.index
      dsimp only
      have hle64 : (UScalar.ofNatCore (len.val % BLOCK_LEN.val)
          (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero block_len_ne0)) BLOCK_LEN.hBounds) : Usize).val ≤ lastB.to_slice.length := by
        simp [block_len_val, Array.to_slice, lastB.property]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
      simp [hle64, tailSl, Slice.drop, Array.to_slice, block_len_val]; omega
    obtain ⟨it', hany⟩ := slice_iter_any_nonzero_aux tailSl tailSl.val.length 0 (by omega)
    have hany_call : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
        ⟨tailSl, 0⟩ () =
        ok (decide (∃ j, 0 ≤ j ∧ ∃ hj : j < tailSl.val.length, tailSl.val[j]'hj ≠ 0#u8), it') := by
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      simpa using hany
    have hequiv : (∃ j, 0 ≤ j ∧ ∃ hj : j < tailSl.val.length, tailSl.val[j]'hj ≠ 0#u8) ↔
        (∃ j, len.val % 64 ≤ j ∧ ∃ hj : j < 64, lastB.val[j]'(by simp [lastB.property]; exact hj) ≠ 0#u8) := by
      have hlb64 : lastB.val.length = 64 := lastB.property
      have htl : tailSl.val.length = 64 - len.val % 64 := by simp [tailSl, hlb64]
      constructor
      · rintro ⟨j, _, hj, hne⟩
        refine ⟨len.val % 64 + j, by omega, by omega, ?_⟩
        simpa [tailSl, List.getElem_drop] using hne
      · rintro ⟨j, hge, hj, hne⟩
        refine ⟨j - len.val % 64, Nat.zero_le _, by omega, ?_⟩
        simpa [tailSl, List.getElem_drop, Nat.add_sub_of_le hge] using hne
    simp only [Std.lift, Bind.bind, bind_ok,
               show Usize.wrapping_sub = UScalar.wrapping_sub (ty := .Usize) from rfl,
               hsub, hwsub, hidx_last, hidx_tail]
    have hiter : core.slice.Slice.iter tailSl = ok ⟨tailSl, 0⟩ := rfl
    rw [hiter]; simp only [Bind.bind, bind_ok, hany_call]
    by_cases hex : ∃ j, len.val % 64 ≤ j ∧ ∃ hj : j < 64, lastB.val[j]'(by simp [lastB.property]; exact hj) ≠ 0#u8
    · have hex' : ∃ j, 0 ≤ j ∧ ∃ hj : j < tailSl.val.length, tailSl.val[j]'hj ≠ 0#u8 := hequiv.mpr hex
      rw [decide_eq_true hex']
      change ok none = if _ then ok none else _
      split_ifs with h
      · rfl
      · exact absurd hex h
    · have hex' : ¬ (∃ j, 0 ≤ j ∧ ∃ hj : j < tailSl.val.length, tailSl.val[j]'hj ≠ 0#u8) := fun h => hex (hequiv.mp h)
      rw [decide_eq_false hex']
      change (do let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice block.Block) blocks { «end» := usedU }; let b2 ← block.Blocks.from_parts s1 len; ok (some { b2 with _borrow := () })) =
        if _ then ok none else _
      split_ifs with h
      · exact absurd h hex
      · simp only [hidx_blocks, Bind.bind, bind_ok, hfp]


/-- **Theorem (`blocks_blocks_empty`):** `Blocks::blocks` returns an empty slice
    when `self.len = 0` without dereferencing `self.ptr`. -/
theorem blocks_blocks_empty (b : block.Blocks) (hemp : b.len = 0#usize) :
    block.Blocks.blocks b = ok (Array.to_slice (Std.Array.empty block.Block)) := by
  unfold block.Blocks.blocks
  rw [hemp, div_ceil_64_ok]
  simp

/-- **Theorem (`blocks_blocks_nonempty`):** `Blocks::blocks` recovers the exact
    `div_ceil(len, 64)` stored blocks from `NonNull.mkBlocks bs`. -/
theorem blocks_blocks_nonempty (b : block.Blocks) (bs : Slice block.Block)
    (hpos : 0 < b.len.val)
    (hptr : b.ptr = .mkBlocks bs)
    (hfit : (b.len.val + 63) / 64 ≤ bs.val.length) :
    ∃ out : Slice block.Block,
      block.Blocks.blocks b = ok out ∧
      out.val = bs.val.take ((b.len.val + 63) / 64) ∧
      out.val.length = (b.len.val + 63) / 64 := by
  have hle_max : (bs.val.take ((b.len.val + 63) / 64)).length ≤ Usize.max := by
    rw [List.length_take]; exact le_trans (Nat.min_le_right ..) bs.property
  refine ⟨Slice.from (bs.val.take ((b.len.val + 63) / 64)) hle_max, ?_, by simp [Slice.from_val],
          by simp [Slice.from_val, List.length_take, Nat.min_eq_left hfit]⟩
  unfold block.Blocks.blocks block.Blocks.nonnull_as_blocks_raw
  rw [div_ceil_64_ok]
  have hne : ¬ ((UScalar.ofNatCore ((b.len.val + 63) / 64) (by have := b.len.hBounds; omega) : Usize) = 0#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this; omega
  simp only [bind_ok, hne, ↓reduceIte, hptr, UScalar.ofNatCore_val_eq, hfit]

/-- **Theorem (`blocks_len_exact`):** `Blocks::len` returns `self.len`. -/
theorem blocks_len_exact (b : block.Blocks) :
    block.Blocks.impl.len b = ok b.len := rfl

/-- **Theorem (`blocks_is_empty_exact`):** `Blocks::is_empty` returns `self.len == 0`. -/
theorem blocks_is_empty_exact (b : block.Blocks) :
    block.Blocks.is_empty b = ok (decide (b.len = 0#usize)) := rfl

/-- **Theorem (`blocks_as_bytes_exact`):** `Blocks::as_bytes` returns the exact
    original message prefix `(flattenBlocks (bs.val.take used)).take b.len.val`
    of length `b.len`. -/
theorem blocks_as_bytes_exact (b : block.Blocks) (bs : Slice block.Block)
    (hptr : b.len = 0#usize ∨ (b.ptr = .mkBlocks bs ∧ (b.len.val + 63) / 64 ≤ bs.val.length))
    (hfit : ((b.len.val + 63) / 64) * 64 ≤ UScalar.max .Usize) :
    ∃ out : Slice U8,
      block.Blocks.as_bytes b = ok out ∧
      out.val.length = b.len.val ∧
      (b.len = 0#usize → out.val = []) ∧
      (0 < b.len.val → out.val = (flattenBlocks (bs.val.take ((b.len.val + 63) / 64))).take b.len.val) := by
  rcases hptr with h0 | ⟨hp, hle_bs⟩
  · have hblks : block.Blocks.blocks { b with _borrow := () } = ok (Array.to_slice (Std.Array.empty block.Block)) :=
      blocks_blocks_empty { b with _borrow := () } h0
    have hbytes : block.Block.bytes (Array.to_slice (Std.Array.empty block.Block)) =
        ok (Slice.from [] (by simp)) := by
      unfold block.Block.bytes block.Block.blocks_as_bytes_raw
      have hemp : flattenBlocks (Std.Array.empty block.Block).val = [] := rfl
      simp [hemp]
    refine ⟨Slice.from [] (by simp), ?_, by simp [h0], fun _ => rfl, fun hpos => by rw [h0] at hpos; simp at hpos⟩
    unfold block.Blocks.as_bytes
    simp only [hblks, hbytes, bind_ok]
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
      core.slice.index.SliceIndexRangeToUsizeSlice.index
    simp [h0]
  · by_cases h0 : b.len = 0#usize
    · have hblks : block.Blocks.blocks { b with _borrow := () } = ok (Array.to_slice (Std.Array.empty block.Block)) :=
        blocks_blocks_empty { b with _borrow := () } h0
      have hbytes : block.Block.bytes (Array.to_slice (Std.Array.empty block.Block)) =
          ok (Slice.from [] (by simp)) := by
        unfold block.Block.bytes block.Block.blocks_as_bytes_raw
        have hemp : flattenBlocks (Std.Array.empty block.Block).val = [] := rfl
        simp [hemp]
      refine ⟨Slice.from [] (by simp), ?_, by simp [h0], fun _ => rfl, fun hpos => by rw [h0] at hpos; simp at hpos⟩
      unfold block.Blocks.as_bytes
      simp only [hblks, hbytes, bind_ok]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
        core.slice.index.SliceIndexRangeToUsizeSlice.index
      simp [h0]
    · have hpos : 0 < b.len.val := by
        by_contra h; apply h0; apply UScalar.eq_of_val_eq; simp; omega
      obtain ⟨blks, hblks, hblks_val, hblks_len⟩ := blocks_blocks_nonempty { b with _borrow := () } bs hpos hp hle_bs
      have hblks_len' : blks.val.length = (b.len.val + 63) / 64 := hblks_len
      obtain ⟨raw, hbytes, hraw_val, hraw_len⟩ := block_bytes_exact blks (by rw [hblks_len']; exact hfit)
      have hle_raw : b.len.val ≤ raw.val.length := by rw [hraw_len, hblks_len']; omega
      let out : Slice U8 := Slice.from (raw.val.take b.len.val)
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) raw.property)
      refine ⟨out, ?_, by simp [out, List.length_take, Nat.min_eq_left hle_raw],
              fun hz => absurd hz h0, fun _ => by simp [out, hraw_val, hblks_val]⟩
      unfold block.Blocks.as_bytes
      simp only [hblks, hbytes, bind_ok]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
        core.slice.index.SliceIndexRangeToUsizeSlice.index
      dsimp only
      simp only [hle_raw, ↓reduceIte]
      congr 1

/-- **Theorems (`part_{bytes,message_len,slot,len,is_empty}_exact`):**
    Exact specifications for all five `Part` accessors. -/
theorem part_bytes_exact [host : CoreHost] (p : block.Part) :
    block.Part.impl.bytes p = ok p.bytes := rfl

theorem part_message_len_exact [host : CoreHost] (p : block.Part) :
    block.Part.impl.message_len p = ok p.message_len := rfl

theorem part_slot_exact [host : CoreHost] (p : block.Part) :
    block.Part.impl.slot p = ok p.slot := rfl

theorem part_len_exact [host : CoreHost] (p : block.Part) (hslot : p.slot.val ≠ 0) :
    block.Part.len p = ok (UScalar.ofNatCore (p.bytes.val.length / p.slot.val) (by
      have hle := Nat.div_le_self p.bytes.val.length p.slot.val
      have := p.bytes.len.hBounds; simpa [Slice.len] using Nat.lt_of_le_of_lt hle this)) := by
  unfold block.Part.len
  rw [uscalar_div_ok p.bytes.len p.slot hslot]
  rfl

theorem part_is_empty_exact [host : CoreHost] (p : block.Part) :
    block.Part.is_empty p = ok (decide (p.bytes.val.length = 0)) := by
  unfold block.Part.is_empty core.slice.Slice.is_empty; rfl

/-- **Theorem (`prepared_part_exact`):** `Prepared::part` delegates to `as_part`
    and slices `[start * slot .. end * slot]` for every valid range `start ≤ end ≤ len`. -/
theorem prepared_part_exact [host : CoreHost] {Self : Type}
    (inst : block.Prepared Self) (x : Self) (p : block.Part)
    (r : core.ops.range.Range Usize)
    (has : inst.as_part x = ok p)
    (hslot : p.slot.val ≠ 0)
    (hord : r.start.val ≤ r.«end».val)
    (hin : r.«end».val ≤ p.bytes.val.length / p.slot.val) :
    block.Prepared.part.default inst x r =
      ok { p with bytes := Slice.from ((p.bytes.val.drop (r.start.val * p.slot.val)).take
        (r.«end».val * p.slot.val - r.start.val * p.slot.val)) (by
          rw [List.length_take, List.length_drop]
          exact le_trans (Nat.min_le_right _ _) (le_trans (Nat.sub_le _ _) p.bytes.property)) } := by
  have hdiv := uscalar_div_ok p.bytes.len p.slot hslot
  have hmul_end_le_len : r.«end».val * p.slot.val ≤ p.bytes.val.length :=
    Nat.le_trans (Nat.mul_le_mul_right p.slot.val hin) (Nat.div_mul_le_self _ _)
  have hmul_start_le_end : r.start.val * p.slot.val ≤ r.«end».val * p.slot.val :=
    Nat.mul_le_mul_right p.slot.val hord
  have hlen_le_max : p.bytes.val.length ≤ UScalar.max .Usize := slice_len_le_max p.bytes
  have hfit_s : r.start.val * p.slot.val ≤ UScalar.max .Usize :=
    Nat.le_trans (Nat.le_trans hmul_start_le_end hmul_end_le_len) hlen_le_max
  have hfit_e : r.«end».val * p.slot.val ≤ UScalar.max .Usize :=
    Nat.le_trans hmul_end_le_len hlen_le_max
  have hm_s := uscalar_mul_ok r.start p.slot hfit_s
  have hwm_s := uscalar_wmul_eq r.start p.slot hfit_s
  have hm_e := uscalar_mul_ok r.«end» p.slot hfit_e
  have hwm_e := uscalar_wmul_eq r.«end» p.slot hfit_e
  have hord_u : r.start ≤ r.«end» := hord
  have hin_u : r.«end» ≤ UScalar.ofNatCore (p.bytes.len.val / p.slot.val)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) p.bytes.len.hBounds) := by
    change r.«end».val ≤ p.bytes.len.val / p.slot.val; simpa [Slice.len] using hin
  unfold block.Prepared.part.default block.Part.part
  simp only [has, bind_ok, hord_u, ↓reduceIte, hdiv, hin_u, Std.lift,
             show Usize.wrapping_mul = UScalar.wrapping_mul (ty := .Usize) from rfl,
             hm_s, hwm_s, hm_e, hwm_e]
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  dsimp only
  have hle_se : (UScalar.ofNatCore (r.start.val * p.slot.val) (lt_pow_of_le_max hfit_s) : Usize) ≤
      UScalar.ofNatCore (r.«end».val * p.slot.val) (lt_pow_of_le_max hfit_e) := hmul_start_le_end
  have hle_el : (UScalar.ofNatCore (r.«end».val * p.slot.val) (lt_pow_of_le_max hfit_e) : Usize).val ≤ p.bytes.length := hmul_end_le_len
  simp only [hle_se, hle_el, and_self, ↓reduceIte, bind_ok]
  congr 2

/-- **Theorem (`prepared_part_refuses_bad_range`):** `Prepared::part` panics on
    inverted (`start > end`) or out-of-bounds (`end > len`) ranges. -/
theorem prepared_part_refuses_bad_range [host : CoreHost] {Self : Type}
    (inst : block.Prepared Self) (x : Self) (p : block.Part)
    (r : core.ops.range.Range Usize)
    (has : inst.as_part x = ok p)
    (hslot : p.slot.val ≠ 0)
    (hbad : r.«end».val < r.start.val ∨ p.bytes.val.length / p.slot.val < r.«end».val) :
    block.Prepared.part.default inst x r = fail panic := by
  unfold block.Prepared.part.default block.Part.part
  simp only [has, bind_ok]
  by_cases hord : r.start ≤ r.«end»
  · have hord' : r.start.val ≤ r.«end».val := hord
    have hout : p.bytes.val.length / p.slot.val < r.«end».val := by rcases hbad with h | h <;> omega
    have hdiv := uscalar_div_ok p.bytes.len p.slot hslot
    have hnot : ¬ (r.«end» ≤ UScalar.ofNatCore (p.bytes.len.val / p.slot.val)
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) p.bytes.len.hBounds)) := by
      intro hle; change r.«end».val ≤ p.bytes.len.val / p.slot.val at hle; simp [Slice.len] at hle; omega
    simp only [hord, ↓reduceIte, hdiv, Bind.bind, bind_ok, hnot,
               core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new,
               core.fmt.rt.Argument, core.fmt.Arguments]
  · simp only [hord, ↓reduceIte, Bind.bind, bind_ok,
               core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new,
               core.fmt.rt.Argument, core.fmt.Arguments]

/-- **Theorem (`batch_as_part_exact`):** `Batch::as_part` exposes the exact
    flattened bytes `flattenBlocks b.blocks.val`, `b.message_len`, and
    `slot = blocksPerNat(b.message_len) * 64`. -/
theorem batch_as_part_exact (b : block.Batch)
    (hfit_bytes : b.blocks.val.length * 64 ≤ UScalar.max .Usize)
    (hfit_slot : blocksPerNat b.message_len.val * 64 ≤ UScalar.max .Usize) :
    ∃ p : block.Part,
      block.Batch.as_part b = ok p ∧
      p.bytes.val = flattenBlocks b.blocks.val ∧
      p.bytes.val.length = b.blocks.val.length * 64 ∧
      p.message_len = b.message_len ∧
      p.slot = UScalar.ofNatCore (blocksPerNat b.message_len.val * 64) (lt_pow_of_le_max hfit_slot) := by
  obtain ⟨raw, hbytes, hraw_val, hraw_len⟩ := block_bytes_exact b.blocks hfit_bytes
  have hbp := blocks_per_exact b.message_len
  let perU : Usize := UScalar.ofNatCore (blocksPerNat b.message_len.val) (by
    have hle := Nat.le_mul_of_pos_right (blocksPerNat b.message_len.val) (by decide : 0 < 64)
    exact lt_pow_of_le_max (Nat.le_trans hle hfit_slot))
  have hfit' : perU.val * BLOCK_LEN.val ≤ UScalar.max .Usize := by
    simpa [perU, block_len_val] using hfit_slot
  have hm := uscalar_mul_ok perU BLOCK_LEN hfit'
  have hwm := uscalar_wmul_eq perU BLOCK_LEN hfit'
  have hm_eq : UScalar.ofNatCore (perU.val * BLOCK_LEN.val) (lt_pow_of_le_max hfit') =
      UScalar.ofNatCore (blocksPerNat b.message_len.val * 64) (lt_pow_of_le_max hfit_slot) := by
    apply UScalar.eq_of_val_eq; simp [perU, block_len_val]
  refine ⟨{ bytes := raw, message_len := b.message_len,
            slot := UScalar.ofNatCore (blocksPerNat b.message_len.val * 64) (lt_pow_of_le_max hfit_slot) },
          ?_, hraw_val, hraw_len, rfl, rfl⟩
  unfold block.Batch.as_part
  simp only [hbytes, bind_ok, hbp, Std.lift,
             show Usize.wrapping_mul = UScalar.wrapping_mul (ty := .Usize) from rfl]
  have hper_eq : UScalar.ofNatCore (blocksPerNat b.message_len.val) (by
      unfold blocksPerNat; have hb := b.message_len.hBounds; have h64 := sixtyfour_lt_usize_pow; omega) = perU := rfl
  rw [hper_eq]
  simp only [hm, hwm, hm_eq, bind_ok]

/-- Mathematical `batchSlotNat(m) = max(nextMultipleOf(m, 64), 64) = blocksPerNat(m) * 64`. -/
theorem blocksPerNat_mul_64 (m : Nat) :
    blocksPerNat m * 64 = max (if m % 64 = 0 then m else m + (64 - m % 64)) 64 := by
  unfold blocksPerNat
  by_cases h0 : m = 0
  · subst h0; decide
  · by_cases hr : m % 64 = 0
    · have : (m + 63) / 64 = m / 64 := by omega
      simp [hr, this]; omega
    · have : (m + 63) / 64 = m / 64 + 1 := by omega
      simp [hr, this]; omega

/-- Helper: `batch_slot_bytes` succeeds iff `nextMultipleOf(message_len, 64) ≤ Usize.max`
    and `blocks_len % blocksPerNat(message_len) = 0`. -/
theorem batch_slot_bytes_exact
    (blocks_len message_len : Usize)
    (hfit : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
    (hdiv : blocks_len.val % blocksPerNat message_len.val = 0) :
    block.batch_slot_bytes blocks_len message_len =
      ok (UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit)) := by
  let next := if message_len.val % 64 = 0 then message_len.val else message_len.val + (64 - message_len.val % 64)
  have hslot_eq : blocksPerNat message_len.val * 64 = max next 64 := blocksPerNat_mul_64 message_len.val
  have hnext_le : next ≤ UScalar.max .Usize := by
    have : next ≤ max next 64 := Nat.le_max_left _ _; omega
  have hcm : core.num.Usize.checked_next_multiple_of message_len BLOCK_LEN =
      ok (some (UScalar.ofNatCore next (lt_pow_of_le_max hnext_le))) := by
    unfold core.num.Usize.checked_next_multiple_of; rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hle : (if message_len.val % (64#usize : Usize).val = 0 then message_len.val
      else message_len.val + ((64#usize : Usize).val - message_len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize := hnext_le
    simp only [hle, ↓reduceDIte]; rfl
  let slotU : Usize := UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit)
  have hmax : core.cmp.impls.OrdUsize.max (UScalar.ofNatCore next (lt_pow_of_le_max hnext_le)) BLOCK_LEN = slotU := by
    apply UScalar.eq_of_val_eq
    rw [ord_usize_max_val, UScalar.ofNatCore_val_eq, block_len_val]
    simpa [slotU] using hslot_eq.symm
  have hdiv64 := uscalar_div_ok slotU BLOCK_LEN block_len_ne0
  let perU : Usize := UScalar.ofNatCore (slotU.val / BLOCK_LEN.val)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) slotU.hBounds)
  have hper_val : perU.val = blocksPerNat message_len.val := by simp [perU, slotU, block_len_val]
  have hper_ne : perU.val ≠ 0 := by rw [hper_val]; unfold blocksPerNat; omega
  have hrem := uscalar_rem_ok blocks_len perU hper_ne
  have hrem0 : UScalar.ofNatCore (blocks_len.val % perU.val)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hper_ne)) perU.hBounds) = 0#usize := by
    apply UScalar.eq_of_val_eq; simpa [hper_val] using hdiv
  unfold block.batch_slot_bytes
  simp only [hcm, bind_ok, core.option.Option.expect, ofOption, Std.lift, hmax, hdiv64]
  change (do let i1 ← blocks_len % perU; if i1 = 0#usize then ok slotU else _) = ok slotU
  simp only [hrem, bind_ok, hrem0, ↓reduceIte]

/-- **Theorem (`batch_from_blocks_with_refuses_overflow`):** `Batch::from_blocks_with`
    panics when `checked_next_multiple_of(message_len, 64)` overflows `usize::MAX`. -/
theorem batch_from_blocks_with_refuses_overflow [host : CoreHost] {F : Type} [dm : core_api.DropModel F]
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (blocks : Slice block.Block) (message_len : Usize) (f : F)
    (hov : UScalar.max .Usize <
      (if message_len.val % 64 = 0 then message_len.val else message_len.val + (64 - message_len.val % 64))) :
    block.Batch.from_blocks_with fnm blocks message_len f = fail panic := by
  have hcm : core.num.Usize.checked_next_multiple_of message_len BLOCK_LEN = ok none := by
    unfold core.num.Usize.checked_next_multiple_of; rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hnot : ¬ ((if message_len.val % (64#usize : Usize).val = 0 then message_len.val
      else message_len.val + ((64#usize : Usize).val - message_len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize) := by
      simpa using (Nat.not_le_of_lt hov)
    simp only [hnot, ↓reduceDIte]
  unfold block.Batch.from_blocks_with block.batch_slot_bytes
  simp [hcm, core.option.Option.expect]

/-- **Theorem (`batch_from_blocks_with_refuses_bad_block_count`):** `Batch::from_blocks_with`
    panics whenever `blocks.len` is not a whole multiple of `blocks_per(message_len)`. -/
theorem batch_from_blocks_with_refuses_bad_block_count [host : CoreHost] {F : Type} [dm : core_api.DropModel F]
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (blocks : Slice block.Block) (message_len : Usize) (f : F)
    (hfit : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
    (hbad : blocks.val.length % blocksPerNat message_len.val ≠ 0) :
    block.Batch.from_blocks_with fnm blocks message_len f = fail panic := by
  let next := if message_len.val % 64 = 0 then message_len.val else message_len.val + (64 - message_len.val % 64)
  have hslot_eq : blocksPerNat message_len.val * 64 = max next 64 := blocksPerNat_mul_64 message_len.val
  have hnext_le : next ≤ UScalar.max .Usize := by
    have : next ≤ max next 64 := Nat.le_max_left _ _; omega
  have hcm : core.num.Usize.checked_next_multiple_of message_len BLOCK_LEN =
      ok (some (UScalar.ofNatCore next (lt_pow_of_le_max hnext_le))) := by
    unfold core.num.Usize.checked_next_multiple_of; rw [block_len_64]
    have h64 : (64#usize : Usize).val ≠ 0 := by decide
    simp only [h64, ↓reduceIte]
    have hle : (if message_len.val % (64#usize : Usize).val = 0 then message_len.val
      else message_len.val + ((64#usize : Usize).val - message_len.val % (64#usize : Usize).val)) ≤ UScalar.max .Usize := hnext_le
    simp only [hle, ↓reduceDIte]; rfl
  let slotU : Usize := UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit)
  have hmax : core.cmp.impls.OrdUsize.max (UScalar.ofNatCore next (lt_pow_of_le_max hnext_le)) BLOCK_LEN = slotU := by
    apply UScalar.eq_of_val_eq
    rw [ord_usize_max_val, UScalar.ofNatCore_val_eq, block_len_val]
    simpa [slotU] using hslot_eq.symm
  have hdiv64 := uscalar_div_ok slotU BLOCK_LEN block_len_ne0
  let perU : Usize := UScalar.ofNatCore (slotU.val / BLOCK_LEN.val)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) slotU.hBounds)
  have hper_val : perU.val = blocksPerNat message_len.val := by simp [perU, slotU, block_len_val]
  have hper_ne : perU.val ≠ 0 := by rw [hper_val]; unfold blocksPerNat; omega
  have hrem := uscalar_rem_ok blocks.len perU hper_ne
  have hrem_ne : ¬ (UScalar.ofNatCore (blocks.len.val % perU.val)
      (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hper_ne)) perU.hBounds) = 0#usize) := by
    intro h; have := congrArg UScalar.val h
    simp only [UScalar.ofNatCore_val_eq, Slice.len, hper_val] at this
    exact hbad (by simpa using this)
  unfold block.Batch.from_blocks_with block.batch_slot_bytes
  simp only [hcm, Bind.bind, bind_ok, core.option.Option.expect, ofOption, Std.lift, hmax, hdiv64]
  change (do let slot ← (do let i1 ← blocks.len % perU; if i1 = 0#usize then ok slotU else _); _) = fail panic
  simp only [hrem, Bind.bind, bind_ok, bind_fail, hrem_ne, ↓reduceIte,
             core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
             core.fmt.rt.Argument, core.fmt.Arguments]

/-- Helper: `List.mapM_with_length (fun _ => ok x) l = ok ⟨List.replicate l.length x, _⟩`. -/
private theorem mapM_const_ok {α : Type _} (x : α) :
    ∀ (l : List α), List.mapM_with_length (fun _ => ok x) l = ok ⟨List.replicate l.length x, by simp⟩
  | [] => rfl
  | _ :: xs => by
    simp only [List.mapM_with_length, mapM_const_ok x xs, Bind.bind, bind_ok, pure]
    rfl

private theorem slice_fill_u8_ok (s : Slice U8) (x : U8) :
    core.slice.Slice.fill core.clone.CloneU8 s x =
      ok (Slice.from (List.replicate s.val.length x) (by simp)) := by
  unfold core.slice.Slice.fill core.clone.CloneU8
  dsimp only
  simp only [core.clone.impls.CloneU8.clone, mapM_const_ok, Bind.bind, bind_ok]

private theorem enum_cem_next_none (buf : Slice U8) (slotLen off : Nat) (cnt : Usize)
    (hnot : ¬ (off + slotLen ≤ buf.val.length)) :
    core_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8)
      ⟨⟨buf, slotLen, off⟩, cnt⟩ =
    ok (none, ⟨⟨buf, slotLen, off⟩, cnt⟩, fun e _ => e) := by
  change core_api.core.iter.EnumStep.step
    (core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8)
    ⟨⟨buf, slotLen, off⟩, cnt⟩ = _
  dsimp only [core_api.core.iter.EnumStep.step,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next]
  simp only [hnot, ↓reduceIte, Bind.bind, bind_ok]
  rfl

private theorem enum_cem_next_some (buf : Slice U8) (slotLen off : Nat) (cnt : Usize)
    (hle : off + slotLen ≤ buf.val.length) (hcnt : cnt.val + 1 ≤ UScalar.max .Usize) :
    core_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8)
      ⟨⟨buf, slotLen, off⟩, cnt⟩ =
    ok (some (cnt, chunksView buf off slotLen),
        ⟨⟨buf, slotLen, off + slotLen⟩, UScalar.ofNatCore (cnt.val + 1) (lt_pow_of_le_max hcnt)⟩,
        fun e v => { e with iter := match v.map Prod.snd with
          | none => e.iter
          | some chunk => { e.iter with buf := e.iter.buf.setSlice! off chunk.val } }) := by
  have hadd := uscalar_add_ok cnt 1#usize (by simpa using hcnt)
  change core_api.core.iter.EnumStep.step
    (core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8)
    ⟨⟨buf, slotLen, off⟩, cnt⟩ = _
  dsimp only [core_api.core.iter.EnumStep.step,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next]
  simp only [hle, ↓reduceIte, Bind.bind, bind_ok]
  change (do let c' ← cnt + 1#usize; ok (some (cnt, chunksView buf off slotLen),
    ({ iter := { buf := buf, width := slotLen, offset := off + slotLen }, count := c' } :
      Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8)), _)) = _
  rw [hadd]; simp only [Bind.bind, bind_ok]
  have h1 : (1#usize : Usize).val = 1 := rfl
  simp only [h1]
  congr 1; congr 1; congr 1; funext e' v; cases v <;> rfl

/-- Pure slot update helper: fills message bytes with `writtenMsg` and zeroes padding
    bytes `[msgLen..slotLen)` whenever `msgLen > 0`, or preserves `origSlot.drop msgLen`
    when `msgLen = 0`. -/
def expectedSlotBytes (slotLen msgLen : Nat) (origSlot : List U8) (writtenMsg : List U8) : List U8 :=
  writtenMsg ++ if 0 < msgLen then List.replicate (slotLen - msgLen) 0#u8 else origSlot.drop msgLen

/-- Pure recursive specification of `Batch::from_blocks_with`: visits `rem` slots starting
    at byte offset `off` and message index `cnt`, threads callback state `f`, passes
    the original message slice `origSlot.take msgLen` to `stepF`, writes `expectedSlotBytes`
    to `[off .. off + slotLen)`, and returns `(finalState, finalBytes)`. -/
def batchFoldSlots {F : Type}
    (stepF : Nat → F → List U8 → F × List U8)
    (slotLen msgLen : Nat) : Nat → Nat → Nat → F → List U8 → F × List U8
  | 0, _, _, f, buf => (f, buf)
  | rem + 1, off, cnt, f, buf =>
    let origSlot := (buf.drop off).take slotLen
    let origMsg := origSlot.take msgLen
    let (f1, writtenMsg) := stepF cnt f origMsg
    let slotOut := expectedSlotBytes slotLen msgLen origSlot writtenMsg
    let (fFinal, bufAfter) := batchFoldSlots stepF slotLen msgLen rem (off + slotLen) (cnt + 1) f1 buf
    (fFinal, bufAfter.setSlice! off slotOut)

/-- **Theorem (`batch_from_blocks_with_loop_exact`):**
    Inductively proves that `Batch::from_blocks_with_loop` visits every remaining slot
    `cnt, cnt+1, ..., cnt+rem-1` in order, invokes `write_message(k, origMsg_k)` threading
    callback state `f`, zeroes every padding byte `[msgLen..slotLen)` when `msgLen > 0`
    (preserving original bytes when `msgLen = 0`), and produces the exact byte buffer
    `(batchFoldSlots stepF slotLen msgLen.val rem off cnt.val f buf.val).2`. -/
theorem batch_from_blocks_with_loop_exact {F : Type}
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (msgLen : Usize) (slotLen : Nat)
    (hmsg_le : msgLen.val ≤ slotLen) (hslot_pos : 0 < slotLen)
    (stepF : Nat → F → List U8 → F × List U8) :
    ∀ (rem : Nat) (buf : Slice U8) (off : Nat) (cnt : Usize)
      (back : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) →
              Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8))
      (f : F),
      (hlen_le : off + rem * slotLen ≤ buf.val.length) →
      (hlen_lt : buf.val.length < off + (rem + 1) * slotLen) →
      (hcnt_le : cnt.val + rem ≤ UScalar.max .Usize) →
      (hfnm : ∀ (k : Nat) (_hk : k < rem) (kU : Usize) (_hkU : kU.val = cnt.val + k) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + k * slotLen)).take slotLen).take msgLen.val →
        let f_k := (batchFoldSlots stepF slotLen msgLen.val k off cnt.val f buf.val).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF (cnt.val + k) f_k msg.val ∧
          msg'.val.length = msgLen.val) →
      ∃ fFinal resBuf,
        block.Batch.from_blocks_with_loop fnm ⟨⟨buf, slotLen, off⟩, cnt⟩ back msgLen f =
          ok (fFinal, back ⟨⟨resBuf, slotLen, off + rem * slotLen⟩,
            UScalar.ofNatCore (cnt.val + rem) (lt_pow_of_le_max hcnt_le)⟩) ∧
        fFinal = (batchFoldSlots stepF slotLen msgLen.val rem off cnt.val f buf.val).1 ∧
        resBuf.val = (batchFoldSlots stepF slotLen msgLen.val rem off cnt.val f buf.val).2 ∧
        resBuf.val.length = buf.val.length ∧
        (∀ p (hp : p < off) (hp' : p < resBuf.val.length) (hp0 : p < buf.val.length), resBuf.val[p]'hp' = buf.val[p]'hp0) ∧
        (∀ p (hp : off + rem * slotLen ≤ p) (hp' : p < resBuf.val.length) (hp0 : p < buf.val.length), resBuf.val[p]'hp' = buf.val[p]'hp0) ∧
        (∀ j (hj : j < rem),
          let slotOff := off + j * slotLen
          0 < msgLen.val →
          ∀ q (hq : msgLen.val ≤ q) (hq2 : q < slotLen) (hp' : slotOff + q < resBuf.val.length),
            resBuf.val[slotOff + q]'hp' = 0#u8) := by
  intro rem
  induction rem with
  | zero =>
    intro buf off cnt back f _ hlt _ _
    refine ⟨f, buf, ?_, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun j hj => by omega⟩
    unfold block.Batch.from_blocks_with_loop
    rw [Aeneas.Std.loop.eq_def]
    dsimp only
    have hbody : block.Batch.from_blocks_with_loop.body fnm msgLen ⟨⟨buf, slotLen, off⟩, cnt⟩ back f =
        ok (done (f, back ⟨⟨buf, slotLen, off⟩, cnt⟩)) := by
      unfold block.Batch.from_blocks_with_loop.body
      rw [enum_cem_next_none buf slotLen off cnt (by omega)]
      simp only [Bind.bind, bind_ok]
      rfl
    rw [hbody]; simp only [Bind.bind, bind_ok, Nat.zero_mul, Nat.add_zero]
    congr 3
  | succ rem ih =>
    intro buf off cnt back f hle hlt hcnt hfnm
    have hstep_le : off + slotLen ≤ buf.val.length := by
      have : off + slotLen ≤ off + (rem + 1) * slotLen := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_trans this hle
    have hcnt1_le : cnt.val + 1 ≤ UScalar.max .Usize := by omega
    have hcnt_add := uscalar_add_ok cnt 1#usize (by simpa using hcnt1_le)
    let cnt1 : Usize := UScalar.ofNatCore (cnt.val + 1) (lt_pow_of_le_max hcnt1_le)
    let chunk : Slice U8 := chunksView buf off slotLen
    have hchunk_len : chunk.val.length = slotLen := by
      simp only [chunk, chunksView, Slice.from_val, List.length_take, List.length_drop]
      omega
    obtain ⟨msgSl, padSl, splitBack, hsplit, hmsg_val, hpad_val, hsplit_back⟩ :=
      split_at_mut_ok chunk msgLen (by rw [hchunk_len]; exact hmsg_le)
    have hmsg_len : msgSl.val.length = msgLen.val := by
      rw [hmsg_val, List.length_take, hchunk_len]; exact Nat.min_eq_left hmsg_le
    have hpad_len : padSl.val.length = slotLen - msgLen.val := by
      rw [hpad_val, List.length_drop, hchunk_len]
    let pad1 : Slice U8 := if msgLen > 0#usize then
      Slice.from (List.replicate padSl.val.length 0#u8) (by simp)
      else padSl
    have hpad1_len : pad1.val.length = slotLen - msgLen.val := by
      dsimp [pad1]; split <;> simp [hpad_len]
    have hmsg_eq : msgSl.val = ((buf.val.drop off).take slotLen).take msgLen.val := by
      simp [hmsg_val, chunk, chunksView]
    obtain ⟨f1, msg1, hcall, hstep_eq, hmsg1_len⟩ :=
      hfnm 0 (by omega) cnt (by simp) msgSl (by simpa using hmsg_eq)
    dsimp only [batchFoldSlots] at hcall hstep_eq
    have hstep' : stepF cnt.val f (((buf.val.drop off).take slotLen).take msgLen.val) = (f1, msg1.val) := by
      rw [← hmsg_eq]; exact hstep_eq.symm
    let slotOut := splitBack (msg1, pad1)
    have hsb_val : slotOut.val = msg1.val ++ pad1.val :=
      hsplit_back msg1 pad1 hmsg1_len (by rw [hchunk_len]; exact hpad1_len)
    have hsb_len : slotOut.val.length = chunk.val.length := by
      rw [hsb_val, List.length_append, hmsg1_len, hpad1_len, hchunk_len]; omega
    have hslot_exp : slotOut.val = expectedSlotBytes slotLen msgLen.val ((buf.val.drop off).take slotLen) msg1.val := by
      rw [hsb_val]
      unfold expectedSlotBytes
      congr 1
      by_cases hgt : 0 < msgLen.val
      · have hgt_u : msgLen > 0#usize := hgt
        simp [pad1, hgt, hgt_u, hpad_len]
      · have hgt_u : ¬ (msgLen > 0#usize) := hgt
        simp [pad1, hgt, hgt_u, hpad_val, chunk, chunksView]
    let nextBack : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) →
        Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) :=
      fun e => back { e with iter := { e.iter with buf := e.iter.buf.setSlice! off slotOut.val } }
    have hnext_off : off + slotLen + rem * slotLen ≤ buf.val.length := by
      have : off + slotLen + rem * slotLen = off + (rem + 1) * slotLen := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hnext_lt : buf.val.length < off + slotLen + (rem + 1) * slotLen := by
      have hmul : (rem + 1 + 1) * slotLen = slotLen + (rem + 1) * slotLen := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    have hfnm_next : ∀ (k : Nat) (_hk : k < rem) (kU : Usize) (_hkU : kU.val = cnt1.val + k) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + slotLen + k * slotLen)).take slotLen).take msgLen.val →
        let f_k := (batchFoldSlots stepF slotLen msgLen.val k (off + slotLen) cnt1.val f1 buf.val).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF (cnt1.val + k) f_k msg.val ∧
          msg'.val.length = msgLen.val := by
      intro k hk kU hkU msg hmsg_k
      have hcnt_eq : cnt1.val + k = cnt.val + (k + 1) := by simp [cnt1]; omega
      have hoff_eq : off + slotLen + k * slotLen = off + (k + 1) * slotLen := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hst_eq : (batchFoldSlots stepF slotLen msgLen.val (k + 1) off cnt.val f buf.val).1 =
          (batchFoldSlots stepF slotLen msgLen.val k (off + slotLen) cnt1.val f1 buf.val).1 := by
        simp only [batchFoldSlots, hstep', cnt1, UScalar.ofNatCore_val_eq]
      have h := hfnm (k + 1) (by omega) kU (by omega) msg (by simpa [hoff_eq] using hmsg_k)
      simpa only [hst_eq, hcnt_eq] using h
    obtain ⟨fFinal, midBuf, hrec, hmid_f, hmid_fold, hmid_len, hmid_pre, hmid_post, hmid_pad⟩ :=
      ih buf (off + slotLen) cnt1 nextBack f1 hnext_off hnext_lt (by simp [cnt1]; omega) hfnm_next
    let resBuf : Slice U8 := midBuf.setSlice! off slotOut.val
    have hslot_len_eq : slotOut.val.length = slotLen := hsb_len.trans hchunk_len
    have hres_val : resBuf.val = midBuf.val.setSlice! off slotOut.val := by
      simp [resBuf, Slice.setSlice!]
    have hres_len : resBuf.val.length = buf.val.length := by
      rw [hres_val, List.length_setSlice!, hmid_len]
    have hres_f : fFinal = (batchFoldSlots stepF slotLen msgLen.val (rem + 1) off cnt.val f buf.val).1 := by
      rw [hmid_f]
      simp only [batchFoldSlots, hstep', cnt1, UScalar.ofNatCore_val_eq]
    have hres_fold : resBuf.val = (batchFoldSlots stepF slotLen msgLen.val (rem + 1) off cnt.val f buf.val).2 := by
      rw [hres_val, hmid_fold, hslot_exp]
      simp only [batchFoldSlots, hstep', cnt1, UScalar.ofNatCore_val_eq]
    refine ⟨fFinal, resBuf, ?_, hres_f, hres_fold, hres_len, ?_, ?_, ?_⟩
    · unfold block.Batch.from_blocks_with_loop
      rw [Aeneas.Std.loop.eq_def]
      dsimp only
      have hbody : block.Batch.from_blocks_with_loop.body fnm msgLen ⟨⟨buf, slotLen, off⟩, cnt⟩ back f =
          ok (cont (⟨⟨buf, slotLen, off + slotLen⟩, cnt1⟩, nextBack, f1)) := by
        unfold block.Batch.from_blocks_with_loop.body
        rw [enum_cem_next_some buf slotLen off cnt hstep_le hcnt1_le]
        simp only [Bind.bind, bind_ok]
        change (do let ((msg, pad), split_at_mut_back) ← core.slice.Slice.split_at_mut chunk msgLen; _) = _
        rw [hsplit]; simp only [Bind.bind, bind_ok]
        let nextIt : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) :=
          { iter := { buf := buf, width := slotLen, offset := off + slotLen }, count := cnt1 }
        by_cases hgt0 : msgLen > 0#usize
        · have hfill : core.slice.Slice.fill core.clone.CloneU8 padSl 0#u8 = ok pad1 := by
            rw [slice_fill_u8_ok]; simp [pad1, hgt0]
          simp only [hgt0, ↓reduceIte, Bind.bind, bind_ok, uncurry]
          rw [hfill]; simp only [Bind.bind, bind_ok, uncurry]
          rw [hcall]; simp only [Bind.bind, bind_ok, uncurry]
          rfl
        · simp only [hgt0, ↓reduceIte, Bind.bind, bind_ok]
          change (do let res ← fnm.call_mut f (cnt, msgSl)
                     ok (cont (nextIt,
                       fun (e : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8)) =>
                         back { e with iter := { e.iter with buf := e.iter.buf.setSlice! off (splitBack (res.2.2, padSl)).val } },
                       res.2.1))) = _
          rw [hcall]; simp only [Bind.bind, bind_ok]
          have hp1 : pad1 = padSl := by simp [pad1, hgt0]
          simp [nextIt, slotOut, nextBack, hp1]
      rw [hbody]; simp only [Bind.bind, bind_ok]
      change block.Batch.from_blocks_with_loop fnm ⟨⟨buf, slotLen, off + slotLen⟩, cnt1⟩ nextBack msgLen f1 = _
      rw [hrec]
      congr 2; simp only [nextBack]
      congr 1
      have h1 : off + slotLen + rem * slotLen = off + (rem + 1) * slotLen := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : UScalar.ofNatCore (cnt1.val + rem) (lt_pow_of_le_max (by simp [cnt1]; omega)) =
          UScalar.ofNatCore (cnt.val + (rem + 1)) (lt_pow_of_le_max hcnt) := by
        apply UScalar.eq_of_val_eq; simp [cnt1]; omega
      simp [h1, h2, resBuf]
    · intro p hp hp' hp0
      have hp_mid : p < midBuf.val.length := by rw [hmid_len]; exact hp0
      simp only [hres_val]
      rw [List.getElem_setSlice!_prefix midBuf.val slotOut.val off p ⟨hp, hp_mid⟩]
      exact hmid_pre p (by omega) hp_mid hp0
    · intro p hp hp' hp0
      have hp_ge : off + slotOut.val.length ≤ p := by
        rw [hslot_len_eq]
        have : off + slotLen ≤ off + (rem + 1) * slotLen := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have hp_mid : p < midBuf.val.length := by rw [hmid_len]; exact hp0
      simp only [hres_val]
      rw [List.getElem_setSlice!_suffix midBuf.val slotOut.val off p ⟨hp_ge, hp_mid⟩]
      exact hmid_post p (by rw [Nat.add_mul, Nat.one_mul] at hp; omega) hp_mid hp0
    · intro j hj slotOff hpos q hq hq2 hp'
      dsimp only [slotOff] at hp' ⊢
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero] at hp' ⊢
        have hlt_slot : q < slotOut.val.length := by rw [hslot_len_eq]; exact hq2
        have hp_mid : off + q < midBuf.val.length := by rw [hmid_len, ← hres_len]; exact hp'
        simp only [hres_val]
        rw [List.getElem_setSlice!_middle midBuf.val slotOut.val off (off + q)
            ⟨Nat.le_add_right off q, by omega, hp_mid⟩]
        simp only [Nat.add_sub_cancel_left]
        have hgt0 : msgLen > 0#usize := hpos
        simp [hsb_val, List.getElem_append_right (by omega : msg1.val.length ≤ q), hmsg1_len, pad1, hgt0]
      | succ j' =>
        have hslot_ge : off + slotOut.val.length ≤ off + (j' + 1) * slotLen + q := by
          rw [hslot_len_eq, Nat.add_mul, Nat.one_mul]; omega
        have hp_mid : off + (j' + 1) * slotLen + q < midBuf.val.length := by
          rw [hmid_len, ← hres_len]; exact hp'
        simp only [hres_val]
        rw [List.getElem_setSlice!_suffix midBuf.val slotOut.val off (off + (j' + 1) * slotLen + q)
            ⟨hslot_ge, hp_mid⟩]
        have hidx_eq : off + (j' + 1) * slotLen + q = off + slotLen + j' * slotLen + q := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [hidx_eq] using hmid_pad j' (by omega) hpos q hq hq2 (by omega)

/-- **Theorem (`batch_from_blocks_with_exact`):** End-to-end specification of
    `Batch::from_blocks_with`: validates `batch_slot_bytes`, executes `from_blocks_with_loop`
    across all `count = blocks.len / blocks_per(message_len)` slots (`0..count`), writes
    every callback-produced message and zeroed trailing padding (or preserved bytes for
    `message_len = 0`) back into `blocks'`, and returns `{ blocks := blocks', message_len }`
    whose flattened bytes equal `(batchFoldSlots ...).2`. -/
theorem batch_from_blocks_with_exact {F : Type} [dm : core_api.DropModel F]
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (blocks : Slice block.Block) (message_len : Usize) (f : F)
    (stepF : Nat → F → List U8 → F × List U8)
    (hfit_slot : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
    (hdiv : blocks.val.length % blocksPerNat message_len.val = 0)
    (hfit_bytes : blocks.val.length * 64 ≤ UScalar.max .Usize)
    (hfnm : ∀ (k : Nat) (_hk : k < blocks.val.length / blocksPerNat message_len.val)
      (kU : Usize) (_hkU : kU.val = k) (msg : Slice U8),
      msg.val = (((flattenBlocks blocks.val).drop (k * (blocksPerNat message_len.val * 64))).take
        (blocksPerNat message_len.val * 64)).take message_len.val →
      let f_k := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val k 0 0 f (flattenBlocks blocks.val)).1
      ∃ (f' : F) (msg' : Slice U8),
        fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
        (f', msg'.val) = stepF k f_k msg.val ∧
        msg'.val.length = message_len.val)
    (hdrop : dm.drop_val
      (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val
        (blocks.val.length / blocksPerNat message_len.val) 0 0 f (flattenBlocks blocks.val)).1 = ok ()) :
    ∃ (batch : block.Batch) (blocks' : Slice block.Block),
      block.Batch.from_blocks_with fnm blocks message_len f = ok (batch, blocks') ∧
      batch.message_len = message_len ∧
      batch.blocks = blocks' ∧
      blocks'.val.length = blocks.val.length ∧
      flattenBlocks blocks'.val =
        (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val
          (blocks.val.length / blocksPerNat message_len.val) 0 0 f (flattenBlocks blocks.val)).2 ∧
      (∀ j (_hj : j < blocks.val.length / blocksPerNat message_len.val),
        0 < message_len.val →
        ∀ q (_hq : message_len.val ≤ q) (_hq2 : q < blocksPerNat message_len.val * 64)
          (hp' : j * (blocksPerNat message_len.val * 64) + q < (flattenBlocks blocks'.val).length),
          (flattenBlocks blocks'.val)[j * (blocksPerNat message_len.val * 64) + q]'hp' = 0#u8) := by
  let per := blocksPerNat message_len.val
  let slotLen := per * 64
  let count := blocks.val.length / per
  have hper_pos : 0 < per := by dsimp [per, blocksPerNat]; omega
  have hslot_pos : 0 < slotLen := by dsimp [slotLen]; omega
  have hmsg_le : message_len.val ≤ slotLen := by
    dsimp [slotLen, per, blocksPerNat]; omega
  obtain ⟨raw, bytesBack, hbm, hraw_val, hraw_len, _, hback_sound⟩ :=
    block_bytes_mut_exact blocks hfit_bytes
  have hcount_mul : count * slotLen = raw.val.length := by
    rw [hraw_len]; dsimp [count, slotLen]
    have h1 : blocks.val.length / per * per = blocks.val.length := by
      have hdm := Nat.div_add_mod blocks.val.length per
      rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
    calc blocks.val.length / per * (per * 64)
        = (blocks.val.length / per * per) * 64 := (Nat.mul_assoc _ _ _).symm
      _ = blocks.val.length * 64 := by rw [h1]
  have hcount_le : count ≤ UScalar.max .Usize :=
    Nat.le_trans (Nat.div_le_self _ _) (slice_len_le_max blocks)
  have hslot_ok := batch_slot_bytes_exact blocks.len message_len hfit_slot (by simpa [Slice.len] using hdiv)
  have hslot_ne0 : (UScalar.ofNatCore slotLen (lt_pow_of_le_max hfit_slot) : Usize).val ≠ 0 := by
    simp [slotLen]; omega
  have hfnm_raw : ∀ (k : Nat) (_hk : k < count) (kU : Usize) (_hkU : kU.val = (0#usize : Usize).val + k) (msg : Slice U8),
      msg.val = ((raw.val.drop (0 + k * slotLen)).take slotLen).take message_len.val →
      let f_k := (batchFoldSlots stepF slotLen message_len.val k 0 (0#usize : Usize).val f raw.val).1
      ∃ (f' : F) (msg' : Slice U8),
        fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
        (f', msg'.val) = stepF ((0#usize : Usize).val + k) f_k msg.val ∧
        msg'.val.length = message_len.val := by
    intro k hk kU hkU msg hmsg
    simpa [hraw_val] using hfnm k hk kU (by simpa using hkU) msg (by simpa [hraw_val] using hmsg)
  obtain ⟨fFinal, resBuf, hloop, hf_eq, hres_fold, hres_len, _, _, hres_pad⟩ :=
    batch_from_blocks_with_loop_exact fnm message_len slotLen hmsg_le hslot_pos stepF
      count raw 0 0#usize (fun e => e) f
      (by simp [hcount_mul]) (by rw [Nat.add_mul, Nat.one_mul]; omega) (by simpa using hcount_le) hfnm_raw
  let blocks' : Slice block.Block := bytesBack resBuf
  obtain ⟨hflat_b', hlen_b'⟩ := hback_sound resBuf (by rw [hres_len, hraw_len])
  refine ⟨{ blocks := blocks', message_len }, blocks', ?_, rfl, rfl, hlen_b',
          by rw [hflat_b', hres_fold, hraw_val]; rfl, ?_⟩
  · unfold block.Batch.from_blocks_with
    dsimp only
    rw [hslot_ok]; simp only [Bind.bind, bind_ok]
    rw [hbm]; simp only [Bind.bind, bind_ok]
    change (do let (cem, chunks_exact_mut_back) ← core.slice.Slice.chunks_exact_mut raw _; _) = _
    have hcem : core.slice.Slice.chunks_exact_mut raw (UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit_slot)) =
        ok (⟨raw, slotLen, 0⟩, fun it => it.buf) := by
      unfold core.slice.Slice.chunks_exact_mut
      simp only [UScalar.ofNatCore_val_eq, show blocksPerNat message_len.val * 64 ≠ 0 from hslot_ne0, ↓reduceIte]
      rfl
    rw [hcem]; simp only [Bind.bind, bind_ok]
    let cem0 : core.slice.iter.ChunksExactMut U8 := { buf := raw, width := slotLen, offset := 0 }
    let enumInst := core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8
    have henum : core_api.core.iter.traits.iterator.Iterator.enumerate.trait_default enumInst cem0 =
        ok (⟨cem0, 0#usize⟩, fun e => e.iter) := rfl
    change (do let p ← core_api.core.iter.traits.iterator.Iterator.enumerate.trait_default enumInst cem0; _) = _
    rw [henum]; simp only [Bind.bind, bind_ok]
    change (do let (wm, back) ← block.Batch.from_blocks_with_loop fnm ⟨cem0, 0#usize⟩ _ message_len f; _) = _
    rw [hloop]; simp only [Bind.bind, bind_ok]
    have hdrop_f : core.mem.drop fFinal = ok () := by
      unfold core.mem.drop
      rw [hf_eq, hraw_val]
      exact hdrop
    change (do core.mem.drop fFinal; core.mem.forget (); ok (({ blocks := blocks', message_len } : block.Batch), blocks')) = _
    rw [hdrop_f]; simp only [Bind.bind, bind_ok, core.mem.forget]
  · intro j hj hpos q hq hq2 hp'
    revert hp'
    rw [hflat_b']
    intro hp'
    have h := hres_pad j hj hpos q hq hq2 (by simpa only [Nat.zero_add] using hp')
    simpa only [Nat.zero_add] using h

private theorem batch_from_blocks_with_loop_fails_at {F : Type}
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (msgLen : Usize) (slotLen : Nat)
    (hmsg_le : msgLen.val ≤ slotLen)
    (stepF : Nat → F → List U8 → F × List U8) :
    ∀ (j : Nat) (buf : Slice U8) (off : Nat) (cnt : Usize)
      (back : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) →
              Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8))
      (f : F),
      (hlen_le : off + (j + 1) * slotLen ≤ buf.val.length) →
      (hcnt_le : cnt.val + (j + 1) ≤ UScalar.max .Usize) →
      (hprefix : ∀ (k : Nat) (_hk : k < j) (kU : Usize) (_hkU : kU.val = cnt.val + k) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + k * slotLen)).take slotLen).take msgLen.val →
        let f_k := (batchFoldSlots stepF slotLen msgLen.val k off cnt.val f buf.val).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF (cnt.val + k) f_k msg.val ∧
          msg'.val.length = msgLen.val) →
      (htrap : ∀ (jU : Usize) (_hjU : jU.val = cnt.val + j) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + j * slotLen)).take slotLen).take msgLen.val →
        let f_j := (batchFoldSlots stepF slotLen msgLen.val j off cnt.val f buf.val).1
        fnm.call_mut f_j (jU, msg) = fail panic) →
      block.Batch.from_blocks_with_loop fnm ⟨⟨buf, slotLen, off⟩, cnt⟩ back msgLen f = fail panic := by
  intro j
  induction j with
  | zero =>
    intro buf off cnt back f hle hcnt _ htrap
    have hstep_le : off + slotLen ≤ buf.val.length := by simpa using hle
    have hcnt1_le : cnt.val + 1 ≤ UScalar.max .Usize := by omega
    let chunk : Slice U8 := chunksView buf off slotLen
    have hchunk_len : chunk.val.length = slotLen := by
      simp only [chunk, chunksView, Slice.from_val, List.length_take, List.length_drop]; omega
    obtain ⟨msgSl, padSl, _, hsplit, hmsg_val, hpad_val, _⟩ :=
      split_at_mut_ok chunk msgLen (by rw [hchunk_len]; exact hmsg_le)
    have hmsg_eq : msgSl.val = ((buf.val.drop off).take slotLen).take msgLen.val := by
      simp [hmsg_val, chunk, chunksView]
    have hcall_fail : fnm.call_mut f (cnt, msgSl) = fail panic := by
      have h := htrap cnt (by simp) msgSl (by simpa using hmsg_eq)
      simpa only [batchFoldSlots] using h
    unfold block.Batch.from_blocks_with_loop
    rw [Aeneas.Std.loop.eq_def]; dsimp only
    have hbody_fail : block.Batch.from_blocks_with_loop.body fnm msgLen ⟨⟨buf, slotLen, off⟩, cnt⟩ back f = fail panic := by
      unfold block.Batch.from_blocks_with_loop.body
      rw [enum_cem_next_some buf slotLen off cnt hstep_le hcnt1_le]
      simp only [Bind.bind, bind_ok]
      change (do let ((msg, pad), split_at_mut_back) ← core.slice.Slice.split_at_mut chunk msgLen; _) = _
      rw [hsplit]; simp only [Bind.bind, bind_ok]
      by_cases hgt0 : msgLen > 0#usize
      · simp only [hgt0, ↓reduceIte, slice_fill_u8_ok, Bind.bind, bind_ok, uncurry]
        rw [hcall_fail, bind_fail]
      · simp only [hgt0, ↓reduceIte, Bind.bind, bind_ok]
        change (do let _ ← fnm.call_mut f (cnt, msgSl); _) = fail panic
        rw [hcall_fail, bind_fail]
    rw [hbody_fail, bind_fail]
  | succ j ih =>
    intro buf off cnt back f hle hcnt hprefix htrap
    have hstep_le : off + slotLen ≤ buf.val.length := by
      have : off + slotLen ≤ off + (j + 1 + 1) * slotLen := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_trans this hle
    have hcnt1_le : cnt.val + 1 ≤ UScalar.max .Usize := by omega
    let cnt1 : Usize := UScalar.ofNatCore (cnt.val + 1) (lt_pow_of_le_max hcnt1_le)
    let chunk : Slice U8 := chunksView buf off slotLen
    have hchunk_len : chunk.val.length = slotLen := by
      simp only [chunk, chunksView, Slice.from_val, List.length_take, List.length_drop]; omega
    obtain ⟨msgSl, padSl, splitBack, hsplit, hmsg_val, hpad_val, _⟩ :=
      split_at_mut_ok chunk msgLen (by rw [hchunk_len]; exact hmsg_le)
    have hmsg_eq : msgSl.val = ((buf.val.drop off).take slotLen).take msgLen.val := by
      simp [hmsg_val, chunk, chunksView]
    obtain ⟨f1, msg1, hcall, hstep_eq, _⟩ :=
      hprefix 0 (by omega) cnt (by simp) msgSl (by simpa using hmsg_eq)
    dsimp only [batchFoldSlots] at hcall hstep_eq
    have hstep' : stepF cnt.val f (((buf.val.drop off).take slotLen).take msgLen.val) = (f1, msg1.val) := by
      rw [← hmsg_eq]; exact hstep_eq.symm
    let pad1 : Slice U8 := if msgLen > 0#usize then
      Slice.from (List.replicate padSl.val.length 0#u8) (by simp) else padSl
    let slotOut := splitBack (msg1, pad1)
    let nextBack : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) →
        Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) :=
      fun e => back { e with iter := { e.iter with buf := e.iter.buf.setSlice! off slotOut.val } }
    have hnext_le : off + slotLen + (j + 1) * slotLen ≤ buf.val.length := by
      have : off + slotLen + (j + 1) * slotLen = off + (j + 1 + 1) * slotLen := by
        rw [Nat.add_mul (j + 1) 1 slotLen, Nat.one_mul]; omega
      omega
    have hprefix_next : ∀ (k : Nat) (_hk : k < j) (kU : Usize) (_hkU : kU.val = cnt1.val + k) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + slotLen + k * slotLen)).take slotLen).take msgLen.val →
        let f_k := (batchFoldSlots stepF slotLen msgLen.val k (off + slotLen) cnt1.val f1 buf.val).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF (cnt1.val + k) f_k msg.val ∧
          msg'.val.length = msgLen.val := by
      intro k hk kU hkU msg hmsg_k
      have hcnt_eq : cnt1.val + k = cnt.val + (k + 1) := by simp [cnt1]; omega
      have hoff_eq : off + slotLen + k * slotLen = off + (k + 1) * slotLen := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hst_eq : (batchFoldSlots stepF slotLen msgLen.val (k + 1) off cnt.val f buf.val).1 =
          (batchFoldSlots stepF slotLen msgLen.val k (off + slotLen) cnt1.val f1 buf.val).1 := by
        simp only [batchFoldSlots, hstep', cnt1, UScalar.ofNatCore_val_eq]
      have h := hprefix (k + 1) (by omega) kU (by omega) msg (by simpa [hoff_eq] using hmsg_k)
      simpa only [hst_eq, hcnt_eq] using h
    have htrap_next : ∀ (jU : Usize) (_hjU : jU.val = cnt1.val + j) (msg : Slice U8),
        msg.val = ((buf.val.drop (off + slotLen + j * slotLen)).take slotLen).take msgLen.val →
        let f_j := (batchFoldSlots stepF slotLen msgLen.val j (off + slotLen) cnt1.val f1 buf.val).1
        fnm.call_mut f_j (jU, msg) = fail panic := by
      intro jU hjU msg hmsg_j
      have hoff_eq : off + slotLen + j * slotLen = off + (j + 1) * slotLen := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hst_eq : (batchFoldSlots stepF slotLen msgLen.val (j + 1) off cnt.val f buf.val).1 =
          (batchFoldSlots stepF slotLen msgLen.val j (off + slotLen) cnt1.val f1 buf.val).1 := by
        simp only [batchFoldSlots, hstep', cnt1, UScalar.ofNatCore_val_eq]
      have h := htrap jU (by simp [cnt1] at hjU; omega) msg (by simpa [hoff_eq] using hmsg_j)
      simpa only [hst_eq] using h
    have hrec := ih buf (off + slotLen) cnt1 nextBack f1 hnext_le (by simp [cnt1]; omega) hprefix_next htrap_next
    unfold block.Batch.from_blocks_with_loop
    rw [Aeneas.Std.loop.eq_def]; dsimp only
    have hbody : block.Batch.from_blocks_with_loop.body fnm msgLen ⟨⟨buf, slotLen, off⟩, cnt⟩ back f =
        ok (cont (⟨⟨buf, slotLen, off + slotLen⟩, cnt1⟩, nextBack, f1)) := by
      unfold block.Batch.from_blocks_with_loop.body
      rw [enum_cem_next_some buf slotLen off cnt hstep_le hcnt1_le]
      simp only [Bind.bind, bind_ok]
      change (do let ((msg, pad), split_at_mut_back) ← core.slice.Slice.split_at_mut chunk msgLen; _) = _
      rw [hsplit]; simp only [Bind.bind, bind_ok]
      let nextIt : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8) :=
        { iter := { buf := buf, width := slotLen, offset := off + slotLen }, count := cnt1 }
      by_cases hgt0 : msgLen > 0#usize
      · have hfill : core.slice.Slice.fill core.clone.CloneU8 padSl 0#u8 = ok pad1 := by
          rw [slice_fill_u8_ok]; simp [pad1, hgt0]
        simp only [hgt0, ↓reduceIte, Bind.bind, bind_ok, uncurry]
        rw [hfill]; simp only [Bind.bind, bind_ok, uncurry]
        rw [hcall]; simp only [Bind.bind, bind_ok, uncurry]; rfl
      · simp only [hgt0, ↓reduceIte, Bind.bind, bind_ok]
        change (do let res ← fnm.call_mut f (cnt, msgSl)
                   ok (cont (nextIt,
                     fun (e : Aeneas.Std.core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExactMut U8)) =>
                       back { e with iter := { e.iter with buf := e.iter.buf.setSlice! off (splitBack (res.2.2, padSl)).val } },
                     res.2.1))) = _
        rw [hcall]; simp only [Bind.bind, bind_ok]
        have hp1 : pad1 = padSl := by simp [pad1, hgt0]
        simp [nextIt, slotOut, nextBack, hp1]
    rw [hbody]; simp only [Bind.bind, bind_ok]
    exact hrec

/-- **Theorem (`batch_from_blocks_with_invokes_all_indices`):**
    Observable invocation-trace theorem for `Batch::from_blocks_with`, valid for every
    `message_len` (including `message_len = 0`): for any slot index
    `j < count = blocks.len / blocks_per(message_len)`, if the callback succeeds along
    the reachable prefix `0..j` and traps (`fail panic`) at `(j, f_j, origMsg_j)`, then
    `Batch::from_blocks_with` returns `fail panic`. Together with
    `batch_from_blocks_with_exact` (whose callback hypothesis covers only reachable
    indices `0..count`), this certifies exact ordered invocation of indices `0..count`
    even when `message_len = 0`. -/
theorem batch_from_blocks_with_invokes_all_indices {F : Type} [dm : core_api.DropModel F]
    (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
    (blocks : Slice block.Block) (message_len : Usize) (f : F)
    (stepF : Nat → F → List U8 → F × List U8)
    (j : Nat) (hj : j < blocks.val.length / blocksPerNat message_len.val)
    (hfit_slot : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
    (hdiv : blocks.val.length % blocksPerNat message_len.val = 0)
    (hfit_bytes : blocks.val.length * 64 ≤ UScalar.max .Usize)
    (hprefix : ∀ (k : Nat) (_hk : k < j) (kU : Usize) (_hkU : kU.val = k) (msg : Slice U8),
      msg.val = (((flattenBlocks blocks.val).drop (k * (blocksPerNat message_len.val * 64))).take
        (blocksPerNat message_len.val * 64)).take message_len.val →
      let f_k := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val k 0 0 f (flattenBlocks blocks.val)).1
      ∃ (f' : F) (msg' : Slice U8),
        fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
        (f', msg'.val) = stepF k f_k msg.val ∧
        msg'.val.length = message_len.val)
    (htrap : ∀ (jU : Usize) (_hjU : jU.val = j) (msg : Slice U8),
      msg.val = (((flattenBlocks blocks.val).drop (j * (blocksPerNat message_len.val * 64))).take
        (blocksPerNat message_len.val * 64)).take message_len.val →
      let f_j := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val j 0 0 f (flattenBlocks blocks.val)).1
      fnm.call_mut f_j (jU, msg) = fail panic) :
    block.Batch.from_blocks_with fnm blocks message_len f = fail panic := by
  let per := blocksPerNat message_len.val
  let slotLen := per * 64
  let count := blocks.val.length / per
  have hper_pos : 0 < per := by dsimp [per, blocksPerNat]; omega
  have hmsg_le : message_len.val ≤ slotLen := by dsimp [slotLen, per, blocksPerNat]; omega
  obtain ⟨raw, _, hbm, hraw_val, hraw_len, _, _⟩ := block_bytes_mut_exact blocks hfit_bytes
  have hcount_mul : count * slotLen = raw.val.length := by
    rw [hraw_len]; dsimp [count, slotLen]
    have h1 : blocks.val.length / per * per = blocks.val.length := by
      have hdm := Nat.div_add_mod blocks.val.length per
      rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
    calc blocks.val.length / per * (per * 64)
        = (blocks.val.length / per * per) * 64 := (Nat.mul_assoc _ _ _).symm
      _ = blocks.val.length * 64 := by rw [h1]
  have hcount_le : count ≤ UScalar.max .Usize :=
    Nat.le_trans (Nat.div_le_self _ _) (slice_len_le_max blocks)
  have hslot_ok := batch_slot_bytes_exact blocks.len message_len hfit_slot (by simpa [Slice.len] using hdiv)
  have hslot_ne0 : (UScalar.ofNatCore slotLen (lt_pow_of_le_max hfit_slot) : Usize).val ≠ 0 := by
    simp [slotLen]; omega
  have hjp1 : j + 1 ≤ count := Nat.succ_le_of_lt hj
  have hle_j : 0 + (j + 1) * slotLen ≤ raw.val.length := by
    rw [Nat.zero_add, ← hcount_mul]
    exact Nat.mul_le_mul_right slotLen hjp1
  have hloop_fail := batch_from_blocks_with_loop_fails_at fnm message_len slotLen hmsg_le stepF
    j raw 0 0#usize (fun e => e) f hle_j (by simp; exact Nat.le_trans hjp1 hcount_le)
    (fun k hk kU hkU msg hmsg => by
      simpa [hraw_val] using hprefix k hk kU (by simpa using hkU) msg (by simpa [hraw_val] using hmsg))
    (fun jU hjU msg hmsg => by
      simpa [hraw_val] using htrap jU (by simpa using hjU) msg (by simpa [hraw_val] using hmsg))
  unfold block.Batch.from_blocks_with
  dsimp only
  rw [hslot_ok]; simp only [Bind.bind, bind_ok]
  rw [hbm]; simp only [Bind.bind, bind_ok]
  change (do let (cem, chunks_exact_mut_back) ← core.slice.Slice.chunks_exact_mut raw _; _) = _
  have hcem : core.slice.Slice.chunks_exact_mut raw (UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit_slot)) =
      ok (⟨raw, slotLen, 0⟩, fun it => it.buf) := by
    unfold core.slice.Slice.chunks_exact_mut
    simp only [UScalar.ofNatCore_val_eq, show blocksPerNat message_len.val * 64 ≠ 0 from hslot_ne0, ↓reduceIte]; rfl
  rw [hcem]; simp only [Bind.bind, bind_ok]
  let cem0 : core.slice.iter.ChunksExactMut U8 := { buf := raw, width := slotLen, offset := 0 }
  let enumInst := core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8
  have henum : core_api.core.iter.traits.iterator.Iterator.enumerate.trait_default enumInst cem0 =
      ok (⟨cem0, 0#usize⟩, fun e => e.iter) := rfl
  change (do let p ← core_api.core.iter.traits.iterator.Iterator.enumerate.trait_default enumInst cem0; _) = _
  rw [henum]; simp only [Bind.bind, bind_ok]
  change (do let (_wm, back) ← block.Batch.from_blocks_with_loop fnm ⟨cem0, 0#usize⟩ (fun e => e) message_len f; _) = _
  rw [show block.Batch.from_blocks_with_loop fnm ⟨cem0, 0#usize⟩ (fun e => e) message_len f = fail panic from hloop_fail]
  simp only [Bind.bind, bind_fail]

/-- Helper: flattening a list of `N`-byte arrays yields length `xs.length * N`. -/
private theorem flatten_arrays_length {T : Type _} {N : Usize} (xs : List (Array T N)) :
    (xs.map fun a => a.val).flatten.length = xs.length * N.val := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [List.length_append, a.property, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **Theorem (`prepared_part_as_part_exact`):** `<Part as Prepared>::as_part` returns `self`. -/
theorem prepared_part_as_part_exact [host : CoreHost] (p : block.Part) :
    block.Part.Insts.Blake3_servil_coreBlockPrepared.as_part p = ok p := rfl

/-- **Theorem (`prepared_batch_as_part_exact`):** `<Batch as Prepared>::as_part` delegates
    directly to `Batch::as_part`. -/
theorem prepared_batch_as_part_exact [host : CoreHost] (b : block.Batch) :
    block.Batch.Insts.Blake3_servil_coreBlockPrepared.as_part b = block.Batch.as_part b := rfl

/-- **Theorems (`prepared_slice{16,32,64}_as_part_exact`):** `<[[u8; N]] as Prepared>::as_part`
    flattens all `N`-byte messages into a contiguous `Part` with `message_len = slot = N`. -/
theorem prepared_slice16_as_part_exact [host : CoreHost]
    (s : Slice (Array U8 16#usize))
    (hfit : s.val.length * 16 ≤ Usize.max) :
    ∃ p,
      SliceArrayU816.Insts.Blake3_servil_coreBlockPrepared.as_part s = ok p ∧
      p.bytes.val = (s.val.map fun a => a.val).flatten ∧
      p.bytes.val.length = s.val.length * 16 ∧
      p.message_len = 16#usize ∧
      p.slot = 16#usize := by
  have hlen : (s.val.map fun a => a.val).flatten.length = s.val.length * 16 := by
    simpa using flatten_arrays_length s.val
  have hle : (s.val.map fun a => a.val).flatten.length ≤ Usize.max := by rwa [hlen]
  refine ⟨{ bytes := Slice.from (s.val.map fun a => a.val).flatten hle, message_len := 16#usize, slot := 16#usize },
          ?_, by simp, by simpa using hlen, rfl, rfl⟩
  unfold SliceArrayU816.Insts.Blake3_servil_coreBlockPrepared.as_part core.slice.SliceArray.as_flattened
  simp only [hle, ↓reduceDIte, Bind.bind, bind_ok]

theorem prepared_slice32_as_part_exact [host : CoreHost]
    (s : Slice (Array U8 32#usize))
    (hfit : s.val.length * 32 ≤ Usize.max) :
    ∃ p,
      SliceArrayU832.Insts.Blake3_servil_coreBlockPrepared.as_part s = ok p ∧
      p.bytes.val = (s.val.map fun a => a.val).flatten ∧
      p.bytes.val.length = s.val.length * 32 ∧
      p.message_len = 32#usize ∧
      p.slot = 32#usize := by
  have hlen : (s.val.map fun a => a.val).flatten.length = s.val.length * 32 := by
    simpa using flatten_arrays_length s.val
  have hle : (s.val.map fun a => a.val).flatten.length ≤ Usize.max := by rwa [hlen]
  refine ⟨{ bytes := Slice.from (s.val.map fun a => a.val).flatten hle, message_len := 32#usize, slot := 32#usize },
          ?_, by simp, by simpa using hlen, rfl, rfl⟩
  unfold SliceArrayU832.Insts.Blake3_servil_coreBlockPrepared.as_part core.slice.SliceArray.as_flattened
  simp only [hle, ↓reduceDIte, Bind.bind, bind_ok]

theorem prepared_slice64_as_part_exact [host : CoreHost]
    (s : Slice (Array U8 64#usize))
    (hfit : s.val.length * 64 ≤ Usize.max) :
    ∃ p,
      SliceArrayU864.Insts.Blake3_servil_coreBlockPrepared.as_part s = ok p ∧
      p.bytes.val = (s.val.map fun a => a.val).flatten ∧
      p.bytes.val.length = s.val.length * 64 ∧
      p.message_len = 64#usize ∧
      p.slot = 64#usize := by
  have hlen : (s.val.map fun a => a.val).flatten.length = s.val.length * 64 := by
    simpa using flatten_arrays_length s.val
  have hle : (s.val.map fun a => a.val).flatten.length ≤ Usize.max := by rwa [hlen]
  refine ⟨{ bytes := Slice.from (s.val.map fun a => a.val).flatten hle, message_len := 64#usize, slot := 64#usize },
          ?_, by simp, by simpa using hlen, rfl, rfl⟩
  unfold SliceArrayU864.Insts.Blake3_servil_coreBlockPrepared.as_part core.slice.SliceArray.as_flattened
  simp only [hle, ↓reduceDIte, Bind.bind, bind_ok]

end CoreVerify
