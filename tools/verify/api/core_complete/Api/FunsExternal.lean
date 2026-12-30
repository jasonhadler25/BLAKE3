-- Zero-axiom Rust `core::` models and `CoreHost` boundary for the `core_complete` suite.
module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option linter.concreteInstances false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace core_api

/- Overloaded `FnOnce`/`FnMut`/`Fn` supporting both pure closures and mutable-slice
   `FnMut(usize, &mut [u8])` callbacks (`Batch::from_blocks_with`). -/
namespace core.ops.function

class FnMutOut (F Args Out : Type _) where
  Ret : Type _

instance (priority := high) {F Out : Type _} :
    FnMutOut F (Std.Usize × Slice Std.U8) Out where
  Ret := Out × F × Slice Std.U8

instance (priority := low) {F Args Out : Type _} :
    FnMutOut F Args Out where
  Ret := Out × F

structure FnOnce (F Args Out : Type _) where
  call_once : F → Args → Result Out

structure FnMut (F Args Out : Type _) [o : FnMutOut F Args Out] where
  FnOnceInst : FnOnce F Args Out
  call_mut : F → Args → Result o.Ret

structure Fn (F Args Out : Type _) [o : FnMutOut F Args Out] where
  FnMutInst : FnMut F Args Out
  call : F → Args → Result Out

end core.ops.function

/-- Universally quantified host boundary for the `core_complete` suite:
    abstracts slice address alignment plus opaque runtime/SIMD/previously-proved
    crate boundaries with ZERO axioms. Raw slice reinterpretations (`Block::{bytes,
    bytes_mut, from_bytes}`, `Blocks::blocks`, `assume_init_cvs_mut`) are modeled
    purely below as content-preserving, writeback-faithful value transformations. -/
class CoreHost where
  -- Address-dependent alignment observation (value-level slices carry no raw address).
  bytes_align_offset : Slice Std.U8 → Result Std.Usize
  -- Opaque runtime, SIMD kernel, and previously-proved crate boundaries.
  detect : Result platform.Platform
  to_own_core : platform.Platform → Result platform.Platform
  sme2_take : platform.Platform → Bool → Result platform.Sme2Turn
  sme2_platform : platform.Sme2Turn → Result platform.Platform
  sme2_drop : platform.Sme2Turn → Result platform.Sme2Turn
  domain_from_mode : Mode → Result domain.Domain
  root_output_block : hasher.Output → Result (Array Std.U8 64#usize)
  xof_many :
    platform.Platform → Array Std.U32 8#usize → Array Std.U8 64#usize →
    Std.U8 → Std.U64 → Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  hash_serial_on :
    Slice Std.U8 → Array Std.U32 8#usize → Std.U8 → platform.Platform → Result Hash
  hash_serial_blocks_on :
    platform.Platform → block.Blocks → Array Std.U32 8#usize → Std.U8 → Result Hash
  many_hash_many_block_run_checked :
    Slice Std.U8 → Array Std.U32 8#usize → Std.U8 → Slice (Array Std.U8 32#usize) →
    platform.Platform → Result (Slice (Array Std.U8 32#usize))
  many_hash_many_multi_checked :
    Slice Std.U8 → Std.Usize → Std.Usize → Array Std.U32 8#usize → Std.U8 →
    Slice (Array Std.U8 32#usize) → platform.Platform → Result (Slice (Array Std.U8 32#usize))
  many_sme2_sized : Std.Usize → Std.Usize → Std.Usize → Result Bool
  tree_turn_if : throughput.TreeHasher → Bool → Result platform.Sme2Turn
  tree_hash : throughput.TreeHasher → Slice Std.U8 → Result Hash
  tree_hasher : throughput.TreeHasher → Result incremental.Hasher
  tree_hash_blocks : throughput.TreeHasher → block.Blocks → Result Hash
  tree_bare_parent_cvs_on :
    throughput.TreeHasher → platform.Platform →
    Slice (Array Std.U8 32#usize) → Slice (Array Std.U8 32#usize) →
    Result (Slice (Array Std.U8 32#usize))
  hasher_update :
    incremental.Hasher → Slice Std.U8 →
    Result (incremental.Hasher × (incremental.Hasher → incremental.Hasher))
  hasher_finalize : incremental.Hasher → Result Hash
  hasher_take_root_hash : incremental.Hasher → Result (Hash × incremental.Hasher)
  hasher_reset : incremental.Hasher → Result incremental.Hasher
  each_hash_each_on :
    {I T1 : Type} → each.Item I → core.ops.function.Fn T1 I Hash →
    Array Std.U32 8#usize → Std.U8 → Slice I → Slice (Array Std.U8 32#usize) →
    platform.Platform → T1 → Result (Slice (Array Std.U8 32#usize))
  each_update_turn_checked :
    Slice incremental.Hasher → Slice (Std.Usize × Slice Std.U8) →
    Result (Slice incremental.Hasher)
  each_finalize_each_one_window :
    {H : Type} → core.borrow.BorrowMut H incremental.Hasher →
    Slice H → Slice (Array Std.U8 32#usize) →
    Result (Slice H × Slice (Array Std.U8 32#usize))

variable [host : CoreHost]

abbrev block.Block.bytes_align_offset := host.bytes_align_offset
abbrev platform.Platform.detect := host.detect
abbrev platform.Platform.to_own_core := host.to_own_core
abbrev platform.Sme2Turn.take := host.sme2_take
abbrev platform.Sme2Turn.impl.platform := host.sme2_platform
abbrev platform.Sme2Turn.Insts.CoreOpsDropDrop.drop := host.sme2_drop
abbrev domain.Domain.from_mode := host.domain_from_mode
abbrev hasher.Output.root_output_block := host.root_output_block
abbrev platform.Platform.xof_many := host.xof_many
abbrev hash_serial_on := host.hash_serial_on
abbrev hash_serial_blocks_on := host.hash_serial_blocks_on
abbrev many.hash_many_block_run_checked := host.many_hash_many_block_run_checked
abbrev many.hash_many_multi_checked := host.many_hash_many_multi_checked
abbrev many.sme2_sized := host.many_sme2_sized
abbrev throughput.TreeHasher.turn_if := host.tree_turn_if
abbrev throughput.TreeHasher.hash := host.tree_hash
abbrev throughput.TreeHasher.hasher := host.tree_hasher
abbrev throughput.TreeHasher.hash_blocks := host.tree_hash_blocks
abbrev throughput.TreeHasher.bare_parent_cvs_on := host.tree_bare_parent_cvs_on
abbrev incremental.Hasher.update := host.hasher_update
abbrev incremental.Hasher.finalize := host.hasher_finalize
abbrev incremental.Hasher.take_root_hash := host.hasher_take_root_hash
abbrev incremental.Hasher.reset := host.hasher_reset
abbrev each.hash_each_on {I T1 : Type} := @host.each_hash_each_on I T1
abbrev each.update_turn_checked := host.each_update_turn_checked
abbrev each.finalize_each_one_window {H : Type} := @host.each_finalize_each_one_window H

/-! ### Content-preserving, writeback-faithful view reinterpretation models -/

/-- Flatten a list of 64-byte `Block`s into contiguous bytes (`length = bs.length * 64`). -/
def flattenBlocks (bs : List (Array Std.U8 64#usize)) : List Std.U8 :=
  (bs.map fun a => a.val).flatten

/-- Group a byte list of exact length `n * 64` into `n` 64-byte `Block`s. -/
def unflattenBlocksAux : Nat → List Std.U8 → Option (List (Array Std.U8 64#usize))
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, bs =>
    if h : 64 ≤ bs.length then
      let blk : Array Std.U8 64#usize := Array.from (bs.take 64) (by rw [List.length_take]; simp; omega)
      match unflattenBlocksAux n (bs.drop 64) with
      | some rest => some (blk :: rest)
      | none => none
    else none

/-- Group a multiple-of-64 byte list into 64-byte `Block`s (`none` if `bs.length % 64 ≠ 0`). -/
def unflattenBlocks (bs : List Std.U8) : Option (List (Array Std.U8 64#usize)) :=
  if bs.length % 64 = 0 then unflattenBlocksAux (bs.length / 64) bs else none

/-- Faithful model of `Block::blocks_as_bytes_raw`: exact 64-byte flattening. -/
def block.Block.blocks_as_bytes_raw (blocks : Slice block.Block) : Result (Slice Std.U8) :=
  let flat := flattenBlocks blocks.val
  if h : flat.length ≤ Usize.max then ok (Slice.from flat h) else fail .panic

/-- Faithful mutable view model of `Block::blocks_as_bytes_mut_raw`: forward yields
    `flattenBlocks blocks.val` and backward unflattens every equal-length byte mutation
    back into 64-byte `Block`s. -/
def block.Block.blocks_as_bytes_mut_raw (blocks : Slice block.Block) :
    Result (Slice Std.U8 × (Slice Std.U8 → Slice block.Block)) :=
  let flat := flattenBlocks blocks.val
  if h : flat.length ≤ Usize.max then
    let back (s' : Slice Std.U8) : Slice block.Block :=
      match unflattenBlocks s'.val with
      | some bs' =>
        if hlen : bs'.length ≤ Usize.max then Slice.from bs' hlen else blocks
      | none => blocks
    ok (Slice.from flat h, back)
  else fail .panic

/-- Faithful model of `Block::bytes_as_blocks_raw`: refuses non-multiples of 64 with
    `.undef` and reconstructs exact 64-byte `Block`s otherwise. -/
def block.Block.bytes_as_blocks_raw (bytes : Slice Std.U8) : Result (Slice block.Block) :=
  match unflattenBlocks bytes.val with
  | some bs =>
    if h : bs.length ≤ Usize.max then ok (Slice.from bs h) else fail .undef
  | none => fail .undef

/-- Faithful model of `Blocks::nonnull_as_blocks_raw`: recovers exact `count` blocks
    from a value-preserving `NonNull.mkBlocks` slice, refusing short/dangling pointers. -/
def block.Blocks.nonnull_as_blocks_raw
    (ptr : core.ptr.non_null.NonNull block.Block) (count : Std.Usize) :
    Result (Slice block.Block) :=
  match ptr with
  | .mkBlocks bs =>
    if count.val ≤ bs.val.length then
      ok (Slice.from (bs.val.take count.val)
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) bs.property))
    else fail .undef
  | _ => fail .undef

/-- Extract all values from a fully initialized `List (Option T)` (`none` if any slot is `none`). -/
def sequenceOptions {T : Type _} : List (Option T) → Option (List T)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (sequenceOptions xs).map (x :: ·)

/-- Faithful model of `TreeHasher::assume_init_cvs_mut`: fails with `.undef` if any slot
    is uninitialized (`none`), otherwise returns the exact `Slice Cv` with writeback mapping
    any subsequent `Cv` mutations back into initialized `some` slots. -/
def throughput.TreeHasher.assume_init_cvs_mut (out : Slice (Option throughput.Cv)) :
    Result (Slice throughput.Cv × (Slice throughput.Cv → Slice (Option throughput.Cv))) :=
  match sequenceOptions out.val with
  | none => fail .undef
  | some cvs =>
    if h : cvs.length ≤ Usize.max then
      ok (Slice.from cvs h,
        fun res' => Slice.from (res'.val.map some) (by rw [List.length_map]; exact res'.property))
    else fail .undef

/-- Standard Rust `u8::try_from(x: u64)` and `u8::try_from(x: usize)`. -/
def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :=
  core.num.tryFromUScalar .U8 x

def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :=
  core.num.tryFromUScalar .U8 x

/-- Unreachable formatters (invoked only on panic paths). -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

def core.ops.range.Range.Insts.CoreFmtDebug.fmt
    {Idx : Type _} (_ : core.fmt.Debug Idx)
    (_ : core.ops.range.Range Idx) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

/-- Standard Rust `core::mem::forget` suppresses `Drop::drop` and always succeeds. -/
def core.mem.forget {T : Type u} (_ : T) : Result Unit := ok ()

/-- Explicit `core::mem::drop` modeling boundary (ZERO wildcard `ok ()` instance!).
    Only types with an explicit `DropModel` instance may be dropped:
    - `self_test.Failed` fails closed (`fail .panic`), matching `Failed::drop -> fail_stop`.
    - `platform.Sme2Turn` delegates to `host.sme2_drop`.
    - Generic callbacks `F` passed to `Batch::from_blocks_with` carry an explicit
      `DropModel F` instance so panicking callback destructors are modeled faithfully. -/
class DropModel (T : Type u) where
  drop_val : T → Result Unit

def core.mem.drop {T : Type u} [dm : DropModel T] (x : T) : Result Unit :=
  dm.drop_val x

instance : DropModel platform.Sme2Turn where
  drop_val t := do
    let _ ← host.sme2_drop t
    ok ()

instance : DropModel self_test.Failed where
  drop_val _ := fail .panic

-- Kernel sanity check: dropping `self_test.Failed` fails (distinct from `core.mem.forget`).
example (g : self_test.Failed) : core.mem.drop g = fail .panic := rfl
example (g : self_test.Failed) : core.mem.forget g = ok () := rfl

/-- Standard Rust `MaybeUninit::{clone, uninit, write}`. -/
def core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone.clone
    {T : Type u} (_ : core.marker.Copy T) (x : Option T) : Result (Option T) := ok x

def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type u) : Result (Option T) := ok none

def core.mem.maybe_uninit.MaybeUninit.write {T : Type u} (_ : Option T) (x : T) :
    Result (T × (T → Option T)) := ok (x, some)

/-- Standard Rust `usize::saturating_mul` and `usize::checked_next_multiple_of`. -/
def core.num.Usize.saturating_mul (a b : Std.Usize) : Result Std.Usize :=
  ok (UScalar.mk (ty := .Usize) (BitVec.ofNat _ (min (a.val * b.val) (UScalar.max .Usize))))

def core.num.Usize.checked_next_multiple_of (a b : Std.Usize) : Result (Option Std.Usize) :=
  if b.val = 0 then ok none
  else
    let rem := a.val % b.val
    let next := if rem = 0 then a.val else a.val + (b.val - rem)
    if h : next ≤ UScalar.max .Usize then
      ok (some (UScalar.ofNatCore next (by scalar_tac)))
    else ok none

/-- Standard Rust `NonZero<T>` helpers (paired with `certificate.fix_nonzero_trait`). -/
class IsZero (T : Type _) where
  isZero : T → Bool

instance : IsZero Std.U64 where
  isZero x := x == 0#u64

def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (x : core.num.niche_types.NonZeroU64Inner) : Result core.num.niche_types.NonZeroU64Inner := ok x

def core.num.nonzero.NonZero.new
    {T : Type _} {Clause0_NonZeroInner : Type _} [iz : IsZero T]
    (_ : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) (x : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  if iz.isZero x then ok none else ok (some x)

def core.num.nonzero.NonZero.get
    {T : Type _} {Clause0_NonZeroInner : Type _}
    (_ : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    (x : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T := ok x

/-- Unreachable `Option::fmt` (panic paths only) and faithful `Option::eq`. -/
def core.option.Option.Insts.CoreFmtDebug.fmt
    {T : Type _} (_ : core.fmt.Debug T)
    (_ : Option T) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

def core.option.Option.Insts.CoreCmpPartialEqOption.eq
    {T : Type _} (eqInst : core.cmp.PartialEq T T) :
    Option T → Option T → Result Bool
  | none, none => ok true
  | some a, some b => eqInst.eq a b
  | _, _ => ok false

/-- Standard Rust `Option` `?` (`Try::branch` / `FromResidual::from_residual`). -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) : Option Never → Result (Option T)
  | none => ok none

/-- Standard Rust `NonNull::{dangling, cast, from}` in `Type 0`. -/
class PackNonNull (T : Type) where
  pack : T → core.ptr.non_null.NonNull T

instance (priority := high) : PackNonNull (Slice (Array Std.U8 64#usize)) where
  pack s := .mkBlocks s

instance (priority := low) {T : Type} : PackNonNull T where
  pack _ := .mkOther

def core.ptr.non_null.NonNull.dangling (T : Type) : Result (core.ptr.non_null.NonNull T) :=
  ok .mkDangling

def core.ptr.non_null.NonNull.cast {T : Type} (U : Type)
    (p : core.ptr.non_null.NonNull T) : Result (core.ptr.non_null.NonNull U) :=
  match p with
  | .mkDangling => ok .mkDangling
  | .mkBlocks s => ok (.mkBlocks s)
  | .mkOther => ok .mkOther

def core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from {T : Type} [pn : PackNonNull T]
    (x : T) : Result (core.ptr.non_null.NonNull T) :=
  ok (pn.pack x)

/-- Standard Rust `[[T; N]]::as_flattened` (pure byte-preserving flattening with `isize`/`usize` length guard). -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result (Slice T) :=
  let flat := (s.val.map fun a => a.val).flatten
  if h : flat.length ≤ Usize.max then ok (Slice.from flat h) else fail panic

/-- Standard Rust `[T]::{first, first_mut, split_first, last, chunks_exact_mut}`. -/
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?

def core.slice.Slice.first_mut {T : Type _} (s : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  match h : s.val with
  | [] => ok (none, fun _ => s)
  | x :: xs =>
    ok (some x, fun
      | some x' => Slice.from (x' :: xs) (by have := s.property; rw [h] at this; simpa using this)
      | none => s)

def core.slice.Slice.split_first {T : Type _} (s : Slice T) :
    Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => ok none
  | x :: xs =>
    ok (some (x, Slice.from xs (by have := s.property; rw [h] at this; simp only [List.length_cons] at this; omega)))

def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.getLast?

def chunksView {T : Type} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take, List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))

def core.slice.Slice.chunks_exact_mut {T : Type} (s : Slice T) (w : Std.Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s, w.val, 0⟩, fun it => it.buf)

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (chunksView it.buf it.offset it.width), { it with offset := it.offset + it.width }, back)
  else ok (none, it, fun rest _ => rest)

/-- Short-circuiting model of `core::slice::iter::Iter::any` & default `Iterator::any`. -/
def sliceIterAnyAux {T F : Type _} [o : core.ops.function.FnMutOut F T Bool]
    (hret : o.Ret = (Bool × F))
    (fnm : core.ops.function.FnMut F T Bool)
    (s : Slice T) : Nat → F → Nat → Result (Bool × core.slice.iter.Iter T)
  | 0, _, idx => ok (false, ⟨s, idx⟩)
  | fuel + 1, f, idx =>
    if h : idx < s.val.length then do
      let res ← fnm.call_mut f (s.val[idx]'h)
      let (b, f') := cast hret res
      if b then ok (true, ⟨s, idx + 1⟩)
      else sliceIterAnyAux hret fnm s fuel f' (idx + 1)
    else ok (false, ⟨s, idx⟩)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    {T F : Type _} [o : core.ops.function.FnMutOut F T Bool]
    (fnm : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (f : F)
    (hret : o.Ret = (Bool × F) := by rfl) :
    Result (Bool × core.slice.iter.Iter T) :=
  sliceIterAnyAux hret fnm it.slice (it.slice.val.length - it.i) f it.i

def core.iter.traits.iterator.Iterator.any.default
    {Self F Item : Type _} [o : core.ops.function.FnMutOut F Item Bool]
    (itInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Item)
    (fnm : core.ops.function.FnMut F Item Bool)
    (it : Self) (f : F)
    (hret : o.Ret = (Bool × F) := by rfl) : Result (Bool × Self) :=
  loop (fun (cur, st) => do
    let (opt, cur') ← itInst.next cur
    match opt with
    | none => ok (done (false, cur'))
    | some x => do
      let res ← fnm.call_mut st x
      let (b, st') := cast hret res
      if b then ok (done (true, cur')) else ok (cont (cur', st'))) (it, f)

/-- Short-circuiting model of `core::slice::iter::Iter::all` & default `Iterator::all`. -/
def sliceIterAllAux {T F : Type _} [o : core.ops.function.FnMutOut F T Bool]
    (hret : o.Ret = (Bool × F))
    (fnm : core.ops.function.FnMut F T Bool)
    (s : Slice T) : Nat → F → Nat → Result (Bool × core.slice.iter.Iter T)
  | 0, _, idx => ok (true, ⟨s, idx⟩)
  | fuel + 1, f, idx =>
    if h : idx < s.val.length then do
      let res ← fnm.call_mut f (s.val[idx]'h)
      let (b, f') := cast hret res
      if b then sliceIterAllAux hret fnm s fuel f' (idx + 1)
      else ok (false, ⟨s, idx + 1⟩)
    else ok (true, ⟨s, idx⟩)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    {T F : Type _} [o : core.ops.function.FnMutOut F T Bool]
    (fnm : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (f : F)
    (hret : o.Ret = (Bool × F) := by rfl) :
    Result (Bool × core.slice.iter.Iter T) :=
  sliceIterAllAux hret fnm it.slice (it.slice.val.length - it.i) f it.i

def core.iter.traits.iterator.Iterator.all.default
    {Self F Item : Type _} [o : core.ops.function.FnMutOut F Item Bool]
    (itInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Item)
    (fnm : core.ops.function.FnMut F Item Bool)
    (it : Self) (f : F)
    (hret : o.Ret = (Bool × F) := by rfl) : Result (Bool × Self) :=
  loop (fun (cur, st) => do
    let (opt, cur') ← itInst.next cur
    match opt with
    | none => ok (done (true, cur'))
    | some x => do
      let res ← fnm.call_mut st x
      let (b, st') := cast hret res
      if b then ok (cont (cur', st')) else ok (done (false, cur'))) (it, f)

omit host in
theorem iter_all_default_step
    {Self F Item : Type _} [o : core.ops.function.FnMutOut F Item Bool]
    (itInst : Aeneas.Std.core.iter.traits.iterator.Iterator Self Item)
    (fnm : core.ops.function.FnMut F Item Bool)
    (it it' : Self) (f f' : F) (x : Item) (hret : o.Ret = (Bool × F))
    (hnext : itInst.next it = ok (some x, it'))
    (hcall : fnm.call_mut f x = ok (cast hret.symm (true, f'))) :
    core.iter.traits.iterator.Iterator.all.default itInst fnm it f hret =
      core.iter.traits.iterator.Iterator.all.default itInst fnm it' f' hret := by
  unfold core.iter.traits.iterator.Iterator.all.default
  rw [Aeneas.Std.loop.eq_def]
  simp [hnext, hcall]

/-! ### Overloaded `Enumerate` supporting both immutable (`parent_cvs`) and mutable (`from_blocks_with`) iterators. -/
namespace core.iter
open Aeneas.Std.core.iter

structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))
  enumerate : I → Result (adapters.enumerate.Enumerate I × (adapters.enumerate.Enumerate I → I))

class EnumBuild (Inst : Type _) (I : outParam (Type _)) (Ret : outParam (Type _)) where
  build : I → Result Ret

instance {I T : Type _} :
    EnumBuild (Aeneas.Std.core.iter.traits.iterator.Iterator I T) I
      (adapters.enumerate.Enumerate I) where
  build it := ok ⟨it, 0#usize⟩

instance {I T : Type _} :
    EnumBuild (traits.iterator.Iterator I T) I
      (adapters.enumerate.Enumerate I × (adapters.enumerate.Enumerate I → I)) where
  build it := ok (⟨it, 0#usize⟩, fun e => e.iter)

@[trait_default]
def traits.iterator.Iterator.enumerate.trait_default
    {Inst I Ret : Type _} [eb : EnumBuild Inst I Ret] (_inst : Inst) (it : I) : Result Ret :=
  eb.build it

class EnumStep (Inst : Type _) (I : outParam (Type _)) (Ret : outParam (Type _)) where
  step : Inst → adapters.enumerate.Enumerate I → Result Ret

instance {I T : Type _} :
    EnumStep (Aeneas.Std.core.iter.traits.iterator.Iterator I T) I
      (Option (Std.Usize × T) × adapters.enumerate.Enumerate I) where
  step inst e := Aeneas.Std.core.iter.adapters.enumerate.IteratorEnumerate.next inst e

instance {I T : Type _} :
    EnumStep (traits.iterator.Iterator I T) I
      (Option (Std.Usize × T) × adapters.enumerate.Enumerate I ×
        (adapters.enumerate.Enumerate I → Option (Std.Usize × T) → adapters.enumerate.Enumerate I)) where
  step inst e := do
    let (o, it', back) ← inst.next e.iter
    match o with
    | none => ok (none, { e with iter := it' }, fun e' _ => { e' with iter := back e'.iter none })
    | some x =>
      let c' ← e.count + 1#usize
      ok (some (e.count, x), ⟨it', c'⟩,
          fun e' v => { e' with iter := back e'.iter (v.map Prod.snd) })

def adapters.enumerate.IteratorEnumerate.next
    {Inst I Ret : Type _} [es : EnumStep Inst I Ret]
    (inst : Inst) (e : adapters.enumerate.Enumerate I) : Result Ret :=
  es.step inst e

end core.iter
end core_api
