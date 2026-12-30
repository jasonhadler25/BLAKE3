-- Zero-axiom external type models for the `core_complete` verification suite.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

/-- Model of `core::mem::MaybeUninit<T>` (`none` = uninitialized, `some v` = initialized). -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type u) : Type u := Option T

/-- Model of `core::num::niche_types::NonZeroU64Inner` (backed by `Std.U64`). -/
abbrev core.num.niche_types.NonZeroU64Inner : Type := Std.U64

/-- Model of `core::num::NonZero<T>` (backed directly by `T`; non-zero invariants
    are proved explicitly in `TreeAndEach.lean`). -/
abbrev core.num.nonzero.NonZero (T : Type u) (_ : Type v) : Type u := T

/-- Value-preserving `Type 0` model of `core::ptr::NonNull<T>` (captures `Slice Block`
    content and extent across `NonNull::from`/`NonNull::cast`; raw addresses and
    allocation identity are not modeled). -/
inductive core.ptr.non_null.NonNull (_ : Type) : Type where
  | mkDangling
  | mkBlocks (val : Slice (Array Std.U8 64#usize))
  | mkOther

/-- Model of `core::slice::iter::ChunksExactMut<'a, T>`. -/
structure core.slice.iter.ChunksExactMut (T : Type) where
  buf : Slice T
  width : Nat
  offset : Nat
