module
public import Api.Block
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

/-- Aeneas knows the generic checked conversion, not this specialization. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

/-- Unreachable: Split.walk proves the checked conversion succeeds. Do
    not give the unavailable formatter a successful result. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

/-- The walk calls contains on a fresh inclusive range of usize. -/
def core.ops.range.RangeInclusive.contains {I T : Type _}
    (_ : core.cmp.PartialOrd I I) (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.RangeInclusive I) (x : T) : Result Bool := do
  if r.exhausted then ok false else
    let first ← lo.le r.start x
    if first then hi.le x r.«end» else ok false
end actual_api
