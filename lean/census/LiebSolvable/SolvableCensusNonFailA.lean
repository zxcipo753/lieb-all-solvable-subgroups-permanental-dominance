module
public import LiebSolvable.SolvableCensusComp25A

@[expose] public section
namespace LiebSolvable.SolvableCensus

def checkNonFailSlice (startIdx cnt : Nat) : Bool :=
  ((compositeNonFailSmallSpecs.drop startIdx).take cnt).all fun (b, _, ordExp, gens) =>
    let (ordGot, histGot) := affineHistFast b gens
    ordGot == ordExp && decide (transferSum (matchingHist histGot) 1 ≤ 1)

theorem nonfail_0_6_ok : checkNonFailSlice 0 6 = true := by decide +kernel
theorem nonfail_6_6_ok : checkNonFailSlice 6 6 = true := by decide +kernel

end LiebSolvable.SolvableCensus
