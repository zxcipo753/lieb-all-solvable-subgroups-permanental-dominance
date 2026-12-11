module
public import LiebSolvable.SolvableCensusNonFailA

@[expose] public section
namespace LiebSolvable.SolvableCensus

-- b=32 non-failing row: G(32,1) (index 23, order 992)
theorem nonfail_23_1_ok : checkNonFailSlice 23 1 = true := by decide +kernel

end LiebSolvable.SolvableCensus
