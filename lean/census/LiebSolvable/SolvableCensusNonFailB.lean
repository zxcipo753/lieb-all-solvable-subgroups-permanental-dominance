module
public import LiebSolvable.SolvableCensusNonFailA

@[expose] public section
namespace LiebSolvable.SolvableCensus

-- Remaining 4 b=25 non-failing rows: indices 12..15
theorem nonfail_12_4_ok : checkNonFailSlice 12 4 = true := by decide +kernel

end LiebSolvable.SolvableCensus
