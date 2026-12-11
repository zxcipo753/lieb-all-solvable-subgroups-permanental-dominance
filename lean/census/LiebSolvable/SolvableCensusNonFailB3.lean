module
public import LiebSolvable.SolvableCensusCoset27

@[expose] public section
namespace LiebSolvable.SolvableCensus

-- b=27 non-failing rows: indices 19..20
theorem nonfail_19_2_ok : checkNonFail27Slice 19 2 = true := by decide +kernel

end LiebSolvable.SolvableCensus
