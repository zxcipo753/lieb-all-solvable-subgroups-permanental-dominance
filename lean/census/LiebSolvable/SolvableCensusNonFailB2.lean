module
public import LiebSolvable.SolvableCensusCoset27

@[expose] public section
namespace LiebSolvable.SolvableCensus

-- b=27 non-failing rows: indices 16..18
theorem nonfail_16_3_ok : checkNonFail27Slice 16 3 = true := by decide +kernel

end LiebSolvable.SolvableCensus
