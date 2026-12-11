module
public import LiebSolvable.SolvableCensusCoset27

@[expose] public section
namespace LiebSolvable.SolvableCensus

-- b=27 non-failing rows: indices 21..22
theorem nonfail_21_2_ok : checkNonFail27Slice 21 2 = true := by decide +kernel

end LiebSolvable.SolvableCensus
