module
public import LiebSolvable.SolvableCensusComp25A

@[expose] public section
namespace LiebSolvable.SolvableCensus

theorem comp25_20_1_ok : checkComposite25Slice 20 1 = true := by decide +kernel

end LiebSolvable.SolvableCensus
