module
public import LiebSolvable.SolvableCensusComp25A

@[expose] public section
namespace LiebSolvable.SolvableCensus

theorem comp25_16_3_ok : checkComposite25Slice 16 3 = true := by decide +kernel

end LiebSolvable.SolvableCensus
