module
public import LiebSolvable.SolvableCensusComp25A

@[expose] public section
namespace LiebSolvable.SolvableCensus

theorem comp25_11_5_ok : checkComposite25Slice 11 5 = true := by decide +kernel

end LiebSolvable.SolvableCensus
