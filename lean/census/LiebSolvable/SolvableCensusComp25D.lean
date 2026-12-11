module
public import LiebSolvable.SolvableCensusComp25A

@[expose] public section
namespace LiebSolvable.SolvableCensus

theorem comp25_21_1_ok : checkComposite25Slice 21 1 = true := by decide +kernel
theorem comp25_22_1_ok : checkComposite25Slice 22 1 = true := by decide +kernel

end LiebSolvable.SolvableCensus
