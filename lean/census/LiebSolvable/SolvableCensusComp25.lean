module
public import LiebSolvable.SolvableCensusComp25A
public import LiebSolvable.SolvableCensusComp25B
public import LiebSolvable.SolvableCensusComp25C
public import LiebSolvable.SolvableCensusComp25C2
public import LiebSolvable.SolvableCensusComp25C3
public import LiebSolvable.SolvableCensusComp25D
public import LiebSolvable.SolvableCensusComp25E
public import LiebSolvable.SolvableCensusComp25E2

@[expose] public section
namespace LiebSolvable.SolvableCensus

def Composite25Statement : Prop :=
  (compositeRawFailSpecs.zip compositeRawFailHists).length = 25 ∧
  checkComposite25Slice 0 11 = true ∧
  checkComposite25Slice 11 5 = true ∧
  checkComposite25Slice 16 3 = true ∧
  checkComposite25Slice 19 1 = true ∧
  checkComposite25Slice 20 1 = true ∧
  checkComposite25Slice 21 1 = true ∧
  checkComposite25Slice 22 1 = true ∧
  checkComp27Entry 23 = true ∧
  checkComp27Entry 24 = true

theorem composite_25_census_ok : Composite25Statement :=
  ⟨by decide +kernel, comp25_0_11_ok, comp25_11_5_ok, comp25_16_3_ok, comp25_19_1_ok,
   comp25_20_1_ok, comp25_21_1_ok, comp25_22_1_ok, comp25_23_1_ok, comp25_24_1_ok⟩

end LiebSolvable.SolvableCensus
