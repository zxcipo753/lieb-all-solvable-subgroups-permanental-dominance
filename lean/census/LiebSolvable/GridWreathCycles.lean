module
public import LiebSolvable.GridWreathCore

@[expose] public section
namespace LiebSolvable.GridWreath

def CycleConstantsStatement : Prop :=
  cycleConstWitsA1.all (checkCycleConstWit factorGridA1) = true ∧
  cycleConstWitsA2.all (checkCycleConstWit factorGridA2) = true

theorem cycle_consts_a1_ok :
    cycleConstWitsA1.all (checkCycleConstWit factorGridA1) = true := by
  decide +kernel

theorem cycle_consts_a2_p1_ok :
    (cycleConstWitsA2.take 25).all (checkCycleConstWit factorGridA2) = true := by
  decide +kernel

theorem cycle_consts_a2_p2_ok :
    ((cycleConstWitsA2.drop 25).take 25).all (checkCycleConstWit factorGridA2) = true := by
  decide +kernel

theorem cycle_consts_a2_p3_ok :
    (cycleConstWitsA2.drop 50).all (checkCycleConstWit factorGridA2) = true := by
  decide +kernel

private theorem list_all_take_drop {α : Type} (p : α → Bool) (xs : List α) (n : Nat)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]
  rfl

theorem cycle_consts_a2_ok :
    cycleConstWitsA2.all (checkCycleConstWit factorGridA2) = true := by
  apply list_all_take_drop _ _ 25 cycle_consts_a2_p1_ok
  exact list_all_take_drop _ _ 25 cycle_consts_a2_p2_ok (by simpa [List.drop_drop] using cycle_consts_a2_p3_ok)

theorem cycle_constants_ok : CycleConstantsStatement :=
  ⟨cycle_consts_a1_ok, cycle_consts_a2_ok⟩

end LiebSolvable.GridWreath
