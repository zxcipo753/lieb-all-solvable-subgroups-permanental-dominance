module
public import LiebSolvable.GridWreathCore

@[expose] public section
namespace LiebSolvable.GridWreath

theorem leaves_s2aff9_chain_ok :
    leaves_s2aff9.length = 43 ∧
    checkIntervalChain (q 9 8) 432 leaves_s2aff9 = true := by
  decide +kernel

theorem leaves_s2aff9_p1_ok :
    (leaves_s2aff9.take 22).all (checkLeaf 9 2 routeClasses9) = true := by
  decide +kernel

theorem leaves_s2aff9_p2_ok :
    (leaves_s2aff9.drop 22).all (checkLeaf 9 2 routeClasses9) = true := by
  decide +kernel

theorem leaves_s2aff9_ok :
    leaves_s2aff9.length = 43 ∧
    checkIntervalCover 9 2 routeClasses9 (q 9 8) 432 leaves_s2aff9 = true := by
  refine ⟨leaves_s2aff9_chain_ok.1, ?_⟩
  unfold checkIntervalCover
  rw [leaves_s2aff9_chain_ok.2]
  have hall : leaves_s2aff9.all (checkLeaf 9 2 routeClasses9) = true := by
    rw [← List.take_append_drop 22 leaves_s2aff9, List.all_append,
        leaves_s2aff9_p1_ok, leaves_s2aff9_p2_ok]
    rfl
  rw [hall]
  rfl

end LiebSolvable.GridWreath
