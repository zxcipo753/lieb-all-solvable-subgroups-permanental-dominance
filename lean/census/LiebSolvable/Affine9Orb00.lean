module
public import LiebSolvable.Affine9Tables

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

theorem aff9_group_size_ok : genAff9Packed.size = 432 := by decide +kernel

theorem aff9_gen_pairs_ok : genAff9PairsLit = genAff9Pairs := by decide +kernel

theorem aff9_orbits_totals_ok :
    orbitsData.size = 599 ∧
    verifyOrbitTotals 9 allShapes orbitsData = true := by
  decide +kernel

theorem aff9_orbits_s00_ok :
    verifyOrbitRange9SC genAff9PairsLit allShapes orbitsData 0 40 = true := by
  decide +kernel

end LiebSolvable.Affine9
