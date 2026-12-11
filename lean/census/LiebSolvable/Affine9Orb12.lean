module
public import LiebSolvable.Affine9Tables

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

theorem aff9_orbits_s12_ok :
    verifyOrbitRange9SC genAff9PairsLit allShapes orbitsData 480 40 = true := by
  decide +kernel

end LiebSolvable.Affine9
