module
public import LiebSolvable.Affine8Orbits

@[expose] public section
namespace LiebSolvable.Affine8

open AffineCommon

theorem aff8_certificate_ok :
    verifyFullCertificateFast 8 genAff8Packed allShapes orbitsData
      cutsSpec cutWitnesses lowerTerms upperClasses
      commonDen budgetNum targetSlopeNum targetSlopeDen expectedDebitCeil = true := by
  decide +kernel

end LiebSolvable.Affine8
