module
public import LiebSolvable.SolvableCensusRows12A

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

theorem row_g16_6_ok : checkRowCertFull 16 6 480 7 params_g16_6 smallWit_g16_6 leaves_g16_6 = true := by decide +kernel
theorem row_g16_7_ok : checkRowCertFull 16 7 576 14 params_g16_7 smallWit_g16_7 leaves_g16_7 = true := by decide +kernel

end LiebSolvable.SolvableCensusRows
