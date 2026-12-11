module
public import LiebSolvable.SolvableCensusNonFailA
public import LiebSolvable.SolvableCensusNonFailB
public import LiebSolvable.SolvableCensusNonFailB2
public import LiebSolvable.SolvableCensusNonFailB3
public import LiebSolvable.SolvableCensusNonFailC
public import LiebSolvable.SolvableCensusNonFailD1
public import LiebSolvable.SolvableCensusNonFailD2

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-- All 25 non-failing composite affine groups in MATRIX_ROWS for b in {25, 27, 32}
    (16 at b=25, 7 at b=27, 2 at b=32 up to order 4,960) verified from matrix generators to satisfy T_2 <= 1. -/
def NonFailSmallStatement : Prop :=
  compositeNonFailSmallSpecs.length = 25 ∧
  checkNonFailSlice 0 6 = true ∧
  checkNonFailSlice 6 6 = true ∧
  checkNonFailSlice 12 4 = true ∧
  checkNonFail27Slice 16 3 = true ∧
  checkNonFail27Slice 19 2 = true ∧
  checkNonFail27Slice 21 2 = true ∧
  checkNonFailSlice 23 1 = true ∧
  checkNonFail32Entry 24 = true

theorem nonfail_small_census_ok : NonFailSmallStatement :=
  ⟨by decide +kernel, nonfail_0_6_ok, nonfail_6_6_ok, nonfail_12_4_ok, nonfail_16_3_ok,
   nonfail_19_2_ok, nonfail_21_2_ok, nonfail_23_1_ok, nonfail_24_1_ok⟩

end LiebSolvable.SolvableCensus
