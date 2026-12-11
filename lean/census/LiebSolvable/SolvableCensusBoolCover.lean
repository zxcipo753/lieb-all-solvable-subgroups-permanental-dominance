module
public import LiebSolvable.SolvableCensusCovers5
public import LiebSolvable.SolvableCensusCovers6

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-- Pure-kernel 1024-vertex Boolean cube Möbius transform cover for (F_{5,4}, a=2, weight 96065643/10^8). -/
theorem boolean_cover_1024_ok :
    checkBooleanCoverF54 booleanCoverF54 = true := by
  decide +kernel

def BlockCoversStatement : Prop :=
  allOrbitCovers.length = 7 ∧
  (allOrbitCovers.take 5).all checkOrbitBlockCover = true ∧
  checkOrbitBlockCover orbitCover_5 = true ∧
  checkOrbitCover6Fast orbitCover_6 = true ∧
  checkBooleanCoverF54 booleanCoverF54 = true

theorem block_covers_verified : BlockCoversStatement :=
  ⟨by decide +kernel, orbit_covers_0_to_4_ok, orbit_cover_5_ok, orbit_cover_6_ok, boolean_cover_1024_ok⟩

end LiebSolvable.SolvableCensus
