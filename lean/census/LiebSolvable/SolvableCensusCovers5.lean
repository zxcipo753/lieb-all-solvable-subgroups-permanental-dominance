module
public import LiebSolvable.SolvableCensusCovers

@[expose] public section
namespace LiebSolvable.SolvableCensus

theorem orbit_cover_5_ok : checkOrbitBlockCover orbitCover_5 = true := by
  decide +kernel

end LiebSolvable.SolvableCensus
