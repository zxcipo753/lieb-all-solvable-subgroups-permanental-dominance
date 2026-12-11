module
public import LiebSolvable.GridWreathCore

@[expose] public section
namespace LiebSolvable.GridWreath

theorem leaves_grid16_ok :
    leaves_grid16.length = 17 ∧
    checkIntervalCover 16 1 routeClasses16 (q 9 8) 1152 leaves_grid16 = true := by
  decide +kernel

theorem leaves_s2aff8_ok :
    leaves_s2aff8.length = 9 ∧
    checkIntervalCover 8 2 routeClasses8 (q 9 8) 168 leaves_s2aff8 = true := by
  decide +kernel

end LiebSolvable.GridWreath
