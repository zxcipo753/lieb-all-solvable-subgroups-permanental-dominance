module
public import LiebSolvable.GridWreathCore
public import LiebSolvable.GridWreathCycles
public import LiebSolvable.GridWreathLeaves16_8
public import LiebSolvable.GridWreathLeaves9

@[expose] public section
namespace LiebSolvable.GridWreath

/-! Pure-kernel Lean 4 formalization of Section 6 (Rank-Two Plane Projection and
Exact Rational Interval Certificates for G(16,10), S_2 wr AGammaL(1,8), and
S_2 wr AGL(2,3)). -/

def GridWreathStatement : Prop :=
  PlaneProjectionConstants ∧
  GroupsAndRoutesStatement ∧
  CycleConstantsStatement ∧
  SmallEndpointsStatement ∧
  (leaves_grid16.length = 17 ∧ checkIntervalCover 16 1 routeClasses16 (q 9 8) 1152 leaves_grid16 = true) ∧
  (leaves_s2aff8.length = 9 ∧ checkIntervalCover 8 2 routeClasses8 (q 9 8) 168 leaves_s2aff8 = true) ∧
  (leaves_s2aff9.length = 43 ∧ checkIntervalCover 9 2 routeClasses9 (q 9 8) 432 leaves_s2aff9 = true) ∧
  CorankOneStatement

theorem grid_wreath_verified : GridWreathStatement :=
  ⟨plane_projection_constants_ok, groups_and_routes_ok, cycle_constants_ok,
   small_endpoints_ok, leaves_grid16_ok, leaves_s2aff8_ok, leaves_s2aff9_ok, corank_one_ok⟩

end LiebSolvable.GridWreath
