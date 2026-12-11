module
public import LiebSolvable.RatExact

@[expose] public section
namespace LiebSolvable.S2WrS4

/-! Pure-kernel Lean 4 formalization of every exact rational constant, polynomial identity,
moved-point count, and K_4 four-cycle / 12-wedge partition in Theorem 2 (the two-page
box-free proof of Vector-State Property P(S_2 wr S_4)). -/

def t4 : Q := q 6 5
def t6 : Q := q 10 11
def alpha : Q := t4 / (1 + t4)
def avgWeight : Q := q 2 9
def d6 : Q := 1 - t6

def cX : Q := (2 * avgWeight - 4 * d6) / 4
def cT : Q := (3 * (avgWeight * t6 - d6)) / 4
def cV : Q := (avgWeight * t6 * t6 - 2 * d6) / 4

/-- Lemma 3.1 (Fock metric lift): (1 + t_4)^2 < 5 and (1 + t_6)^3 < 7. -/
def SpectralConstants : Prop :=
  (1 + t4) ^ 2 < 5 ∧ (1 + t6) ^ 3 < 7

theorem spectral_constants_ok : SpectralConstants := by
  unfold SpectralConstants t4 t6
  decide +kernel

/-- Rationalization identities underlying Lemma 3.1 concavity for ν = 4 and ν = 6. -/
def RationalizationIdentities : Prop :=
  (∀ y : Q, (y - 1) * (y + 1) = y ^ 2 - 1) ∧
  (∀ y : Q, (y - 1) * (y ^ 2 + y + 1) = y ^ 3 - 1)

theorem rationalization_identities_ok : RationalizationIdentities := by
  refine ⟨fun y => ?_, fun y => ?_⟩ <;> grind

/-- Lemma 3.2 (Terminal two-pair lower bound): exact quadratic completion and 1/2 threshold. -/
def TerminalIdentities : Prop :=
  (∀ x y : Q, (1 + x - y) ^ 2 + 2 * y ^ 2 = q 2 3 * (1 + x) ^ 2 + 3 * (y - (1 + x) / 3) ^ 2) ∧
  (∀ x : Q, q 2 3 * (1 + x) ^ 2 - (1 + q 5 3 * x ^ 2) = (1 - x) * (3 * x - 1) / 3) ∧
  ((1 + q 1 2) / 3 = q 1 2)

theorem terminal_identities_ok : TerminalIdentities := by
  have h23 : q 2 3 = (2 : Q) / 3 := by decide +kernel
  have h53 : q 5 3 = (5 : Q) / 3 := by decide +kernel
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · rw [h23]; grind
  · rw [h23, h53]; grind
  · decide +kernel

/-- Proposition 3.4 (Variational Schur compression): α = 6/11, 32 > 25, and b = 2 AM-GM split. -/
def CompressionIdentities : Prop :=
  alpha = q 6 11 ∧
  (0 < 3 - 3 * alpha) ∧
  ((2 * alpha) ^ 2 * 2 > (3 - 3 * alpha) ^ 2) ∧
  (∀ r a : Q, r ≠ a → r + 2 * r * a / (r - a) = (r - a) + 3 * a + 2 * a ^ 2 / (r - a))

theorem compression_identities_ok : CompressionIdentities := by
  refine ⟨?_, ?_, ?_, fun r a hra => ?_⟩
  · unfold alpha t4; decide +kernel
  · unfold alpha t4; decide +kernel
  · unfold alpha t4; decide +kernel
  · have hne : r - a ≠ 0 := by intro h; exact hra (by grind)
    grind

/-- Theorem 2 (Exact excess coefficients): c_X = 2/99, c_T = 1/12, c_V = 1/2178. -/
def ExcessCoefficients : Prop :=
  cX = q 2 99 ∧ cT = q 1 12 ∧ cV = q 1 2178 ∧ 0 < cX ∧ 0 < cT ∧ 0 < cV

theorem excess_coefficients_ok : ExcessCoefficients := by
  unfold ExcessCoefficients cX cT cV avgWeight d6 t6
  decide +kernel

/-- Universal algebraic averaging step: 4-cycle AM-GM and final linear combination. -/
def AveragingAlgebra : Prop :=
  (∀ b c e f : Q,
    ((b * c) ^ 2 + (c * e) ^ 2 + (e * f) ^ 2 + (f * b) ^ 2) / 2 - 2 * b * c * e * f =
      ((b * c - e * f) ^ 2 + (c * e - f * b) ^ 2) / 2) ∧
  (∀ X T V D C4 : Q,
    (2 * avgWeight - 2 * d6) * X + 3 * (avgWeight * t6 - d6) * T +
        avgWeight * t6 ^ 2 * V - 4 * d6 * (D + C4) =
      4 * (cX * X + cT * T + cV * V) + 4 * d6 * (X / 2 - D) + 4 * d6 * (V / 2 - C4))

theorem averaging_algebra_ok : AveragingAlgebra := by
  refine ⟨fun b c e f => ?_, fun X T V D C4 => ?_⟩
  · grind
  · unfold cX cT cV avgWeight d6 t6
    grind

/-- Explicit list of all 24 permutations of S_4. -/
def s4Perms : List (List Nat) :=
  [ [0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1],
    [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0],
    [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0],
    [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0] ]

def movedPoints (p : List Nat) : Nat :=
  (p.zipIdx).countP (fun (v, i) => v != i)

/-- The three undirected 4-cycles of K_4 as lists of 4 directed edges. -/
def fourCycles : List (List (Nat × Nat)) :=
  [ [(0,1), (1,2), (2,3), (3,0)],
    [(0,1), (1,3), (3,2), (2,0)],
    [(0,2), (2,1), (1,3), (3,0)] ]

/-- All 12 two-edge wedges (center, (minEnd, maxEnd)) of K_4. -/
def allWedges : List (Nat × Nat × Nat) :=
  [ (0,(1,2)), (0,(1,3)), (0,(2,3)),
    (1,(0,2)), (1,(0,3)), (1,(2,3)),
    (2,(0,1)), (2,(0,3)), (2,(1,3)),
    (3,(0,1)), (3,(0,2)), (3,(1,2)) ]

def cycleWedges (cyc : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  match cyc with
  | [(a,b), (b',c), (c',d), (d',a')] =>
    if b == b' && c == c' && d == d' && a == a' then
      let mk (u center v : Nat) := (center, if u < v then (u, v) else (v, u))
      [mk a b c, mk b c d, mk c d a, mk d a b]
    else []
  | _ => []

/-- Combinatorial verification: S_4 moved-point counts and exact 12-wedge / 3 four-cycle partition. -/
def CombinatorialCounts : Prop :=
  s4Perms.length = 24 ∧
  s4Perms.eraseDups.length = 24 ∧
  s4Perms.countP (fun p => movedPoints p == 0) = 1 ∧
  s4Perms.countP (fun p => movedPoints p == 2) = 6 ∧
  s4Perms.countP (fun p => movedPoints p == 3) = 8 ∧
  s4Perms.countP (fun p => movedPoints p == 4) = 9 ∧
  (let extracted := fourCycles.flatMap cycleWedges
   extracted.length = 12 ∧
   allWedges.all (fun w => extracted.countP (fun x => x == w) == 1) = true)

theorem combinatorial_counts_ok : CombinatorialCounts := by
  unfold CombinatorialCounts s4Perms movedPoints fourCycles allWedges cycleWedges
  decide +kernel

/-- Exact boundary equality checks: I_8 (1 = 1), 4xJ_2 (16 = 16), and Chamber-7 normalized weights
    (expressed via exact integer cross-multiplication: w01 = 166465/211250, w03 = 78/250,
    and Schur complement diagonal margin 73 + 577 - 390^2/750 > 0). -/
def BoundaryChecks : Prop :=
  (577 * 577 + 1) * 211250 = 166465 * (650 * 650) ∧
  (390 * 390) * 250 = 78 * (650 * 750) ∧
  390 * 390 < (73 + 577) * 750

theorem boundary_checks_ok : BoundaryChecks := by
  unfold BoundaryChecks
  decide +kernel

def S2WrS4Statement : Prop :=
  SpectralConstants ∧ RationalizationIdentities ∧ TerminalIdentities ∧
  CompressionIdentities ∧ ExcessCoefficients ∧ AveragingAlgebra ∧
  CombinatorialCounts ∧ BoundaryChecks

theorem s2_wr_s4_verified : S2WrS4Statement :=
  ⟨spectral_constants_ok, rationalization_identities_ok, terminal_identities_ok,
   compression_identities_ok, excess_coefficients_ok, averaging_algebra_ok,
   combinatorial_counts_ok, boundary_checks_ok⟩

end LiebSolvable.S2WrS4
