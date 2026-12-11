module
public import LiebSolvable.RatExact

@[expose] public section
namespace LiebSolvable.FrameInduction

/-! Pure-kernel Lean 4 formalization of Theorem 4 (Frame-Operator Induction
1 + a(b - 1) ≥ 2^(b - 1)), the multiaffine corner inequality k ≤ 2^(k - 1),
the geometric telescoping identities, and the elementary S_3 base algebra
(including the explicit (3/2)I_3 - (1/2)J_3 non-absolute dominance witness). -/

/-- Multiaffine corner bound: k ≤ 2^(k - 1) for every k ≥ 1. -/
theorem corner_le_pow2 (k : Nat) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  match k, hk with
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, _ =>
    have ih : k + 2 ≤ 2 ^ (k + 1) := corner_le_pow2 (k + 2) (by omega)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    change k + 3 ≤ 2 ^ (k + 2)
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Frame-operator induction threshold holds for all (a, b) with b = 2 (a ≥ 1),
    b = 3 (a ≥ 2, closing K wr S_3), b = 4 (a ≥ 3, closing K wr S_4 & K wr A_4),
    and b = 5 (a ≥ 4). -/
def ThresholdTheorem : Prop :=
  (∀ a : Nat, 1 ≤ a → 1 + a * (2 - 1) ≥ 2 ^ (2 - 1)) ∧
  (∀ a : Nat, 2 ≤ a → 1 + a * (3 - 1) ≥ 2 ^ (3 - 1)) ∧
  (∀ a : Nat, 3 ≤ a → 1 + a * (4 - 1) ≥ 2 ^ (4 - 1)) ∧
  (∀ a : Nat, 4 ≤ a → 1 + a * (5 - 1) ≥ 2 ^ (5 - 1)) ∧
  (1 + 2 * (4 - 1) = 7 ∧ 7 < 2 ^ (4 - 1))

theorem threshold_theorem_ok : ThresholdTheorem := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · decide +kernel

/-- Exact geometric telescoping identity for the concave spectral trace
    λ / (1 - (1 + c λ)^(-1/m)) = λ + (1/c) ∑_{j=0}^{m-1} (1 + c λ)^(j/m)
    at m = 1, 2, 3, 4 (covering b = 2, 3, 4, 5). -/
def TelescopingIdentities : Prop :=
  (∀ y : Q, (y - 1) * 1 = y - 1) ∧
  (∀ y : Q, (y - 1) * (1 + y) = y ^ 2 - 1) ∧
  (∀ y : Q, (y - 1) * (1 + y + y ^ 2) = y ^ 3 - 1) ∧
  (∀ y : Q, (y - 1) * (1 + y + y ^ 2 + y ^ 3) = y ^ 4 - 1)

theorem telescoping_identities_ok : TelescopingIdentities := by
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩ <;> grind

def s3Off : Q := q (-1) 2
def s3X : Q := s3Off * s3Off
def s3S : Q := 3 * s3X
def s3Z : Q := s3Off * s3Off * s3Off
def s3Per : Q := 1 + s3S + 2 * s3Z
def s3Abs : Q := 1 + s3S + 2 * (-s3Z)
def s3Det : Q := 1 - s3S + 2 * s3Z

/-- Elementary P(S_3) base algebra and exact non-absolute witness A = (3/2)I_3 - (1/2)J_3
    (correlation matrix with diagonal 1 and off-diagonal -1/2). -/
def S3BaseStatement : Prop :=
  (∀ s Qv t imz : Q,
    ((1 + s + 2 * t) - (1 - t)) ^ 2 - (s ^ 2 - 3 * Qv + 3 * imz ^ 2) =
      3 * (Qv + 2 * s * t + 4 * t ^ 2 - (t ^ 2 + imz ^ 2))) ∧
  (s3Per = q 3 2 ∧ s3Abs = 2 ∧ s3Per < s3Abs ∧ s3Det = 0 ∧ 1 - s3Z = q 9 8 ∧ 1 - s3Z ≤ s3Per)

theorem s3_base_ok : S3BaseStatement := by
  refine ⟨fun s Qv t imz => ?_, ?_⟩
  · grind
  · unfold s3Per s3Abs s3Det s3S s3Z s3X s3Off
    decide +kernel

def FrameInductionStatement : Prop :=
  (∀ k : Nat, 1 ≤ k → k ≤ 2 ^ (k - 1)) ∧
  ThresholdTheorem ∧ TelescopingIdentities ∧ S3BaseStatement

theorem frame_induction_verified : FrameInductionStatement :=
  ⟨corner_le_pow2, threshold_theorem_ok, telescoping_identities_ok, s3_base_ok⟩

end LiebSolvable.FrameInduction
