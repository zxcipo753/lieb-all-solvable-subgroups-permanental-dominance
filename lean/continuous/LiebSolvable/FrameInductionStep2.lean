module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.FrameInduction
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-
Partial implementation, uncompiled. It covers the positive-definite perturbation
reduction, the scalar estimates for the root-cell inequality, and the numerical
specializations of an assumed induction step. The density-matrix Fock cut,
the operator inequalities, the wreath-frame decomposition, and the one-block
transport remain unfinished. The five requested theorems are therefore still
unproved here.
-/

private theorem frame_gap_continuous {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) :
    Continuous (fun A : Matrix ι ι ℂ =>
      permanent A • (1 : Matrix H H ℂ) - orbitGram H A) := by
  classical
  have hp : Continuous (fun A : Matrix ι ι ℂ => permanent A) := by
    simp only [permanent]
    fun_prop
  have hg : Continuous (fun A : Matrix ι ι ℂ => orbitGram H A) := by
    apply continuous_pi
    intro g
    apply continuous_pi
    intro h
    simp only [orbitGram]
    fun_prop
  exact (hp.smul continuous_const).sub hg

private theorem frame_psd_closed {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsClosed {M : Matrix ι ι ℂ | M.PosSemidef} := by
  classical
  have hh : IsClosed {M : Matrix ι ι ℂ | M.IsHermitian} := by
    change IsClosed {M : Matrix ι ι ℂ | Mᴴ = M}
    apply isClosed_eq _ continuous_id
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun M : Matrix ι ι ℂ => star (M j i))
    fun_prop
  have hq (x : ι → ℂ) :
      IsClosed {M : Matrix ι ι ℂ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    have hc : Continuous (fun M : Matrix ι ι ℂ => star x ⬝ᵥ (M *ᵥ x)) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact isClosed_le continuous_const hc
  have he :
      {M : Matrix ι ι ℂ | M.PosSemidef} =
        {M : Matrix ι ι ℂ | M.IsHermitian} ∩
          ⋂ x : ι → ℂ, {M : Matrix ι ι ℂ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [he]
  exact hh.inter (isClosed_iInter hq)

theorem frame_hasPropertyP_of_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι))
    (h : ∀ A : Matrix ι ι ℂ, A.PosDef →
      (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).PosSemidef) :
    HasPropertyP H := by
  classical
  intro A hA
  let path (t : ℝ) : Matrix ι ι ℂ := A + (t : ℂ) • 1
  have hc : Continuous path := by
    dsimp only [path]
    fun_prop
  have hpos (t : ℝ) (ht : 0 < t) : (path t).PosDef := by
    have htC : (0 : ℂ) < (t : ℂ) := by exact_mod_cast ht
    have hd : ∀ i : ι, 0 < (fun _ : ι => (t : ℂ)) i := fun _ => htC
    have hI : ((t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have he :
          (t : ℂ) • (1 : Matrix ι ι ℂ) =
            Matrix.diagonal (fun _ : ι => (t : ℂ)) := by
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.diagonal, Matrix.smul_apply, hij]
      rw [he]
      exact Matrix.PosDef.diagonal hd
    change (A + (t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef
    simpa only [add_comm] using hI.add_posSemidef hA
  let K : Set ℝ := {t |
    (permanent (path t) • (1 : Matrix H H ℂ) - orbitGram H (path t)).PosSemidef}
  have hK : IsClosed K :=
    frame_psd_closed.preimage ((frame_gap_continuous H).comp hc)
  have hsub : Set.Ioi (0 : ℝ) ⊆ K := fun t ht => h (path t) (hpos t ht)
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have h0 := (closure_minimal hsub hK) hz
  change (permanent (path 0) • (1 : Matrix H H ℂ) -
    orbitGram H (path 0)).PosSemidef at h0
  simpa [path] using h0

private theorem frame_uniform_amgm {k : ℕ} (hk : 0 < k)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i ^ (1 / (k : ℝ))) ≤ ∑ i, (1 / (k : ℝ)) * x i := by
  classical
  let w : Fin k → ℝ := fun _ => 1 / (k : ℝ)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w i :=
    fun _ _ => (one_div_pos.mpr hkR).le
  have hsum : ∑ i, w i = 1 := by
    simp [w, nsmul_eq_mul, div_eq_mul_inv, hkR.ne']
  have hx' : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ x i := fun i _ => hx i
  change (∏ i, x i ^ w i) ≤ ∑ i, w i * x i
  apply Real.geom_mean_le_arith_mean_weighted <;> assumption

theorem frame_complement_products_le_one {k : ℕ} (hk : 0 < k)
    (z : Fin k → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∀ i, z i ≤ 1) :
    (∏ i, (1 - z i) ^ (1 / (k : ℝ))) +
      (∏ i, z i ^ (1 / (k : ℝ))) ≤ 1 := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (∑ i, (1 / (k : ℝ)) * (1 - z i)) +
          ∑ i, (1 / (k : ℝ)) * z i :=
      add_le_add
        (frame_uniform_amgm hk (fun i => 1 - z i) (fun i => sub_nonneg.mpr (hz₁ i)))
        (frame_uniform_amgm hk z hz₀)
    _ = ∑ _i : Fin k, 1 / (k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := by simp [nsmul_eq_mul, div_eq_mul_inv, hkR.ne']

private theorem frame_power_tangent {x u p : ℝ}
    (hx : 0 ≤ x) (hu : 0 < u) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p ≤ u ^ p * ((1 - p) + p * (x / u)) := by
  have hxu := div_nonneg hx hu.le
  have hp' := sub_nonneg.mpr hp₁
  have hmix :
      (x / u) ^ p * (1 : ℝ) ^ (1 - p) ≤
        p * (x / u) + (1 - p) * 1 := by
    apply Real.geom_mean_le_arith_mean2_weighted <;>
      first | assumption | positivity | linarith
  have hscaled : (x / u) ^ p ≤ (1 - p) + p * (x / u) := by
    simpa [add_comm] using hmix
  have hcancel : u * (x / u) = x := by field_simp [hu.ne']
  calc
    x ^ p = (u * (x / u)) ^ p := by rw [hcancel]
    _ = u ^ p * (x / u) ^ p := by rw [Real.mul_rpow hu.le hxu]
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hu.le _)

/-- The tangent has nonnegative intercept as a function of the spectral mass.
Consequently an upper bound on the support cardinality suffices. -/
private theorem frame_power_sum_le {ι : Type*}
    (s : Finset ι) (mass : ι → ℝ) {a : ℕ} (ha : 0 < a)
    (hs : s.card ≤ a) (hmass : ∀ i ∈ s, 0 ≤ mass i)
    (htrace : ∑ i ∈ s, mass i = 1) {c p : ℝ}
    (hc : 0 ≤ c) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, (1 + c * mass i) ^ p) ≤
      (a : ℝ) * (1 + c / (a : ℝ)) ^ p := by
  classical
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hsR : (s.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs
  let u : ℝ := 1 + c / (a : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  let intercept := u ^ p * ((1 - p) + p / u)
  let slope := u ^ p * (p * c / u)
  have hintercept : 0 ≤ intercept :=
    mul_nonneg (Real.rpow_nonneg hu.le _)
      (add_nonneg (sub_nonneg.mpr hp₁) (div_nonneg hp₀ hu.le))
  have haff (t : ℝ) :
      u ^ p * ((1 - p) + p * ((1 + c * t) / u)) =
        intercept + slope * t := by
    dsimp only [intercept, slope]
    simp only [div_eq_mul_inv]
    ring
  have hcenter : intercept + slope * (1 / (a : ℝ)) = u ^ p := by
    rw [← haff]
    have hu' : 1 + c * (1 / (a : ℝ)) = u := by
      simp [u, div_eq_mul_inv]
    rw [hu', div_self hu.ne']
    ring
  calc
    _ ≤ ∑ i ∈ s, (intercept + slope * mass i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← haff]
      exact frame_power_tangent
        (add_nonneg zero_le_one (mul_nonneg hc (hmass i hi))) hu hp₀ hp₁
    _ = (s.card : ℝ) * intercept + slope := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, htrace, mul_one]
    _ ≤ (a : ℝ) * intercept + slope := by
      linarith [mul_le_mul_of_nonneg_right hsR hintercept]
    _ = (a : ℝ) * (1 + c / (a : ℝ)) ^ p := by
      change (a : ℝ) * intercept + slope = (a : ℝ) * u ^ p
      rw [← hcenter]
      field_simp [haR.ne']

private theorem frame_geom_identity (w : ℝ) (m : ℕ) :
    (w - 1) * (∑ j ∈ Finset.range m, w ^ (j + 1)) =
      w * (w ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ w m]
      ring

private theorem frame_density_ratio_identity {c t : ℝ} {m : ℕ}
    (hc : 0 < c) (ht : 0 < t) (hm : 0 < m) :
    t / (1 - (1 + c * t) ^ (-(1 : ℝ) / (m : ℝ))) =
      (∑ j ∈ Finset.range m,
        (1 + c * t) ^ (((j + 1 : ℕ) : ℝ) / (m : ℝ))) / c := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let x : ℝ := 1 + c * t
  let w : ℝ := x ^ (1 / (m : ℝ))
  have hx : 1 < x := by dsimp [x]; linarith [mul_pos hc ht]
  have hx₀ : 0 ≤ x := le_trans zero_le_one hx.le
  have hw : 1 < w := Real.one_lt_rpow hx (one_div_pos.mpr hmR)
  have hw₀ : w ≠ 0 := (lt_trans zero_lt_one hw).ne'
  have hpow (k : ℕ) : x ^ ((k : ℝ) / (m : ℝ)) = w ^ k := by
    calc
      _ = x ^ ((1 / (m : ℝ)) * (k : ℝ)) := by congr 1; ring
      _ = (x ^ (1 / (m : ℝ))) ^ (k : ℝ) := Real.rpow_mul hx₀ _ _
      _ = w ^ k := by rw [Real.rpow_natCast]
  have hwM : w ^ m = x := by
    rw [← hpow m, div_self hmR.ne', Real.rpow_one]
  have hneg : x ^ (-(1 : ℝ) / (m : ℝ)) = w⁻¹ := by
    rw [neg_div, Real.rpow_neg hx₀]
  have hdiff : 1 - w⁻¹ = (w - 1) / w := by
    field_simp [hw₀]
  have hd : 1 - w⁻¹ ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (sub_ne_zero.mpr hw.ne') hw₀
  have hsum :
      (∑ j ∈ Finset.range m, x ^ (((j + 1 : ℕ) : ℝ) / (m : ℝ))) =
        ∑ j ∈ Finset.range m, w ^ (j + 1) :=
    Finset.sum_congr rfl (fun j _ => hpow (j + 1))
  change t / (1 - x ^ (-(1 : ℝ) / (m : ℝ))) =
    (∑ j ∈ Finset.range m, x ^ (((j + 1 : ℕ) : ℝ) / (m : ℝ))) / c
  rw [hneg, hsum]
  apply (div_eq_div_iff hd hc.ne').2
  rw [hdiff, ← mul_div_assoc]
  apply (eq_div_iff hw₀).2
  calc
    t * c * w = w * (x - 1) := by dsimp [x]; ring
    _ = (w - 1) * (∑ j ∈ Finset.range m, w ^ (j + 1)) := by
      simpa only [hwM] using (frame_geom_identity w m).symm
    _ = _ := mul_comm _ _

theorem frame_density_ratio_sum_le {ι : Type*}
    (s : Finset ι) (mass : ι → ℝ) {a m : ℕ} {c : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hc : 0 < c)
    (hs : s.card ≤ a) (hmass : ∀ i ∈ s, 0 < mass i)
    (htrace : ∑ i ∈ s, mass i = 1) :
    (∑ i ∈ s, mass i /
      (1 - (1 + c * mass i) ^ (-(1 : ℝ) / (m : ℝ)))) ≤
      1 / (1 - (1 + c / (a : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
  classical
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let p (j : ℕ) := ((j + 1 : ℕ) : ℝ) / (m : ℝ)
  have hj (j : ℕ) (hj' : j ∈ Finset.range m) :
      (∑ i ∈ s, (1 + c * mass i) ^ p j) ≤
        (a : ℝ) * (1 + c / (a : ℝ)) ^ p j := by
    have hsmall : j + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hj')
    have hsmallR : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsmall
    have hp₀ : 0 ≤ p j := by dsimp [p]; positivity
    have hp₁ : p j ≤ 1 := by
      apply (div_le_iff₀ hmR).2
      simpa using hsmallR
    exact frame_power_sum_le s mass ha hs (fun i hi => (hmass i hi).le)
      htrace hc.le hp₀ hp₁
  have hu : 1 + c * (1 / (a : ℝ)) = 1 + c / (a : ℝ) := by ring
  have hcenter :
      (1 / (a : ℝ)) / (1 - (1 + c / (a : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) =
        (∑ j ∈ Finset.range m, (1 + c / (a : ℝ)) ^ p j) / c := by
    simpa only [p, hu] using
      (frame_density_ratio_identity hc (one_div_pos.mpr haR) hm)
  calc
    _ = ∑ i ∈ s, ((∑ j ∈ Finset.range m, (1 + c * mass i) ^ p j) / c) :=
      Finset.sum_congr rfl (fun i hi => frame_density_ratio_identity hc (hmass i hi) hm)
    _ = (∑ i ∈ s, ∑ j ∈ Finset.range m, (1 + c * mass i) ^ p j) / c := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = (∑ j ∈ Finset.range m, ∑ i ∈ s, (1 + c * mass i) ^ p j) / c := by
      rw [Finset.sum_comm]
    _ ≤ (∑ j ∈ Finset.range m, (a : ℝ) * (1 + c / (a : ℝ)) ^ p j) / c :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hj) hc.le
    _ = (a : ℝ) * ((∑ j ∈ Finset.range m, (1 + c / (a : ℝ)) ^ p j) / c) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← hcenter]
      simp [div_eq_mul_inv, haR.ne']

theorem frame_small_blocks_of_induction {a : ℕ}
    (L : Subgroup (Equiv.Perm (Fin a)))
    (hOne : HasPropertyP (wreathSubgroup L 1))
    (step : ∀ {b : ℕ}, 1 ≤ a → 2 ≤ b →
      2 ^ (b - 1) ≤ 1 + a * (b - 1) →
      HasPropertyP (wreathSubgroup L (b - 1)) →
      HasPropertyP (wreathSubgroup L b)) :
    (1 ≤ a → HasPropertyP (wreathSubgroup L 2)) ∧
    (2 ≤ a → HasPropertyP (wreathSubgroup L 3)) ∧
    (3 ≤ a → HasPropertyP (wreathSubgroup L 4)) := by
  have h₂ (ha : 1 ≤ a) : HasPropertyP (wreathSubgroup L 2) :=
    step (b := 2) ha (by decide) (by norm_num; omega) hOne
  have h₃ (ha : 2 ≤ a) : HasPropertyP (wreathSubgroup L 3) :=
    step (b := 3) (by omega) (by decide) (by norm_num; omega) (h₂ (by omega))
  exact ⟨h₂, h₃, fun ha =>
    step (b := 4) (by omega) (by decide) (by norm_num; omega) (h₃ (by omega))⟩

end LiebSolvable
end
