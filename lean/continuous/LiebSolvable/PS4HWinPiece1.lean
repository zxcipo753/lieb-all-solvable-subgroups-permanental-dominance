module

public import LiebSolvable.PS4HWinCommon

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-!
# PS4HWinPiece1: Computer-Free Proof on the `2+2` Collar (`Piece 1`, `min c_{ij|kl} ≤ 1/5`)

Proves `piece1_coordDeficit_posSemidef`: for every `E ∈ W_4` with
`min(cut01 E, cut02 E, cut03 E) ≤ 1/5`, the coordinate permanental deficit matrix
`coordDeficit 4 E` is Hermitian PSD.
-/

private def p1S4List : List (PermN 4) :=
  [1,
   Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1,
   Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 3 1,
   Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 3 2,
   Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 3 2,
   Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
   Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1,
   Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
   Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1,
   Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
   Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2]

private lemma p1S4List_nodup : p1S4List.Nodup := by decide

private lemma p1_sum_perm4 {M : Type*} [AddCommMonoid M] (f : PermN 4 → M) :
    ∑ g : PermN 4, f g = (p1S4List.map f).sum := by
  have huniv : (Finset.univ : Finset (PermN 4)) = p1S4List.toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup p1S4List_nodup]
    decide
  rw [huniv, List.sum_toFinset _ p1S4List_nodup]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_ofReal_norm_sq]

private lemma star_ofReal_c (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

private lemma star_two_c : star (2 : ℂ) = 2 := by simp

private lemma add_star_c (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.add_conj]

private lemma re_star_c (z : ℂ) : (star z).re = z.re := by simp

private lemma re_two_mul_c (z : ℂ) : (2 * z).re = 2 * z.re := by simp

private lemma re_four_mul_c (z : ℂ) : (4 * z).re = 4 * z.re := by simp

private lemma am_gm_sq (x y : ℝ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma norm_sq_add_sub_four (a0 b0 a1 b1 : ℂ) :
    ‖a0 + b0 + a1 + b1‖ ^ 2 + ‖a0 - b0 + a1 - b1‖ ^ 2 +
    ‖a0 + b0 - a1 - b1‖ ^ 2 + ‖a0 - b0 - a1 + b1‖ ^ 2 =
      4 * (‖a0‖ ^ 2 + ‖b0‖ ^ 2 + ‖a1‖ ^ 2 + ‖b1‖ ^ 2) := by
  have hc : ((‖a0 + b0 + a1 + b1‖ ^ 2 + ‖a0 - b0 + a1 - b1‖ ^ 2 +
      ‖a0 + b0 - a1 - b1‖ ^ 2 + ‖a0 - b0 - a1 + b1‖ ^ 2 : ℝ) : ℂ) =
      ((4 * (‖a0‖ ^ 2 + ‖b0‖ ^ 2 + ‖a1‖ ^ 2 + ‖b1‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    simp only [← star_mul_self_eq_norm_sq, star_add, star_sub]
    ring
  exact_mod_cast hc

set_option maxHeartbeats 800000 in
/-- **Spectral inequality Eq. (4)**: `(1 - h²)(1 - t²) ≤ s (1 + h t)` on `W_4`. -/
private lemma piece1_spectral_ineq {E : MatN 4} (hW : IsW4 E)
    {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE01 : E 0 1 = (h : ℂ)) (hE23 : E 2 3 = (t : ℂ)) :
    (1 - h ^ 2) * (1 - t ^ 2) ≤ cut01 E * (1 + h * t) := by
  let a0 := E 0 2
  let b0 := E 0 3
  let a1 := E 1 2
  let b1 := E 1 3
  let s : ℝ := cut01 E
  have hs_def : s = ‖a0‖ ^ 2 + ‖b0‖ ^ 2 + ‖a1‖ ^ 2 + ‖b1‖ ^ 2 := rfl
  have hs_nn : 0 ≤ s := by unfold s cut01 cut22; positivity
  by_cases hh_eq : h = 1
  · subst hh_eq; norm_num; exact mul_nonneg hs_nn (by linarith)
  by_cases ht_eq : t = 1
  · subst ht_eq; norm_num; exact mul_nonneg hs_nn (by linarith)
  have hh_lt : h < 1 := lt_of_le_of_ne hh1 hh_eq
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
  have h1ph : 0 < 1 + h := by linarith
  have h1mh : 0 < 1 - h := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hst : ∀ i j : Fin 4, star (E i j) = E j i := fun i j => by
    have hq := congr_fun (congr_fun hW.psd.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using hq
  have hE10 : E 1 0 = (h : ℂ) := by rw [← hst 0 1, hE01]; simp
  have hE32 : E 3 2 = (t : ℂ) := by rw [← hst 2 3, hE23]; simp
  have hE20 : E 2 0 = star a0 := (hst 0 2).symm
  have hE30 : E 3 0 = star b0 := (hst 0 3).symm
  have hE21 : E 2 1 = star a1 := (hst 1 2).symm
  have hE31 : E 3 1 = star b1 := (hst 1 3).symm
  let cpp : ℂ := a0 + b0 + a1 + b1
  let cpm : ℂ := a0 - b0 + a1 - b1
  let cmp : ℂ := a0 + b0 - a1 - b1
  let cmm : ℂ := a0 - b0 - a1 + b1
  have hpar : ‖cpp‖ ^ 2 + ‖cpm‖ ^ 2 + ‖cmp‖ ^ 2 + ‖cmm‖ ^ 2 = 4 * s := by
    rw [hs_def]; exact norm_sq_add_sub_four a0 b0 a1 b1
  -- Part A: from `E.det = 0`, derive `4 ≤ ‖cpp‖²/((1+h)(1+t)) + ...`
  have hPartA :
      4 ≤ ‖cpp‖ ^ 2 / ((1 + h) * (1 + t)) + ‖cpm‖ ^ 2 / ((1 + h) * (1 - t)) +
          ‖cmp‖ ^ 2 / ((1 - h) * (1 + t)) + ‖cmm‖ ^ 2 / ((1 - h) * (1 - t)) := by
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hW.det_zero
    have hr0 : (E *ᵥ v) 0 = 0 := congr_fun hv_zero 0
    have hr1 : (E *ᵥ v) 1 = 0 := congr_fun hv_zero 1
    have hr2 : (E *ᵥ v) 2 = 0 := congr_fun hv_zero 2
    have hr3 : (E *ᵥ v) 3 = 0 := congr_fun hv_zero 3
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hW.diag_one, hE01, hE10, hE23, hE32,
      hE20, hE30, hE21, hE31, one_mul] at hr0 hr1 hr2 hr3
    let xp : ℂ := v 0 + v 1
    let xm : ℂ := v 0 - v 1
    let yp : ℂ := v 2 + v 3
    let ym : ℂ := v 2 - v 3
    have heq1 : 2 * ((1 + h : ℝ) : ℂ) * xp = -(cpp * yp + cpm * ym) := by
      push_cast; simp only [xp, yp, ym, cpp, cpm, a0, b0, a1, b1]
      linear_combination 2 * (hr0 + hr1)
    have heq2 : 2 * ((1 - h : ℝ) : ℂ) * xm = -(cmp * yp + cmm * ym) := by
      push_cast; simp only [xm, yp, ym, cmp, cmm, a0, b0, a1, b1]
      linear_combination 2 * (hr0 - hr1)
    have heq3 : 2 * ((1 + t : ℝ) : ℂ) * yp = -(star cpp * xp + star cmp * xm) := by
      push_cast; simp only [xp, xm, yp, cpp, cmp, a0, b0, a1, b1, star_add, star_sub]
      linear_combination 2 * (hr2 + hr3)
    have heq4 : 2 * ((1 - t : ℝ) : ℂ) * ym = -(star cpm * xp + star cmm * xm) := by
      push_cast; simp only [xp, xm, ym, cpm, cmm, a0, b0, a1, b1, star_add, star_sub]
      linear_combination 2 * (hr2 - hr3)
    let Px : ℝ := (1 + h) * ‖xp‖ ^ 2 + (1 - h) * ‖xm‖ ^ 2
    let Py : ℝ := (1 + t) * ‖yp‖ ^ 2 + (1 - t) * ‖ym‖ ^ 2
    have hPxPy : Px = Py := by
      have hc : (2 * (Px : ℂ)) = (2 * (Py : ℂ)) := by
        have hL : star xp * (2 * ((1 + h : ℝ) : ℂ) * xp) + star xm * (2 * ((1 - h : ℝ) : ℂ) * xm) =
            2 * (Px : ℂ) := by
          simp only [Px]; push_cast
          simp only [← star_mul_self_eq_norm_sq]; ring
        have hR : star (star yp * (2 * ((1 + t : ℝ) : ℂ) * yp) + star ym * (2 * ((1 - t : ℝ) : ℂ) * ym)) =
            2 * (Py : ℂ) := by
          simp only [Py, star_add, star_mul', star_star, star_ofReal_c, star_two_c]
          push_cast
          simp only [← star_mul_self_eq_norm_sq]; ring
        rw [← hL, ← hR, heq1, heq2, heq3, heq4]
        simp only [star_neg, star_add, star_mul', star_star]
        ring
      have h2 : (Px : ℂ) = (Py : ℂ) := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hc
      exact_mod_cast h2
    have hPy_pos : 0 < Py := by
      by_contra hle
      push Not at hle
      have hyp0 : yp = 0 := by
        have : ‖yp‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖yp‖, sq_nonneg ‖ym‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hym0 : ym = 0 := by
        have : ‖ym‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖yp‖, sq_nonneg ‖ym‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hxp0 : xp = 0 := by
        rw [hyp0, hym0] at heq1; simp only [mul_zero, add_zero, neg_zero] at heq1
        have hc : 2 * ((1 + h : ℝ) : ℂ) ≠ 0 := by
          exact mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt h1ph)
        exact (mul_eq_zero.mp heq1).resolve_left hc
      have hxm0 : xm = 0 := by
        rw [hyp0, hym0] at heq2; simp only [mul_zero, add_zero, neg_zero] at heq2
        have hc : 2 * ((1 - h : ℝ) : ℂ) ≠ 0 := by
          exact mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt h1mh)
        exact (mul_eq_zero.mp heq2).resolve_left hc
      dsimp only [xp, xm, yp, ym] at hxp0 hxm0 hyp0 hym0
      apply hv_ne
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> simp only [Pi.zero_apply]
      · linear_combination (1 / 2 : ℂ) * hxp0 + (1 / 2 : ℂ) * hxm0
      · linear_combination (1 / 2 : ℂ) * hxp0 - (1 / 2 : ℂ) * hxm0
      · linear_combination (1 / 2 : ℂ) * hyp0 + (1 / 2 : ℂ) * hym0
      · linear_combination (1 / 2 : ℂ) * hyp0 - (1 / 2 : ℂ) * hym0
    -- Weighted 2-term Cauchy-Schwarz: ‖c1 * yp + c2 * ym‖² ≤ (‖c1‖²/(1+t) + ‖c2‖²/(1-t)) * Py
    have hcs2 : ∀ c1 c2 : ℂ,
        ‖c1 * yp + c2 * ym‖ ^ 2 ≤ (‖c1‖ ^ 2 / (1 + t) + ‖c2‖ ^ 2 / (1 - t)) * Py := by
      intro c1 c2
      have htri : ‖c1 * yp + c2 * ym‖ ≤ ‖c1‖ * ‖yp‖ + ‖c2‖ * ‖ym‖ := by
        calc
          ‖c1 * yp + c2 * ym‖ ≤ ‖c1 * yp‖ + ‖c2 * ym‖ := norm_add_le _ _
          _ = ‖c1‖ * ‖yp‖ + ‖c2‖ * ‖ym‖ := by simp
      have hsq : ‖c1 * yp + c2 * ym‖ ^ 2 ≤ (‖c1‖ * ‖yp‖ + ‖c2‖ * ‖ym‖) ^ 2 := by
        nlinarith [norm_nonneg (c1 * yp + c2 * ym)]
      have halg : (1 + t) * (1 - t) * ((‖c1‖ ^ 2 / (1 + t) + ‖c2‖ ^ 2 / (1 - t)) * Py -
          (‖c1‖ * ‖yp‖ + ‖c2‖ * ‖ym‖) ^ 2) =
          ((1 - t) * ‖c1‖ * ‖ym‖ - (1 + t) * ‖c2‖ * ‖yp‖) ^ 2 := by
        simp only [Py]; field_simp; ring
      have hnn : 0 ≤ (‖c1‖ ^ 2 / (1 + t) + ‖c2‖ ^ 2 / (1 - t)) * Py -
          (‖c1‖ * ‖yp‖ + ‖c2‖ * ‖ym‖) ^ 2 := by
        nlinarith [sq_nonneg ((1 - t) * ‖c1‖ * ‖ym‖ - (1 + t) * ‖c2‖ * ‖yp‖), mul_pos h1pt h1mt]
      linarith
    have hxp_b : 4 * (1 + h) ^ 2 * ‖xp‖ ^ 2 ≤ (‖cpp‖ ^ 2 / (1 + t) + ‖cpm‖ ^ 2 / (1 - t)) * Py := by
      have hn : ‖2 * ((1 + h : ℝ) : ℂ) * xp‖ ^ 2 = 4 * (1 + h) ^ 2 * ‖xp‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ph.le]
        norm_num; ring
      rw [← hn, heq1, norm_neg]
      exact hcs2 cpp cpm
    have hxm_b : 4 * (1 - h) ^ 2 * ‖xm‖ ^ 2 ≤ (‖cmp‖ ^ 2 / (1 + t) + ‖cmm‖ ^ 2 / (1 - t)) * Py := by
      have hn : ‖2 * ((1 - h : ℝ) : ℂ) * xm‖ ^ 2 = 4 * (1 - h) ^ 2 * ‖xm‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mh.le]
        norm_num; ring
      rw [← hn, heq2, norm_neg]
      exact hcs2 cmp cmm
    have h1 : 4 * (1 + h) * ‖xp‖ ^ 2 ≤
        (‖cpp‖ ^ 2 / ((1 + h) * (1 + t)) + ‖cpm‖ ^ 2 / ((1 + h) * (1 - t))) * Py := by
      have hdiv := div_le_div_of_nonneg_right hxp_b h1ph.le
      have hne : 1 + h ≠ 0 := ne_of_gt h1ph
      have hL : 4 * (1 + h) ^ 2 * ‖xp‖ ^ 2 / (1 + h) = 4 * (1 + h) * ‖xp‖ ^ 2 := by
        field_simp [hne]
      have hR : (‖cpp‖ ^ 2 / (1 + t) + ‖cpm‖ ^ 2 / (1 - t)) * Py / (1 + h) =
          (‖cpp‖ ^ 2 / ((1 + h) * (1 + t)) + ‖cpm‖ ^ 2 / ((1 + h) * (1 - t))) * Py := by
        rw [mul_div_right_comm, add_div, div_div, div_div, mul_comm (1 + t), mul_comm (1 - t)]
      linarith
    have h2 : 4 * (1 - h) * ‖xm‖ ^ 2 ≤
        (‖cmp‖ ^ 2 / ((1 - h) * (1 + t)) + ‖cmm‖ ^ 2 / ((1 - h) * (1 - t))) * Py := by
      have hdiv := div_le_div_of_nonneg_right hxm_b h1mh.le
      have hne : 1 - h ≠ 0 := ne_of_gt h1mh
      have hL : 4 * (1 - h) ^ 2 * ‖xm‖ ^ 2 / (1 - h) = 4 * (1 - h) * ‖xm‖ ^ 2 := by
        field_simp [hne]
      have hR : (‖cmp‖ ^ 2 / (1 + t) + ‖cmm‖ ^ 2 / (1 - t)) * Py / (1 - h) =
          (‖cmp‖ ^ 2 / ((1 - h) * (1 + t)) + ‖cmm‖ ^ 2 / ((1 - h) * (1 - t))) * Py := by
        rw [mul_div_right_comm, add_div, div_div, div_div, mul_comm (1 + t), mul_comm (1 - t)]
      linarith
    have hsum : 4 * Py ≤
        (‖cpp‖ ^ 2 / ((1 + h) * (1 + t)) + ‖cpm‖ ^ 2 / ((1 + h) * (1 - t)) +
         ‖cmp‖ ^ 2 / ((1 - h) * (1 + t)) + ‖cmm‖ ^ 2 / ((1 - h) * (1 - t))) * Py := by
      have : 4 * Px = 4 * (1 + h) * ‖xp‖ ^ 2 + 4 * (1 - h) * ‖xm‖ ^ 2 := by simp only [Px]; ring
      linarith
    nlinarith
  -- Part B: from `∃ i, 2 < λ_i`, derive `4 < ‖cpp‖²/((1-h)(1-t)) + ...`
  have hPartB :
      4 < ‖cpp‖ ^ 2 / ((1 - h) * (1 - t)) + ‖cpm‖ ^ 2 / ((1 - h) * (1 + t)) +
          ‖cmp‖ ^ 2 / ((1 + h) * (1 - t)) + ‖cmm‖ ^ 2 / ((1 + h) * (1 + t)) := by
    have hnot : ¬ ((2 : ℂ) • (1 : MatN 4) - E).PosSemidef :=
      (exists_gt_two_iff_not_comp_psd hW.psd.isHermitian).mp hW.lam_gt_two
    have hH2 : ((2 : ℂ) • (1 : MatN 4) - E).IsHermitian := by
      have h1 : ((2 : ℂ) • (1 : MatN 4)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; norm_num
      exact h1.sub hW.psd.isHermitian
    have hex : ∃ v : Fin 4 → ℂ, (star v ⬝ᵥ (((2 : ℂ) • (1 : MatN 4) - E) *ᵥ v)).re < 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2 fun v => ?_
      rw [Complex.nonneg_iff]
      exact ⟨hall v, (isHermitian_quadForm_im_zero hH2 v).symm⟩
    obtain ⟨v, hv_neg⟩ := hex
    let xp : ℂ := v 0 + v 1
    let xm : ℂ := v 0 - v 1
    let yp : ℂ := v 2 + v 3
    let ym : ℂ := v 2 - v 3
    let Ax : ℝ := (1 - h) * ‖xp‖ ^ 2 + (1 + h) * ‖xm‖ ^ 2
    let Ay : ℝ := (1 - t) * ‖yp‖ ^ 2 + (1 + t) * ‖ym‖ ^ 2
    let cross : ℂ := star xp * cpp * yp + star xp * cpm * ym +
                     star xm * cmp * yp + star xm * cmm * ym
    have hquad_id : 2 * (star v ⬝ᵥ (((2 : ℂ) • (1 : MatN 4) - E) *ᵥ v)).re =
        Ax + Ay - cross.re := by
      have hc : 4 * (star v ⬝ᵥ (((2 : ℂ) • (1 : MatN 4) - E) *ᵥ v)) =
          2 * (Ax : ℂ) + 2 * (Ay : ℂ) - cross - star cross := by
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, hW.diag_one, hE01, hE10, hE23, hE32,
          hE20, hE30, hE21, hE31, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
          Ax, Ay, cross]
        push_cast
        simp only [← star_mul_self_eq_norm_sq, xp, xm, yp, ym, cpp, cpm, cmp, cmm,
          a0, b0, a1, b1, star_add, star_sub, star_mul', star_star]
        ring
      have hre := congrArg Complex.re hc
      simp only [re_four_mul_c, re_two_mul_c, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.star_def, Complex.conj_re] at hre
      linarith
    have hlt : Ax + Ay < cross.re := by linarith
    have hcross_le : cross.re ≤
        ‖cpp‖ * ‖xp‖ * ‖yp‖ + ‖cpm‖ * ‖xp‖ * ‖ym‖ +
        ‖cmp‖ * ‖xm‖ * ‖yp‖ + ‖cmm‖ * ‖xm‖ * ‖ym‖ := by
      calc
        cross.re ≤ ‖cross‖ := Complex.re_le_norm _
        _ ≤ ‖star xp * cpp * yp‖ + ‖star xp * cpm * ym‖ +
            ‖star xm * cmp * yp‖ + ‖star xm * cmm * ym‖ := by
              have h1 := norm_add_le (star xp * cpp * yp + star xp * cpm * ym + star xm * cmp * yp)
                (star xm * cmm * ym)
              have h2 := norm_add_le (star xp * cpp * yp + star xp * cpm * ym) (star xm * cmp * yp)
              have h3 := norm_add_le (star xp * cpp * yp) (star xp * cpm * ym)
              linarith
        _ = ‖cpp‖ * ‖xp‖ * ‖yp‖ + ‖cpm‖ * ‖xp‖ * ‖ym‖ +
            ‖cmp‖ * ‖xm‖ * ‖yp‖ + ‖cmm‖ * ‖xm‖ * ‖ym‖ := by
              simp only [norm_mul, Complex.star_def, Complex.norm_conj]; ring
    let R : ℝ := ‖cpp‖ * ‖xp‖ * ‖yp‖ + ‖cpm‖ * ‖xp‖ * ‖ym‖ +
                 ‖cmp‖ * ‖xm‖ * ‖yp‖ + ‖cmm‖ * ‖xm‖ * ‖ym‖
    have hAx_nn : 0 ≤ Ax := by positivity
    have hAy_nn : 0 ≤ Ay := by positivity
    have hAxAy_pos : 0 < Ax * Ay := by
      by_contra hle
      push Not at hle
      have hzero : Ax = 0 ∨ Ay = 0 :=
        mul_eq_zero.mp (le_antisymm hle (mul_nonneg hAx_nn hAy_nn))
      rcases hzero with hAx0 | hAy0
      · have hxp0 : ‖xp‖ = 0 :=
          sq_eq_zero_iff.mp (by nlinarith only [hAx0, h1mh, h1ph, sq_nonneg ‖xp‖, sq_nonneg ‖xm‖])
        have hxm0 : ‖xm‖ = 0 :=
          sq_eq_zero_iff.mp (by nlinarith only [hAx0, h1mh, h1ph, sq_nonneg ‖xp‖, sq_nonneg ‖xm‖])
        have hR0 : R = 0 := by simp [R, hxp0, hxm0]
        linarith only [hlt, hcross_le, hR0, hAx0, hAy_nn]
      · have hyp0 : ‖yp‖ = 0 :=
          sq_eq_zero_iff.mp (by nlinarith only [hAy0, h1mt, h1pt, sq_nonneg ‖yp‖, sq_nonneg ‖ym‖])
        have hym0 : ‖ym‖ = 0 :=
          sq_eq_zero_iff.mp (by nlinarith only [hAy0, h1mt, h1pt, sq_nonneg ‖yp‖, sq_nonneg ‖ym‖])
        have hR0 : R = 0 := by simp [R, hyp0, hym0]
        linarith only [hlt, hcross_le, hR0, hAy0, hAx_nn]
    -- 4-term Cauchy-Schwarz: R² ≤ (∑ ‖c‖² / (D_x D_y)) * (Ax * Ay)
    let K : ℝ := ‖cpp‖ ^ 2 / ((1 - h) * (1 - t)) + ‖cpm‖ ^ 2 / ((1 - h) * (1 + t)) +
                 ‖cmp‖ ^ 2 / ((1 + h) * (1 - t)) + ‖cmm‖ ^ 2 / ((1 + h) * (1 + t))
    have hcs4 : R ^ 2 ≤ K * (Ax * Ay) := by
      let f : Fin 4 → ℝ := fun
        | 0 => ‖cpp‖ / Real.sqrt ((1 - h) * (1 - t))
        | 1 => ‖cpm‖ / Real.sqrt ((1 - h) * (1 + t))
        | 2 => ‖cmp‖ / Real.sqrt ((1 + h) * (1 - t))
        | 3 => ‖cmm‖ / Real.sqrt ((1 + h) * (1 + t))
      let g : Fin 4 → ℝ := fun
        | 0 => Real.sqrt ((1 - h) * (1 - t)) * (‖xp‖ * ‖yp‖)
        | 1 => Real.sqrt ((1 - h) * (1 + t)) * (‖xp‖ * ‖ym‖)
        | 2 => Real.sqrt ((1 + h) * (1 - t)) * (‖xm‖ * ‖yp‖)
        | 3 => Real.sqrt ((1 + h) * (1 + t)) * (‖xm‖ * ‖ym‖)
      have hfg := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) f g
      have hsum_fg : ∑ i : Fin 4, f i * g i = R := by
        simp only [Fin.sum_univ_four, f, g, R]
        have h1 : Real.sqrt ((1 - h) * (1 - t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1mh h1mt))
        have h2 : Real.sqrt ((1 - h) * (1 + t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1mh h1pt))
        have h3 : Real.sqrt ((1 + h) * (1 - t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1ph h1mt))
        have h4 : Real.sqrt ((1 + h) * (1 + t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1ph h1pt))
        field_simp [h1, h2, h3, h4]
      have hsum_f : ∑ i : Fin 4, f i ^ 2 = K := by
        simp only [Fin.sum_univ_four, f, K, div_pow,
          Real.sq_sqrt (mul_pos h1mh h1mt).le, Real.sq_sqrt (mul_pos h1mh h1pt).le,
          Real.sq_sqrt (mul_pos h1ph h1mt).le, Real.sq_sqrt (mul_pos h1ph h1pt).le]
      have hsum_g : ∑ i : Fin 4, g i ^ 2 = Ax * Ay := by
        simp only [Fin.sum_univ_four, g, Ax, Ay, mul_pow,
          Real.sq_sqrt (mul_pos h1mh h1mt).le, Real.sq_sqrt (mul_pos h1mh h1pt).le,
          Real.sq_sqrt (mul_pos h1ph h1mt).le, Real.sq_sqrt (mul_pos h1ph h1pt).le]
        ring
      rwa [hsum_fg, hsum_f, hsum_g] at hfg
    have h4lt : 4 * (Ax * Ay) < R ^ 2 := by
      have h1 : 4 * (Ax * Ay) ≤ (Ax + Ay) ^ 2 := by nlinarith only [sq_nonneg (Ax - Ay)]
      have h2 : (Ax + Ay) ^ 2 < R ^ 2 := by nlinarith only [hAx_nn, hAy_nn, hlt, hcross_le]
      linarith only [h1, h2]
    nlinarith only [hcs4, h4lt, hAxAy_pos]
  -- Combine Parts A & B
  have hsumAB :
      8 < ‖cpp‖ ^ 2 * (1 / ((1 + h) * (1 + t)) + 1 / ((1 - h) * (1 - t))) +
          ‖cpm‖ ^ 2 * (1 / ((1 + h) * (1 - t)) + 1 / ((1 - h) * (1 + t))) +
          ‖cmp‖ ^ 2 * (1 / ((1 - h) * (1 + t)) + 1 / ((1 + h) * (1 - t))) +
          ‖cmm‖ ^ 2 * (1 / ((1 - h) * (1 - t)) + 1 / ((1 + h) * (1 + t))) := by
    have hEq :
        ‖cpp‖ ^ 2 * (1 / ((1 + h) * (1 + t)) + 1 / ((1 - h) * (1 - t))) +
        ‖cpm‖ ^ 2 * (1 / ((1 + h) * (1 - t)) + 1 / ((1 - h) * (1 + t))) +
        ‖cmp‖ ^ 2 * (1 / ((1 - h) * (1 + t)) + 1 / ((1 + h) * (1 - t))) +
        ‖cmm‖ ^ 2 * (1 / ((1 - h) * (1 - t)) + 1 / ((1 + h) * (1 + t))) =
        (‖cpp‖ ^ 2 / ((1 + h) * (1 + t)) + ‖cpm‖ ^ 2 / ((1 + h) * (1 - t)) +
         ‖cmp‖ ^ 2 / ((1 - h) * (1 + t)) + ‖cmm‖ ^ 2 / ((1 - h) * (1 - t))) +
        (‖cpp‖ ^ 2 / ((1 - h) * (1 - t)) + ‖cpm‖ ^ 2 / ((1 - h) * (1 + t)) +
         ‖cmp‖ ^ 2 / ((1 + h) * (1 - t)) + ‖cmm‖ ^ 2 / ((1 + h) * (1 + t))) := by ring
    linarith only [hPartA, hPartB, hEq]
  have hdenom_pos : 0 < (1 - h ^ 2) * (1 - t ^ 2) := by
    nlinarith [mul_pos h1ph h1mh, mul_pos h1pt h1mt]
  have hmul := mul_lt_mul_of_pos_left hsumAB hdenom_pos
  have hsimp_rhs :
      (1 - h ^ 2) * (1 - t ^ 2) *
        (‖cpp‖ ^ 2 * (1 / ((1 + h) * (1 + t)) + 1 / ((1 - h) * (1 - t))) +
         ‖cpm‖ ^ 2 * (1 / ((1 + h) * (1 - t)) + 1 / ((1 - h) * (1 + t))) +
         ‖cmp‖ ^ 2 * (1 / ((1 - h) * (1 + t)) + 1 / ((1 + h) * (1 - t))) +
         ‖cmm‖ ^ 2 * (1 / ((1 - h) * (1 - t)) + 1 / ((1 + h) * (1 + t)))) =
      2 * (1 + h * t) * (‖cpp‖ ^ 2 + ‖cmm‖ ^ 2) + 2 * (1 - h * t) * (‖cpm‖ ^ 2 + ‖cmp‖ ^ 2) := by
    have h1 : (1 + h) ≠ 0 := ne_of_gt h1ph
    have h2 : (1 - h) ≠ 0 := ne_of_gt h1mh
    have h3 : (1 + t) ≠ 0 := ne_of_gt h1pt
    have h4 : (1 - t) ≠ 0 := ne_of_gt h1mt
    field_simp [h1, h2, h3, h4]; ring
  rw [hsimp_rhs] at hmul
  have hub : 2 * (1 + h * t) * (‖cpp‖ ^ 2 + ‖cmm‖ ^ 2) + 2 * (1 - h * t) * (‖cpm‖ ^ 2 + ‖cmp‖ ^ 2) ≤
      2 * (1 + h * t) * (‖cpp‖ ^ 2 + ‖cpm‖ ^ 2 + ‖cmp‖ ^ 2 + ‖cmm‖ ^ 2) := by
    have hht_nn : 0 ≤ h * t := mul_nonneg hh0 ht0
    nlinarith [sq_nonneg ‖cpm‖, sq_nonneg ‖cmp‖]
  rw [hpar] at hub
  linarith

/-- Helper: 3-component Cauchy-Schwarz for `B_t`-weighted complex inner products. -/
private lemma bt_inner_cs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p0 q0 p1 q1 : ℂ) :
    ‖p0 * star p1 + q0 * star q1 + (t : ℂ) * (p0 * star q1 + q0 * star p1)‖ ^ 2 ≤
      (‖p0‖ ^ 2 + ‖q0‖ ^ 2 + 2 * t * (star p0 * q0).re) *
      (‖p1‖ ^ 2 + ‖q1‖ ^ 2 + 2 * t * (star p1 * q1).re) := by
  let s1 : ℝ := Real.sqrt (1 - t)
  let s2 : ℝ := Real.sqrt t
  have hs1 : s1 ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hs2 : s2 ^ 2 = t := Real.sq_sqrt ht0
  let u : Fin 3 → ℂ := fun
    | 0 => (s1 : ℂ) * p0
    | 1 => (s1 : ℂ) * q0
    | 2 => (s2 : ℂ) * (p0 + q0)
  let v : Fin 3 → ℂ := fun
    | 0 => (s1 : ℂ) * p1
    | 1 => (s1 : ℂ) * q1
    | 2 => (s2 : ℂ) * (p1 + q1)
  have hip : ∑ i : Fin 3, u i * star (v i) =
      p0 * star p1 + q0 * star q1 + (t : ℂ) * (p0 * star q1 + q0 * star p1) := by
    simp only [Fin.sum_univ_three, u, v, star_mul', star_add, star_ofReal_c]
    have hc1 : (s1 : ℂ) * (s1 : ℂ) = ((1 - t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs1]
    have hc2 : (s2 : ℂ) * (s2 : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs2]
    push_cast at hc1
    linear_combination (p0 * star p1 + q0 * star q1) * hc1 + ((p0 + q0) * (star p1 + star q1)) * hc2
  have hu_sq : ∑ i : Fin 3, ‖u i‖ ^ 2 = ‖p0‖ ^ 2 + ‖q0‖ ^ 2 + 2 * t * (star p0 * q0).re := by
    have hc : ((∑ i : Fin 3, ‖u i‖ ^ 2 : ℝ) : ℂ) =
        ((‖p0‖ ^ 2 + ‖q0‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * (star p0 * q0 + star (star p0 * q0)) := by
      simp only [Fin.sum_univ_three, u, Complex.ofReal_add]
      push_cast
      simp only [← star_mul_self_eq_norm_sq, star_mul', star_add, star_star, star_ofReal_c]
      have hc1 : (s1 : ℂ) * (s1 : ℂ) = ((1 - t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hs1]
      have hc2 : (s2 : ℂ) * (s2 : ℂ) = (t : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hs2]
      push_cast at hc1
      linear_combination (star p0 * p0 + star q0 * q0) * hc1 +
        ((star p0 + star q0) * (p0 + q0)) * hc2
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.add_re, re_ofReal_mul, re_star_c] at hre
    linarith
  have hv_sq : ∑ i : Fin 3, ‖v i‖ ^ 2 = ‖p1‖ ^ 2 + ‖q1‖ ^ 2 + 2 * t * (star p1 * q1).re := by
    have hc : ((∑ i : Fin 3, ‖v i‖ ^ 2 : ℝ) : ℂ) =
        ((‖p1‖ ^ 2 + ‖q1‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * (star p1 * q1 + star (star p1 * q1)) := by
      simp only [Fin.sum_univ_three, v, Complex.ofReal_add]
      push_cast
      simp only [← star_mul_self_eq_norm_sq, star_mul', star_add, star_star, star_ofReal_c]
      have hc1 : (s1 : ℂ) * (s1 : ℂ) = ((1 - t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hs1]
      have hc2 : (s2 : ℂ) * (s2 : ℂ) = (t : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hs2]
      push_cast at hc1
      linear_combination (star p1 * p1 + star q1 * q1) * hc1 +
        ((star p1 + star q1) * (p1 + q1)) * hc2
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.add_re, re_ofReal_mul, re_star_c] at hre
    linarith
  rw [← hip, ← hu_sq, ← hv_sq]
  have htri : ‖∑ i : Fin 3, u i * star (v i)‖ ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := by
    calc
      ‖∑ i : Fin 3, u i * star (v i)‖ ≤ ∑ i : Fin 3, ‖u i * star (v i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := by simp
  have hsq : ‖∑ i : Fin 3, u i * star (v i)‖ ^ 2 ≤ (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i : Fin 3, u i * star (v i))]
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))

private lemma bt_quad_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ℂ) :
    0 ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 + 2 * t * (star p * q).re := by
  have hcr : -(‖p‖ * ‖q‖) ≤ (star p * q).re := by
    have h1 : ‖star p * q‖ = ‖p‖ * ‖q‖ := by simp
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (star p * q))]
  nlinarith [sq_nonneg (‖p‖ - ‖q‖)]

private lemma bt_quad_neg_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ℂ) :
    0 ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * t * (star p * q).re := by
  have h := bt_quad_nonneg ht0 ht1 p (-q)
  simp only [norm_neg, mul_neg, Complex.neg_re] at h
  linarith

set_option maxHeartbeats 2400000 in
/-- **Piece 1, Subcase `h ≤ 1/2`** (gauged `E 0 1 = h`, `E 2 3 = t`, `0 ≤ h ≤ t ≤ 1`, `cut01 E ≤ 1/5`). -/
private lemma piece1_subcase_small_h {E : MatN 4} (hW : IsW4 E)
    {h t : ℝ} (hh0 : 0 ≤ h) (hh_half : h ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE01 : E 0 1 = (h : ℂ)) (hE23 : E 2 3 = (t : ℂ)) (hs : cut01 E ≤ 1 / 5) :
    (coordDeficit 4 E).PosSemidef := by
  have hh1 : h ≤ 1 := by linarith
  have hspec := piece1_spectral_ineq hW hh0 hh1 ht0 ht1 hE01 hE23
  let a0 := E 0 2
  let b0 := E 0 3
  let a1 := E 1 2
  let b1 := E 1 3
  let s : ℝ := ‖a0‖ ^ 2 + ‖b0‖ ^ 2 + ‖a1‖ ^ 2 + ‖b1‖ ^ 2
  have hs_eq : s = cut01 E := rfl
  rw [← hs_eq] at hspec
  have hs_le : s ≤ 1 / 5 := hs
  have hs_nn : 0 ≤ s := by positivity
  have ht2_ge : 3 / 5 ≤ t ^ 2 := by
    have h1 : 3 / 4 ≤ 1 - h ^ 2 := by nlinarith only [hh0, hh_half]
    have hht : h * t ≤ 1 / 2 := by nlinarith only [hh0, hh_half, ht0, ht1]
    have h2 : s * (1 + h * t) ≤ 3 / 10 := by nlinarith only [hht, hs_le, hs_nn]
    have h3 : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
    have hmul : (3 / 4 : ℝ) * (1 - t ^ 2) ≤ (1 - h ^ 2) * (1 - t ^ 2) := by nlinarith only [h1, h3]
    linarith only [hspec, h2, hmul]
  have ht_ge : 0 ≤ t := ht0
  have hst : ∀ i j : Fin 4, star (E i j) = E j i := fun i j => by
    have hq := congr_fun (congr_fun hW.psd.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using hq
  have hE10 : E 1 0 = (h : ℂ) := by rw [← hst 0 1, hE01]; simp
  have hE32 : E 3 2 = (t : ℂ) := by rw [← hst 2 3, hE23]; simp
  have hE20 : E 2 0 = star a0 := (hst 0 2).symm
  have hE30 : E 3 0 = star b0 := (hst 0 3).symm
  have hE21 : E 2 1 = star a1 := (hst 1 2).symm
  have hE31 : E 3 1 = star b1 := (hst 1 3).symm
  let m0 : ℝ := ‖a0‖ ^ 2 + ‖b0‖ ^ 2 + 2 * t * (star a0 * b0).re
  let m1 : ℝ := ‖a1‖ ^ 2 + ‖b1‖ ^ 2 + 2 * t * (star a1 * b1).re
  let m0' : ℝ := ‖a0‖ ^ 2 + ‖b0‖ ^ 2 - 2 * t * (star a0 * b0).re
  let m1' : ℝ := ‖a1‖ ^ 2 + ‖b1‖ ^ 2 - 2 * t * (star a1 * b1).re
  have hm0_nn : 0 ≤ m0 := bt_quad_nonneg ht0 ht1 a0 b0
  have hm1_nn : 0 ≤ m1 := bt_quad_nonneg ht0 ht1 a1 b1
  have hm0'_nn : 0 ≤ m0' := bt_quad_neg_nonneg ht0 ht1 a0 b0
  have hm1'_nn : 0 ≤ m1' := bt_quad_neg_nonneg ht0 ht1 a1 b1
  let m : ℝ := m0 + m1
  let m' : ℝ := m0' + m1'
  have hmm' : m + m' = 2 * s := by simp only [m, m', m0, m1, m0', m1', s]; ring
  have hm_nn : 0 ≤ m := add_nonneg hm0_nn hm1_nn
  have hm'_nn : 0 ≤ m' := add_nonneg hm0'_nn hm1'_nn
  have hm_le : m ≤ 2 * s := by linarith
  let K01 : ℂ := a0 * star a1 + b0 * star b1 + (t : ℂ) * (a0 * star b1 + b0 * star a1)
  have hK01_cs : ‖K01‖ ≤ Real.sqrt m0 * Real.sqrt m1 := by
    have hsq := bt_inner_cs ht0 ht1 a0 b0 a1 b1
    have h1 : ‖K01‖ ^ 2 ≤ (Real.sqrt m0 * Real.sqrt m1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm0_nn, Real.sq_sqrt hm1_nn]
      exact hsq
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg m0) (Real.sqrt_nonneg m1))
  let P : ℂ := a0 * b1 + b0 * a1
  let detC : ℂ := a0 * b1 - b0 * a1
  have hdetC_le : ‖detC‖ ≤ s / 2 := by
    have h1 : ‖detC‖ ≤ ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by
      calc
        ‖a0 * b1 - b0 * a1‖ ≤ ‖a0 * b1‖ + ‖b0 * a1‖ := norm_sub_le _ _
        _ = ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by simp
    nlinarith [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖b0‖ - ‖a1‖)]
  -- Row-crossing complex scalars R0 = (C_0 + h C_1) B_t J C_0ᴴ, R1 = (C_1 + h C_0) B_t J C_1ᴴ
  let R00 : ℂ := a0 * star a0 - b0 * star b0 + (t : ℂ) * (b0 * star a0 - a0 * star b0)
  let R10 : ℂ := a1 * star a0 - b1 * star b0 + (t : ℂ) * (b1 * star a0 - a1 * star b0)
  let R11 : ℂ := a1 * star a1 - b1 * star b1 + (t : ℂ) * (b1 * star a1 - a1 * star b1)
  let R01 : ℂ := a0 * star a1 - b0 * star b1 + (t : ℂ) * (b0 * star a1 - a0 * star b1)
  have hR00_le : ‖R00‖ ≤ Real.sqrt m0 * Real.sqrt m0' := by
    have hsq := bt_inner_cs ht0 ht1 a0 b0 a0 (-b0)
    have hEq : a0 * star a0 + b0 * star (-b0) + (t : ℂ) * (a0 * star (-b0) + b0 * star a0) = R00 := by
      simp only [R00, star_neg]; ring
    have hm0'_eq : ‖a0‖ ^ 2 + ‖-b0‖ ^ 2 + 2 * t * (star a0 * (-b0)).re = m0' := by
      simp only [m0', norm_neg, mul_neg, Complex.neg_re]; ring
    rw [hEq, hm0'_eq] at hsq
    have h1 : ‖R00‖ ^ 2 ≤ (Real.sqrt m0 * Real.sqrt m0') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm0_nn, Real.sq_sqrt hm0'_nn]; exact hsq
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg m0) (Real.sqrt_nonneg m0'))
  have hR10_le : ‖R10‖ ≤ Real.sqrt m1 * Real.sqrt m0' := by
    have hsq := bt_inner_cs ht0 ht1 a1 b1 a0 (-b0)
    have hEq : a1 * star a0 + b1 * star (-b0) + (t : ℂ) * (a1 * star (-b0) + b1 * star a0) = R10 := by
      simp only [R10, star_neg]; ring
    have hm0'_eq : ‖a0‖ ^ 2 + ‖-b0‖ ^ 2 + 2 * t * (star a0 * (-b0)).re = m0' := by
      simp only [m0', norm_neg, mul_neg, Complex.neg_re]; ring
    rw [hEq, hm0'_eq] at hsq
    have h1 : ‖R10‖ ^ 2 ≤ (Real.sqrt m1 * Real.sqrt m0') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm1_nn, Real.sq_sqrt hm0'_nn]; exact hsq
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg m1) (Real.sqrt_nonneg m0'))
  have hR11_le : ‖R11‖ ≤ Real.sqrt m1 * Real.sqrt m1' := by
    have hsq := bt_inner_cs ht0 ht1 a1 b1 a1 (-b1)
    have hEq : a1 * star a1 + b1 * star (-b1) + (t : ℂ) * (a1 * star (-b1) + b1 * star a1) = R11 := by
      simp only [R11, star_neg]; ring
    have hm1'_eq : ‖a1‖ ^ 2 + ‖-b1‖ ^ 2 + 2 * t * (star a1 * (-b1)).re = m1' := by
      simp only [m1', norm_neg, mul_neg, Complex.neg_re]; ring
    rw [hEq, hm1'_eq] at hsq
    have h1 : ‖R11‖ ^ 2 ≤ (Real.sqrt m1 * Real.sqrt m1') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm1_nn, Real.sq_sqrt hm1'_nn]; exact hsq
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg m1) (Real.sqrt_nonneg m1'))
  have hR01_le : ‖R01‖ ≤ Real.sqrt m0 * Real.sqrt m1' := by
    have hsq := bt_inner_cs ht0 ht1 a0 b0 a1 (-b1)
    have hEq : a0 * star a1 + b0 * star (-b1) + (t : ℂ) * (a0 * star (-b1) + b0 * star a1) = R01 := by
      simp only [R01, star_neg]; ring
    have hm1'_eq : ‖a1‖ ^ 2 + ‖-b1‖ ^ 2 + 2 * t * (star a1 * (-b1)).re = m1' := by
      simp only [m1', norm_neg, mul_neg, Complex.neg_re]; ring
    rw [hEq, hm1'_eq] at hsq
    have h1 : ‖R01‖ ^ 2 ≤ (Real.sqrt m0 * Real.sqrt m1') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm0_nn, Real.sq_sqrt hm1'_nn]; exact hsq
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg m0) (Real.sqrt_nonneg m1'))
  -- Exact expansions of the relevant combinations of `N = coordDeficit 4 E`
  let N : MatN 4 := coordDeficit 4 E
  have hN_herm : N.IsHermitian := coordDeficit_isHermitian hW.psd.isHermitian
  have hper4 : permanent E = (p1S4List.map (permWeight E)).sum := by
    rw [← sum_permWeight_eq_permanent, p1_sum_perm4]
  have hcf4 : ∀ i j : Fin 4, coordFourier 4 E i j =
      (p1S4List.map fun g => if g j = i then permWeight E g else 0).sum := fun i j => by
    rw [coordFourier_apply, p1_sum_perm4]
  have hN00 : N 0 0 = ((m0 + h ^ 2 * (1 + t ^ 2) + 2 * h * K01.re + ‖P‖ ^ 2 : ℝ) : ℂ) := by
    have hm0_c : (m0 : ℂ) = a0 * star a0 + b0 * star b0 + (t : ℂ) * (star a0 * b0 + a0 * star b0) := by
      have hre : ((2 * (star a0 * b0).re : ℝ) : ℂ) = star a0 * b0 + a0 * star b0 := by
        rw [← add_star_c (star a0 * b0), star_mul', star_star]
      simp only [m0]; push_cast
      rw [show (2 : ℂ) * (t : ℂ) * ((star a0 * b0).re : ℂ) = (t : ℂ) * (star a0 * b0 + a0 * star b0) by
        rw [← hre]; push_cast; ring]
      simp only [← mul_star_self_eq_norm_sq]
    have hK_c : ((2 * K01.re : ℝ) : ℂ) = K01 + star K01 := (add_star_c K01).symm
    simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hper4, hcf4, p1S4List, permWeight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32,
      hE20, hE30, hE21, hE31]
    push_cast
    rw [hm0_c, show (2 : ℂ) * (h : ℂ) * (K01.re : ℂ) = (h : ℂ) * (K01 + star K01) by
      rw [← hK_c]; push_cast; ring, ← mul_star_self_eq_norm_sq]
    simp only [K01, P, a0, b0, a1, b1, star_add, star_mul', star_star, star_ofReal_c]
    ring
  have hN11 : N 1 1 = ((m1 + h ^ 2 * (1 + t ^ 2) + 2 * h * K01.re + ‖P‖ ^ 2 : ℝ) : ℂ) := by
    have hm1_c : (m1 : ℂ) = a1 * star a1 + b1 * star b1 + (t : ℂ) * (star a1 * b1 + a1 * star b1) := by
      have hre : ((2 * (star a1 * b1).re : ℝ) : ℂ) = star a1 * b1 + a1 * star b1 := by
        rw [← add_star_c (star a1 * b1), star_mul', star_star]
      simp only [m1]; push_cast
      rw [show (2 : ℂ) * (t : ℂ) * ((star a1 * b1).re : ℂ) = (t : ℂ) * (star a1 * b1 + a1 * star b1) by
        rw [← hre]; push_cast; ring]
      simp only [← mul_star_self_eq_norm_sq]
    have hK_c : ((2 * K01.re : ℝ) : ℂ) = K01 + star K01 := (add_star_c K01).symm
    simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hper4, hcf4, p1S4List, permWeight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32,
      hE20, hE30, hE21, hE31]
    push_cast
    rw [hm1_c, show (2 : ℂ) * (h : ℂ) * (K01.re : ℂ) = (h : ℂ) * (K01 + star K01) by
      rw [← hK_c]; push_cast; ring, ← mul_star_self_eq_norm_sq]
    simp only [K01, P, a0, b0, a1, b1, star_add, star_mul', star_star, star_ofReal_c]
    ring
  have hN01 : N 0 1 = (h : ℂ) * star K01 - ((h ^ 2 * (1 + t ^ 2) + 2 * h * K01.re : ℝ) : ℂ) := by
    have hK_c : ((2 * K01.re : ℝ) : ℂ) = K01 + star K01 := (add_star_c K01).symm
    simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub, hcf4, p1S4List, permWeight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hW.diag_one, hE01, hE10,
      hE23, hE32, hE21, hE31]
    push_cast
    rw [show (2 : ℂ) * (h : ℂ) * (K01.re : ℂ) = (h : ℂ) * (K01 + star K01) by
      rw [← hK_c]; push_cast; ring]
    simp only [K01, a0, b0, a1, b1, star_add, star_mul', star_star, star_ofReal_c]
    ring
  have hN023 : N 0 2 - N 0 3 = -((R00 + (h : ℂ) * R10) + P * star detC) := by
    simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub, hcf4, p1S4List, permWeight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hW.diag_one, hE01,
      hE23, hE32, hE20, hE30, hE21, hE31, R00, R10, P, detC, a0, b0, a1, b1,
      star_sub, star_mul']
    ring
  have hN123 : N 1 2 - N 1 3 = -((R11 + (h : ℂ) * R01) - P * star detC) := by
    simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub, hcf4, p1S4List, permWeight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hW.diag_one, hE10,
      hE23, hE32, hE20, hE30, hE21, hE31, R11, R01, P, detC, a0, b0, a1, b1,
      star_sub, star_mul']
    ring
  -- Bottom entry `w^* N w = N 2 2 - N 2 3 - N 3 2 + N 3 3 ≥ 119/60`
  let Ct01 : ℂ := star a0 * b0 + star a1 * b1 + (h : ℂ) * (star a0 * b1 + star a1 * b0)
  have hCt01_le : ‖Ct01‖ ≤ (1 + h) * s / 2 := by
    have h1 : ‖Ct01‖ ≤ ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + h * (‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖) := by
      dsimp only [Ct01]
      have ha : ‖star a0 * b0 + star a1 * b1 + (h : ℂ) * (star a0 * b1 + star a1 * b0)‖ ≤
          ‖star a0 * b0 + star a1 * b1‖ + ‖(h : ℂ) * (star a0 * b1 + star a1 * b0)‖ := norm_add_le _ _
      have hb : ‖star a0 * b0 + star a1 * b1‖ ≤ ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ := by
        calc ‖star a0 * b0 + star a1 * b1‖ ≤ ‖star a0 * b0‖ + ‖star a1 * b1‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ := by simp only [norm_mul, norm_star]
      have hc : ‖star a0 * b1 + star a1 * b0‖ ≤ ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ := by
        calc ‖star a0 * b1 + star a1 * b0‖ ≤ ‖star a0 * b1‖ + ‖star a1 * b0‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ := by simp only [norm_mul, norm_star]
      have hd : ‖(h : ℂ) * (star a0 * b1 + star a1 * b0)‖ = h * ‖star a0 * b1 + star a1 * b0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0]
      nlinarith only [ha, hb, hc, hd, hh0]
    have h2 : ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖b0‖), sq_nonneg (‖a1‖ - ‖b1‖)]
    have h3 : ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖a1‖ - ‖b0‖)]
    nlinarith only [h1, h2, h3, hh0]
  have hBot_ge : (119 / 60 : ℝ) ≤ (N 2 2 - N 2 3 - N 3 2 + N 3 3).re := by
    have hq_id : N 2 2 - N 2 3 - N 3 2 + N 3 3 =
        ((m + 2 * h * K01.re + 2 * ‖P‖ ^ 2 + 4 * t ^ 2 * (1 + h ^ 2) + 4 * t * Ct01.re : ℝ) : ℂ) := by
      have hm_c : (m : ℂ) = a0 * star a0 + b0 * star b0 + a1 * star a1 + b1 * star b1 +
          (t : ℂ) * (star a0 * b0 + a0 * star b0 + star a1 * b1 + a1 * star b1) := by
        have hr0 : ((2 * (star a0 * b0).re : ℝ) : ℂ) = star a0 * b0 + a0 * star b0 := by
          rw [← add_star_c (star a0 * b0), star_mul', star_star]
        have hr1 : ((2 * (star a1 * b1).re : ℝ) : ℂ) = star a1 * b1 + a1 * star b1 := by
          rw [← add_star_c (star a1 * b1), star_mul', star_star]
        simp only [m, m0, m1]; push_cast
        rw [show (2 : ℂ) * (t : ℂ) * ((star a0 * b0).re : ℂ) = (t : ℂ) * (star a0 * b0 + a0 * star b0) by
          rw [← hr0]; push_cast; ring]
        rw [show (2 : ℂ) * (t : ℂ) * ((star a1 * b1).re : ℂ) = (t : ℂ) * (star a1 * b1 + a1 * star b1) by
          rw [← hr1]; push_cast; ring]
        simp only [← mul_star_self_eq_norm_sq]; ring
      have hK_c : ((2 * K01.re : ℝ) : ℂ) = K01 + star K01 := (add_star_c K01).symm
      have hCt_c : ((2 * Ct01.re : ℝ) : ℂ) = Ct01 + star Ct01 := (add_star_c Ct01).symm
      simp only [N, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_sub, hper4, hcf4,
        p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31]
      push_cast
      rw [hm_c, show (2 : ℂ) * (h : ℂ) * (K01.re : ℂ) = (h : ℂ) * (K01 + star K01) by
        rw [← hK_c]; push_cast; ring]
      rw [show (4 : ℂ) * (t : ℂ) * (Ct01.re : ℂ) = (2 : ℂ) * (t : ℂ) * (Ct01 + star Ct01) by
        rw [← hCt_c]; push_cast; ring]
      rw [← mul_star_self_eq_norm_sq]
      simp only [K01, Ct01, P, a0, b0, a1, b1, star_add, star_mul', star_star, star_ofReal_c]
      ring
    rw [hq_id, Complex.ofReal_re]
    have hmK : 0 ≤ m + 2 * h * K01.re := by
      have h1 : -‖K01‖ ≤ K01.re := neg_le_of_abs_le (Complex.abs_re_le_norm K01)
      have h2 : 2 * Real.sqrt m0 * Real.sqrt m1 ≤ m := by
        have := sq_nonneg (Real.sqrt m0 - Real.sqrt m1)
        rw [sub_sq, Real.sq_sqrt hm0_nn, Real.sq_sqrt hm1_nn] at this
        linarith
      nlinarith only [h1, h2, hK01_cs, hh0, hh_half, hm_nn]
    have hCt_lb : -((1 + h) * s / 2) ≤ Ct01.re := by
      have h1 := neg_le_of_abs_le (Complex.abs_re_le_norm Ct01)
      linarith only [h1, hCt01_le]
    have hstep1 : 4 * t ^ 2 * (1 + h ^ 2) - 2 * t * (1 + h) * s ≤
        m + 2 * h * K01.re + 2 * ‖P‖ ^ 2 + 4 * t ^ 2 * (1 + h ^ 2) + 4 * t * Ct01.re := by
      nlinarith only [hmK, hCt_lb, ht0, sq_nonneg ‖P‖]
    have hstep2 : 2 + (12 * h ^ 2 - 2 * h) / 5 ≤ 4 * t ^ 2 * (1 + h ^ 2) - 2 * t * (1 + h) * s := by
      have hts : t * s ≤ 1 / 5 := by nlinarith only [ht0, ht1, hs_nn, hs_le]
      have ht_le1 : t * (1 + h) * s ≤ (1 + h) / 5 := by nlinarith only [hts, hh0]
      nlinarith only [ht2_ge, ht_le1, hh0, hh_half, sq_nonneg h]
    have hstep3 : (119 / 60 : ℝ) ≤ 2 + (12 * h ^ 2 - 2 * h) / 5 := by
      nlinarith only [sq_nonneg (h - 1 / 12)]
    linarith only [hstep1, hstep2, hstep3]
  -- Now prove N.PosSemidef for any test vector y : Fin 4 → ℂ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN_herm fun y => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hN_herm y).symm⟩
  let shift : ℂ := -((y 2 + y 3) / 2)
  let x : Fin 4 → ℂ := y + fun _ => shift
  rw [← quadForm_coordDeficit_shift E y shift]
  change 0 ≤ (star x ⬝ᵥ (N *ᵥ x)).re
  let x0 : ℂ := x 0
  let x1 : ℂ := x 1
  let z : ℂ := x 2
  have hx3 : x 3 = -z := by simp only [x, z, shift, Pi.add_apply]; ring
  let Top : ℝ := (star x0 * N 0 0 * x0 + star x0 * N 0 1 * x1 +
                  star x1 * N 1 0 * x0 + star x1 * N 1 1 * x1).re
  let Mix : ℂ := star x0 * (N 0 2 - N 0 3) + star x1 * (N 1 2 - N 1 3)
  let Bot : ℝ := (N 2 2 - N 2 3 - N 3 2 + N 3 3).re
  have hN10 : N 1 0 = star (N 0 1) := by
    have h := congr_fun (congr_fun hN_herm.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hN20 : N 2 0 = star (N 0 2) := by
    have h := congr_fun (congr_fun hN_herm.eq 2) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hN30 : N 3 0 = star (N 0 3) := by
    have h := congr_fun (congr_fun hN_herm.eq 3) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hN21 : N 2 1 = star (N 1 2) := by
    have h := congr_fun (congr_fun hN_herm.eq 2) 1
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hN31 : N 3 1 = star (N 1 3) := by
    have h := congr_fun (congr_fun hN_herm.eq 3) 1
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hquad : (star x ⬝ᵥ (N *ᵥ x)).re = Top + 2 * (Mix * z).re + ‖z‖ ^ 2 * Bot := by
    have hc : star x ⬝ᵥ (N *ᵥ x) =
        (star x0 * N 0 0 * x0 + star x0 * N 0 1 * x1 +
         star x1 * N 1 0 * x0 + star x1 * N 1 1 * x1) +
        (Mix * z + star (Mix * z)) +
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (N 2 2 - N 2 3 - N 3 2 + N 3 3) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four, hx3, x0, x1, z, Mix,
        hN20, hN30, hN21, hN31, star_neg, star_add, star_sub, star_mul', star_star,
        ← star_mul_self_eq_ofReal_norm_sq]
      ring
    rw [hc]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, re_ofReal_mul, Top, Bot]
    ring
  rw [hquad]
  -- Define U, V, L, k
  let Δ : ℝ := ‖x0 - x1‖
  let U : ℝ := Real.sqrt (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2)
  let V : ℝ := h * Real.sqrt (1 + t ^ 2) * Δ
  let L : ℝ := ‖P‖ * Real.sqrt (‖x0‖ ^ 2 + ‖x1‖ ^ 2)
  let k : ℝ := Real.sqrt (m / (1 + t ^ 2))
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hV_nn : 0 ≤ V := mul_nonneg (mul_nonneg hh0 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hL_nn : 0 ≤ L := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hU_sq : U ^ 2 = m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hV_sq : V ^ 2 = h ^ 2 * (1 + t ^ 2) * Δ ^ 2 := by
    simp only [V, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  have hL_sq : L ^ 2 = ‖P‖ ^ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
    simp only [L, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖x0‖ ^ 2 + ‖x1‖ ^ 2)]
  have hk_sq : k ^ 2 = m / (1 + t ^ 2) :=
    Real.sq_sqrt (div_nonneg hm_nn (by positivity))
  have hk2_le : k ^ 2 ≤ 5 / 8 * m := by
    rw [hk_sq]
    have h1 : 8 / 5 ≤ 1 + t ^ 2 := by linarith
    have h2 : m / (1 + t ^ 2) ≤ m / (8 / 5) :=
      div_le_div_of_nonneg_left hm_nn (by norm_num) h1
    linarith
  have hden_ge : 1 / 4 ≤ 1 - h - k ^ 2 := by linarith only [hh_half, hk2_le, hm_le, hs_le]
  have hden_pos : 0 < 1 - h - k ^ 2 := by linarith only [hden_ge]
  -- Weighted CS: √m0 * √m1 * Δ ≤ √m * U
  have hwcs : Real.sqrt m0 * Real.sqrt m1 * Δ ≤ Real.sqrt m * U := by
    have hΔ : Δ ≤ ‖x0‖ + ‖x1‖ := norm_sub_le x0 x1
    have h1 : Real.sqrt m0 * Real.sqrt m1 * Δ ≤
        Real.sqrt m1 * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m0 * (Real.sqrt m1 * ‖x1‖) := by
      have := mul_le_mul_of_nonneg_left hΔ (mul_nonneg (Real.sqrt_nonneg m0) (Real.sqrt_nonneg m1))
      linarith
    have h2 : (Real.sqrt m1 * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m0 * (Real.sqrt m1 * ‖x1‖)) ^ 2 ≤
        (Real.sqrt m * U) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_nn, hU_sq]
      have hs0 := Real.sq_sqrt hm0_nn
      have hs1 := Real.sq_sqrt hm1_nn
      have hsq : 0 ≤ (Real.sqrt m1 * (Real.sqrt m1 * ‖x1‖) - Real.sqrt m0 * (Real.sqrt m0 * ‖x0‖)) ^ 2 :=
        sq_nonneg _
      have hid : (m0 + m1) * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2) -
          (Real.sqrt m1 * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m0 * (Real.sqrt m1 * ‖x1‖)) ^ 2 =
          (m1 * ‖x1‖ - m0 * ‖x0‖) ^ 2 := by
        ring_nf
        rw [hs0, hs1]
        ring
      have : (Real.sqrt m1 * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m0 * (Real.sqrt m1 * ‖x1‖)) ^ 2 ≤
          (m0 + m1) * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2) := by
        nlinarith [sq_nonneg (m1 * ‖x1‖ - m0 * ‖x0‖)]
      exact this
    have h3 : Real.sqrt m1 * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m0 * (Real.sqrt m1 * ‖x1‖) ≤
        Real.sqrt m * U :=
      le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg m) hU_nn)
    linarith only [h1, h3]
  have hkUV : h * Real.sqrt m * Δ = k * V := by
    simp only [k, V]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    rw [Real.sqrt_div hm_nn]
    have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1t)
    field_simp [hne]
  -- Lower bound on Top: (1 - h) U² - 2 k U V + V² + L² ≤ Top
  have hTop_ge : (1 - h) * U ^ 2 - 2 * k * U * V + V ^ 2 + L ^ 2 ≤ Top := by
    have hTop_eq : Top =
        m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2 + 2 * h * (star x0 * star K01 * x1).re +
        (h ^ 2 * (1 + t ^ 2) + 2 * h * K01.re) * Δ ^ 2 + ‖P‖ ^ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
      have hΔ_c : ((Δ ^ 2 : ℝ) : ℂ) = star (x0 - x1) * (x0 - x1) :=
        (star_mul_self_eq_ofReal_norm_sq (x0 - x1)).symm
      have hc : star x0 * N 0 0 * x0 + star x0 * N 0 1 * x1 +
          star x1 * N 1 0 * x0 + star x1 * N 1 1 * x1 =
          ((m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2 : ℝ) : ℂ) +
          (h : ℂ) * (star x0 * star K01 * x1 + star (star x0 * star K01 * x1)) +
          ((h ^ 2 * (1 + t ^ 2) + 2 * h * K01.re : ℝ) : ℂ) * ((Δ ^ 2 : ℝ) : ℂ) +
          ((‖P‖ ^ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) : ℝ) : ℂ) := by
        rw [hN00, hN11, hN10, hN01, hΔ_c]
        simp only [star_sub, star_mul', star_star, star_ofReal_c]
        push_cast
        simp only [← star_mul_self_eq_norm_sq]
        ring
      have hre := congrArg Complex.re hc
      simp only [Complex.add_re, Complex.ofReal_re, re_ofReal_mul, re_star_c] at hre
      simp only [Top, Complex.add_re, hre]; ring
    rw [hTop_eq, hU_sq, hV_sq, hL_sq]
    have htermA : -(h * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2)) ≤ 2 * h * (star x0 * star K01 * x1).re := by
      have h1 : -(‖K01‖ * ‖x0‖ * ‖x1‖) ≤ (star x0 * star K01 * x1).re := by
        have hn : ‖star x0 * star K01 * x1‖ = ‖K01‖ * ‖x0‖ * ‖x1‖ := by
          simp only [norm_mul, norm_star]; ring
        linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (star x0 * star K01 * x1))]
      have h2 : 2 * Real.sqrt m0 * Real.sqrt m1 * ‖x0‖ * ‖x1‖ ≤ m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2 := by
        have hsq := sq_nonneg (Real.sqrt m0 * ‖x0‖ - Real.sqrt m1 * ‖x1‖)
        have hs0 := Real.sq_sqrt hm0_nn
        have hs1 := Real.sq_sqrt hm1_nn
        have hid : (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2) - 2 * Real.sqrt m0 * Real.sqrt m1 * ‖x0‖ * ‖x1‖ =
            (Real.sqrt m0 * ‖x0‖ - Real.sqrt m1 * ‖x1‖) ^ 2 := by
          ring_nf; rw [hs0, hs1]; ring
        linarith only [hid, hsq]
      have h3 : ‖K01‖ * ‖x0‖ * ‖x1‖ ≤ Real.sqrt m0 * Real.sqrt m1 * ‖x0‖ * ‖x1‖ := by
        have hx := mul_nonneg (norm_nonneg x0) (norm_nonneg x1)
        have hm := mul_le_mul_of_nonneg_right hK01_cs hx
        linarith only [hm]
      nlinarith only [h1, h2, h3, hh0]
    have htermB : -(2 * k * U * V) ≤ 2 * h * K01.re * Δ ^ 2 := by
      have h1 : -‖K01‖ ≤ K01.re := neg_le_of_abs_le (Complex.abs_re_le_norm K01)
      have h2 : h * ‖K01‖ * Δ ^ 2 ≤ k * U * V := by
        have hΔnn : 0 ≤ Δ := norm_nonneg _
        have h3 : h * (Real.sqrt m0 * Real.sqrt m1 * Δ) * Δ ≤ h * (Real.sqrt m * U) * Δ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwcs hΔnn) hh0
          linarith only [this]
        have h4 : h * (Real.sqrt m * U) * Δ = k * U * V := by
          calc
            h * (Real.sqrt m * U) * Δ = (h * Real.sqrt m * Δ) * U := by ring
            _ = (k * V) * U := by rw [hkUV]
            _ = k * U * V := by ring
        have h5 : h * ‖K01‖ * Δ ^ 2 ≤ h * (Real.sqrt m0 * Real.sqrt m1 * Δ) * Δ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK01_cs (sq_nonneg Δ)) hh0
          linarith only [this]
        linarith only [h3, h4, h5]
      have h6 : -(h * ‖K01‖ * Δ ^ 2) ≤ h * K01.re * Δ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg Δ)) hh0
        linarith only [this]
      linarith only [h2, h6]
    linarith only [htermA, htermB]
  -- Upper bound on ‖Mix‖: ‖Mix‖ ≤ √m' * ((1 + h) U + k V) + (s / √2) L
  have hMix_le : ‖Mix‖ ≤ Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L := by
    have hMix_eq : Mix =
        -(star x0 * (R00 + (h : ℂ) * R10) + star x1 * (R11 + (h : ℂ) * R01)) -
        P * star detC * (star x0 - star x1) := by
      simp only [Mix, hN023, hN123]; ring
    rw [hMix_eq]
    have htri : ‖-(star x0 * (R00 + (h : ℂ) * R10) + star x1 * (R11 + (h : ℂ) * R01)) -
        P * star detC * (star x0 - star x1)‖ ≤
        ‖x0‖ * (‖R00‖ + h * ‖R10‖) + ‖x1‖ * (‖R11‖ + h * ‖R01‖) + ‖P‖ * ‖detC‖ * Δ := by
      have h1 := norm_sub_le (-(star x0 * (R00 + (h : ℂ) * R10) + star x1 * (R11 + (h : ℂ) * R01)))
        (P * star detC * (star x0 - star x1))
      rw [norm_neg] at h1
      have h2 := norm_add_le (star x0 * (R00 + (h : ℂ) * R10)) (star x1 * (R11 + (h : ℂ) * R01))
      have h3 : ‖star x0 * (R00 + (h : ℂ) * R10)‖ ≤ ‖x0‖ * (‖R00‖ + h * ‖R10‖) := by
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc
          ‖R00 + (h : ℂ) * R10‖ ≤ ‖R00‖ + ‖(h : ℂ) * R10‖ := norm_add_le _ _
          _ = ‖R00‖ + h * ‖R10‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0]
      have h4 : ‖star x1 * (R11 + (h : ℂ) * R01)‖ ≤ ‖x1‖ * (‖R11‖ + h * ‖R01‖) := by
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc
          ‖R11 + (h : ℂ) * R01‖ ≤ ‖R11‖ + ‖(h : ℂ) * R01‖ := norm_add_le _ _
          _ = ‖R11‖ + h * ‖R01‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0]
      have h5 : ‖P * star detC * (star x0 - star x1)‖ = ‖P‖ * ‖detC‖ * Δ := by
        rw [norm_mul, norm_mul, norm_star, ← star_sub, norm_star]
      linarith only [h1, h2, h3, h4, h5]
    -- Bound 2-crossing part
    have h2cross : ‖x0‖ * (‖R00‖ + h * ‖R10‖) + ‖x1‖ * (‖R11‖ + h * ‖R01‖) ≤
        Real.sqrt m' * ((1 + h) * U + k * V) := by
      have hx0_le : ‖x0‖ ≤ ‖x1‖ + Δ := by
        have := norm_add_le x1 (x0 - x1)
        simpa [add_sub_cancel] using this
      have hx1_le : ‖x1‖ ≤ ‖x0‖ + Δ := by
        have := norm_add_le x0 (x1 - x0)
        simpa [add_sub_cancel, norm_sub_rev] using this
      have ha : ‖x0‖ * (‖R00‖ + h * ‖R10‖) ≤
          Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖ + h * Real.sqrt m1 * ‖x1‖ + h * Real.sqrt m1 * Δ) := by
        have h1 : ‖R00‖ + h * ‖R10‖ ≤ Real.sqrt m0' * (Real.sqrt m0 + h * Real.sqrt m1) := by
          nlinarith only [hR00_le, hR10_le, hh0]
        have h2 : ‖x0‖ * (‖R00‖ + h * ‖R10‖) ≤
            Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖ + h * Real.sqrt m1 * ‖x0‖) := by
          nlinarith only [h1, norm_nonneg x0]
        have h3 : h * Real.sqrt m1 * ‖x0‖ ≤ h * Real.sqrt m1 * (‖x1‖ + Δ) :=
          mul_le_mul_of_nonneg_left hx0_le (mul_nonneg hh0 (Real.sqrt_nonneg m1))
        have h4 : Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖ + h * Real.sqrt m1 * ‖x0‖) ≤
            Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖ + h * Real.sqrt m1 * (‖x1‖ + Δ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3]) (Real.sqrt_nonneg m0')
        linarith only [h2, h4]
      have hb : ‖x1‖ * (‖R11‖ + h * ‖R01‖) ≤
          Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖ + h * Real.sqrt m0 * ‖x0‖ + h * Real.sqrt m0 * Δ) := by
        have h1 : ‖R11‖ + h * ‖R01‖ ≤ Real.sqrt m1' * (Real.sqrt m1 + h * Real.sqrt m0) := by
          nlinarith only [hR11_le, hR01_le, hh0]
        have h2 : ‖x1‖ * (‖R11‖ + h * ‖R01‖) ≤
            Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖ + h * Real.sqrt m0 * ‖x1‖) := by
          nlinarith only [h1, norm_nonneg x1]
        have h3 : h * Real.sqrt m0 * ‖x1‖ ≤ h * Real.sqrt m0 * (‖x0‖ + Δ) :=
          mul_le_mul_of_nonneg_left hx1_le (mul_nonneg hh0 (Real.sqrt_nonneg m0))
        have h4 : Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖ + h * Real.sqrt m0 * ‖x1‖) ≤
            Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖ + h * Real.sqrt m0 * (‖x0‖ + Δ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3]) (Real.sqrt_nonneg m1')
        linarith only [h2, h4]
      -- Cauchy-Schwarz on the two pairs
      have hcsA : Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖) ≤
          Real.sqrt m' * U := by
        have hsq : (Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖)) ^ 2 ≤
            (Real.sqrt m' * U) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm'_nn, hU_sq]
          have h1 := Real.sq_sqrt hm0'_nn; have h2 := Real.sq_sqrt hm1'_nn
          have h3 := Real.sq_sqrt hm0_nn; have h4 := Real.sq_sqrt hm1_nn
          have hnn := sq_nonneg (Real.sqrt m0' * (Real.sqrt m1 * ‖x1‖) - Real.sqrt m1' * (Real.sqrt m0 * ‖x0‖))
          have hid : (m0' + m1') * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2) -
              (Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖) + Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖)) ^ 2 =
              (Real.sqrt m0' * (Real.sqrt m1 * ‖x1‖) - Real.sqrt m1' * (Real.sqrt m0 * ‖x0‖)) ^ 2 := by
            ring_nf; rw [h1, h2, h3, h4]; ring
          change _ ≤ (m0' + m1') * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2)
          linarith only [hid, hnn]
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg m') hU_nn)
      have hcsB : Real.sqrt m0' * (Real.sqrt m1 * ‖x1‖) + Real.sqrt m1' * (Real.sqrt m0 * ‖x0‖) ≤
          Real.sqrt m' * U := by
        have hsq : (Real.sqrt m0' * (Real.sqrt m1 * ‖x1‖) + Real.sqrt m1' * (Real.sqrt m0 * ‖x0‖)) ^ 2 ≤
            (Real.sqrt m' * U) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm'_nn, hU_sq]
          have h1 := Real.sq_sqrt hm0'_nn; have h2 := Real.sq_sqrt hm1'_nn
          have h3 := Real.sq_sqrt hm0_nn; have h4 := Real.sq_sqrt hm1_nn
          have hnn := sq_nonneg (Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖) - Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖))
          have hid : (m0' + m1') * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2) -
              (Real.sqrt m0' * (Real.sqrt m1 * ‖x1‖) + Real.sqrt m1' * (Real.sqrt m0 * ‖x0‖)) ^ 2 =
              (Real.sqrt m0' * (Real.sqrt m0 * ‖x0‖) - Real.sqrt m1' * (Real.sqrt m1 * ‖x1‖)) ^ 2 := by
            ring_nf; rw [h1, h2, h3, h4]; ring
          change _ ≤ (m0' + m1') * (m0 * ‖x0‖ ^ 2 + m1 * ‖x1‖ ^ 2)
          linarith only [hid, hnn]
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg m') hU_nn)
      have hcsC : Real.sqrt m0' * Real.sqrt m1 + Real.sqrt m1' * Real.sqrt m0 ≤
          Real.sqrt m' * Real.sqrt m := by
        have hsq : (Real.sqrt m0' * Real.sqrt m1 + Real.sqrt m1' * Real.sqrt m0) ^ 2 ≤
            (Real.sqrt m' * Real.sqrt m) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm'_nn, Real.sq_sqrt hm_nn]
          have h1 := Real.sq_sqrt hm0'_nn; have h2 := Real.sq_sqrt hm1'_nn
          have h3 := Real.sq_sqrt hm0_nn; have h4 := Real.sq_sqrt hm1_nn
          have hnn := sq_nonneg (Real.sqrt m0' * Real.sqrt m0 - Real.sqrt m1' * Real.sqrt m1)
          have hid : (m0' + m1') * (m0 + m1) -
              (Real.sqrt m0' * Real.sqrt m1 + Real.sqrt m1' * Real.sqrt m0) ^ 2 =
              (Real.sqrt m0' * Real.sqrt m0 - Real.sqrt m1' * Real.sqrt m1) ^ 2 := by
            ring_nf; rw [h1, h2, h3, h4]; ring
          change _ ≤ (m0' + m1') * (m0 + m1)
          linarith only [hid, hnn]
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg m') (Real.sqrt_nonneg m))
      have hC_scaled : h * (Real.sqrt m0' * Real.sqrt m1 + Real.sqrt m1' * Real.sqrt m0) * Δ ≤
          Real.sqrt m' * (k * V) := by
        calc
          h * (Real.sqrt m0' * Real.sqrt m1 + Real.sqrt m1' * Real.sqrt m0) * Δ
              ≤ h * (Real.sqrt m' * Real.sqrt m) * Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcsC hh0) (norm_nonneg _)
          _ = Real.sqrt m' * (h * Real.sqrt m * Δ) := by ring
          _ = Real.sqrt m' * (k * V) := by rw [hkUV]
      nlinarith only [ha, hb, hcsA, hcsB, hC_scaled, hh0]
    -- Bound 4-crossing part
    have h4cross : ‖P‖ * ‖detC‖ * Δ ≤ s / Real.sqrt 2 * L := by
      have hΔ_le : Δ ≤ Real.sqrt 2 * Real.sqrt (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
        have h1 : Δ ^ 2 ≤ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
          have htr : Δ ≤ ‖x0‖ + ‖x1‖ := norm_sub_le x0 x1
          nlinarith only [htr, sq_nonneg (‖x0‖ - ‖x1‖), norm_nonneg (x0 - x1)]
        have h2 : (Real.sqrt 2 * Real.sqrt (‖x0‖ ^ 2 + ‖x1‖ ^ 2)) ^ 2 = 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        exact le_of_sq_le_sq (h2.symm ▸ h1) (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcoeff : (s / 2) * Real.sqrt 2 = s / Real.sqrt 2 := by
        have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
        field_simp [hne]; rw [hs2_sq]
      calc
        ‖P‖ * ‖detC‖ * Δ ≤ ‖P‖ * (s / 2) * (Real.sqrt 2 * Real.sqrt (‖x0‖ ^ 2 + ‖x1‖ ^ 2)) := by
          have h1 : ‖P‖ * ‖detC‖ ≤ ‖P‖ * (s / 2) := mul_le_mul_of_nonneg_left hdetC_le (norm_nonneg P)
          exact mul_le_mul h1 hΔ_le (norm_nonneg _) (mul_nonneg (norm_nonneg P) (by linarith only [hs_nn]))
        _ = ((s / 2) * Real.sqrt 2) * L := by simp only [L]; ring
        _ = s / Real.sqrt 2 * L := by rw [hcoeff]
    linarith only [htri, h2cross, h4cross]
  -- Dual quadratic bound: ‖Mix‖² ≤ (91/50) * Top
  let Q1 : ℝ := (1 - h) * U ^ 2 - 2 * k * U * V + V ^ 2
  have hQ1_nn : 0 ≤ Q1 := by
    have hid : Q1 = (1 - h - k ^ 2) * U ^ 2 + (V - k * U) ^ 2 := by simp only [Q1]; ring
    rw [hid]
    nlinarith only [hden_pos, sq_nonneg U, sq_nonneg (V - k * U)]
  let A1 : ℝ := m' * ((1 + h) ^ 2 + (3 + h) * k ^ 2) / (1 - h - k ^ 2)
  have hA1_nn : 0 ≤ A1 := div_nonneg (mul_nonneg hm'_nn (by positivity)) hden_pos.le
  have hquad_uv : (Real.sqrt m' * ((1 + h) * U + k * V)) ^ 2 ≤ A1 * Q1 := by
    rw [mul_pow, Real.sq_sqrt hm'_nn]
    have halg : (1 - h - k ^ 2) * (A1 * Q1 - m' * ((1 + h) * U + k * V) ^ 2) =
        m' * (2 * k * U - (1 + h + k ^ 2) * V) ^ 2 := by
      have hne : 1 - h - k ^ 2 ≠ 0 := ne_of_gt hden_pos
      simp only [A1, Q1]
      field_simp [hne]; ring
    have hnn : 0 ≤ A1 * Q1 - m' * ((1 + h) * U + k * V) ^ 2 := by
      nlinarith only [halg, hden_pos, mul_nonneg hm'_nn (sq_nonneg (2 * k * U - (1 + h + k ^ 2) * V))]
    linarith only [hnn]
  have hMix_sq : ‖Mix‖ ^ 2 ≤ (A1 + s ^ 2 / 2) * Top := by
    have hsq1 : ‖Mix‖ ^ 2 ≤ (Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L) ^ 2 := by
      nlinarith only [hMix_le, norm_nonneg Mix]
    have hsq2 : (Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L) ^ 2 ≤
        (A1 + s ^ 2 / 2) * (Q1 + L ^ 2) := by
      have h1 : Real.sqrt m' * ((1 + h) * U + k * V) ≤ Real.sqrt (A1 * Q1) := by
        have hsq' : (Real.sqrt m' * ((1 + h) * U + k * V)) ^ 2 ≤ (Real.sqrt (A1 * Q1)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hA1_nn hQ1_nn)]; exact hquad_uv
        exact le_of_sq_le_sq hsq' (Real.sqrt_nonneg _)
      have h2 : s / Real.sqrt 2 * L = Real.sqrt (s ^ 2 / 2 * L ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg s),
          Real.sqrt_sq hs_nn, Real.sqrt_sq hL_nn]
      have h3 : (Real.sqrt (A1 * Q1) + Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 ≤
          (A1 + s ^ 2 / 2) * (Q1 + L ^ 2) := by
        rw [add_sq, Real.sq_sqrt (mul_nonneg hA1_nn hQ1_nn), Real.sq_sqrt (by positivity)]
        have hmid : 2 * Real.sqrt (A1 * Q1) * Real.sqrt (s ^ 2 / 2 * L ^ 2) ≤
            A1 * L ^ 2 + s ^ 2 / 2 * Q1 := by
          have hprod : (Real.sqrt (A1 * Q1) * Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 =
              (A1 * L ^ 2) * (s ^ 2 / 2 * Q1) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hA1_nn hQ1_nn), Real.sq_sqrt (by positivity)]; ring
          have hnn1 : 0 ≤ A1 * L ^ 2 := mul_nonneg hA1_nn (sq_nonneg L)
          have hnn2 : 0 ≤ s ^ 2 / 2 * Q1 := mul_nonneg (by positivity) hQ1_nn
          have hle_sq : (2 * Real.sqrt (A1 * Q1) * Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 ≤
              (A1 * L ^ 2 + s ^ 2 / 2 * Q1) ^ 2 := by
            have h4 : (2 * Real.sqrt (A1 * Q1) * Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 =
                4 * (Real.sqrt (A1 * Q1) * Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 := by ring
            rw [h4, hprod]
            exact am_gm_sq (A1 * L ^ 2) (s ^ 2 / 2 * Q1)
          exact le_of_sq_le_sq hle_sq (add_nonneg hnn1 hnn2)
        linarith only [hmid]
      have hnn_sum : 0 ≤ Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L :=
        add_nonneg
          (mul_nonneg (Real.sqrt_nonneg m')
            (add_nonneg (mul_nonneg (by linarith only [hh0]) hU_nn) (mul_nonneg hk_nn hV_nn)))
          (mul_nonneg (div_nonneg hs_nn (Real.sqrt_nonneg 2)) hL_nn)
      have hle_sum : Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L ≤
          Real.sqrt (A1 * Q1) + Real.sqrt (s ^ 2 / 2 * L ^ 2) := by linarith only [h1, h2]
      have hsq_sum : (Real.sqrt m' * ((1 + h) * U + k * V) + s / Real.sqrt 2 * L) ^ 2 ≤
          (Real.sqrt (A1 * Q1) + Real.sqrt (s ^ 2 / 2 * L ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hnn_sum hle_sum 2
      exact hsq_sum.trans h3
    have hTop_eq' : Q1 + L ^ 2 ≤ Top := hTop_ge
    have hcoeff_nn : 0 ≤ A1 + s ^ 2 / 2 := add_nonneg hA1_nn (div_nonneg (sq_nonneg s) (by norm_num))
    exact (hsq1.trans hsq2).trans (mul_le_mul_of_nonneg_left hTop_eq' hcoeff_nn)
  have hA1_ub : A1 ≤ 9 / 5 := by
    have hnum_le : m' * ((1 + h) ^ 2 + (3 + h) * k ^ 2) ≤
        (2 / 5 - m) * (9 / 4 + 35 / 16 * m) := by
      have hm'_le : m' ≤ 2 / 5 - m := by linarith only [hmm', hs_le]
      have h1 : (1 + h) ^ 2 ≤ 9 / 4 := by nlinarith only [hh0, hh_half]
      have h2 : (3 + h) * k ^ 2 ≤ 35 / 16 * m := by nlinarith only [hh0, hh_half, hk2_le, sq_nonneg k]
      have h3 : (1 + h) ^ 2 + (3 + h) * k ^ 2 ≤ 9 / 4 + 35 / 16 * m := by linarith only [h1, h2]
      have h4 : 0 ≤ (1 + h) ^ 2 + (3 + h) * k ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hh0]) (sq_nonneg k))
      nlinarith only [hm'_nn, hm'_le, h3, h4, hm_nn]
    have hden_ge' : 1 / 2 - 5 / 8 * m ≤ 1 - h - k ^ 2 := by linarith only [hh_half, hk2_le]
    have hslack : (2 / 5 - m) * (9 / 4 + 35 / 16 * m) ≤ (9 / 5) * (1 / 2 - 5 / 8 * m) := by
      nlinarith only [hm_nn, sq_nonneg m]
    have hmul : m' * ((1 + h) ^ 2 + (3 + h) * k ^ 2) ≤ (9 / 5) * (1 - h - k ^ 2) := by
      linarith only [hnum_le, hslack, hden_ge']
    exact (div_le_iff₀ hden_pos).mpr hmul
  have hMix_final : ‖Mix‖ ^ 2 ≤ Bot * Top := by
    have hTop_nn : 0 ≤ Top := by linarith only [hTop_ge, hQ1_nn, sq_nonneg L]
    have h1 : A1 + s ^ 2 / 2 ≤ 91 / 50 := by nlinarith only [hA1_ub, hs_nn, hs_le]
    have h2 : (91 / 50 : ℝ) ≤ Bot := by linarith only [hBot_ge]
    nlinarith only [hMix_sq, hTop_nn, h1, h2]
  -- Complete the square in z: Bot > 0 and ‖Mix‖² ≤ Bot * Top ⇒ Top + 2 Re(Mix*z) + ‖z‖² Bot ≥ 0
  have hBot_pos : 0 < Bot := by linarith only [hBot_ge]
  have hRe_lb : -(‖Mix‖ * ‖z‖) ≤ (Mix * z).re := by
    have hn : ‖Mix * z‖ = ‖Mix‖ * ‖z‖ := norm_mul _ _
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (Mix * z))]
  have hprod_nn : 0 ≤ Bot * (Top - 2 * ‖Mix‖ * ‖z‖ + ‖z‖ ^ 2 * Bot) := by
    nlinarith only [hMix_final, sq_nonneg (Bot * ‖z‖ - ‖Mix‖)]
  nlinarith only [hBot_pos, hprod_nn, hRe_lb]

set_option maxHeartbeats 1200000 in
/-- **Piece 1, Subcase `h ≥ 1/2`** (gauged `E 0 1 = h`, `E 2 3 = t`, `1/2 ≤ h ≤ t ≤ 1`, `cut01 E ≤ 1/5`). -/
private lemma piece1_subcase_large_h {E : MatN 4} (hW : IsW4 E)
    {h t : ℝ} (hh_half : 1 / 2 ≤ h) (hht : h ≤ t) (ht1 : t ≤ 1)
    (hE01 : E 0 1 = (h : ℂ)) (hE23 : E 2 3 = (t : ℂ)) (hs : cut01 E ≤ 1 / 5) :
    (coordDeficit 4 E).PosSemidef := by
  have hh0 : 0 ≤ h := by linarith
  have hh1 : h ≤ 1 := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hspec := piece1_spectral_ineq hW hh0 hh1 ht0 ht1 hE01 hE23
  let a0 := E 0 2
  let b0 := E 0 3
  let a1 := E 1 2
  let b1 := E 1 3
  let s : ℝ := ‖a0‖ ^ 2 + ‖b0‖ ^ 2 + ‖a1‖ ^ 2 + ‖b1‖ ^ 2
  have hs_eq : s = cut01 E := rfl
  rw [← hs_eq] at hspec
  have hs_le : s ≤ 1 / 5 := hs
  have hs_nn : 0 ≤ s := by positivity
  -- Deduce t > 2/3 from Eq. (4)
  have ht_gt : 2 / 3 < t := by
    by_contra hle
    push Not at hle
    have h1 : 5 / 9 ≤ 1 - t ^ 2 := by nlinarith
    have h2 : 5 / 9 ≤ 1 - h ^ 2 := by nlinarith
    have hL : 25 / 81 ≤ (1 - h ^ 2) * (1 - t ^ 2) := by nlinarith only [h1, h2]
    have hht_le : h * t ≤ 4 / 9 := by nlinarith only [hh0, hht, hle]
    have hR : s * (1 + h * t) ≤ 13 / 45 := by nlinarith only [hht_le, hs_nn, hs_le]
    linarith only [hspec, hL, hR]
  have hst : ∀ i j : Fin 4, star (E i j) = E j i := fun i j => by
    have hq := congr_fun (congr_fun hW.psd.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using hq
  have hE10 : E 1 0 = (h : ℂ) := by rw [← hst 0 1, hE01]; simp
  have hE32 : E 3 2 = (t : ℂ) := by rw [← hst 2 3, hE23]; simp
  have hE20 : E 2 0 = star a0 := (hst 0 2).symm
  have hE30 : E 3 0 = star b0 := (hst 0 3).symm
  have hE21 : E 2 1 = star a1 := (hst 1 2).symm
  have hE31 : E 3 1 = star b1 := (hst 1 3).symm
  -- Positive semidefinite B-inner product realized explicitly in ℂ⁴
  let s_pp : ℝ := Real.sqrt ((1 + h) * (1 + t)) / 2
  let s_pm : ℝ := Real.sqrt ((1 + h) * (1 - t)) / 2
  let s_mp : ℝ := Real.sqrt ((1 - h) * (1 + t)) / 2
  let s_mm : ℝ := Real.sqrt ((1 - h) * (1 - t)) / 2
  let phi (x00 x01 x10 x11 : ℂ) : Fin 4 → ℂ := fun
    | 0 => (s_pp : ℂ) * (x00 + x01 + x10 + x11)
    | 1 => (s_pm : ℂ) * (x00 - x01 + x10 - x11)
    | 2 => (s_mp : ℂ) * (x00 + x01 - x10 - x11)
    | 3 => (s_mm : ℂ) * (x00 - x01 - x10 + x11)
  let ip4 (u v : Fin 4 → ℂ) : ℂ := ∑ i : Fin 4, star (u i) * v i
  have hphi_norm_le : ∀ x00 x01 x10 x11 : ℂ,
      (ip4 (phi x00 x01 x10 x11) (phi x00 x01 x10 x11)).re ≤
        (1 + h) * (1 + t) * (‖x00‖ ^ 2 + ‖x01‖ ^ 2 + ‖x10‖ ^ 2 + ‖x11‖ ^ 2) := by
    intro x00 x01 x10 x11
    have hre : (ip4 (phi x00 x01 x10 x11) (phi x00 x01 x10 x11)).re =
        ((1 + h) * (1 + t)) / 4 * ‖x00 + x01 + x10 + x11‖ ^ 2 +
        ((1 + h) * (1 - t)) / 4 * ‖x00 - x01 + x10 - x11‖ ^ 2 +
        ((1 - h) * (1 + t)) / 4 * ‖x00 + x01 - x10 - x11‖ ^ 2 +
        ((1 - h) * (1 - t)) / 4 * ‖x00 - x01 - x10 + x11‖ ^ 2 := by
      have hc : ip4 (phi x00 x01 x10 x11) (phi x00 x01 x10 x11) =
          (((1 + h) * (1 + t) / 4 * ‖x00 + x01 + x10 + x11‖ ^ 2 +
            (1 + h) * (1 - t) / 4 * ‖x00 - x01 + x10 - x11‖ ^ 2 +
            (1 - h) * (1 + t) / 4 * ‖x00 + x01 - x10 - x11‖ ^ 2 +
            (1 - h) * (1 - t) / 4 * ‖x00 - x01 - x10 + x11‖ ^ 2 : ℝ) : ℂ) := by
        simp only [ip4, phi, Fin.sum_univ_four, star_mul', star_ofReal_c]
        push_cast
        have h1 : (s_pp : ℂ) * (s_pp : ℂ) = (((1 + h) * (1 + t) / 4 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          simp only [s_pp]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
        have h2 : (s_pm : ℂ) * (s_pm : ℂ) = (((1 + h) * (1 - t) / 4 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          simp only [s_pm]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
        have h3 : (s_mp : ℂ) * (s_mp : ℂ) = (((1 - h) * (1 + t) / 4 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          simp only [s_mp]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
        have h4 : (s_mm : ℂ) * (s_mm : ℂ) = (((1 - h) * (1 - t) / 4 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          simp only [s_mm]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
        push_cast at h1 h2 h3 h4
        simp only [← star_mul_self_eq_norm_sq]
        linear_combination
          (star (x00 + x01 + x10 + x11) * (x00 + x01 + x10 + x11)) * h1 +
          (star (x00 - x01 + x10 - x11) * (x00 - x01 + x10 - x11)) * h2 +
          (star (x00 + x01 - x10 - x11) * (x00 + x01 - x10 - x11)) * h3 +
          (star (x00 - x01 - x10 + x11) * (x00 - x01 - x10 + x11)) * h4
      rw [hc, Complex.ofReal_re]
    rw [hre]
    have hpar := norm_sq_add_sub_four x00 x01 x10 x11
    have hc2 : (1 + h) * (1 - t) ≤ (1 + h) * (1 + t) := by nlinarith only [hh0, ht0]
    have hc3 : (1 - h) * (1 + t) ≤ (1 + h) * (1 + t) := by nlinarith only [hh0, ht0]
    have hc4 : (1 - h) * (1 - t) ≤ (1 + h) * (1 + t) := by nlinarith only [hh0, ht0]
    nlinarith only [hpar, hc2, hc3, hc4,
      sq_nonneg ‖x00 + x01 + x10 + x11‖, sq_nonneg ‖x00 - x01 + x10 - x11‖,
      sq_nonneg ‖x00 + x01 - x10 - x11‖, sq_nonneg ‖x00 - x01 - x10 + x11‖]
  have hip4_cs : ∀ u v : Fin 4 → ℂ, ‖ip4 u v‖ ^ 2 ≤ (ip4 u u).re * (ip4 v v).re := by
    intro u v
    have hu : (ip4 u u).re = ∑ i : Fin 4, ‖u i‖ ^ 2 := by
      have hc : ip4 u u = ((∑ i : Fin 4, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [ip4, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_ofReal_norm_sq (u i)
      rw [hc, Complex.ofReal_re]
    have hv : (ip4 v v).re = ∑ i : Fin 4, ‖v i‖ ^ 2 := by
      have hc : ip4 v v = ((∑ i : Fin 4, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [ip4, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_ofReal_norm_sq (v i)
      rw [hc, Complex.ofReal_re]
    rw [hu, hv]
    have htri : ‖ip4 u v‖ ≤ ∑ i : Fin 4, ‖u i‖ * ‖v i‖ := by
      calc
        ‖∑ i : Fin 4, star (u i) * v i‖ ≤ ∑ i : Fin 4, ‖star (u i) * v i‖ := norm_sum_le _ _
        _ = ∑ i : Fin 4, ‖u i‖ * ‖v i‖ := by simp
    have hsq : ‖ip4 u v‖ ^ 2 ≤ (∑ i : Fin 4, ‖u i‖ * ‖v i‖) ^ 2 := by
      nlinarith [norm_nonneg (ip4 u v)]
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))
  have hip4_self_nn : ∀ u : Fin 4 → ℂ, 0 ≤ (ip4 u u).re := by
    intro u
    have hc : ip4 u u = ((∑ i : Fin 4, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ip4, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_ofReal_norm_sq (u i)
    rw [hc, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Explicit formula for ip4 (phi X) (phi Y) = tr(Xᴴ B_h Y B_t)
  have hip4_phi : ∀ x00 x01 x10 x11 y00 y01 y10 y11 : ℂ,
      ip4 (phi x00 x01 x10 x11) (phi y00 y01 y10 y11) =
        star x00 * (y00 + (t : ℂ) * y01 + (h : ℂ) * (y10 + (t : ℂ) * y11)) +
        star x01 * ((t : ℂ) * y00 + y01 + (h : ℂ) * ((t : ℂ) * y10 + y11)) +
        star x10 * ((h : ℂ) * (y00 + (t : ℂ) * y01) + y10 + (t : ℂ) * y11) +
        star x11 * ((h : ℂ) * ((t : ℂ) * y00 + y01) + (t : ℂ) * y10 + y11) := by
    intro x00 x01 x10 x11 y00 y01 y10 y11
    simp only [ip4, phi, Fin.sum_univ_four, star_mul', star_add, star_sub, star_ofReal_c]
    have h1 : (s_pp : ℂ) * (s_pp : ℂ) = (((1 + h) * (1 + t) / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      simp only [s_pp]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
    have h2 : (s_pm : ℂ) * (s_pm : ℂ) = (((1 + h) * (1 - t) / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      simp only [s_pm]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
    have h3 : (s_mp : ℂ) * (s_mp : ℂ) = (((1 - h) * (1 + t) / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      simp only [s_mp]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
    have h4 : (s_mm : ℂ) * (s_mm : ℂ) = (((1 - h) * (1 - t) / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      simp only [s_mm]; rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by nlinarith)]; norm_num
    push_cast at h1 h2 h3 h4
    linear_combination
      ((star x00 + star x01 + star x10 + star x11) * (y00 + y01 + y10 + y11)) * h1 +
      ((star x00 - star x01 + star x10 - star x11) * (y00 - y01 + y10 - y11)) * h2 +
      ((star x00 + star x01 - star x10 - star x11) * (y00 + y01 - y10 - y11)) * h3 +
      ((star x00 - star x01 - star x10 + star x11) * (y00 - y01 - y10 + y11)) * h4
  let pC := phi a0 b0 a1 b1
  let pJC := phi a0 b0 (-a1) (-b1)
  let pCJ := phi a0 (-b0) a1 (-b1)
  let pJCJ := phi a0 (-b0) (-a1) b1
  let P : ℂ := a0 * b1 + b0 * a1
  let detC : ℂ := a0 * b1 - b0 * a1
  let K01 : ℂ := a0 * star a1 + b0 * star b1 + (t : ℂ) * (a0 * star b1 + b0 * star a1)
  let Ct01 : ℂ := star a0 * b0 + star a1 * b1 + (h : ℂ) * (star a0 * b1 + star a1 * b0)
  have hP_le : ‖P‖ ≤ s / 2 := by
    have h1 : ‖P‖ ≤ ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by
      calc ‖a0 * b1 + b0 * a1‖ ≤ ‖a0 * b1‖ + ‖b0 * a1‖ := norm_add_le _ _
        _ = ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by simp
    nlinarith [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖b0‖ - ‖a1‖)]
  have hdetC_le : ‖detC‖ ≤ s / 2 := by
    have h1 : ‖detC‖ ≤ ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by
      calc ‖a0 * b1 - b0 * a1‖ ≤ ‖a0 * b1‖ + ‖b0 * a1‖ := norm_sub_le _ _
        _ = ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by simp
    nlinarith [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖b0‖ - ‖a1‖)]
  have hK01_le : ‖K01‖ ≤ (1 + t) * s / 2 := by
    have h1 : ‖K01‖ ≤ ‖a0‖ * ‖a1‖ + ‖b0‖ * ‖b1‖ + t * (‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖) := by
      dsimp only [K01]
      have ha := norm_add_le (a0 * star a1 + b0 * star b1) ((t : ℂ) * (a0 * star b1 + b0 * star a1))
      have hb : ‖a0 * star a1 + b0 * star b1‖ ≤ ‖a0‖ * ‖a1‖ + ‖b0‖ * ‖b1‖ := by
        calc ‖a0 * star a1 + b0 * star b1‖ ≤ ‖a0 * star a1‖ + ‖b0 * star b1‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖a1‖ + ‖b0‖ * ‖b1‖ := by simp only [norm_mul, norm_star]
      have hc : ‖a0 * star b1 + b0 * star a1‖ ≤ ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by
        calc ‖a0 * star b1 + b0 * star a1‖ ≤ ‖a0 * star b1‖ + ‖b0 * star a1‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ := by simp only [norm_mul, norm_star]
      have hd : ‖(t : ℂ) * (a0 * star b1 + b0 * star a1)‖ = t * ‖a0 * star b1 + b0 * star a1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith only [ha, hb, hc, hd, ht0]
    have h2 : ‖a0‖ * ‖a1‖ + ‖b0‖ * ‖b1‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖a1‖), sq_nonneg (‖b0‖ - ‖b1‖)]
    have h3 : ‖a0‖ * ‖b1‖ + ‖b0‖ * ‖a1‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖b0‖ - ‖a1‖)]
    nlinarith only [h1, h2, h3, ht0]
  have hCt01_le : ‖Ct01‖ ≤ (1 + h) * s / 2 := by
    have h1 : ‖Ct01‖ ≤ ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ + h * (‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖) := by
      dsimp only [Ct01]
      have ha := norm_add_le (star a0 * b0 + star a1 * b1) ((h : ℂ) * (star a0 * b1 + star a1 * b0))
      have hb : ‖star a0 * b0 + star a1 * b1‖ ≤ ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ := by
        calc ‖star a0 * b0 + star a1 * b1‖ ≤ ‖star a0 * b0‖ + ‖star a1 * b1‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ := by simp only [norm_mul, norm_star]
      have hc : ‖star a0 * b1 + star a1 * b0‖ ≤ ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ := by
        calc ‖star a0 * b1 + star a1 * b0‖ ≤ ‖star a0 * b1‖ + ‖star a1 * b0‖ := norm_add_le _ _
          _ = ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ := by simp only [norm_mul, norm_star]
      have hd : ‖(h : ℂ) * (star a0 * b1 + star a1 * b0)‖ = h * ‖star a0 * b1 + star a1 * b0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0]
      nlinarith only [ha, hb, hc, hd, hh0]
    have h2 : ‖a0‖ * ‖b0‖ + ‖a1‖ * ‖b1‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖b0‖), sq_nonneg (‖a1‖ - ‖b1‖)]
    have h3 : ‖a0‖ * ‖b1‖ + ‖a1‖ * ‖b0‖ ≤ s / 2 := by
      nlinarith only [sq_nonneg (‖a0‖ - ‖b1‖), sq_nonneg (‖a1‖ - ‖b0‖)]
    nlinarith only [h1, h2, h3, hh0]
  -- Compute the 6 entries of the 3x3 Gram matrix of N on u=(1,1,0,0), v=(1,-1,0,0), w=(0,0,1,-1)
  let N : MatN 4 := coordDeficit 4 E
  have hN_herm : N.IsHermitian := coordDeficit_isHermitian hW.psd.isHermitian
  let uV : Fin 4 → ℂ := fun | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0
  let vV : Fin 4 → ℂ := fun | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0
  let wV : Fin 4 → ℂ := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
  have hper4 : permanent E = (p1S4List.map (permWeight E)).sum := by
    rw [← sum_permWeight_eq_permanent, p1_sum_perm4]
  have hcf4 : ∀ i j : Fin 4, coordFourier 4 E i j =
      (p1S4List.map fun g => if g j = i then permWeight E g else 0).sum := fun i j => by
    rw [coordFourier_apply, p1_sum_perm4]
  let guu : ℂ := star uV ⬝ᵥ (N *ᵥ uV)
  let gvu : ℂ := star vV ⬝ᵥ (N *ᵥ uV)
  let gwu : ℂ := star wV ⬝ᵥ (N *ᵥ uV)
  let gvv : ℂ := star vV ⬝ᵥ (N *ᵥ vV)
  let gww : ℂ := star wV ⬝ᵥ (N *ᵥ wV)
  let gvw : ℂ := star vV ⬝ᵥ (N *ᵥ wV)
  have hguu : guu = ip4 pC pC + 2 * (P * star P) := by
    simp only [guu, uV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      pC, hip4_phi, P, a0, b0, a1, b1, star_add, star_mul', star_zero, star_one]
    ring
  have hgvu : gvu = ip4 pJC pC := by
    simp only [gvu, uV, vV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      pC, pJC, hip4_phi, a0, b0, a1, b1, star_neg, star_zero, star_one]
    ring
  have hgwu : gwu = -star (ip4 pCJ pC) := by
    simp only [gwu, uV, wV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      pC, pCJ, hip4_phi, a0, b0, a1, b1, star_add, star_neg, star_mul', star_star, star_zero,
      star_one, star_ofReal_c]
    ring
  have hgvv : gvv = guu + 4 * ((h : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2)) + 2 * (h : ℂ) * (K01 + star K01) := by
    simp only [gvv, guu, uV, vV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      K01, a0, b0, a1, b1, star_add, star_neg, star_mul', star_star, star_zero, star_one,
      star_ofReal_c]
    ring
  have hgww : gww = guu + 4 * ((t : ℂ) ^ 2 * (1 + (h : ℂ) ^ 2)) + 2 * (t : ℂ) * (Ct01 + star Ct01) := by
    simp only [gww, guu, uV, wV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      Ct01, a0, b0, a1, b1, star_add, star_neg, star_mul', star_star, star_zero, star_one,
      star_ofReal_c]
    ring
  have hgvw : gvw = -ip4 pJCJ pC - 2 * P * star detC := by
    simp only [gvw, vV, wV, N, coordDeficit, dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_four,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4,
      p1S4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, hW.diag_one, hE01, hE10, hE23, hE32, hE20, hE30, hE21, hE31,
      pC, pJCJ, hip4_phi, P, detC, a0, b0, a1, b1, star_sub, star_neg, star_mul', star_zero,
      star_one]
    ring
  have hdiff_JC : ip4 pC pC - ip4 pJC pJC = 2 * (h : ℂ) * (K01 + star K01) := by
    simp only [pC, pJC, hip4_phi, K01, a0, b0, a1, b1, star_add, star_neg, star_mul', star_star,
      star_ofReal_c]
    ring
  have hdiff_CJ : ip4 pC pC - ip4 pCJ pCJ = 2 * (t : ℂ) * (Ct01 + star Ct01) := by
    simp only [pC, pCJ, hip4_phi, Ct01, a0, b0, a1, b1, star_add, star_neg, star_mul', star_star,
      star_ofReal_c]
    ring
  let q : ℝ := guu.re
  have hq_eq : q = (ip4 pC pC).re + 2 * ‖P‖ ^ 2 := by
    simp only [q, hguu, mul_star_self_eq_ofReal_norm_sq, Complex.add_re, re_two_mul_c,
      Complex.ofReal_re]
  have hq_nn : 0 ≤ q := by linarith only [hq_eq, hip4_self_nn pC, sq_nonneg ‖P‖]
  -- Normalized Schur complement bounds
  let D : ℝ := (1 + h) * (1 + t)
  have hD_pos : 0 < D := by positivity
  have hAB_pC : (ip4 pC pC).re ≤ D * s := hphi_norm_le a0 b0 a1 b1
  have hAB_pJC : (ip4 pJC pJC).re ≤ D * s := by
    simpa [norm_neg] using hphi_norm_le a0 b0 (-a1) (-b1)
  have hAB_pCJ : (ip4 pCJ pCJ).re ≤ D * s := by
    simpa [norm_neg] using hphi_norm_le a0 (-b0) a1 (-b1)
  have hAB_pJCJ : (ip4 pJCJ pJCJ).re ≤ D * s := by
    simpa [norm_neg] using hphi_norm_le a0 (-b0) (-a1) b1
  -- Monotonicity lower bounds for normalized S_vv, S_ww, |S_vw|
  have hmono_h : 14 / 45 * D ≤ 4 * h * (h * (1 + t ^ 2) - (1 + t) * s) := by
    have h1 : 1 / 3 ≤ h / (1 + h) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hh0])]; linarith only [hh_half]
    have h2 : 13 / 15 ≤ (1 + t ^ 2) / (1 + t) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [ht0])]
      nlinarith only [ht_gt, sq_nonneg (t - 2 / 3)]
    have h3 : 7 / 30 ≤ h * ((1 + t ^ 2) / (1 + t)) - s := by nlinarith only [hh_half, h2, hs_le]
    have hprod : 14 / 45 ≤ 4 * (h / (1 + h)) * (h * ((1 + t ^ 2) / (1 + t)) - s) := by
      nlinarith only [h1, h3]
    have h4 : 4 * (h / (1 + h)) * (h * ((1 + t ^ 2) / (1 + t)) - s) * D =
        4 * h * (h * (1 + t ^ 2) - (1 + t) * s) := by
      have hne1 : 1 + h ≠ 0 := by linarith only [hh0]
      have hne2 : 1 + t ≠ 0 := by linarith only [ht0]
      simp only [D]; field_simp [hne1, hne2]
    nlinarith only [hprod, h4, hD_pos]
  have hmono_t : 128 / 225 * D ≤ 4 * t * (t * (1 + h ^ 2) - (1 + h) * s) := by
    have h1 : 2 / 5 ≤ t / (1 + t) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [ht0])]; linarith only [ht_gt]
    have h2 : 5 / 6 ≤ (1 + h ^ 2) / (1 + h) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hh0])]
      nlinarith only [hh_half, sq_nonneg (h - 1 / 2)]
    have h3 : 16 / 45 ≤ t * ((1 + h ^ 2) / (1 + h)) - s := by nlinarith only [ht_gt, h2, hs_le]
    have hprod : 128 / 225 ≤ 4 * (t / (1 + t)) * (t * ((1 + h ^ 2) / (1 + h)) - s) := by
      nlinarith only [h1, h3]
    have h4 : 4 * (t / (1 + t)) * (t * ((1 + h ^ 2) / (1 + h)) - s) * D =
        4 * t * (t * (1 + h ^ 2) - (1 + h) * s) := by
      have hne1 : 1 + h ≠ 0 := by linarith only [hh0]
      have hne2 : 1 + t ≠ 0 := by linarith only [ht0]
      simp only [D]; field_simp [hne1, hne2]
    nlinarith only [hprod, h4, hD_pos]
  have hmono_vw : 2 * D * s + s ^ 2 / 2 ≤ 51 / 125 * D := by
    have hD_ge : 5 / 2 ≤ D := by simp only [D]; nlinarith only [hh_half, ht_gt]
    nlinarith only [hD_ge, hs_nn, hs_le]
  -- Prove N.PosSemidef for any test vector y : Fin 4 → ℂ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN_herm fun y => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hN_herm y).symm⟩
  let shift : ℂ := -((y 2 + y 3) / 2)
  let x : Fin 4 → ℂ := y + fun _ => shift
  rw [← quadForm_coordDeficit_shift E y shift]
  change 0 ≤ (star x ⬝ᵥ (N *ᵥ x)).re
  let lu : ℂ := (x 0 + x 1) / 2
  let lv : ℂ := (x 0 - x 1) / 2
  let lw : ℂ := x 2
  have hx_decomp : x = fun i => lu * uV i + lv * vV i + lw * wV i := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · simp [uV, vV, wV, lu, lv, lw]; ring
    · simp [uV, vV, wV, lu, lv, lw]; ring
    · simp [uV, vV, wV, lu, lv, lw]
    · simp only [uV, vV, wV, lu, lv, lw, mul_zero, add_zero, mul_neg,
        mul_one, x, shift, Pi.add_apply]
      ring
  -- Hermitian symmetry of bilinear forms on uV, vV, wV
  have hbilin_symm : ∀ a b : Fin 4 → ℂ, star a ⬝ᵥ (N *ᵥ b) = star (star b ⬝ᵥ (N *ᵥ a)) := by
    intro a b
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (N i j) = N j i := by
      have h := congr_fun (congr_fun hN_herm.eq j) i
      simpa [Matrix.conjTranspose_apply] using h
    rw [hij]; ring
  have hquad3 : star x ⬝ᵥ (N *ᵥ x) =
      star lu * guu * lu + star lv * gvu * lu + star lu * star gvu * lv +
      star lw * gwu * lu + star lu * star gwu * lw +
      star lv * gvv * lv + star lw * gww * lw +
      star lv * gvw * lw + star lw * star gvw * lv := by
    have hguv : star uV ⬝ᵥ (N *ᵥ vV) = star gvu := hbilin_symm uV vV
    have hguw : star uV ⬝ᵥ (N *ᵥ wV) = star gwu := hbilin_symm uV wV
    have hgwv : star wV ⬝ᵥ (N *ᵥ vV) = star gvw := hbilin_symm wV vV
    have hx_vec : x = lu • uV + lv • vV + lw • wV := by
      rw [hx_decomp]; ext i; simp
    rw [hx_vec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hguv, hguw, hgwv]
    change lu * (star lu * guu + star lv * gvu + star lw * gwu) +
      lv * (star lu * star gvu + star lv * gvv + star lw * star gvw) +
      lw * (star lu * star gwu + star lv * gvw + star lw * gww) = _
    ring
  -- Helper: given real bounds Svv ≥ 14/45*D, Sww ≥ 128/225*D, ‖Svw‖ ≤ 51/125*D,
  -- Svv*‖lv‖² + 2*Re(star lv * Svw * lw) + Sww*‖lw‖² ≥ 0
  have h2x2_psd : ∀ (Svv Sww : ℝ) (Svw : ℂ),
      14 / 45 * D ≤ Svv → 128 / 225 * D ≤ Sww → ‖Svw‖ ≤ 51 / 125 * D →
      0 ≤ Svv * ‖lv‖ ^ 2 + 2 * (star lv * Svw * lw).re + Sww * ‖lw‖ ^ 2 := by
    intro Svv Sww Svw hvv hww hvw
    have hSvv_pos : 0 < Svv := by linarith only [hvv, hD_pos]
    have hdet_pos : 0 ≤ Svv * Sww - ‖Svw‖ ^ 2 := by
      have h1 : (14 / 45 * D) * (128 / 225 * D) ≤ Svv * Sww := by
        nlinarith only [hvv, hww, hD_pos]
      have h2 : ‖Svw‖ ^ 2 ≤ (51 / 125 * D) ^ 2 := by
        nlinarith only [hvw, norm_nonneg Svw, hD_pos]
      nlinarith only [h1, h2, sq_nonneg D]
    have hcr : -(‖Svw‖ * ‖lv‖ * ‖lw‖) ≤ (star lv * Svw * lw).re := by
      have hn : ‖star lv * Svw * lw‖ = ‖Svw‖ * ‖lv‖ * ‖lw‖ := by
        simp only [norm_mul, norm_star]; ring
      linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (star lv * Svw * lw))]
    have hprod : 0 ≤ Svv * (Svv * ‖lv‖ ^ 2 - 2 * ‖Svw‖ * ‖lv‖ * ‖lw‖ + Sww * ‖lw‖ ^ 2) := by
      nlinarith only [hdet_pos, sq_nonneg (Svv * ‖lv‖ - ‖Svw‖ * ‖lw‖), sq_nonneg ‖lw‖]
    nlinarith only [hSvv_pos, hprod, hcr]
  have hguu_im : guu.im = 0 := isHermitian_quadForm_im_zero hN_herm uV
  have hgvv_im : gvv.im = 0 := isHermitian_quadForm_im_zero hN_herm vV
  have hgww_im : gww.im = 0 := isHermitian_quadForm_im_zero hN_herm wV
  have hguu_eq : guu = (q : ℂ) := Complex.ext rfl hguu_im
  have hgvv_eq : gvv = ((gvv.re : ℝ) : ℂ) := Complex.ext rfl hgvv_im
  have hgww_eq : gww = ((gww.re : ℝ) : ℂ) := Complex.ext rfl hgww_im
  have hK01_lb : -((1 + t) * s / 2) ≤ K01.re := by
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm K01)]
  have hCt01_lb : -((1 + h) * s / 2) ≤ Ct01.re := by
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm Ct01)]
  have hgvv_re : gvv.re = q + 4 * h ^ 2 * (1 + t ^ 2) + 4 * h * K01.re := by
    have h1 : ((h : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2)).re = h ^ 2 * (1 + t ^ 2) := by norm_cast
    have h2 : (2 * (h : ℂ) * (K01 + star K01)).re = 4 * h * K01.re := by
      have : 2 * (h : ℂ) * (K01 + star K01) = ((4 * h * K01.re : ℝ) : ℂ) := by
        rw [add_star_c K01]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hgvv]
    simp only [Complex.add_re, re_four_mul_c, h1, h2, q]; ring
  have hgww_re : gww.re = q + 4 * t ^ 2 * (1 + h ^ 2) + 4 * t * Ct01.re := by
    have h1 : ((t : ℂ) ^ 2 * (1 + (h : ℂ) ^ 2)).re = t ^ 2 * (1 + h ^ 2) := by norm_cast
    have h2 : (2 * (t : ℂ) * (Ct01 + star Ct01)).re = 4 * t * Ct01.re := by
      have : 2 * (t : ℂ) * (Ct01 + star Ct01) = ((4 * t * Ct01.re : ℝ) : ℂ) := by
        rw [add_star_c Ct01]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hgww]
    simp only [Complex.add_re, re_four_mul_c, h1, h2, q]; ring
  have hdiff_JC_re : (ip4 pC pC).re - (ip4 pJC pJC).re = 4 * h * K01.re := by
    have hc : 2 * (h : ℂ) * (K01 + star K01) = ((4 * h * K01.re : ℝ) : ℂ) := by
      rw [add_star_c K01]; push_cast; ring
    have hre := congrArg Complex.re hdiff_JC
    rw [hc, Complex.ofReal_re, Complex.sub_re] at hre
    exact hre
  have hdiff_CJ_re : (ip4 pC pC).re - (ip4 pCJ pCJ).re = 4 * t * Ct01.re := by
    have hc : 2 * (t : ℂ) * (Ct01 + star Ct01) = ((4 * t * Ct01.re : ℝ) : ℂ) := by
      rw [add_star_c Ct01]; push_cast; ring
    have hre := congrArg Complex.re hdiff_CJ
    rw [hc, Complex.ofReal_re, Complex.sub_re] at hre
    exact hre
  by_cases hq0 : q = 0
  · -- Zero pivot q = 0 ⇒ pC = 0 and P = 0 ⇒ gvu = gwu = 0
    have hpC0 : (ip4 pC pC).re = 0 := by linarith only [hq0, hq_eq, hip4_self_nn pC, sq_nonneg ‖P‖]
    have hgvu0 : gvu = 0 := by
      have hcs := hip4_cs pJC pC
      rw [hpC0, mul_zero] at hcs
      rw [hgvu]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have hgwu0 : gwu = 0 := by
      have hcs := hip4_cs pCJ pC
      rw [hpC0, mul_zero] at hcs
      have h0 : ip4 pCJ pC = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
      rw [hgwu, h0, star_zero, neg_zero]
    rw [hquad3, hguu_eq, hq0, hgvu0, hgwu0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add, star_zero]
    have hre : (star lv * gvv * lv + star lw * gww * lw +
        star lv * gvw * lw + star lw * star gvw * lv).re =
        gvv.re * ‖lv‖ ^ 2 + 2 * (star lv * gvw * lw).re + gww.re * ‖lw‖ ^ 2 := by
      have hEq : star lv * gvv * lv + star lw * gww * lw +
          star lv * gvw * lw + star lw * star gvw * lv =
          ((gvv.re * ‖lv‖ ^ 2 + gww.re * ‖lw‖ ^ 2 : ℝ) : ℂ) +
          (star lv * gvw * lw + star (star lv * gvw * lw)) := by
        conv_lhs => rw [hgvv_eq, hgww_eq]
        push_cast
        simp only [← star_mul_self_eq_norm_sq, star_mul', star_star]; ring
      rw [hEq]
      simp only [Complex.add_re, Complex.ofReal_re, re_star_c]; ring
    rw [hre]
    have hvv_ge : 14 / 45 * D ≤ gvv.re := by
      have h1 : 4 * h * (h * (1 + t ^ 2) - (1 + t) * s) ≤ gvv.re := by
        have hnn : 0 ≤ h * ((1 + t) * s) := mul_nonneg hh0 (mul_nonneg (by linarith only [ht0]) hs_nn)
        rw [hgvv_re, hq0]; nlinarith only [hK01_lb, hh0, hnn]
      linarith only [h1, hmono_h]
    have hww_ge : 128 / 225 * D ≤ gww.re := by
      have h1 : 4 * t * (t * (1 + h ^ 2) - (1 + h) * s) ≤ gww.re := by
        have hnn : 0 ≤ t * ((1 + h) * s) := mul_nonneg ht0 (mul_nonneg (by linarith only [hh0]) hs_nn)
        rw [hgww_re, hq0]; nlinarith only [hCt01_lb, ht0, hnn]
      linarith only [h1, hmono_t]
    have hvw_le : ‖gvw‖ ≤ 51 / 125 * D := by
      have h1 : ‖gvw‖ ≤ ‖ip4 pJCJ pC‖ + 2 * ‖P‖ * ‖detC‖ := by
        rw [hgvw]
        calc
          ‖-ip4 pJCJ pC - 2 * P * star detC‖ ≤ ‖-ip4 pJCJ pC‖ + ‖2 * P * star detC‖ :=
            norm_sub_le _ _
          _ = ‖ip4 pJCJ pC‖ + 2 * ‖P‖ * ‖detC‖ := by
            simp only [norm_neg, norm_mul, norm_star]; norm_num
      have h2 : ‖ip4 pJCJ pC‖ = 0 := by
        have hcs := hip4_cs pJCJ pC
        rw [hpC0, mul_zero] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      have h3 : 2 * ‖P‖ * ‖detC‖ ≤ s ^ 2 / 2 := by
        nlinarith only [hP_le, hdetC_le, norm_nonneg P, norm_nonneg detC]
      linarith only [h1, h2, h3, hmono_vw, mul_nonneg hD_pos.le hs_nn]
    exact h2x2_psd gvv.re gww.re gvw hvv_ge hww_ge hvw_le
  · -- Positive pivot q > 0: complete the square in lu
    have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hq_cne : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq_pos
    let Svv : ℝ := gvv.re - ‖gvu‖ ^ 2 / q
    let Sww : ℝ := gww.re - ‖gwu‖ ^ 2 / q
    let Svw : ℂ := gvw - gvu * star gwu / (q : ℂ)
    let lu' : ℂ := lu + (star gvu * lv + star gwu * lw) / (q : ℂ)
    have hdecomp : star x ⬝ᵥ (N *ᵥ x) =
        ((q * ‖lu'‖ ^ 2 + Svv * ‖lv‖ ^ 2 + Sww * ‖lw‖ ^ 2 : ℝ) : ℂ) +
        (star lv * Svw * lw + star (star lv * Svw * lw)) := by
      rw [hquad3, hguu_eq, hgvv_eq, hgww_eq]
      simp only [Svv, Sww, Svw, lu']
      push_cast
      have hlu' : ((‖lu + (star gvu * lv + star gwu * lw) / (q : ℂ)‖ : ℂ) ^ 2) =
          star (lu + (star gvu * lv + star gwu * lw) / (q : ℂ)) *
          (lu + (star gvu * lv + star gwu * lw) / (q : ℂ)) :=
        (star_mul_self_eq_norm_sq _).symm
      rw [hlu']
      simp only [← star_mul_self_eq_norm_sq, star_add, star_sub, star_div₀, star_mul', star_star,
        star_ofReal_c]
      field_simp [hq_cne]
      ring
    rw [hdecomp]
    have hre : (((q * ‖lu'‖ ^ 2 + Svv * ‖lv‖ ^ 2 + Sww * ‖lw‖ ^ 2 : ℝ) : ℂ) +
        (star lv * Svw * lw + star (star lv * Svw * lw))).re =
        q * ‖lu'‖ ^ 2 + (Svv * ‖lv‖ ^ 2 + 2 * (star lv * Svw * lw).re + Sww * ‖lw‖ ^ 2) := by
      simp only [Complex.add_re, Complex.ofReal_re, re_star_c]; ring
    rw [hre]
    have hSvv_ge : 14 / 45 * D ≤ Svv := by
      have hcs : ‖gvu‖ ^ 2 ≤ (ip4 pJC pJC).re * (ip4 pC pC).re := by
        rw [hgvu]; exact hip4_cs pJC pC
      have hfrac : ‖gvu‖ ^ 2 / q ≤ (ip4 pJC pJC).re := by
        rw [div_le_iff₀ hq_pos]
        have h1 : (ip4 pC pC).re ≤ q := by linarith only [hq_eq, sq_nonneg ‖P‖]
        nlinarith only [hcs, h1, hip4_self_nn pJC]
      have h1 : 4 * h * (h * (1 + t ^ 2) - (1 + t) * s) ≤ Svv := by
        simp only [Svv]; rw [hgvv_re]
        have h2 : q - (ip4 pJC pJC).re = 4 * h * K01.re + 2 * ‖P‖ ^ 2 := by
          linarith only [hq_eq, hdiff_JC_re]
        nlinarith only [hfrac, h2, hK01_lb, hh0, sq_nonneg ‖P‖]
      linarith only [h1, hmono_h]
    have hSww_ge : 128 / 225 * D ≤ Sww := by
      have hcs : ‖gwu‖ ^ 2 ≤ (ip4 pCJ pCJ).re * (ip4 pC pC).re := by
        rw [hgwu, norm_neg, norm_star]; exact hip4_cs pCJ pC
      have hfrac : ‖gwu‖ ^ 2 / q ≤ (ip4 pCJ pCJ).re := by
        rw [div_le_iff₀ hq_pos]
        have h1 : (ip4 pC pC).re ≤ q := by linarith only [hq_eq, sq_nonneg ‖P‖]
        nlinarith only [hcs, h1, hip4_self_nn pCJ]
      have h1 : 4 * t * (t * (1 + h ^ 2) - (1 + h) * s) ≤ Sww := by
        simp only [Sww]; rw [hgww_re]
        have h2 : q - (ip4 pCJ pCJ).re = 4 * t * Ct01.re + 2 * ‖P‖ ^ 2 := by
          linarith only [hq_eq, hdiff_CJ_re]
        nlinarith only [hfrac, h2, hCt01_lb, ht0, sq_nonneg ‖P‖]
      linarith only [h1, hmono_t]
    have hSvw_le : ‖Svw‖ ≤ 51 / 125 * D := by
      have h1 : ‖Svw‖ ≤ ‖ip4 pJCJ pC‖ + 2 * ‖P‖ * ‖detC‖ + ‖gvu‖ * ‖gwu‖ / q := by
        simp only [Svw, hgvw]
        have ha := norm_sub_le (-ip4 pJCJ pC - 2 * P * star detC) (gvu * star gwu / (q : ℂ))
        have hb := norm_sub_le (-ip4 pJCJ pC) (2 * P * star detC)
        have hc : ‖-ip4 pJCJ pC‖ = ‖ip4 pJCJ pC‖ := norm_neg _
        have hd : ‖2 * P * star detC‖ = 2 * ‖P‖ * ‖detC‖ := by
          simp only [norm_mul, norm_star]; norm_num
        have he : ‖gvu * star gwu / (q : ℂ)‖ = ‖gvu‖ * ‖gwu‖ / q := by
          rw [norm_div, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hq_pos.le]
        linarith only [ha, hb, hc, hd, he]
      have h2 : ‖ip4 pJCJ pC‖ ≤ D * s := by
        have hcs := hip4_cs pJCJ pC
        have hsq : ‖ip4 pJCJ pC‖ ^ 2 ≤ (D * s) ^ 2 := by
          nlinarith only [hcs, hAB_pJCJ, hAB_pC, hip4_self_nn pJCJ, hip4_self_nn pC]
        exact le_of_sq_le_sq hsq (mul_nonneg hD_pos.le hs_nn)
      have h3 : ‖gvu‖ * ‖gwu‖ / q ≤ D * s := by
        rw [div_le_iff₀ hq_pos]
        have hcs1 : ‖gvu‖ ^ 2 ≤ (ip4 pJC pJC).re * (ip4 pC pC).re := by
          rw [hgvu]; exact hip4_cs pJC pC
        have hcs2 : ‖gwu‖ ^ 2 ≤ (ip4 pCJ pCJ).re * (ip4 pC pC).re := by
          rw [hgwu, norm_neg, norm_star]; exact hip4_cs pCJ pC
        have hprod_sq : (‖gvu‖ * ‖gwu‖) ^ 2 ≤ (D * s * q) ^ 2 := by
          have hpc_le : (ip4 pC pC).re ≤ q := by linarith only [hq_eq, sq_nonneg ‖P‖]
          have h1 : (ip4 pJC pJC).re * (ip4 pCJ pCJ).re ≤ (D * s) ^ 2 := by
            nlinarith only [hAB_pJC, hAB_pCJ, hip4_self_nn pJC, hip4_self_nn pCJ]
          have h2 : (ip4 pC pC).re ^ 2 ≤ q ^ 2 := by nlinarith only [hpc_le, hip4_self_nn pC]
          have h3 : (‖gvu‖ * ‖gwu‖) ^ 2 = ‖gvu‖ ^ 2 * ‖gwu‖ ^ 2 := by ring
          rw [h3]
          have h4 : ‖gvu‖ ^ 2 * ‖gwu‖ ^ 2 ≤
              ((ip4 pJC pJC).re * (ip4 pCJ pCJ).re) * (ip4 pC pC).re ^ 2 := by
            nlinarith only [hcs1, hcs2, sq_nonneg ‖gvu‖, sq_nonneg ‖gwu‖,
              mul_nonneg (hip4_self_nn pJC) (hip4_self_nn pC),
              mul_nonneg (hip4_self_nn pCJ) (hip4_self_nn pC)]
          nlinarith only [h4, h1, h2, sq_nonneg (D * s), sq_nonneg (ip4 pC pC).re]
        exact le_of_sq_le_sq hprod_sq (mul_nonneg (mul_nonneg hD_pos.le hs_nn) hq_pos.le)
      have h4 : 2 * ‖P‖ * ‖detC‖ ≤ s ^ 2 / 2 := by
        nlinarith only [hP_le, hdetC_le, norm_nonneg P, norm_nonneg detC]
      linarith only [h1, h2, h3, h4, hmono_vw]
    have h22 := h2x2_psd Svv Sww Svw hSvv_ge hSww_ge hSvw_le
    nlinarith only [h22, mul_nonneg hq_pos.le (sq_nonneg ‖lu'‖)]

/-- **Piece 1 (gauged on `{0,1}|{2,3}`)**: handles both `h ≤ 1/2` and `h ≥ 1/2`. -/
private lemma piece1_of_cut01 {E : MatN 4} (hW : IsW4 E) (hcut : cut01 E ≤ 1 / 5) :
    (coordDeficit 4 E).PosSemidef := by
  obtain ⟨u01, hu01_u, hu01_mul⟩ := exists_unit_phase_mul_eq_norm (E 0 1)
  obtain ⟨u23, hu23_u, hu23_mul⟩ := exists_unit_phase_mul_eq_norm (E 2 3)
  let d : Fin 4 → ℂ := fun | 0 => u01 | 1 => 1 | 2 => u23 | 3 => 1
  have hd : ∀ i, star (d i) * d i = 1 := fun i => by
    fin_cases i
    · exact hu01_u
    · simp [d]
    · exact hu23_u
    · simp [d]
  let E1 : MatN 4 := Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ
  have hW1 : IsW4 E1 := hW.diagGauge d hd
  have hE1_entry : ∀ i j : Fin 4, E1 i j = d i * E i j * star (d j) := fun i j => by
    have hda : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
      ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
    simp [E1, hda, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hnorm_d : ∀ i : Fin 4, ‖d i‖ = 1 := fun i => by
    have hc : ((‖d i‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← star_mul_self_eq_ofReal_norm_sq, hd i]
    have hr : ‖d i‖ ^ 2 = 1 := by exact_mod_cast hc
    nlinarith [norm_nonneg (d i)]
  have hcut1 : cut01 E1 = cut01 E := by
    simp only [cut01, cut22, hE1_entry, norm_mul, Complex.star_def, Complex.norm_conj, hnorm_d,
      one_mul, mul_one]
  rw [← coordDeficit_diagGauge E d hd]
  change (coordDeficit 4 E1).PosSemidef
  have hE1_01 : E1 0 1 = (‖E 0 1‖ : ℂ) := by
    rw [hE1_entry]; simp [d, hu01_mul]
  have hE1_23 : E1 2 3 = (‖E 2 3‖ : ℂ) := by
    rw [hE1_entry]; simp [d, hu23_mul]
  have hh0 : 0 ≤ ‖E 0 1‖ := norm_nonneg _
  have hh1 : ‖E 0 1‖ ≤ 1 := norm_entry_le_one hW.psd hW.diag_one 0 1
  have ht0 : 0 ≤ ‖E 2 3‖ := norm_nonneg _
  have ht1 : ‖E 2 3‖ ≤ 1 := norm_entry_le_one hW.psd hW.diag_one 2 3
  by_cases hle : ‖E 0 1‖ ≤ ‖E 2 3‖
  · by_cases hhalf : ‖E 0 1‖ ≤ 1 / 2
    · exact piece1_subcase_small_h hW1 hh0 hhalf ht0 ht1 hE1_01 hE1_23 (hcut1.symm ▸ hcut)
    · exact piece1_subcase_large_h hW1 (le_of_not_ge hhalf) hle ht1 hE1_01 hE1_23 (hcut1.symm ▸ hcut)
  · -- Swap pairs {0,1} ↔ {2,3} so the smaller internal edge is first
    let σ : PermN 4 := Equiv.swap 0 2 * Equiv.swap 1 3
    let E2 : MatN 4 := E1.submatrix σ σ
    have hW2 : IsW4 E2 := hW1.submatrix σ
    have hE2_01 : E2 0 1 = (‖E 2 3‖ : ℂ) := by
      change E1 (σ 0) (σ 1) = _
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 3 := by decide
      rw [h0, h1, hE1_23]
    have hE2_23 : E2 2 3 = (‖E 0 1‖ : ℂ) := by
      change E1 (σ 2) (σ 3) = _
      have h2 : σ 2 = 0 := by decide
      have h3 : σ 3 = 1 := by decide
      rw [h2, h3, hE1_01]
    have hcut2 : cut01 E2 = cut01 E1 := by
      have hst : ∀ a b : Fin 4, ‖E1 a b‖ = ‖E1 b a‖ := fun a b => by
        have h := congr_fun (congr_fun hW1.psd.isHermitian.eq b) a
        have hba : E1 b a = star (E1 a b) := by simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hba, Complex.star_def, Complex.norm_conj]
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 3 := by decide
      have h2 : σ 2 = 0 := by decide
      have h3 : σ 3 = 1 := by decide
      simp only [cut01, cut22, E2, Matrix.submatrix_apply, h0, h1, h2, h3]
      rw [hst 2 0, hst 2 1, hst 3 0, hst 3 1]
      ring
    have hN2 : (coordDeficit 4 E2).PosSemidef := by
      by_cases hhalf : ‖E 2 3‖ ≤ 1 / 2
      · exact piece1_subcase_small_h hW2 ht0 hhalf hh0 hh1 hE2_01 hE2_23
          (by rw [hcut2, hcut1]; exact hcut)
      · exact piece1_subcase_large_h hW2 (le_of_not_ge hhalf) (le_of_not_ge hle) hh1 hE2_01 hE2_23
          (by rw [hcut2, hcut1]; exact hcut)
    rw [coordDeficit_submatrix] at hN2
    have hback : coordDeficit 4 E1 = ((coordDeficit 4 E1).submatrix σ σ).submatrix σ.symm σ.symm := by
      ext i j; simp
    rw [hback]
    exact hN2.submatrix σ.symm

/-- **Piece 1 (Full)**: If any of the three `2+2` balanced cuts is `≤ 1/5`, then `N(E) ⪰ 0`. -/
theorem piece1_coordDeficit_posSemidef {E : MatN 4} (hW : IsW4 E)
    (hcut : cut01 E ≤ 1 / 5 ∨ cut02 E ≤ 1 / 5 ∨ cut03 E ≤ 1 / 5) :
    (coordDeficit 4 E).PosSemidef := by
  rcases hcut with h1 | h2 | h3
  · exact piece1_of_cut01 hW h1
  · let σ : PermN 4 := Equiv.swap 1 2
    have hW' : IsW4 (E.submatrix σ σ) := hW.submatrix σ
    have hc' : cut01 (E.submatrix σ σ) = cut02 E := by
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 1 := by decide
      have h3 : σ 3 = 3 := by decide
      simp only [cut01, cut02, cut22, Matrix.submatrix_apply, h0, h1, h2, h3]
    have hN' : (coordDeficit 4 (E.submatrix σ σ)).PosSemidef :=
      piece1_of_cut01 hW' (hc'.symm ▸ h2)
    rw [coordDeficit_submatrix] at hN'
    have hback : coordDeficit 4 E = ((coordDeficit 4 E).submatrix σ σ).submatrix σ.symm σ.symm := by
      ext i j; simp
    rw [hback]
    exact hN'.submatrix σ.symm
  · let σ : PermN 4 := Equiv.swap 1 3
    have hW' : IsW4 (E.submatrix σ σ) := hW.submatrix σ
    have hc' : cut01 (E.submatrix σ σ) = cut03 E := by
      have h0 : σ 0 = 0 := by decide
      have h1 : σ 1 = 3 := by decide
      have h2 : σ 2 = 2 := by decide
      have h3 : σ 3 = 1 := by decide
      simp only [cut01, cut03, cut22, Matrix.submatrix_apply, h0, h1, h2, h3]
      ring
    have hN' : (coordDeficit 4 (E.submatrix σ σ)).PosSemidef :=
      piece1_of_cut01 hW' (hc'.symm ▸ h3)
    rw [coordDeficit_submatrix] at hN'
    have hback : coordDeficit 4 E = ((coordDeficit 4 E).submatrix σ σ).submatrix σ.symm σ.symm := by
      ext i j; simp
    rw [hback]
    exact hN'.submatrix σ.symm

end LiebSolvable
