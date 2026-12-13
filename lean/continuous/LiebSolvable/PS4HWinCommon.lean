module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.PS4Analytic
public import LiebSolvable.PS4Closure

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-!
# PS4HWinCommon: Coordinate Deficit, Symmetries, and Window `W_4` Invariants

Shared definitions and elementary symmetry reductions for closing the singular spectral window
`W_4` of `P(S_4)` (`hasPropertyP_S4_of_std31_window` in `PS4Closure.lean`).
-/

lemma coordRep_apply {n : ℕ} (g : PermN n) (i j : Fin n) :
    coordRep n g i j = if g j = i then 1 else 0 := rfl

lemma sum_permWeight_eq_permanent {n : ℕ} (A : MatN n) :
    ∑ g : PermN n, permWeight A g = permanent A := by
  unfold permanent permWeight
  refine Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The coordinate Fourier matrix `F(E) = ∑_{g ∈ S_n} f_E(g) P_g`. -/
def coordFourier (n : ℕ) (E : MatN n) : MatN n :=
  ∑ g : PermN n, permWeight E g • coordRep n g

/-- The coordinate permanental deficit matrix `N(E) = per(E) I - F(E)`. -/
def coordDeficit (n : ℕ) (E : MatN n) : MatN n :=
  permanent E • 1 - coordFourier n E

/-- Entrywise formula for `coordFourier n E`. -/
lemma coordFourier_apply {n : ℕ} (E : MatN n) (i j : Fin n) :
    coordFourier n E i j = ∑ g : PermN n, if g j = i then permWeight E g else 0 := by
  simp only [coordFourier, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coordRep_apply,
    mul_ite, mul_one, mul_zero]

/-- Conjugating `coordDeficit 4 E` by `v31` reproduces the `(3,1)` Fourier block deficit. -/
theorem std31_deficit_eq (E : MatN 4) :
    permanent E • 1 - fourierBlock std31Rep E = v31ᴴ * coordDeficit 4 E * v31 := by
  have h1 : v31ᴴ * (permanent E • (1 : MatN 4)) * v31 = permanent E • (1 : MatN 3) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, v31_orth]
  have h2 : v31ᴴ * coordFourier 4 E * v31 = fourierBlock std31Rep E := by
    simp only [coordFourier, fourierBlock, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun g _ => rfl
  rw [coordDeficit, Matrix.mul_sub, Matrix.sub_mul, h1, h2]

/-- Conjugating `coordDeficit 3 G` by `v21` reproduces the `(2,1)` Fourier block deficit. -/
theorem std21_deficit_eq (G : MatN 3) :
    permanent G • 1 - fourierBlock std21Rep G = v21ᴴ * coordDeficit 3 G * v21 := by
  have h1 : v21ᴴ * (permanent G • (1 : MatN 3)) * v21 = permanent G • (1 : MatN 2) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, v21_orth]
  have h2 : v21ᴴ * coordFourier 3 G * v21 = fourierBlock std21Rep G := by
    simp only [coordFourier, fourierBlock, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun g _ => rfl
  rw [coordDeficit, Matrix.mul_sub, Matrix.sub_mul, h1, h2]

lemma coordDeficit_mul_onesMat {n : ℕ} (E : MatN n) :
    coordDeficit n E * onesMat n = 0 := by
  simp only [coordDeficit, coordFourier, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sum_mul, coord_ones, ← Finset.sum_smul]
  rw [sum_permWeight_eq_permanent, sub_self]

lemma onesMat_mul_coordDeficit {n : ℕ} (E : MatN n) :
    onesMat n * coordDeficit n E = 0 := by
  simp only [coordDeficit, coordFourier, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_sum, ones_coord, ← Finset.sum_smul]
  rw [sum_permWeight_eq_permanent, sub_self]

/-- PSD of `coordDeficit 4 E` implies PSD of the `(3,1)` Fourier block deficit. -/
theorem std31_deficit_posSemidef_of_coordDeficit {E : MatN 4}
    (hN : (coordDeficit 4 E).PosSemidef) :
    (permanent E • 1 - fourierBlock std31Rep E).PosSemidef := by
  rw [std31_deficit_eq]
  exact hN.conjTranspose_mul_mul_same v31

/-- Conversely, PSD of the `(3,1)` Fourier block deficit implies PSD of `coordDeficit 4 E`. -/
theorem coordDeficit_posSemidef_of_std31 {E : MatN 4}
    (hD : (permanent E • 1 - fourierBlock std31Rep E).PosSemidef) :
    (coordDeficit 4 E).PosSemidef := by
  have hmul : v31 * (permanent E • 1 - fourierBlock std31Rep E) * v31ᴴ = coordDeficit 4 E := by
    rw [std31_deficit_eq]
    calc
      v31 * (v31ᴴ * coordDeficit 4 E * v31) * v31ᴴ
          = (v31 * v31ᴴ) * coordDeficit 4 E * (v31 * v31ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 - (1 / 4 : ℂ) • onesMat 4) * coordDeficit 4 E * (1 - (1 / 4 : ℂ) • onesMat 4) := by
            rw [v31_proj]
      _ = coordDeficit 4 E := by
            simp [Matrix.sub_mul, Matrix.mul_sub,
              onesMat_mul_coordDeficit, coordDeficit_mul_onesMat]
  rw [← hmul]
  exact hD.mul_mul_conjTranspose_same v31

lemma permWeight_inv_of_isHermitian {n : ℕ} {E : MatN n} (hE : E.IsHermitian) (g : PermN n) :
    permWeight E g⁻¹ = star (permWeight E g) := by
  unfold permWeight
  rw [star_prod]
  refine Fintype.prod_equiv g⁻¹ _ _ fun i => ?_
  have hij : star (E (g⁻¹ i) i) = E i (g⁻¹ i) := by
    have h := congr_fun (congr_fun hE.eq i) (g⁻¹ i)
    simpa [Matrix.conjTranspose_apply] using h
  rw [← hij]
  congr 1
  simp

lemma star_permanent_of_isHermitian {n : ℕ} {E : MatN n} (hE : E.IsHermitian) :
    star (permanent E) = permanent E := by
  rw [← sum_permWeight_eq_permanent, star_sum]
  refine Fintype.sum_equiv (Equiv.inv (PermN n)) _ _ fun g => ?_
  exact (permWeight_inv_of_isHermitian hE g).symm

theorem coordDeficit_isHermitian {n : ℕ} {E : MatN n} (hE : E.IsHermitian) :
    (coordDeficit n E).IsHermitian := by
  have hF : (coordFourier n E).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [coordFourier, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, coord_adj]
    refine Fintype.sum_equiv (Equiv.inv (PermN n)) _ _ fun g => ?_
    simp [permWeight_inv_of_isHermitian hE]
  have h1 : (permanent E • (1 : MatN n)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      star_permanent_of_isHermitian hE]
  exact h1.sub hF

lemma coordDeficit_mulVec_const {n : ℕ} (E : MatN n) (c : ℂ) :
    coordDeficit n E *ᵥ (fun _ => c) = 0 := by
  ext i
  simp only [mulVec, dotProduct, Pi.zero_apply]
  have hrow : ∑ j : Fin n, coordDeficit n E i j = 0 := by
    have h := congr_fun (congr_fun (coordDeficit_mul_onesMat E) i) i
    simpa [Matrix.mul_apply, onesMat] using h
  calc
    ∑ j : Fin n, coordDeficit n E i j * c = (∑ j : Fin n, coordDeficit n E i j) * c := by
      rw [Finset.sum_mul]
    _ = 0 := by rw [hrow, zero_mul]

lemma const_dotProduct_coordDeficit_mulVec {n : ℕ} (E : MatN n) (c : ℂ) (x : Fin n → ℂ) :
    (fun _ => c) ⬝ᵥ (coordDeficit n E *ᵥ x) = 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hcol : ∑ i : Fin n, coordDeficit n E i j = 0 := by
    have h := congr_fun (congr_fun (onesMat_mul_coordDeficit E) j) j
    simpa [Matrix.mul_apply, onesMat] using h
  calc
    ∑ i : Fin n, c * (coordDeficit n E i j * x j)
        = (∑ i : Fin n, coordDeficit n E i j) * (c * x j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hcol, zero_mul]

/-- Shifting a test vector by a constant vector leaves the quadratic form of `coordDeficit` unchanged. -/
theorem quadForm_coordDeficit_shift {n : ℕ} (E : MatN n) (x : Fin n → ℂ) (c : ℂ) :
    star (x + fun _ => c) ⬝ᵥ (coordDeficit n E *ᵥ (x + fun _ => c)) =
      star x ⬝ᵥ (coordDeficit n E *ᵥ x) := by
  rw [Matrix.mulVec_add, coordDeficit_mulVec_const, add_zero, star_add, add_dotProduct]
  have hc : star (fun _ : Fin n => c) = fun _ => star c := rfl
  rw [hc, const_dotProduct_coordDeficit_mulVec, add_zero]

/-- Entrywise conjugation of a matrix preserves PSD. -/
lemma posSemidef_map_star_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (M.map star).PosSemidef ↔ M.PosSemidef := by
  have hmapH : (M.map star).IsHermitian ↔ M.IsHermitian := by
    constructor <;> intro h <;> ext i j
    · have hij := congr_fun (congr_fun h i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at hij
      exact star_injective (by simpa [Matrix.conjTranspose_apply] using hij)
    · have hij := congr_fun (congr_fun h i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at hij ⊢
      exact congrArg star hij
  have hquad : ∀ x : ι → ℂ,
      star x ⬝ᵥ ((M.map star) *ᵥ x) = star (star (star x) ⬝ᵥ (M *ᵥ star x)) := by
    intro x
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
  constructor
  · intro hMs
    have hH : M.IsHermitian := hmapH.mp hMs.isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    have hx := hMs.dotProduct_mulVec_nonneg (star x)
    have hq : star (star x) ⬝ᵥ ((M.map star) *ᵥ star x) = star (star x ⬝ᵥ (M *ᵥ x)) := by
      simpa only [star_star] using hquad (star x)
    rw [hq] at hx
    have him := isHermitian_quadForm_im_zero hH x
    have hst : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
      rw [Complex.star_def, Complex.conj_eq_iff_im]; exact him
    rwa [hst] at hx
  · intro hM
    have hH : (M.map star).IsHermitian := hmapH.mpr hM.isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [hquad x]
    have hx := hM.dotProduct_mulVec_nonneg (star x)
    have him := isHermitian_quadForm_im_zero hM.isHermitian (star x)
    have hst : star (star (star x) ⬝ᵥ (M *ᵥ star x)) = star (star x) ⬝ᵥ (M *ᵥ star x) := by
      rw [Complex.star_def, Complex.conj_eq_iff_im]; exact him
    rwa [hst]

lemma permWeight_map_star {n : ℕ} (E : MatN n) (g : PermN n) :
    permWeight (E.map star) g = star (permWeight E g) := by
  simp [permWeight, star_prod]

lemma permanent_map_star {n : ℕ} (E : MatN n) :
    permanent (E.map star) = star (permanent E) := by
  simp [permanent, star_sum, star_prod]

theorem coordDeficit_map_star {n : ℕ} (E : MatN n) :
    coordDeficit n (E.map star) = (coordDeficit n E).map star := by
  ext i j
  simp only [coordDeficit, coordFourier_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, permanent_map_star, permWeight_map_star]
  by_cases hij : i = j <;> simp [hij, star_sub, star_sum, apply_ite star]

/-- Permuting indices conjugates `coordDeficit`. -/
lemma permWeight_submatrix {n : ℕ} (E : MatN n) (σ g : PermN n) :
    permWeight (E.submatrix σ σ) g = permWeight E (σ * g * σ⁻¹) := by
  unfold permWeight
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [Equiv.Perm.mul_apply]

theorem coordDeficit_submatrix {n : ℕ} (E : MatN n) (σ : PermN n) :
    coordDeficit n (E.submatrix σ σ) = (coordDeficit n E).submatrix σ σ := by
  ext i j
  simp only [coordDeficit, coordFourier_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.submatrix_apply, smul_eq_mul, permanent_congr_equiv]
  congr 1
  · simp [σ.injective.eq_iff]
  · refine Fintype.sum_equiv (Equiv.permCongr σ) _ _ fun g => ?_
    have heq : (σ * g * σ⁻¹) (σ j) = σ i ↔ g j = i := by
      simp [Equiv.Perm.mul_apply, σ.injective.eq_iff]
    have hcg : Equiv.permCongr σ g = σ * g * σ⁻¹ := by
      ext k; simp [Equiv.Perm.mul_apply]
    rw [hcg, permWeight_submatrix]
    by_cases h : g j = i
    · simp [h, heq.mpr h]
    · simp [h]

/-- Diagonal unitary gauging leaves `permWeight`, `permanent`, and `coordDeficit` invariant. -/
lemma permWeight_diagGauge {n : ℕ} (E : MatN n) (d : Fin n → ℂ)
    (hd : ∀ i, star (d i) * d i = 1) (g : PermN n) :
    permWeight (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ) g = permWeight E g := by
  have hentry : ∀ i j, (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ) i j =
      d i * E i j * star (d j) := by
    intro i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold permWeight
  simp_rw [hentry]
  calc
    ∏ i : Fin n, d i * E i (g i) * star (d (g i))
        = (∏ i : Fin n, d i) * (∏ i : Fin n, E i (g i)) * (∏ i : Fin n, star (d (g i))) := by
          simp only [Finset.prod_mul_distrib]
    _ = (∏ i : Fin n, star (d i) * d i) * (∏ i : Fin n, E i (g i)) := by
          have hre : ∏ i : Fin n, star (d (g i)) = ∏ i : Fin n, star (d i) :=
            Fintype.prod_equiv g _ _ fun _ => rfl
          rw [hre, Finset.prod_mul_distrib]
          ring
    _ = ∏ i : Fin n, E i (g i) := by
          have h1 : ∏ i : Fin n, star (d i) * d i = 1 :=
            Finset.prod_eq_one fun i _ => hd i
          rw [h1, one_mul]

theorem coordDeficit_diagGauge {n : ℕ} (E : MatN n) (d : Fin n → ℂ)
    (hd : ∀ i, star (d i) * d i = 1) :
    coordDeficit n (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ) = coordDeficit n E := by
  have hp : permanent (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ) = permanent E := by
    rw [← sum_permWeight_eq_permanent, ← sum_permWeight_eq_permanent]
    refine Finset.sum_congr rfl fun g _ => permWeight_diagGauge E d hd g
  ext i j
  simp only [coordDeficit, coordFourier_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hp]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g j = i
  · simp only [h, ite_true, permWeight_diagGauge E d hd g]
  · simp only [h, ite_false]

/-- Predicate for the singular spectral window `W_4`. -/
structure IsW4 (E : MatN 4) : Prop where
  psd : E.PosSemidef
  diag_one : ∀ i, E i i = 1
  det_zero : E.det = 0
  lam_gt_two : ∃ i, (2 : ℝ) < psd.isHermitian.eigenvalues i
  lam_lt_three : ∀ i, psd.isHermitian.eigenvalues i < (3 : ℝ)

lemma exists_gt_two_iff_not_comp_psd {n : ℕ} {E : MatN n} (hE : E.IsHermitian) :
    (∃ i, (2 : ℝ) < hE.eigenvalues i) ↔ ¬ ((2 : ℂ) • (1 : MatN n) - E).PosSemidef := by
  let U : MatN n := (hE.eigenvectorUnitary : MatN n)
  have hU1 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hspec : (2 : ℂ) • (1 : MatN n) - E =
      U * Matrix.diagonal (fun i => (2 : ℂ) - (hE.eigenvalues i : ℂ)) * Uᴴ := by
    have hE' : E = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      simpa [U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hE.spectral_theorem
    have h2 : (2 : ℂ) • (1 : MatN n) = U * Matrix.diagonal (fun _ => (2 : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin n => (2 : ℂ)) = (2 : ℂ) • (1 : MatN n) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hsub : Matrix.diagonal (fun _ : Fin n => (2 : ℂ)) -
        Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (2 : ℂ) - (hE.eigenvalues i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [h2, hE']
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  constructor
  · rintro ⟨i, hi⟩ hpsd
    have hdiag := hpsd.conjTranspose_mul_mul_same U
    rw [hspec] at hdiag
    have hsimp : Uᴴ * (U * Matrix.diagonal (fun k => (2 : ℂ) - (hE.eigenvalues k : ℂ)) * Uᴴ) * U =
        Matrix.diagonal (fun k => (2 : ℂ) - (hE.eigenvalues k : ℂ)) := by
      calc
        Uᴴ * (U * Matrix.diagonal (fun k => (2 : ℂ) - (hE.eigenvalues k : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun k => (2 : ℂ) - (hE.eigenvalues k : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp] at hdiag
    have hle : (0 : ℂ) ≤ (2 : ℂ) - (hE.eigenvalues i : ℂ) :=
      (Matrix.posSemidef_diagonal_iff.mp hdiag) i
    have hre : (0 : ℝ) ≤ 2 - hE.eigenvalues i := by
      have := (Complex.nonneg_iff.mp hle).1
      simpa using this
    linarith
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    rw [hspec]
    have hdiag : (Matrix.diagonal (fun i => (2 : ℂ) - (hE.eigenvalues i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast sub_nonneg.mpr (hall i)
    exact hdiag.mul_mul_conjTranspose_same U

lemma forall_lt_three_iff_shift_posDef {n : ℕ} {E : MatN n} (hE : E.IsHermitian) :
    (∀ i, hE.eigenvalues i < (3 : ℝ)) ↔
      ((3 : ℂ) • (1 : MatN n) - E).PosSemidef ∧ ((3 : ℂ) • (1 : MatN n) - E).det ≠ 0 := by
  let U : MatN n := (hE.eigenvectorUnitary : MatN n)
  have hU1 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hspec : (3 : ℂ) • (1 : MatN n) - E =
      U * Matrix.diagonal (fun i => (3 : ℂ) - (hE.eigenvalues i : ℂ)) * Uᴴ := by
    have hE' : E = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      simpa [U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hE.spectral_theorem
    have h3 : (3 : ℂ) • (1 : MatN n) = U * Matrix.diagonal (fun _ => (3 : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin n => (3 : ℂ)) = (3 : ℂ) • (1 : MatN n) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hsub : Matrix.diagonal (fun _ : Fin n => (3 : ℂ)) -
        Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (3 : ℂ) - (hE.eigenvalues i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [h3, hE']
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  have hdet : ((3 : ℂ) • (1 : MatN n) - E).det =
      ((∏ i, (3 - hE.eigenvalues i) : ℝ) : ℂ) := by
    have hu : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have : U.det * (∏ i, ((3 : ℂ) - (hE.eigenvalues i : ℂ))) * Uᴴ.det =
        ∏ i, ((3 : ℂ) - (hE.eigenvalues i : ℂ)) := by
      linear_combination (∏ i, ((3 : ℂ) - (hE.eigenvalues i : ℂ))) * hu
    rw [this]
    simp [Complex.ofReal_prod]
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · rw [hspec]
      have hdiag : (Matrix.diagonal (fun i => (3 : ℂ) - (hE.eigenvalues i : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact_mod_cast sub_nonneg.mpr (hlt i).le
      exact hdiag.mul_mul_conjTranspose_same U
    · rw [hdet]
      have hpos : (0 : ℝ) < ∏ i, (3 - hE.eigenvalues i) :=
        Finset.prod_pos fun i _ => sub_pos.mpr (hlt i)
      exact_mod_cast ne_of_gt hpos
  · rintro ⟨hpsd, hne⟩ i
    have hdiag := hpsd.conjTranspose_mul_mul_same U
    rw [hspec] at hdiag
    have hsimp : Uᴴ * (U * Matrix.diagonal (fun k => (3 : ℂ) - (hE.eigenvalues k : ℂ)) * Uᴴ) * U =
        Matrix.diagonal (fun k => (3 : ℂ) - (hE.eigenvalues k : ℂ)) := by
      calc
        Uᴴ * (U * Matrix.diagonal (fun k => (3 : ℂ) - (hE.eigenvalues k : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun k => (3 : ℂ) - (hE.eigenvalues k : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp] at hdiag
    have hle : (0 : ℝ) ≤ 3 - hE.eigenvalues i := by
      have := (Complex.nonneg_iff.mp ((Matrix.posSemidef_diagonal_iff.mp hdiag) i)).1
      simpa using this
    have hneq : 3 - hE.eigenvalues i ≠ 0 := by
      intro hz
      apply hne
      rw [hdet]
      have : ∏ k, (3 - hE.eigenvalues k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp [this]
    have hpos : 0 < 3 - hE.eigenvalues i := lt_of_le_of_ne hle (Ne.symm hneq)
    linarith

lemma isW4_of_unitary_conj {E : MatN 4} (hW : IsW4 E) (U : MatN 4)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hdiag' : ∀ i, (U * E * Uᴴ) i i = 1) :
    IsW4 (U * E * Uᴴ) := by
  have hpsd' : (U * E * Uᴴ).PosSemidef := hW.psd.mul_mul_conjTranspose_same U
  have hdet' : (U * E * Uᴴ).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hW.det_zero, mul_zero, zero_mul]
  have hshift (t : ℂ) : t • (1 : MatN 4) - U * E * Uᴴ = U * (t • 1 - E) * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  have hlow' : ∃ i, (2 : ℝ) < hpsd'.isHermitian.eigenvalues i := by
    rw [exists_gt_two_iff_not_comp_psd hpsd'.isHermitian]
    intro hcomp
    have h2 : ((2 : ℂ) • 1 - E).PosSemidef := by
      have hc := hcomp.conjTranspose_mul_mul_same U
      rw [hshift 2] at hc
      have hsimp : Uᴴ * (U * ((2 : ℂ) • 1 - E) * Uᴴ) * U = (2 : ℂ) • 1 - E := by
        calc
          Uᴴ * (U * ((2 : ℂ) • 1 - E) * Uᴴ) * U
              = (Uᴴ * U) * ((2 : ℂ) • 1 - E) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rwa [hsimp] at hc
    exact ((exists_gt_two_iff_not_comp_psd hW.psd.isHermitian).mp hW.lam_gt_two) h2
  have hhigh' : ∀ i, hpsd'.isHermitian.eigenvalues i < (3 : ℝ) := by
    rw [forall_lt_three_iff_shift_posDef hpsd'.isHermitian]
    have ⟨h3psd, h3ne⟩ := (forall_lt_three_iff_shift_posDef hW.psd.isHermitian).mp hW.lam_lt_three
    refine ⟨?_, ?_⟩
    · rw [hshift 3]; exact h3psd.mul_mul_conjTranspose_same U
    · rw [hshift 3, Matrix.det_mul, Matrix.det_mul]
      have hu : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
      have : U.det * ((3 : ℂ) • 1 - E).det * Uᴴ.det = ((3 : ℂ) • 1 - E).det := by
        linear_combination ((3 : ℂ) • 1 - E).det * hu
      rwa [this]
  exact ⟨hpsd', hdiag', hdet', hlow', hhigh'⟩

theorem IsW4.submatrix {E : MatN 4} (hW : IsW4 E) (σ : PermN 4) :
    IsW4 (E.submatrix σ σ) := by
  let U : MatN 4 := coordRep 4 σ⁻¹
  have hU1 : U * Uᴴ = 1 := by
    rw [coord_adj, ← map_mul, mul_inv_cancel, map_one]
  have hU2 : Uᴴ * U = 1 := by
    rw [coord_adj, ← map_mul, inv_mul_cancel, map_one]
  have hEq : U * E * Uᴴ = E.submatrix σ σ := by
    ext i j
    have hUadj : Uᴴ = coordRep 4 σ := by rw [coord_adj, inv_inv]
    rw [hUadj]
    simp only [U, Matrix.mul_apply, coordRep_apply, Matrix.submatrix_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro k _ hk
        have hne : σ.symm k ≠ i := fun hc => hk ((Equiv.symm_apply_eq σ).mp hc)
        simp [Equiv.Perm.inv_def, hne]
      · simp
    · intro k _ hk
      have : σ j ≠ k := fun hc => hk hc.symm
      simp [this]
    · simp
  rw [← hEq]
  refine isW4_of_unitary_conj hW U hU1 hU2 fun i => ?_
  rw [hEq]
  exact hW.diag_one (σ i)

theorem IsW4.diagGauge {E : MatN 4} (hW : IsW4 E) (d : Fin 4 → ℂ)
    (hd : ∀ i, star (d i) * d i = 1) :
    IsW4 (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ) := by
  let U : MatN 4 := Matrix.diagonal d
  have hU1 : U * Uᴴ = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_comm]; exact hd i
    · simp [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply_ne hij, hij]
  have hU2 : Uᴴ * U = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hd i
    · simp [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply_ne hij, hij]
  refine isW4_of_unitary_conj hW U hU1 hU2 fun i => ?_
  dsimp only [U]
  have hdiag_adj : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
    ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
  rw [hdiag_adj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [hW.diag_one i, mul_one, Pi.star_apply]
  rw [mul_comm]; exact hd i

theorem IsW4.map_star {E : MatN 4} (hW : IsW4 E) : IsW4 (E.map star) := by
  have hpsd' : (E.map star).PosSemidef := (posSemidef_map_star_iff E).mpr hW.psd
  have hdiag' : ∀ i, (E.map star) i i = 1 := fun i => by simp [hW.diag_one i]
  have hdet_star : ∀ M : MatN 4, (M.map star).det = star M.det := fun M => by
    have hm : M.map star = (starRingEnd ℂ).mapMatrix M := rfl
    rw [hm, ← RingHom.map_det (starRingEnd ℂ) M]
    rfl
  have hdet' : (E.map star).det = 0 := by
    rw [hdet_star E, hW.det_zero, star_zero]
  have hshift (t : ℝ) : (t : ℂ) • (1 : MatN 4) - E.map star = ((t : ℂ) • 1 - E).map star := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hlow' : ∃ i, (2 : ℝ) < hpsd'.isHermitian.eigenvalues i := by
    rw [exists_gt_two_iff_not_comp_psd hpsd'.isHermitian]
    intro hcomp
    have h2' : ((2 : ℂ) • (1 : MatN 4) - E).map star = (2 : ℂ) • 1 - E.map star := by
      simpa using (hshift 2).symm
    rw [← h2', posSemidef_map_star_iff] at hcomp
    exact ((exists_gt_two_iff_not_comp_psd hW.psd.isHermitian).mp hW.lam_gt_two) hcomp
  have hhigh' : ∀ i, hpsd'.isHermitian.eigenvalues i < (3 : ℝ) := by
    rw [forall_lt_three_iff_shift_posDef hpsd'.isHermitian]
    have ⟨h3psd, h3ne⟩ := (forall_lt_three_iff_shift_posDef hW.psd.isHermitian).mp hW.lam_lt_three
    have h3' : ((3 : ℂ) • (1 : MatN 4) - E).map star = (3 : ℂ) • 1 - E.map star := by
      simpa using (hshift 3).symm
    rw [← h3']
    refine ⟨(posSemidef_map_star_iff _).mpr h3psd, ?_⟩
    rw [hdet_star]
    exact fun h => h3ne (star_eq_zero.mp h)
  exact ⟨hpsd', hdiag', hdet', hlow', hhigh'⟩

/-- For any PSD correlation matrix, every entry has modulus at most `1`. -/
lemma norm_entry_le_one {n : ℕ} {E : MatN n} (hE : E.PosSemidef) (hd : ∀ i, E i i = 1)
    (i j : Fin n) : ‖E i j‖ ≤ 1 := by
  have h2 := (hE.submatrix (![i, j] : Fin 2 → Fin n)).det_nonneg
  have hji : E j i = star (E i j) := by
    have h := congr_fun (congr_fun hE.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hdet : (E.submatrix (![i, j] : Fin 2 → Fin n) (![i, j] : Fin 2 → Fin n)).det =
      ((1 - ‖E i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hd, hji]
    rw [one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hdet] at h2
  have hre : (0 : ℝ) ≤ 1 - ‖E i j‖ ^ 2 := by
    have h := (Complex.nonneg_iff.mp h2).1
    rwa [Complex.ofReal_re] at h
  nlinarith [norm_nonneg (E i j)]

lemma norm_sq_entry_le_one {n : ℕ} {E : MatN n} (hE : E.PosSemidef) (hd : ∀ i, E i i = 1)
    (i j : Fin n) : ‖E i j‖ ^ 2 ≤ 1 := by
  have h := norm_entry_le_one hE hd i j
  nlinarith [norm_nonneg (E i j)]

/-- Unit-modulus complex phase `u` with `u * z = ‖z‖`. -/
lemma exists_unit_phase_mul_eq_norm (z : ℂ) :
    ∃ u : ℂ, star u * u = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · refine ⟨1, by simp, by simp [hz]⟩
  · refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
    · have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      have hmul : star z * z = ((‖z‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hst : star (star z / (‖z‖ : ℂ)) = z / (‖z‖ : ℂ) := by simp
      rw [hst, div_mul_div_comm, mul_comm z (star z), hmul, sq]
      exact div_self (mul_ne_zero hnz hnz)
    · have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      have hmul : star z * z = ((‖z‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hnz]

/-- Singleton cut `r_i = ∑_{j ≠ i} |E_{ij}|^2`. -/
def vdeg (E : MatN 4) (i : Fin 4) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖E i j‖ ^ 2

/-- Balanced `2+2` cut `c_{ij|kl} = |E_{ik}|^2 + |E_{il}|^2 + |E_{jk}|^2 + |E_{jl}|^2`. -/
def cut22 (E : MatN 4) (a b c d : Fin 4) : ℝ :=
  ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2

/-- The three balanced cuts of a `4×4` matrix. -/
def cut01 (E : MatN 4) : ℝ := cut22 E 0 1 2 3
def cut02 (E : MatN 4) : ℝ := cut22 E 0 2 1 3
def cut03 (E : MatN 4) : ℝ := cut22 E 0 3 1 2

end LiebSolvable
