module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# LiebCore: Foundation for End-to-End Permanental Dominance in Lean 4

Defines `permanent`, `permWeight`, `orbitGram`, `normImmanant`, and `HasPropertyP H` for complex
Hermitian PSD matrices, and establishes with zero `sorry`:
1. Gram factorization (`exists_gram_factor`, `exists_gram_vecs`) and `orbitGram_posSemidef`.
2. Symmetrized Fock tensor identity (`permanent_gramMatrix_eq_real_sum`) and `permanent_nonneg_of_posSemidef`.
3. Quadratic-form equivalence (`hasPropertyP_iff_quadForm`) and absolute row-sum dominance
   (`posSemidef_of_abs_row_sum`).
4. Fock Cut Identity (`sum_fockSwapTerm`, `fockSwapTerm_nonneg`), Lieb's 1966 Block Permanent Inequality
   (`lieb_block_permanent_sum`, `lieb_block_permanent_finset`), and Marcus's inequality (`marcus_permanent_ineq`).
5. Subgroup heredity (`hasPropertyP_of_le`) and direct-product heredity (`hasPropertyP_directProduct`).
-/

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-- The permanent of a square matrix over a commutative semiring. -/
def permanent {ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  ∑ σ : Equiv.Perm ι, ∏ i : ι, A i (σ i)

/-- The permutation monomial weight `f_A(g) = ∏ i, A i (g i)`. -/
def permWeight {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (g : Equiv.Perm ι) : ℂ :=
  ∏ i : ι, A i (g i)

/-- The `H`-orbit Gram matrix `M_H(A)_{h,k} = ∏ i, A (h i) (k i) = f_A(k * h⁻¹)`. -/
def orbitGram {ι : Type*} [Fintype ι] (H : Subgroup (Equiv.Perm ι))
    (A : Matrix ι ι ℂ) : Matrix H H ℂ :=
  fun h k => ∏ i : ι, A (h.1 i) (k.1 i)

/-- The normalized immanant `(1 / d) ∑_{g ∈ H} χ(g) f_A(g)`. -/
def normImmanant {ι : Type*} [Fintype ι] (H : Subgroup (Equiv.Perm ι))
    (χ : H → ℂ) (d : ℕ) (A : Matrix ι ι ℂ) : ℂ :=
  (1 / (d : ℂ)) * ∑ g : H, χ g * permWeight A g.1

/-- The Vector-State Property `P(H)`: for every complex Hermitian PSD matrix `A`,
    `per(A) • I - M_H(A)` is Hermitian PSD. -/
def HasPropertyP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) : Prop :=
  ∀ A : Matrix ι ι ℂ, A.PosSemidef →
    (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).PosSemidef

/-! ### 1. Basic Permanent, Gram Matrix, and Factorization Lemmas -/

/-- Gram matrix of a finite family of vectors `u : ι → (κ → ℂ)`. -/
def gramMatrix {ι κ : Type*} [Fintype κ] (u : ι → κ → ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑ α : κ, star (u i α) * u j α

lemma gramMatrix_eq_conjTranspose_mul_self {ι κ : Type*} [Fintype κ]
    (u : ι → κ → ℂ) :
    gramMatrix u = (Matrix.of (fun α i => u i α))ᴴ * Matrix.of (fun α i => u i α) := by
  ext i j
  simp [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma gramMatrix_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → κ → ℂ) : (gramMatrix u).PosSemidef := by
  rw [gramMatrix_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every complex Hermitian PSD matrix factors as `Bᴴ * B`, hence is a `gramMatrix`. -/
lemma exists_gram_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℂ := fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
  refine ⟨diagonal d * Uᴴ, ?_⟩
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar_d : (diagonal d)ᴴ = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hdd : diagonal d * diagonal d = diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  calc
    A = U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * star U := hspec
    _ = U * (diagonal d * diagonal d) * Uᴴ := by rw [hdd]; rfl
    _ = (U * diagonal d) * (diagonal d * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = (diagonal d * Uᴴ)ᴴ * (diagonal d * Uᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hstar_d]

lemma exists_gram_vecs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ u : ι → ι → ℂ, A = gramMatrix u := by
  rcases exists_gram_factor hA with ⟨B, rfl⟩
  refine ⟨fun i α => B α i, ?_⟩
  ext i j
  simp [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma permanent_congr_equiv {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [CommSemiring R]
    (e : ι ≃ ι') (A : Matrix ι' ι' R) :
    permanent (A.submatrix e e) = permanent A := by
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  simp only [submatrix_apply, Equiv.permCongr_apply]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp

lemma permWeight_orbitGram_eq {ι : Type*} [Fintype ι]
    (H : Subgroup (Equiv.Perm ι)) (A : Matrix ι ι ℂ) (h k : H) :
    orbitGram H A h k = permWeight A (k.1 * h.1⁻¹) := by
  unfold orbitGram permWeight
  refine Fintype.prod_equiv h.1 _ _ fun i => ?_
  simp

lemma orbitGram_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (orbitGram H A).PosSemidef := by
  rcases exists_gram_vecs hA with ⟨u, rfl⟩
  have hEq : orbitGram H (gramMatrix u) =
      gramMatrix (fun (h : H) (α : ι → ι) => ∏ i, u (h.1 i) (α i)) := by
    ext h k
    simp only [orbitGram, gramMatrix]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hEq]
  exact gramMatrix_posSemidef _

/-! ### 2. Symmetrized Fock Tensor and Permanent Nonnegativity -/

/-- Unnormalized symmetrized tensor `Ψ(u)(α) = ∑_{σ ∈ S_ι} ∏_i u (σ i) (α i)`. -/
def symTensor {ι κ : Type*} [Fintype ι] (u : ι → κ → ℂ) : (ι → κ) → ℂ :=
  fun α => ∑ σ : Equiv.Perm ι, ∏ i : ι, u (σ i) (α i)

lemma symTensor_perm_invariant {ι κ : Type*} [Fintype ι]
    (u : ι → κ → ℂ) (τ : Equiv.Perm ι) (α : ι → κ) :
    symTensor u (α ∘ τ) = symTensor u α := by
  unfold symTensor
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  refine Fintype.prod_equiv τ _ _ fun i => ?_
  simp

lemma sum_star_mul_symTensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → κ → ℂ) :
    ∑ α : ι → κ, star (symTensor u α) * symTensor u α =
      ((Fintype.card ι).factorial : ℂ) * permanent (gramMatrix u) := by
  have h1 : ∀ α : ι → κ,
      star (symTensor u α) * symTensor u α =
        ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
          ∏ i : ι, star (u (σ i) (α i)) * u (τ i) (α i) := by
    intro α
    unfold symTensor
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∑ α : ι → κ,
      ∏ i : ι, star (u (σ i) (α i)) * u (τ i) (α i)
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  have hinner : ∀ σ τ : Equiv.Perm ι,
      ∑ α : ι → κ, ∏ i : ι, star (u (σ i) (α i)) * u (τ i) (α i) =
        ∏ i : ι, gramMatrix u (σ i) (τ i) := by
    intro σ τ
    simp only [gramMatrix]
    exact (Fintype.prod_sum (fun i a => star (u (σ i) a) * u (τ i) a)).symm
  simp_rw [hinner]
  have hconst : ∀ σ : Equiv.Perm ι,
      ∑ τ : Equiv.Perm ι, ∏ i : ι, gramMatrix u (σ i) (τ i) = permanent (gramMatrix u) := by
    intro σ
    unfold permanent
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm]

lemma permanent_gramMatrix_eq_real_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → κ → ℂ) :
    permanent (gramMatrix u) =
      (((∑ α : ι → κ, ‖symTensor u α‖ ^ 2) / ((Fintype.card ι).factorial : ℝ) : ℝ) : ℂ) := by
  have hfac : ((Fintype.card ι).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum := sum_star_mul_symTensor u
  have hnorm : ∑ α : ι → κ, star (symTensor u α) * symTensor u α =
      ((∑ α : ι → κ, ‖symTensor u α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm] at hsum
  apply mul_left_cancel₀ hfac
  rw [← hsum]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

lemma permanent_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (permanent A).im = 0 := by
  rcases exists_gram_vecs hA with ⟨u, rfl⟩
  rw [permanent_gramMatrix_eq_real_sum, Complex.ofReal_im]

lemma permanent_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ (permanent A).re := by
  rcases exists_gram_vecs hA with ⟨u, rfl⟩
  rw [permanent_gramMatrix_eq_real_sum, Complex.ofReal_re]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma permanent_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (0 : ℂ) ≤ permanent A := by
  rw [Complex.nonneg_iff]
  exact ⟨permanent_re_nonneg hA, (permanent_im_eq_zero hA).symm⟩

lemma star_permanent_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : star (permanent A) = permanent A := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact permanent_im_eq_zero hA

/-! ### 3. Quadratic Form Equivalence, Congruence, and Absolute Row-Sum Dominance -/

lemma isHermitian_quadForm_im_zero {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (x : α → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have hself : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M j i) = M i j := by
      have h := congr_fun (congr_fun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using h
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hself

lemma quadForm_sub_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℂ) (M : Matrix α α ℂ) (x : α → ℂ) :
    star x ⬝ᵥ ((c • (1 : Matrix α α ℂ) - M) *ᵥ x) =
      c * ((∑ h : α, ‖x h‖ ^ 2 : ℝ) : ℂ) - ∑ h : α, ∑ k : α, star (x h) * M h k * x k := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1
  · congr 1
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

lemma re_mul_ofReal (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma hasPropertyP_iff_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) :
    HasPropertyP H ↔
      ∀ A : Matrix ι ι ℂ, A.PosSemidef → ∀ x : H → ℂ,
        (∑ h : H, ∑ k : H, star (x h) * orbitGram H A h k * x k).re ≤
          (permanent A).re * ∑ h : H, ‖x h‖ ^ 2 := by
  constructor
  · intro hP A hA x
    have hnn := (hP A hA).re_dotProduct_nonneg x
    rw [quadForm_sub_smul_one] at hnn
    simp only [RCLike.re_to_complex, Complex.sub_re, re_mul_ofReal] at hnn
    linarith
  · intro hQ A hA
    have hH : (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).IsHermitian := by
      have h1 : (permanent A • (1 : Matrix H H ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          star_permanent_of_posSemidef hA]
      exact h1.sub (orbitGram_posSemidef H hA).isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (isHermitian_quadForm_im_zero hH x).symm⟩
    rw [quadForm_sub_smul_one, Complex.sub_re, re_mul_ofReal]
    linarith [hQ A hA x]

/-- Absolute row-sum dominance implies the Vector-State Property `P(H)` for a given `A`. -/
lemma posSemidef_of_abs_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hdom : ∑ g : H, ‖permWeight A g.1‖ ≤ (permanent A).re) :
    (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).PosSemidef := by
  have hH : (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).IsHermitian := by
    have h1 : (permanent A • (1 : Matrix H H ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        star_permanent_of_posSemidef hA]
    exact h1.sub (orbitGram_posSemidef H hA).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hH x).symm⟩
  rw [quadForm_sub_smul_one, Complex.sub_re, re_mul_ofReal]
  have hbound : (∑ h : H, ∑ k : H, star (x h) * orbitGram H A h k * x k).re ≤
      (∑ g : H, ‖permWeight A g.1‖) * (∑ h : H, ‖x h‖ ^ 2) := by
    have hle1 : (∑ h : H, ∑ k : H, star (x h) * orbitGram H A h k * x k).re ≤
        ∑ h : H, ∑ k : H, ‖orbitGram H A h k‖ * ((‖x h‖ ^ 2 + ‖x k‖ ^ 2) / 2) := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        (star (x h) * orbitGram H A h k * x k).re
            ≤ ‖star (x h) * orbitGram H A h k * x k‖ := Complex.re_le_norm _
        _ = ‖orbitGram H A h k‖ * (‖x h‖ * ‖x k‖) := by
            simp only [norm_mul, Complex.star_def, Complex.norm_conj]; ring
        _ ≤ ‖orbitGram H A h k‖ * ((‖x h‖ ^ 2 + ‖x k‖ ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            nlinarith [sq_nonneg (‖x h‖ - ‖x k‖)]
    have hrow : ∀ h : H, ∑ k : H, ‖orbitGram H A h k‖ = ∑ g : H, ‖permWeight A g.1‖ := by
      intro h
      refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun k => ?_
      rw [permWeight_orbitGram_eq]
      rfl
    have hcol : ∀ k : H, ∑ h : H, ‖orbitGram H A h k‖ = ∑ g : H, ‖permWeight A g.1‖ := by
      intro k
      have hsym : ∀ h : H, ‖orbitGram H A h k‖ = ‖orbitGram H A k h‖ := by
        intro h
        have hEq := (orbitGram_posSemidef H hA).isHermitian.apply k h
        rw [← hEq, Complex.star_def, Complex.norm_conj]
      simp_rw [hsym]
      exact hrow k
    calc
      (∑ h : H, ∑ k : H, star (x h) * orbitGram H A h k * x k).re
          ≤ ∑ h : H, ∑ k : H, ‖orbitGram H A h k‖ * ((‖x h‖ ^ 2 + ‖x k‖ ^ 2) / 2) := hle1
      _ = (∑ h : H, (∑ k : H, ‖orbitGram H A h k‖) * (‖x h‖ ^ 2 / 2)) +
          (∑ k : H, (∑ h : H, ‖orbitGram H A h k‖) * (‖x k‖ ^ 2 / 2)) := by
            simp_rw [add_div, mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun h _ => (Finset.sum_mul _ _ _).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = (∑ g : H, ‖permWeight A g.1‖) * (∑ h : H, ‖x h‖ ^ 2) := by
            simp_rw [hrow, hcol, ← Finset.mul_sum, ← Finset.sum_div]
            ring
  have hmul := mul_le_mul_of_nonneg_right hdom
    (Finset.sum_nonneg (s := Finset.univ) fun (h : H) _ => sq_nonneg ‖x h‖)
  linarith

/-! ### 4. Fock Cut Identity & Lieb's 1966 Block Permanent Inequality -/

/-- Tensor-contraction term `I(σ)` in the Fock Cut Identity for a split `α ⊕ β`. -/
def fockSwapTerm {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → κ → ℂ) (v : β → κ → ℂ)
    (σ : Equiv.Perm (α ⊕ β)) : ℂ :=
  ∑ γ : (α ⊕ β) → κ,
    star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
      (symTensor u ((γ ∘ σ) ∘ Sum.inl) * symTensor v ((γ ∘ σ) ∘ Sum.inr))

lemma sum_perm_prod_shift {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A : Matrix ι ι R) (ep eq : Equiv.Perm ι) :
    ∑ σ : Equiv.Perm ι, ∏ x : ι, A (ep x) (eq (σ⁻¹ x)) = permanent A := by
  let ePerm : Equiv.Perm ι ≃ Equiv.Perm ι :=
    { toFun := fun σ => eq * σ⁻¹ * ep⁻¹
      invFun := fun τ => (eq⁻¹ * τ * ep)⁻¹
      left_inv := fun σ => by group
      right_inv := fun τ => by group }
  unfold permanent
  refine Fintype.sum_equiv ePerm _ _ fun σ => ?_
  refine Fintype.prod_equiv ep _ _ fun x => ?_
  have hact : (ePerm σ) (ep x) = eq (σ⁻¹ x) := by
    simp [ePerm, Equiv.Perm.mul_apply]
  rw [hact]

lemma fockSwapTerm_expand {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → κ → ℂ) (v : β → κ → ℂ) (σ : Equiv.Perm (α ⊕ β)) :
    fockSwapTerm u v σ =
      ∑ p : Equiv.Perm α × Equiv.Perm β,
        ∑ q : Equiv.Perm α × Equiv.Perm β,
          ∏ x : α ⊕ β,
            gramMatrix (Sum.elim u v) ((Equiv.sumCongr p.1 p.2) x)
              ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)) := by
  let w : α ⊕ β → κ → ℂ := Sum.elim u v
  have hprod : ∀ (γ : (α ⊕ β) → κ),
      symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr) =
        ∑ p : Equiv.Perm α × Equiv.Perm β,
          ∏ x : α ⊕ β, w ((Equiv.sumCongr p.1 p.2) x) (γ x) := by
    intro γ
    unfold symTensor
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.prod_sum_type]
    simp [w]
  unfold fockSwapTerm
  simp_rw [hprod]
  have hexp : ∀ γ : (α ⊕ β) → κ,
      star (∑ p : Equiv.Perm α × Equiv.Perm β,
            ∏ x : α ⊕ β, w ((Equiv.sumCongr p.1 p.2) x) (γ x)) *
        (∑ q : Equiv.Perm α × Equiv.Perm β,
            ∏ x : α ⊕ β, w ((Equiv.sumCongr q.1 q.2) x) ((γ ∘ σ) x)) =
      ∑ p : Equiv.Perm α × Equiv.Perm β,
        ∑ q : Equiv.Perm α × Equiv.Perm β,
          ∏ x : α ⊕ β,
            star (w ((Equiv.sumCongr p.1 p.2) x) (γ x)) *
              w ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)) (γ x) := by
    intro γ
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hreidx : ∏ x : α ⊕ β, w ((Equiv.sumCongr q.1 q.2) x) ((γ ∘ σ) x) =
        ∏ x : α ⊕ β, w ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)) (γ x) := by
      refine Fintype.prod_equiv σ _ _ fun x => ?_
      have hinv : σ⁻¹ (σ x) = x := Equiv.symm_apply_apply σ x
      rw [hinv]; rfl
    rw [hreidx, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ p : Equiv.Perm α × Equiv.Perm β, ∑ q : Equiv.Perm α × Equiv.Perm β,
      ∑ γ : (α ⊕ β) → κ, ∏ x : α ⊕ β,
        star (w ((Equiv.sumCongr p.1 p.2) x) (γ x)) *
          w ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)) (γ x)
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact (Fintype.prod_sum (fun x a =>
    star (w ((Equiv.sumCongr p.1 p.2) x) a) *
      w ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)) a)).symm

/-- Summing `fockSwapTerm` over all `σ ∈ S_{α ⊕ β}` recovers `(|α|! |β|!)^2 per(A)`. -/
lemma sum_fockSwapTerm {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → κ → ℂ) (v : β → κ → ℂ) :
    ∑ σ : Equiv.Perm (α ⊕ β), fockSwapTerm u v σ =
      (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ) *
        permanent (gramMatrix (Sum.elim u v)) := by
  simp_rw [fockSwapTerm_expand]
  rw [Finset.sum_comm]
  trans ∑ p : Equiv.Perm α × Equiv.Perm β, ∑ q : Equiv.Perm α × Equiv.Perm β,
      ∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β,
        gramMatrix (Sum.elim u v) ((Equiv.sumCongr p.1 p.2) x) ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x))
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have houter :
      (∑ p : Equiv.Perm α × Equiv.Perm β, ∑ q : Equiv.Perm α × Equiv.Perm β,
        ∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β,
          gramMatrix (Sum.elim u v) ((Equiv.sumCongr p.1 p.2) x) ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x))) =
      ∑ _p : Equiv.Perm α × Equiv.Perm β, ∑ _q : Equiv.Perm α × Equiv.Perm β,
        permanent (gramMatrix (Sum.elim u v)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hs := sum_perm_prod_shift (gramMatrix (Sum.elim u v))
      (Equiv.sumCongr p.1 p.2) (Equiv.sumCongr q.1 q.2)
    calc
      (∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β,
          gramMatrix (Sum.elim u v) ((Equiv.sumCongr p.1 p.2) x) ((Equiv.sumCongr q.1 q.2) (σ⁻¹ x)))
          = _ := Finset.sum_congr (by ext; simp) fun _ _ => rfl
      _ = permanent (gramMatrix (Sum.elim u v)) := hs
  rw [houter]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_perm]
  push_cast
  ring

lemma fockSwapTerm_mul_left_sumCongr {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → κ → ℂ) (v : β → κ → ℂ)
    (p : Equiv.Perm α) (q : Equiv.Perm β) (σ : Equiv.Perm (α ⊕ β)) :
    fockSwapTerm u v ((Equiv.sumCongr p q) * σ) = fockSwapTerm u v σ := by
  unfold fockSwapTerm
  let ep : Equiv.Perm (α ⊕ β) := Equiv.sumCongr p q
  let eγ : ((α ⊕ β) → κ) ≃ ((α ⊕ β) → κ) :=
    { toFun := fun γ x => γ (ep⁻¹ x)
      invFun := fun γ x => γ (ep x)
      left_inv := fun γ => by ext x; simp [ep]
      right_inv := fun γ => by ext x; simp [ep] }
  refine (Fintype.sum_equiv eγ
    (fun γ => star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
      (symTensor u ((γ ∘ σ) ∘ Sum.inl) * symTensor v ((γ ∘ σ) ∘ Sum.inr)))
    (fun γ => star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
      (symTensor u ((γ ∘ (ep * σ)) ∘ Sum.inl) * symTensor v ((γ ∘ (ep * σ)) ∘ Sum.inr)))
    fun γ => ?_).symm
  have hl : (eγ γ) ∘ Sum.inl = (γ ∘ Sum.inl) ∘ ⇑(p⁻¹) := by
    ext a; simp [eγ, ep]
  have hr : (eγ γ) ∘ Sum.inr = (γ ∘ Sum.inr) ∘ ⇑(q⁻¹) := by
    ext b; simp [eγ, ep]
  have hcomp : (eγ γ) ∘ (ep * σ) = γ ∘ σ := by
    ext x; simp [eγ]
  rw [hl, hr, hcomp, symTensor_perm_invariant, symTensor_perm_invariant]

/-- Every individual `fockSwapTerm u v σ` is real and nonnegative. -/
lemma fockSwapTerm_nonneg {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq α] [DecidableEq β]
    (u : α → κ → ℂ) (v : β → κ → ℂ) (σ : Equiv.Perm (α ⊕ β)) :
    (0 : ℂ) ≤ fockSwapTerm u v σ := by
  let S : Finset α := Finset.univ.filter fun a => (σ (Sum.inl a)).isRight
  let T : Finset β := Finset.univ.filter fun b => (σ (Sum.inr b)).isLeft
  have hcard : S.card = T.card := by
    have hdisj : Disjoint (Sᶜ.image fun a => (σ (Sum.inl a))) (T.image fun b => (σ (Sum.inr b))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hEq⟩
      have := σ.injective hEq.symm
      exact Sum.inl_ne_inr this
    have hunion : (Sᶜ.image fun a => σ (Sum.inl a)) ∪ (T.image fun b => σ (Sum.inr b)) =
        Finset.univ.image (Sum.inl : α → α ⊕ β) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_compl, Finset.mem_filter,
        Finset.mem_univ, true_and, S, T]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · cases h : σ (Sum.inl a) with
          | inl a' => exact ⟨a', rfl⟩
          | inr b' => simp [h] at ha
        · cases h : σ (Sum.inr b) with
          | inl a' => exact ⟨a', rfl⟩
          | inr b' => simp [h] at hb
      · rintro ⟨a', rfl⟩
        have hself : σ (σ⁻¹ (Sum.inl a')) = Sum.inl a' := σ.apply_symm_apply (Sum.inl a')
        cases h : σ⁻¹ (Sum.inl a') with
        | inl a =>
          rw [h] at hself
          left
          refine ⟨a, ?_, hself⟩
          rw [hself]; simp
        | inr b =>
          rw [h] at hself
          right
          refine ⟨b, ?_, hself⟩
          rw [hself]; simp
    have hc1 := congr_arg Finset.card hunion
    have hinjL : Function.Injective (fun a : α => σ (Sum.inl a)) :=
      fun a₁ a₂ h => Sum.inl_injective (σ.injective h)
    have hinjR : Function.Injective (fun b : β => σ (Sum.inr b)) :=
      fun b₁ b₂ h => Sum.inr_injective (σ.injective h)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinjL,
      Finset.card_image_of_injective _ hinjR,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_compl, Finset.card_univ] at hc1
    have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
    omega
  have hne_equiv : Nonempty ({a : α // a ∈ S} ≃ {b : β // b ∈ T}) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  obtain ⟨φ⟩ := hne_equiv
  let τ : Equiv.Perm (α ⊕ β) :=
    { toFun := fun x => match x with
        | Sum.inl a => if ha : a ∈ S then Sum.inr (φ ⟨a, ha⟩).1 else Sum.inl a
        | Sum.inr b => if hb : b ∈ T then Sum.inl (φ.symm ⟨b, hb⟩).1 else Sum.inr b
      invFun := fun x => match x with
        | Sum.inl a => if ha : a ∈ S then Sum.inr (φ ⟨a, ha⟩).1 else Sum.inl a
        | Sum.inr b => if hb : b ∈ T then Sum.inl (φ.symm ⟨b, hb⟩).1 else Sum.inr b
      left_inv := by
        intro x; cases x with
        | inl a =>
          by_cases ha : a ∈ S
          · simp [ha, (φ ⟨a, ha⟩).2]
          · simp [ha]
        | inr b =>
          by_cases hb : b ∈ T
          · simp [hb, (φ.symm ⟨b, hb⟩).2]
          · simp [hb]
      right_inv := by
        intro x; cases x with
        | inl a =>
          by_cases ha : a ∈ S
          · simp [ha, (φ ⟨a, ha⟩).2]
          · simp [ha]
        | inr b =>
          by_cases hb : b ∈ T
          · simp [hb, (φ.symm ⟨b, hb⟩).2]
          · simp [hb] }
  let ρ : Equiv.Perm (α ⊕ β) := σ * τ⁻¹
  have hpresL : ∀ a : α, (ρ (Sum.inl a)).isLeft := by
    intro a
    change (σ (if ha : a ∈ S then Sum.inr (φ ⟨a, ha⟩).1 else Sum.inl a)).isLeft
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceDIte]
      exact (Finset.mem_filter.mp (φ ⟨a, ha⟩).2).2
    · simp only [ha, ↓reduceDIte]
      have hnot := (Finset.mem_filter.not.mp ha)
      cases h : σ (Sum.inl a) with
      | inl _ => simp
      | inr _ => simp [h] at hnot
  have hpresR : ∀ b : β, (ρ (Sum.inr b)).isRight := by
    intro b
    change (σ (if hb : b ∈ T then Sum.inl (φ.symm ⟨b, hb⟩).1 else Sum.inr b)).isRight
    by_cases hb : b ∈ T
    · simp only [hb, ↓reduceDIte]
      exact (Finset.mem_filter.mp (φ.symm ⟨b, hb⟩).2).2
    · simp only [hb, ↓reduceDIte]
      have hnot := (Finset.mem_filter.not.mp hb)
      cases h : σ (Sum.inr b) with
      | inl _ => simp [h] at hnot
      | inr _ => simp
  have hρL : ∀ a : α, ∃ a' : α, ρ (Sum.inl a) = Sum.inl a' := by
    intro a
    have h := hpresL a
    cases hEq : ρ (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b' => simp [hEq] at h
  have hρR : ∀ b : β, ∃ b' : β, ρ (Sum.inr b) = Sum.inr b' := by
    intro b
    have h := hpresR b
    cases hEq : ρ (Sum.inr b) with
    | inl a' => simp [hEq] at h
    | inr b' => exact ⟨b', rfl⟩
  let pf : α → α := fun a => Classical.choose (hρL a)
  let qf : β → β := fun b => Classical.choose (hρR b)
  have hpf : ∀ a, ρ (Sum.inl a) = Sum.inl (pf a) := fun a => Classical.choose_spec (hρL a)
  have hqf : ∀ b, ρ (Sum.inr b) = Sum.inr (qf b) := fun b => Classical.choose_spec (hρR b)
  have hp_inj : Function.Injective pf := fun a₁ a₂ h =>
    Sum.inl_injective (ρ.injective (by rw [hpf, hpf, h]))
  have hq_inj : Function.Injective qf := fun b₁ b₂ h =>
    Sum.inr_injective (ρ.injective (by rw [hqf, hqf, h]))
  let p : Equiv.Perm α := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hp_inj)
  let q : Equiv.Perm β := Equiv.ofBijective qf (Finite.injective_iff_bijective.mp hq_inj)
  have hσ_eq : σ = Equiv.sumCongr p q * τ := by
    ext x
    have hρ_eq : ρ = Equiv.sumCongr p q := by
      ext y; cases y with
      | inl a => exact hpf a
      | inr b => exact hqf b
    rw [← hρ_eq]
    simp [ρ]
  rw [hσ_eq, fockSwapTerm_mul_left_sumCongr]
  let mkA : ({a : α // a ∈ S} → κ) → ({a : α // a ∉ S} → κ) → (α → κ) :=
    fun f₁ f₂ a => if ha : a ∈ S then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩
  let mkB : ({a : α // a ∈ S} → κ) → ({b : β // b ∉ T} → κ) → (β → κ) :=
    fun g₁ g₂ b => if hb : b ∈ T then g₁ (φ.symm ⟨b, hb⟩) else g₂ ⟨b, hb⟩
  let eγ : (({a : α // a ∈ S} → κ) × ({a : α // a ∉ S} → κ) ×
            ({a : α // a ∈ S} → κ) × ({b : β // b ∉ T} → κ)) ≃ ((α ⊕ β) → κ) :=
    { toFun := fun ⟨f₁, f₂, g₁, g₂⟩ x => match x with
        | Sum.inl a => mkA f₁ f₂ a
        | Sum.inr b => mkB g₁ g₂ b
      invFun := fun γ =>
        (fun a => γ (Sum.inl a.1), fun a => γ (Sum.inl a.1),
         fun a => γ (Sum.inr (φ a).1), fun b => γ (Sum.inr b.1))
      left_inv := by
        rintro ⟨f₁, f₂, g₁, g₂⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext a; simp [mkA, a.2]
        · ext a; simp [mkA, a.2]
        · ext a; simp [mkB, (φ a).2]
        · ext b; simp [mkB, b.2]
      right_inv := by
        intro γ; ext x; cases x with
        | inl a => by_cases ha : a ∈ S <;> simp [mkA, ha]
        | inr b => by_cases hb : b ∈ T <;> simp [mkB, hb] }
  have hτ_val : ∀ (f₁ : {a : α // a ∈ S} → κ) (f₂ : {a : α // a ∉ S} → κ)
      (g₁ : {a : α // a ∈ S} → κ) (g₂ : {b : β // b ∉ T} → κ),
      ((eγ (f₁, f₂, g₁, g₂) ∘ τ) ∘ Sum.inl = mkA g₁ f₂) ∧
      ((eγ (f₁, f₂, g₁, g₂) ∘ τ) ∘ Sum.inr = mkB f₁ g₂) := by
    intro f₁ f₂ g₁ g₂
    constructor
    · ext a
      by_cases ha : a ∈ S
      · simp [eγ, τ, mkA, mkB, ha, (φ ⟨a, ha⟩).2]
      · simp [eγ, τ, mkA, ha]
    · ext b
      by_cases hb : b ∈ T
      · simp [eγ, τ, mkA, mkB, hb, (φ.symm ⟨b, hb⟩).2]
      · simp [eγ, τ, mkB, hb]
  unfold fockSwapTerm
  have heq_sum :
      ∑ γ : (α ⊕ β) → κ,
        star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
          (symTensor u ((γ ∘ τ) ∘ Sum.inl) * symTensor v ((γ ∘ τ) ∘ Sum.inr)) =
      ∑ z : ({a : α // a ∈ S} → κ) × ({a : α // a ∉ S} → κ) ×
            ({a : α // a ∈ S} → κ) × ({b : β // b ∉ T} → κ),
        star (symTensor u (eγ z ∘ Sum.inl) * symTensor v (eγ z ∘ Sum.inr)) *
          (symTensor u ((eγ z ∘ τ) ∘ Sum.inl) * symTensor v ((eγ z ∘ τ) ∘ Sum.inr)) :=
    (Fintype.sum_equiv eγ _ _ fun _ => rfl).symm
  have hcongr_fintype :
      (∑ γ : (α ⊕ β) → κ,
        star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
          (symTensor u ((γ ∘ τ) ∘ Sum.inl) * symTensor v ((γ ∘ τ) ∘ Sum.inr))) =
      ∑ z : ({a : α // a ∈ S} → κ) × ({a : α // a ∉ S} → κ) ×
            ({a : α // a ∈ S} → κ) × ({b : β // b ∉ T} → κ),
        star (symTensor u (eγ z ∘ Sum.inl) * symTensor v (eγ z ∘ Sum.inr)) *
          (symTensor u ((eγ z ∘ τ) ∘ Sum.inl) * symTensor v ((eγ z ∘ τ) ∘ Sum.inr)) := heq_sum
  convert (show (0 : ℂ) ≤ ∑ z : ({a : α // a ∈ S} → κ) × ({a : α // a ∉ S} → κ) ×
            ({a : α // a ∈ S} → κ) × ({b : β // b ∉ T} → κ),
        star (symTensor u (eγ z ∘ Sum.inl) * symTensor v (eγ z ∘ Sum.inr)) *
          (symTensor u ((eγ z ∘ τ) ∘ Sum.inl) * symTensor v ((eγ z ∘ τ) ∘ Sum.inr)) by
    have hrewrite :
      ∑ z : ({a : α // a ∈ S} → κ) × ({a : α // a ∉ S} → κ) ×
            ({a : α // a ∈ S} → κ) × ({b : β // b ∉ T} → κ),
        star (symTensor u (eγ z ∘ Sum.inl) * symTensor v (eγ z ∘ Sum.inr)) *
          (symTensor u ((eγ z ∘ τ) ∘ Sum.inl) * symTensor v ((eγ z ∘ τ) ∘ Sum.inr)) =
      ∑ f₂ : {a : α // a ∉ S} → κ, ∑ g₂ : {b : β // b ∉ T} → κ,
        star (∑ g₁ : {a : α // a ∈ S} → κ, star (symTensor u (mkA g₁ f₂)) * symTensor v (mkB g₁ g₂)) *
          (∑ f₁ : {a : α // a ∈ S} → κ, star (symTensor u (mkA f₁ f₂)) * symTensor v (mkB f₁ g₂)) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      trans ∑ g₂ : {b : β // b ∉ T} → κ, ∑ g₁ : {a : α // a ∈ S} → κ, ∑ f₁ : {a : α // a ∈ S} → κ,
          star (symTensor u (mkA f₁ f₂) * symTensor v (mkB g₁ g₂)) *
            (symTensor u (mkA g₁ f₂) * symTensor v (mkB f₁ g₂))
      · rw [Finset.sum_comm]
        trans ∑ g₁ : {a : α // a ∈ S} → κ, ∑ g₂ : {b : β // b ∉ T} → κ, ∑ f₁ : {a : α // a ∈ S} → κ,
            star (symTensor u (mkA f₁ f₂) * symTensor v (mkB g₁ g₂)) *
              (symTensor u (mkA g₁ f₂) * symTensor v (mkB f₁ g₂))
        · refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun f₁ _ => ?_
          have h1 : eγ (f₁, f₂, g₁, g₂) ∘ Sum.inl = mkA f₁ f₂ := by ext a; rfl
          have h2 : eγ (f₁, f₂, g₁, g₂) ∘ Sum.inr = mkB g₁ g₂ := by ext b; rfl
          rw [h1, h2, (hτ_val f₁ f₂ g₁ g₂).1, (hτ_val f₁ f₂ g₁ g₂).2]
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        simp only [star_mul, star_star]
        ring
    rw [hrewrite]
    exact Finset.sum_nonneg fun f₂ _ => Finset.sum_nonneg fun g₂ _ => star_mul_self_nonneg _) using 1
  · rw [← hcongr_fintype]
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

/-- Value of `fockSwapTerm` on block-preserving permutations `Equiv.sumCongr p q`. -/
lemma fockSwapTerm_sumCongr {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (u : α → κ → ℂ) (v : β → κ → ℂ) (p : Equiv.Perm α) (q : Equiv.Perm β) :
    fockSwapTerm u v (Equiv.sumCongr p q) =
      ((Fintype.card α).factorial * (Fintype.card β).factorial : ℂ) *
        permanent (gramMatrix u) * permanent (gramMatrix v) := by
  have h1 : fockSwapTerm u v (Equiv.sumCongr p q) = fockSwapTerm u v 1 := by
    simpa using fockSwapTerm_mul_left_sumCongr u v p q 1
  rw [h1]
  unfold fockSwapTerm
  let e : ((α → κ) × (β → κ)) ≃ ((α ⊕ β) → κ) := (Equiv.sumArrowEquivProdArrow α β κ).symm
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hsplit : ∀ (f : α → κ) (g : β → κ),
      star (symTensor u (e (f, g) ∘ Sum.inl) * symTensor v (e (f, g) ∘ Sum.inr)) *
        (symTensor u ((e (f, g) ∘ (1 : Equiv.Perm (α ⊕ β))) ∘ Sum.inl) *
         symTensor v ((e (f, g) ∘ (1 : Equiv.Perm (α ⊕ β))) ∘ Sum.inr)) =
      (star (symTensor u f) * symTensor u f) * (star (symTensor v g) * symTensor v g) := by
    intro f g
    have hl : e (f, g) ∘ Sum.inl = f := by ext a; rfl
    have hr : e (f, g) ∘ Sum.inr = g := by ext b; rfl
    simp only [Equiv.Perm.coe_one, Function.comp_id, hl, hr, star_mul]
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_star_mul_symTensor]
  ring

/-- **Lieb's 1966 Block Permanent Inequality** on a disjoint sum `α ⊕ β`:
    for any complex Hermitian PSD matrix `A` on `α ⊕ β`,
    `per(A[α]) * per(A[β]) ≤ per(A)`. -/
theorem lieb_block_permanent_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hA : A.PosSemidef) :
    (permanent (A.submatrix Sum.inl Sum.inl)).re *
      (permanent (A.submatrix Sum.inr Sum.inr)).re ≤ (permanent A).re := by
  rcases exists_gram_vecs hA with ⟨w, rfl⟩
  let u : α → (α ⊕ β) → ℂ := fun a => w (Sum.inl a)
  let v : β → (α ⊕ β) → ℂ := fun b => w (Sum.inr b)
  have hw : w = Sum.elim u v := by ext x; cases x <;> rfl
  have hAu : (gramMatrix w).submatrix Sum.inl Sum.inl = gramMatrix u := rfl
  have hAv : (gramMatrix w).submatrix Sum.inr Sum.inr = gramMatrix v := rfl
  rw [hAu, hAv, hw]
  let blockSet : Finset (Equiv.Perm (α ⊕ β)) :=
    Finset.univ.image fun pq : Equiv.Perm α × Equiv.Perm β => Equiv.sumCongr pq.1 pq.2
  have hinj : Function.Injective (fun pq : Equiv.Perm α × Equiv.Perm β => Equiv.sumCongr pq.1 pq.2) := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    refine Prod.ext ?_ ?_
    · ext a; simpa using Equiv.congr_fun h (Sum.inl a)
    · ext b; simpa using Equiv.congr_fun h (Sum.inr b)
  have hle : ∑ σ ∈ blockSet, (fockSwapTerm u v σ).re ≤
      ∑ σ : Equiv.Perm (α ⊕ β), (fockSwapTerm u v σ).re := by
    refine Finset.sum_le_univ_sum_of_nonneg fun σ => ?_
    exact (Complex.nonneg_iff.mp (fockSwapTerm_nonneg u v σ)).1
  have hblock : ∑ σ ∈ blockSet, fockSwapTerm u v σ =
      (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ) *
        permanent (gramMatrix u) * permanent (gramMatrix v) := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    simp_rw [fockSwapTerm_sumCongr]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_perm]
    push_cast
    ring
  have hre_le : ((((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) *
      ((permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re)) ≤
      (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) *
        (permanent (gramMatrix (Sum.elim u v))).re := by
    have h1 : (∑ σ ∈ blockSet, (fockSwapTerm u v σ).re) =
        (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) *
          ((permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re) := by
      rw [← Complex.re_sum, hblock]
      have himu := permanent_im_eq_zero (gramMatrix_posSemidef u)
      have himv := permanent_im_eq_zero (gramMatrix_posSemidef v)
      have hc : ((((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) : ℂ) =
          (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ) := by push_cast; rfl
      rw [← hc, mul_assoc, re_ofReal_mul, Complex.mul_re, himu, himv]
      ring
    have h2 : (∑ σ : Equiv.Perm (α ⊕ β), (fockSwapTerm u v σ).re) =
        (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) *
          (permanent (gramMatrix (Sum.elim u v))).re := by
      rw [← Complex.re_sum]
      have htot := sum_fockSwapTerm u v
      have hsum_eq : (∑ σ : Equiv.Perm (α ⊕ β), fockSwapTerm u v σ) =
          (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ) *
            permanent (gramMatrix (Sum.elim u v)) := by
        convert htot using 1
        exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
      rw [hsum_eq]
      have hc : ((((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℝ) : ℂ) =
          (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ) := by push_cast; rfl
      rw [← hc, re_ofReal_mul]
    linarith
  have hpos : (0 : ℝ) < ((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 := by
    positivity
  exact le_of_mul_le_mul_left hre_le hpos

/-- **Lieb's 1966 Block Permanent Inequality** for any subset `S : Finset ι` and its complement `Sᶜ`. -/
theorem lieb_block_permanent_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (S : Finset ι) :
    (permanent (A.submatrix (Subtype.val : {i // i ∈ S} → ι) Subtype.val)).re *
      (permanent (A.submatrix (Subtype.val : {i // i ∉ S} → ι) Subtype.val)).re ≤
      (permanent A).re := by
  let e : ({i // i ∈ S} ⊕ {i // i ∉ S}) ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if hi : i ∈ S then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · simp [hi]
      right_inv := by
        intro i
        by_cases hi : i ∈ S <;> simp [hi] }
  have hAe : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hlieb := lieb_block_permanent_sum hAe
  rw [permanent_congr_equiv e A] at hlieb
  exact hlieb

/-- **Marcus's Permanent Inequality (1963)**: for any Hermitian PSD `A`, `∏ i, (A i i).re ≤ (per A).re`. -/
theorem marcus_permanent_ineq.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∏ i : ι, (A i i).re ≤ (permanent A).re := by
  suffices ∀ (n : ℕ) (κ : Type u) [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ (M : Matrix κ κ ℂ), M.PosSemidef → ∏ i : κ, (M i i).re ≤ (permanent M).re by
    exact this (Fintype.card ι) ι rfl A hA
  intro n
  induction n with
  | zero =>
    intro κ _ _ hcard M _
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    simp [permanent]
  | succ m ih =>
    intro κ _ _ hcard M hM
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let S : Finset κ := {i₀}
    have hlieb := lieb_block_permanent_finset hM S
    have h1 : (permanent (M.submatrix (Subtype.val : {i // i ∈ S} → κ) Subtype.val)).re =
        (M i₀ i₀).re := by
      let : Unique {i // i ∈ S} :=
        { default := ⟨i₀, Finset.mem_singleton_self i₀⟩
          uniq := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx) }
      simp [permanent]
      rfl
    have hcard_c : Fintype.card {i // i ∉ S} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, hcard]
      omega
    have hMc : (M.submatrix (Subtype.val : {i // i ∉ S} → κ) Subtype.val).PosSemidef :=
      hM.submatrix _
    have hih := ih {i // i ∉ S} hcard_c _ hMc
    have hdiag_nn : 0 ≤ (M i₀ i₀).re := (Complex.nonneg_iff.mp hM.diag_nonneg).1
    have hprod_eq : ∏ i : κ, (M i i).re =
        (M i₀ i₀).re * ∏ j : {i // i ∉ S}, (M j.1 j.1).re := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_bij (fun x hx => ⟨x, by simpa [S] using (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using congr_arg Subtype.val h)
        (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_erase.mpr ⟨by simpa [S] using hx, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_eq]
    calc
      (M i₀ i₀).re * ∏ j : {i // i ∉ S}, (M j.1 j.1).re
          ≤ (M i₀ i₀).re * (permanent (M.submatrix (Subtype.val : {i // i ∉ S} → κ) Subtype.val)).re :=
            mul_le_mul_of_nonneg_left hih hdiag_nn
      _ ≤ (permanent M).re := by rwa [← h1]

/-! ### 5. Subgroup Heredity and Direct-Product Heredity of `HasPropertyP` -/

/-- **Subgroup Heredity**: if `H₁ ≤ H₂` and `P(H₂)` holds, then `P(H₁)` holds. -/
theorem hasPropertyP_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Subgroup (Equiv.Perm ι)} (hle : H₁ ≤ H₂) (hP : HasPropertyP H₂) :
    HasPropertyP H₁ := by
  intro A hA
  let incl : H₁ → H₂ := fun h => ⟨h.1, hle h.2⟩
  have hsub := (hP A hA).submatrix incl
  have hEq : (permanent A • (1 : Matrix H₂ H₂ ℂ) - orbitGram H₂ A).submatrix incl incl =
      permanent A • (1 : Matrix H₁ H₁ ℂ) - orbitGram H₁ A := by
    ext h k
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, orbitGram, incl]
    have hiff : (⟨h.1, hle h.2⟩ : H₂) = ⟨k.1, hle k.2⟩ ↔ h = k := by
      constructor
      · intro heq; exact Subtype.ext (congr_arg (Subtype.val : H₂ → Equiv.Perm ι) heq)
      · intro heq; subst heq; rfl
    simp [hiff]
  rwa [hEq] at hsub

/-- Kronecker product of two complex Hermitian PSD matrices is Hermitian PSD. -/
lemma posSemidef_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  rcases exists_gram_factor hA with ⟨X, rfl⟩
  rcases exists_gram_factor hB with ⟨Y, rfl⟩
  have hEq : (Xᴴ * X) ⊗ₖ (Yᴴ * Y) = (X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y) := by
    rw [Matrix.mul_kronecker_mul]
    congr 1
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Direct product subgroup of `H₁ ≤ S_α` and `H₂ ≤ S_β` acting on `α ⊕ β`. -/
def directProdSubgroup {α β : Type*} (H₁ : Subgroup (Equiv.Perm α)) (H₂ : Subgroup (Equiv.Perm β)) :
    Subgroup (Equiv.Perm (α ⊕ β)) where
  carrier := {g | ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = Equiv.sumCongr h₁ h₂}
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂, H₁.mul_mem ha₁ ha₂, b₁ * b₂, H₂.mul_mem hb₁ hb₂, ?_⟩
    ext x; cases x <;> rfl
  one_mem' := ⟨1, H₁.one_mem, 1, H₂.one_mem, by ext x; cases x <;> rfl⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a⁻¹, H₁.inv_mem ha, b⁻¹, H₂.inv_mem hb, ?_⟩
    ext x; cases x <;> rfl

/-- **Direct-Product Heredity**: `P(H₁)` and `P(H₂)` imply `P(H₁ × H₂)` on `α ⊕ β`. -/
theorem hasPropertyP_directProduct {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {H₁ : Subgroup (Equiv.Perm α)} {H₂ : Subgroup (Equiv.Perm β)}
    (hP₁ : HasPropertyP H₁) (hP₂ : HasPropertyP H₂) :
    HasPropertyP (directProdSubgroup H₁ H₂) := by
  intro A hA
  let A₁ : Matrix α α ℂ := A.submatrix Sum.inl Sum.inl
  let A₂ : Matrix β β ℂ := A.submatrix Sum.inr Sum.inr
  have hA₁ : A₁.PosSemidef := hA.submatrix Sum.inl
  have hA₂ : A₂.PosSemidef := hA.submatrix Sum.inr
  let M₁ := orbitGram H₁ A₁
  let M₂ := orbitGram H₂ A₂
  let p₁ := permanent A₁
  let p₂ := permanent A₂
  have hD₁ : (p₁ • (1 : Matrix H₁ H₁ ℂ) - M₁).PosSemidef := hP₁ A₁ hA₁
  have hD₂ : (p₂ • (1 : Matrix H₂ H₂ ℂ) - M₂).PosSemidef := hP₂ A₂ hA₂
  have hM₁ : M₁.PosSemidef := orbitGram_posSemidef H₁ hA₁
  have hI₂ : (p₂ • (1 : Matrix H₂ H₂ ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (permanent_nonneg_of_posSemidef hA₂)
  have hK1 : ((p₁ • (1 : Matrix H₁ H₁ ℂ) - M₁) ⊗ₖ (p₂ • (1 : Matrix H₂ H₂ ℂ))).PosSemidef :=
    posSemidef_kronecker hD₁ hI₂
  have hK2 : (M₁ ⊗ₖ (p₂ • (1 : Matrix H₂ H₂ ℂ) - M₂)).PosSemidef :=
    posSemidef_kronecker hM₁ hD₂
  have hKsum : ((p₁ * p₂) • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂)).PosSemidef := by
    have hEq : (p₁ * p₂) • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂) =
        ((p₁ • (1 : Matrix H₁ H₁ ℂ) - M₁) ⊗ₖ (p₂ • (1 : Matrix H₂ H₂ ℂ))) +
        (M₁ ⊗ₖ (p₂ • (1 : Matrix H₂ H₂ ℂ) - M₂)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
        simp [ha, hb, Matrix.kroneckerMap_apply] <;> ring
    rw [hEq]
    exact hK1.add hK2
  have hlieb : (p₁ * p₂).re ≤ (permanent A).re := by
    have him1 := permanent_im_eq_zero hA₁
    have him2 := permanent_im_eq_zero hA₂
    have hre : (p₁ * p₂).re = p₁.re * p₂.re := by rw [Complex.mul_re, him1, him2]; ring
    rw [hre]
    exact lieb_block_permanent_sum hA
  have hgap : (0 : ℂ) ≤ permanent A - p₁ * p₂ := by
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [Complex.sub_re]; linarith
    · rw [Complex.sub_im, permanent_im_eq_zero hA, Complex.mul_im,
        permanent_im_eq_zero hA₁, permanent_im_eq_zero hA₂]
      ring
  have hKfull : (permanent A • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂)).PosSemidef := by
    have hEq : permanent A • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂) =
        (permanent A - p₁ * p₂) • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) +
        ((p₁ * p₂) • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂)) := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    exact (Matrix.PosSemidef.one.smul hgap).add hKsum
  have hbij : ∀ g : directProdSubgroup H₁ H₂,
      ∃ pq : H₁ × H₂, g.1 = Equiv.sumCongr pq.1.1 pq.2.1 := by
    rintro ⟨g, h₁, hh₁, h₂, hh₂, rfl⟩
    exact ⟨(⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩), rfl⟩
  let f : directProdSubgroup H₁ H₂ → H₁ × H₂ := fun g => Classical.choose (hbij g)
  have hf : ∀ g, g.1 = Equiv.sumCongr (f g).1.1 (f g).2.1 := fun g => Classical.choose_spec (hbij g)
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    apply Subtype.ext
    rw [hf g₁, hf g₂, h]
  have hsub := hKfull.submatrix f
  have hEq : (permanent A • (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) - (M₁ ⊗ₖ M₂)).submatrix f f =
      permanent A • (1 : Matrix (directProdSubgroup H₁ H₂) (directProdSubgroup H₁ H₂) ℂ) -
        orbitGram (directProdSubgroup H₁ H₂) A := by
    ext g₁ g₂
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.kroneckerMap_apply, hf_inj.eq_iff]
    congr 1
    change orbitGram H₁ A₁ (f g₁).1 (f g₂).1 * orbitGram H₂ A₂ (f g₁).2 (f g₂).2 =
      orbitGram (directProdSubgroup H₁ H₂) A g₁ g₂
    simp only [orbitGram, A₁, A₂, Matrix.submatrix_apply]
    rw [hf g₁, hf g₂, Fintype.prod_sum_type]
    simp
  rwa [hEq] at hsub

end LiebSolvable
end
