module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.FirstOrderFockCut
public import LiebSolvable.FrameInductionClosure
public import LiebSolvable.S2WrS4Analytic
public import LiebSolvable.S2WrS4Step2
public import LiebSolvable.S2WrS4Step3

@[expose] public section

/-!
# S2WrS4Complete: Unconditional Pure-Analytic Proof of `P(S_2 ≀ S_4)`

Closes 100% end-to-end with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms:
- `s2WrS4_ordered_minorant` (Proposition `prop:12-minorants`, Eq. (8))
- `s2WrS4_main_minorant` (Eq. (1): `per(A)/∏ P_i ≥ per(w) + (2/99)X + (1/12)T + (1/2178)V`)
- `hasPropertyP_s2WrS4 : HasPropertyP s2WrS4`
-/

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-! ### 1. Hilbert–Schmidt Pair Inner Product & Balancing Identities -/

private def wrNormSq {κ : Type*} [Fintype κ] (x : κ → ℂ) : ℝ :=
  (∑ c : κ, star (x c) * x c).re

private lemma wrNormSq_nonneg {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    0 ≤ wrNormSq x := by
  unfold wrNormSq
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg (x c).re, sq_nonneg (x c).im]

private lemma wrNormSq_eq_sum_normSq {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    wrNormSq x = ∑ c : κ, Complex.normSq (x c) := by
  unfold wrNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private lemma wrNormSq_smul {κ : Type*} [Fintype κ] (r : ℝ) (x : κ → ℂ) :
    wrNormSq (r • x) = r ^ 2 * wrNormSq x := by
  simp only [wrNormSq_eq_sum_normSq, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.normSq_ofReal, ← pow_two, Finset.mul_sum]

private lemma wrNormSq_csmul {κ : Type*} [Fintype κ] (r : ℝ) (x : κ → ℂ) :
    wrNormSq ((r : ℂ) • x) = r ^ 2 * wrNormSq x := by
  simp only [wrNormSq_eq_sum_normSq, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.normSq_ofReal, ← pow_two, Finset.mul_sum]

private lemma wr_inner_self_ofReal {κ : Type*} [Fintype κ] (x : κ → ℂ) :
    (∑ c : κ, star (x c) * x c) = (wrNormSq x : ℂ) := by
  apply Complex.ext
  · simp [wrNormSq]
  · simp only [Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma wr_pair_permanent_eq {κ : Type*} [Fintype κ] (p q : κ → ℂ) :
    (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re =
      wrNormSq p * wrNormSq q + Complex.normSq (∑ c : κ, star (p c) * q c) := by
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro h; have := congr_arg (fun g : Equiv.Perm (Fin 2) => g 0) h; simp at this
    norm_num [Fintype.card_perm, Nat.factorial, hne]
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _) := by
    intro h; simp only [Finset.mem_singleton] at h
    have := congr_arg (fun g : Equiv.Perm (Fin 2) => g 0) h; simp at this
  have hsum : permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ)) =
      ∑ σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))),
        ∏ i, gramMatrix (![p, q] : Fin 2 → κ → ℂ) i (σ i) := by
    unfold permanent
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp [← hS2]
  rw [hsum, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, gramMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re]
  rw [wr_inner_self_ofReal p, wr_inner_self_ofReal q, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  have hconj : (∑ c : κ, star (q c) * p c) = star (∑ c : κ, star (p c) * q c) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma wr_pairE_trace_mul {κ : Type*} [Fintype κ]
    (p₁ q₁ p₂ q₂ : κ → ℂ) :
    (pairE p₁ q₁ * pairE p₂ q₂).trace.re / 2 =
      (Complex.normSq (∑ c : κ, star (p₁ c) * p₂ c) +
       Complex.normSq (∑ c : κ, star (q₁ c) * q₂ c) +
       Complex.normSq (∑ c : κ, star (p₁ c) * q₂ c) +
       Complex.normSq (∑ c : κ, star (q₁ c) * p₂ c)) / 2 := by
  have hrank1 (a b : κ → ℂ) :
      (∑ x : κ, ∑ y : κ, (a x * star (a y)) * (b y * star (b x))) =
        (Complex.normSq (∑ c : κ, star (a c) * b c) : ℂ) := by
    have h1 : (∑ x : κ, ∑ y : κ, (a x * star (a y)) * (b y * star (b x))) =
        (∑ y : κ, star (a y) * b y) * (∑ x : κ, star (b x) * a x) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : (∑ x : κ, star (b x) * a x) = star (∑ y : κ, star (a y) * b y) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [star_mul', star_star, mul_comm]
    rw [h1, h2, Complex.star_def, Complex.mul_conj]
  have htr : (pairE p₁ q₁ * pairE p₂ q₂).trace =
      (Complex.normSq (∑ c : κ, star (p₁ c) * p₂ c) : ℂ) +
      (Complex.normSq (∑ c : κ, star (q₁ c) * q₂ c) : ℂ) +
      (Complex.normSq (∑ c : κ, star (p₁ c) * q₂ c) : ℂ) +
      (Complex.normSq (∑ c : κ, star (q₁ c) * p₂ c) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pairE]
    have hexp : ∀ x y : κ,
        (p₁ x * star (p₁ y) + q₁ x * star (q₁ y)) * (p₂ y * star (p₂ x) + q₂ y * star (q₂ x)) =
        (p₁ x * star (p₁ y)) * (p₂ y * star (p₂ x)) +
        (q₁ x * star (q₁ y)) * (q₂ y * star (q₂ x)) +
        (p₁ x * star (p₁ y)) * (q₂ y * star (q₂ x)) +
        (q₁ x * star (q₁ y)) * (p₂ y * star (p₂ x)) := fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hrank1 p₁ p₂, hrank1 q₁ q₂, hrank1 p₁ q₂, hrank1 q₁ p₂]
  rw [htr]
  simp

private lemma wr_pairE_diag_of_balanced {κ : Type*} [Fintype κ]
    (p q : κ → ℂ) (hbal : (∑ c : κ, star (p c) * p c) = ∑ c : κ, star (q c) * q c) :
    (pairE p q * pairE p q).trace.re / 2 =
      (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re := by
  rw [wr_pairE_trace_mul, wr_pair_permanent_eq]
  have hnp : wrNormSq p = wrNormSq q := congr_arg Complex.re hbal
  have h1 : Complex.normSq (∑ c : κ, star (p c) * p c) = wrNormSq p ^ 2 := by
    rw [wr_inner_self_ofReal p, Complex.normSq_ofReal, pow_two]
  have h2 : Complex.normSq (∑ c : κ, star (q c) * q c) = wrNormSq q ^ 2 := by
    rw [wr_inner_self_ofReal q, Complex.normSq_ofReal, pow_two]
  have h3 : Complex.normSq (∑ c : κ, star (q c) * p c) =
      Complex.normSq (∑ c : κ, star (p c) * q c) := by
    have hconj : (∑ c : κ, star (q c) * p c) = star (∑ c : κ, star (p c) * q c) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
    rw [hconj, Complex.star_def, Complex.normSq_conj]
  rw [h1, h2, h3, hnp]
  ring

private lemma wrPairC_eq_trace {κ : Type*} [Fintype κ]
    (v : WrSlot → κ → ℂ) (a b : Fin 4) :
    wrPairC (gramMatrix v) a b =
      (pairE (v (a, 0)) (v (a, 1)) * pairE (v (b, 0)) (v (b, 1))).trace.re / 2 := by
  rw [wr_pairE_trace_mul]
  simp only [wrPairC, gramMatrix, Complex.normSq_eq_norm_sq]

private lemma wr_pairE_mulVec {κ : Type*} [Fintype κ]
    (M : Matrix κ κ ℂ) (hM : Mᴴ = M) (p q : κ → ℂ) :
    pairE (M *ᵥ p) (M *ᵥ q) = M * pairE p q * M := by
  ext a b
  simp only [pairE, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hrow (u : κ → ℂ) :
      (∑ x : κ, M a x * u x) * star (∑ y : κ, M b y * u y) =
        ∑ y : κ, (∑ x : κ, M a x * (u x * star (u y))) * M y b := by
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hMb : star (M b y) = M y b := by
      have := congr_fun (congr_fun hM y) b
      simpa [Matrix.conjTranspose_apply] using this
    rw [star_mul', hMb]; ring
  rw [hrow p, hrow q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma wr_hs_gram_posSemidef {J κ : Type*} [Fintype J] [Fintype κ]
    (H : J → Matrix κ κ ℂ) (hH : ∀ j, (H j).IsHermitian) :
    (Matrix.of fun a b : J => (H a * H b).trace.re / 2).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [Matrix.trace_mul_comm]
  · intro x
    let X : Matrix κ κ ℂ := ∑ a : J, (x a : ℂ) • H a
    have hX_herm : Xᴴ = X := by
      dsimp [X]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, hH a]; simp
    have hquad : star x ⬝ᵥ ((Matrix.of fun a b : J => (H a * H b).trace.re / 2) *ᵥ x) =
        (Xᴴ * X).trace.re / 2 := by
      rw [hX_herm]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, X,
        Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_sum, re_ofReal_mul,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.trace_mul_comm]; ring
    rw [hquad]
    apply div_nonneg _ (by norm_num)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg (X m k).re, sq_nonneg (X m k).im]

private lemma wr_hs_rank_one_posSemidef {J : Type*} [Fintype J]
    (c : J → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (Matrix.of fun a b : J => t * c a * c b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b; simp [mul_comm, mul_left_comm]
  · intro x
    have hq : star x ⬝ᵥ ((Matrix.of fun a b : J => t * c a * c b) *ᵥ x) =
        t * (∑ a : J, x a * c a) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, pow_two,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hq]
    exact mul_nonneg ht (sq_nonneg _)

/-! ### 2. Unified Fock Metric Lift (`ν = 6, t_6 = 10/11` and `ν = 4, t_4 = 6/5`) -/

private lemma wr_unit_diag_mul_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (d₁ d₂ : κ → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun k => d₁ k * d₂ k) * Uᴴ := by
  calc
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
        = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k => d₁ k * d₂ k) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma wr_unit_diag_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (d : κ → ℝ) :
    (U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext k j
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private lemma wr_fock_lift_gram_aux {κ J : Type*} [Fintype κ] [DecidableEq κ] [Fintype J]
    (p q : κ → ℂ) (P t : ℝ) (hP : 0 < P) (ht : 0 ≤ t)
    (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (e l : κ → ℝ) (hl_ge1 : ∀ k, 1 ≤ l k)
    (hdiag_E : Uᴴ * pairE p q * U = Matrix.diagonal (fun k => (e k : ℂ)))
    (i₀ j₀ : κ) (hij : i₀ ≠ j₀) (hsupp : ∀ k, k ≠ i₀ → k ≠ j₀ → e k = 0)
    (_hsum_e2 : ∑ k : κ, e k ^ 2 = 2 * P)
    (g₀ h₀ : ℝ) (hg₀ : 0 < g₀) (hh₀ : 0 < h₀)
    (hga : (e i₀ / Real.sqrt (2 * P)) ^ 2 = g₀ * (l i₀ ^ 2 - 1))
    (hhb : (e j₀ / Real.sqrt (2 * P)) ^ 2 = h₀ * (l j₀ ^ 2 - 1))
    (hgain : t * (g₀ + h₀) ≤ 1)
    (f g : J → κ → ℂ) :
    let L_half : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) * Uᴴ
    let C_new : Matrix J J ℝ :=
      Matrix.of fun r s => (pairE (L_half *ᵥ f r) (L_half *ᵥ g r) *
        pairE (L_half *ᵥ f s) (L_half *ᵥ g s)).trace.re / 2
    let C_old : Matrix J J ℝ :=
      Matrix.of fun r s => (pairE (f r) (g r) * pairE (f s) (g s)).trace.re / 2
    let c_vec : J → ℝ := fun r => (pairE (f r) (g r) * pairE p q).trace.re / 2
    (C_new - (C_old + Matrix.of fun r s => (t / P) * c_vec r * c_vec s)).PosSemidef := by
  intro L_half C_new C_old c_vec
  have h2P_pos : 0 < 2 * P := by linarith
  have hl_pos : ∀ k, 0 < l k := fun k => lt_of_lt_of_le zero_lt_one (hl_ge1 k)
  let a : ℝ := e i₀ / Real.sqrt (2 * P)
  let b : ℝ := e j₀ / Real.sqrt (2 * P)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      star_trivial, C_new, C_old, c_vec]
    rw [Matrix.trace_mul_comm (pairE (L_half *ᵥ f s) (L_half *ᵥ g s)),
      Matrix.trace_mul_comm (pairE (f s) (g s))]
    ring
  · intro x
    let X₀ : Matrix κ κ ℂ := ∑ r : J, (x r : ℂ) • pairE (f r) (g r)
    have hX₀_herm : X₀ᴴ = X₀ := by
      dsimp [X₀]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.conjTranspose_smul, pairE_isHermitian]; simp
    let X : Matrix κ κ ℂ := Uᴴ * X₀ * U
    have hX_herm : Xᴴ = X := by
      simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX₀_herm,
        Matrix.mul_assoc]
    have hX_diag_im : ∀ k : κ, (X k k).im = 0 := fun k => by
      have h := congr_fun (congr_fun hX_herm k) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
    have hquad_old : star x ⬝ᵥ (C_old *ᵥ x) = (∑ k : κ, ∑ m : κ, Complex.normSq (X k m)) / 2 := by
      have h1 : star x ⬝ᵥ (C_old *ᵥ x) = (X₀ᴴ * X₀).trace.re / 2 := by
        rw [hX₀_herm]
        simp only [dotProduct, Matrix.mulVec, C_old, Matrix.of_apply, star_trivial, X₀,
          Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_sum, re_ofReal_mul,
          Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.trace_mul_comm]; ring
      have h2 : (X₀ᴴ * X₀).trace = (Xᴴ * X).trace := by
        have hXX : Xᴴ * X = Uᴴ * (X₀ᴴ * X₀) * U := by
          dsimp [X]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
        rw [hXX]
        calc
          (X₀ᴴ * X₀).trace = (X₀ᴴ * X₀ * (U * Uᴴ)).trace := by rw [hU2, Matrix.mul_one]
          _ = ((X₀ᴴ * X₀ * U) * Uᴴ).trace := by rw [← Matrix.mul_assoc]
          _ = (Uᴴ * (X₀ᴴ * X₀ * U)).trace := Matrix.trace_mul_comm _ _
          _ = (Uᴴ * (X₀ᴴ * X₀) * U).trace := by simp only [Matrix.mul_assoc]
      have h3 : (Xᴴ * X).trace.re = ∑ k : κ, ∑ m : κ, Complex.normSq (X k m) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      rw [h1, h2, h3]
    have hquad_new : star x ⬝ᵥ (C_new *ᵥ x) =
        (∑ k : κ, ∑ m : κ, (l k * l m) * Complex.normSq (X k m)) / 2 := by
      let X₁ : Matrix κ κ ℂ := ∑ r : J, (x r : ℂ) • pairE (L_half *ᵥ f r) (L_half *ᵥ g r)
      have hX₁_eq : X₁ = L_half * X₀ * L_half := by
        dsimp [X₁, X₀]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [wr_pairE_mulVec L_half (wr_unit_diag_conjTranspose U _), Matrix.mul_smul, Matrix.smul_mul]
      have hX₁_herm : X₁ᴴ = X₁ := by
        have hLh : L_halfᴴ = L_half := wr_unit_diag_conjTranspose U _
        rw [hX₁_eq, Matrix.conjTranspose_mul, hLh, Matrix.conjTranspose_mul, hX₀_herm, hLh]
        dsimp [L_half]
        simp only [Matrix.mul_assoc]
      have h1 : star x ⬝ᵥ (C_new *ᵥ x) = (X₁ᴴ * X₁).trace.re / 2 := by
        rw [hX₁_herm]
        simp only [dotProduct, Matrix.mulVec, C_new, Matrix.of_apply, star_trivial, X₁,
          Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_sum, re_ofReal_mul,
          Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.trace_mul_comm]; ring
      let D : Matrix κ κ ℂ := Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ))
      let Y : Matrix κ κ ℂ := D * X * D
      have hY : Uᴴ * X₁ * U = Y := by
        rw [hX₁_eq]
        dsimp [L_half, X, D, Y]
        calc
          Uᴴ * ((U * D * Uᴴ) * X₀ * (U * D * Uᴴ)) * U
              = (Uᴴ * U) * D * (Uᴴ * X₀ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = D * (Uᴴ * X₀ * U) * D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      have h2 : (X₁ᴴ * X₁).trace = (Yᴴ * Y).trace := by
        rw [← hY]
        have hEq : (Uᴴ * X₁ * U)ᴴ * (Uᴴ * X₁ * U) = Uᴴ * (X₁ᴴ * X₁) * U := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
        rw [hEq]
        calc
          (X₁ᴴ * X₁).trace = (X₁ᴴ * X₁ * (U * Uᴴ)).trace := by rw [hU2, Matrix.mul_one]
          _ = ((X₁ᴴ * X₁ * U) * Uᴴ).trace := by rw [← Matrix.mul_assoc]
          _ = (Uᴴ * (X₁ᴴ * X₁ * U)).trace := Matrix.trace_mul_comm _ _
          _ = (Uᴴ * (X₁ᴴ * X₁) * U).trace := by simp only [Matrix.mul_assoc]
      have hYent : ∀ k m : κ, Y k m = (Real.sqrt (l k) : ℂ) * X k m * (Real.sqrt (l m) : ℂ) := by
        intro k m; dsimp [Y, D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have h3 : (Yᴴ * Y).trace.re =
          ∑ k : κ, ∑ m : κ, (l k * l m) * Complex.normSq (X k m) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        rw [hYent k m]
        have hnorm : (star ((Real.sqrt (l k) : ℂ) * X k m * (Real.sqrt (l m) : ℂ)) *
              ((Real.sqrt (l k) : ℂ) * X k m * (Real.sqrt (l m) : ℂ))).re =
            Complex.normSq ((Real.sqrt (l k) : ℂ) * X k m * (Real.sqrt (l m) : ℂ)) := by
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
          ring
        rw [hnorm, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
          Real.mul_self_sqrt (hl_pos k).le, Real.mul_self_sqrt (hl_pos m).le]
        ring
      rw [h1, h2, h3]
    have hquad_rank : star x ⬝ᵥ ((Matrix.of fun r s => (t / P) * c_vec r * c_vec s) *ᵥ x) =
        (t * Complex.normSq ((a : ℂ) * X i₀ i₀ + (b : ℂ) * X j₀ j₀)) / 2 := by
      have hlin : (∑ r : J, x r * c_vec r) =
          (e i₀ * (X i₀ i₀).re + e j₀ * (X j₀ j₀).re) / 2 := by
        have h1 : (∑ r : J, x r * c_vec r) = (X₀ * pairE p q).trace.re / 2 := by
          simp only [c_vec, X₀, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul, Complex.re_sum, re_ofReal_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => by ring
        have h2 : (X₀ * pairE p q).trace = (X * Matrix.diagonal (fun k => (e k : ℂ))).trace := by
          rw [← hdiag_E]
          dsimp [X]
          calc
            (X₀ * pairE p q).trace = (X₀ * pairE p q * (U * Uᴴ)).trace := by
              rw [hU2, Matrix.mul_one]
            _ = ((X₀ * pairE p q * U) * Uᴴ).trace := by rw [← Matrix.mul_assoc]
            _ = (Uᴴ * (X₀ * pairE p q * U)).trace := Matrix.trace_mul_comm _ _
            _ = (Uᴴ * X₀ * (U * Uᴴ) * pairE p q * U).trace := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Uᴴ * X₀ * U * (Uᴴ * pairE p q * U)).trace := by
              simp only [Matrix.mul_assoc]
        have h3 : (X * Matrix.diagonal (fun k => (e k : ℂ))).trace.re =
            e i₀ * (X i₀ i₀).re + e j₀ * (X j₀ j₀).re := by
          rw [Matrix.trace, Complex.re_sum]
          simp only [Matrix.diag]
          have hsub : ∑ k ∈ ({i₀, j₀} : Finset κ), ((X * Matrix.diagonal (fun k => (e k : ℂ))) k k).re =
              ∑ k : κ, ((X * Matrix.diagonal (fun k => (e k : ℂ))) k k).re := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Matrix.mul_diagonal, hsupp k hk.1 hk.2]
          rw [← hsub, Finset.sum_pair hij]
          simp only [Matrix.mul_diagonal, re_mul_ofReal]; ring
        rw [h1, h2, h3]
      have hq : star x ⬝ᵥ ((Matrix.of fun r s => (t / P) * c_vec r * c_vec s) *ᵥ x) =
          (t / P) * (∑ r : J, x r * c_vec r) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, pow_two,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hq, hlin]
      have hns : Complex.normSq ((a : ℂ) * X i₀ i₀ + (b : ℂ) * X j₀ j₀) =
          (a * (X i₀ i₀).re + b * (X j₀ j₀).re) ^ 2 := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hX_diag_im i₀, hX_diag_im j₀]
        ring
      rw [hns]
      dsimp [a, b]
      have hsq : Real.sqrt (2 * P) ^ 2 = 2 * P := Real.sq_sqrt h2P_pos.le
      have hsq_ne : Real.sqrt (2 * P) ≠ 0 := (Real.sqrt_pos.mpr h2P_pos).ne'
      field_simp [hP.ne', hsq_ne]
      rw [mul_comm P 2, hsq]
      ring
    have hhs := wr_diagonal_hs_bound l hl_ge1 hij hg₀ hh₀ ht hgain hga hhb X
    have hsub_quad : star x ⬝ᵥ ((C_new - (C_old + Matrix.of fun r s => (t / P) * c_vec r * c_vec s)) *ᵥ x) =
        star x ⬝ᵥ (C_new *ᵥ x) - star x ⬝ᵥ (C_old *ᵥ x) -
          star x ⬝ᵥ ((Matrix.of fun r s => (t / P) * c_vec r * c_vec s) *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]; ring
    rw [hsub_quad, hquad_new, hquad_old, hquad_rank]
    have hdiff_sum : (∑ k : κ, ∑ m : κ, (l k * l m) * Complex.normSq (X k m)) -
          (∑ k : κ, ∑ m : κ, Complex.normSq (X k m)) =
        ∑ k : κ, ∑ m : κ, (l k * l m - 1) * Complex.normSq (X k m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith

private lemma wr_fock_lift_core {ν : ℕ} (hν : 0 < ν) {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    (p q : κ → ℂ)
    (hbal : (∑ c : κ, star (p c) * p c) = ∑ c : κ, star (q c) * q c)
    (hP : 0 < (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re)
    (t : ℝ) (ht : 0 ≤ t)
    (hslot : ∀ (l μ : Fin ν → ℝ), (∀ r, l r ^ ν = 1 + (2 * ν : ℝ) * μ r) →
      (∏ r, l r) ≤ 1 + 2 * ∑ r, μ r)
    (hmode : ∀ {a b u v : ℝ}, a ^ 2 + b ^ 2 = 1 →
      u ^ ν = 1 + (2 * ν : ℝ) * a ^ 2 → v ^ ν = 1 + (2 * ν : ℝ) * b ^ 2 →
      ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
        a ^ 2 = g * (u ^ 2 - 1) ∧ b ^ 2 = h * (v ^ 2 - 1) ∧ t * (g + h) ≤ 1) :
    ∃ L_half : Matrix κ κ ℂ,
      L_halfᴴ = L_half ∧
      (∀ x : κ → ℂ, wrNormSq x ≤ wrNormSq (L_half *ᵥ x)) ∧
      (∀ rest : Fin ν → κ → ℂ,
        (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re *
          (permanent (gramMatrix (fun r => L_half *ᵥ rest r))).re ≤
        (permanent (gramMatrix (Sum.elim (![p, q] : Fin 2 → κ → ℂ) rest))).re) ∧
      (∀ (J : Type) [Fintype J] (f g : J → κ → ℂ),
        let P := (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re
        let C_new : Matrix J J ℝ :=
          Matrix.of fun a b => (pairE (L_half *ᵥ f a) (L_half *ᵥ g a) *
            pairE (L_half *ᵥ f b) (L_half *ᵥ g b)).trace.re / 2
        let C_old : Matrix J J ℝ :=
          Matrix.of fun a b => (pairE (f a) (g a) * pairE (f b) (g b)).trace.re / 2
        let c_vec : J → ℝ := fun a => (pairE (f a) (g a) * pairE p q).trace.re / 2
        (C_new - (C_old + Matrix.of fun a b => (t / P) * c_vec a * c_vec b)).PosSemidef) := by
  let P : ℝ := (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re
  have hE_psd : (pairE p q).PosSemidef := pairE_posSemidef p q
  have hE_herm : (pairE p q).IsHermitian := hE_psd.isHermitian
  let U : Matrix κ κ ℂ := hE_herm.eigenvectorUnitary.1
  let e : κ → ℝ := hE_herm.eigenvalues
  have hU1 : Uᴴ * U = 1 := by
    dsimp [U]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hE_herm.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := by
    dsimp [U]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hE_herm.eigenvectorUnitary
  have hspec : pairE p q = U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ := by
    dsimp [U, e]; rw [← Matrix.star_eq_conjTranspose]
    simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hE_herm.spectral_theorem
  have hdiag_E : Uᴴ * pairE p q * U = Matrix.diagonal (fun k => (e k : ℂ)) := by
    rw [hspec]
    calc
      Uᴴ * (U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun k => (e k : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (e k : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨i₀, j₀, hij, hsupp⟩ := wr_pairE_diagonal_support p q U e hdiag_E
  have hEE : pairE p q * pairE p q = U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [wr_unit_diag_mul_diag U hU1]
    apply congr_arg (fun d => U * Matrix.diagonal d * Uᴴ)
    funext k; rw [← Complex.ofReal_mul, pow_two]
  have hsum_e2 : ∑ k : κ, e k ^ 2 = 2 * P := by
    have htr1 : (pairE p q * pairE p q).trace = ((∑ k : κ, e k ^ 2 : ℝ) : ℂ) := by
      rw [hEE, Complex.ofReal_sum]
      calc
        (U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)) * Uᴴ).trace
            = (Uᴴ * (U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ))).trace := by
              rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ))).trace := by rw [hU1, Matrix.one_mul]
        _ = ∑ k : κ, ((e k ^ 2 : ℝ) : ℂ) := Matrix.trace_diagonal _
    have htr2 : (pairE p q * pairE p q).trace.re = 2 * P := by
      have h := wr_pairE_diag_of_balanced p q hbal
      linarith
    rw [htr1, Complex.ofReal_re] at htr2
    exact htr2
  have h2P_pos : 0 < 2 * P := by linarith
  let μ : κ → ℝ := fun k => e k ^ 2 / (2 * P)
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k => div_nonneg (sq_nonneg _) h2P_pos.le
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
  let l : κ → ℝ := fun k => (1 + (2 * ν : ℝ) * μ k) ^ (1 / (ν : ℝ))
  have hl_ge1 : ∀ k, 1 ≤ l k := fun k => by
    dsimp [l]
    have hbase : 1 ≤ 1 + (2 * ν : ℝ) * μ k := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν) (hμ_nn k)]
    calc
      (1 : ℝ) = (1 + (2 * ν : ℝ) * μ k) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (1 + (2 * ν : ℝ) * μ k) ^ (1 / (ν : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase (by positivity)
  have hl_pos : ∀ k, 0 < l k := fun k => lt_of_lt_of_le zero_lt_one (hl_ge1 k)
  have hl_pow : ∀ k, l k ^ ν = 1 + (2 * ν : ℝ) * μ k := fun k => by
    dsimp [l]
    have hnn : 0 ≤ 1 + (2 * ν : ℝ) * μ k := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ν) (hμ_nn k)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel hνR.ne', Real.rpow_one]
  let L_half : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) * Uᴴ
  refine ⟨L_half, wr_unit_diag_conjTranspose U _, ?_, ?_, ?_⟩
  -- Property 2: norm non-decreasing
  · intro x
    let y : κ → ℂ := Uᴴ *ᵥ x
    have hx_norm : wrNormSq x = wrNormSq y := by
      have hg := gramMatrix_mulVec_unitary (fun (_ : Unit) => x) U hU2
      have h00 := congr_fun (congr_fun hg ()) ()
      exact congr_arg Complex.re h00.symm
    have hLx_norm : wrNormSq (L_half *ᵥ x) =
        ∑ k : κ, l k * Complex.normSq (y k) := by
      have hg := gramMatrix_mulVec_unitary (fun (_ : Unit) => L_half *ᵥ x) U hU2
      have h00 := congr_fun (congr_fun hg ()) ()
      have hvec : Uᴴ *ᵥ (L_half *ᵥ x) = Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) *ᵥ y := by
        dsimp [L_half, y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hmul : Uᴴ * (U * Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) * Uᴴ) =
            Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) * Uᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
        rw [hmul]
      have hre : wrNormSq (L_half *ᵥ x) = wrNormSq (Matrix.diagonal (fun k => (Real.sqrt (l k) : ℂ)) *ᵥ y) := by
        have h1 : wrNormSq (L_half *ᵥ x) = (gramMatrix (fun (_ : Unit) => L_half *ᵥ x) () ()).re := rfl
        rw [h1, ← h00]
        change (gramMatrix (fun (_ : Unit) => Uᴴ *ᵥ (L_half *ᵥ x)) () ()).re = _
        rw [hvec]; rfl
      rw [hre, wrNormSq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_diagonal, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hl_pos k).le]
    rw [hx_norm, hLx_norm, wrNormSq_eq_sum_normSq]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (hl_ge1 k) (Complex.normSq_nonneg (y k))
    linarith
  -- Property 3: Permanent lift
  · intro rest
    let rest' : Fin ν → κ → ℂ := fun r => Uᴴ *ᵥ rest r
    let sd : κ → ℂ := fun k => (Real.sqrt (l k) : ℂ)
    have hgram : gramMatrix (fun r => L_half *ᵥ rest r) =
        gramMatrix (fun r => Matrix.diagonal sd *ᵥ rest' r) := by
      rw [← gramMatrix_mulVec_unitary (fun r => L_half *ᵥ rest r) U hU2]
      congr 1; funext r
      dsimp [L_half, rest', sd]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hmul : Uᴴ * (U * Matrix.diagonal sd * Uᴴ) = Matrix.diagonal sd * Uᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [hmul]
    have hfac_pos : (0 : ℝ) < (ν.factorial : ℝ) := by positivity
    have hper_eq : (ν.factorial : ℝ) * (permanent (gramMatrix (fun r => L_half *ᵥ rest r))).re =
        ∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * ∏ r : Fin ν, l (γ r) := by
      rw [hgram, permanent_gramMatrix_eq_real_sum, Complex.ofReal_re]
      simp only [Fintype.card_fin]
      rw [mul_div_cancel₀ _ hfac_pos.ne']
      refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
      rw [symTensor_mulVec_diagonal, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      have hprod_l : ∏ r : Fin ν, ‖sd (γ r)‖ ^ 2 = ∏ r : Fin ν, l (γ r) := by
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp [sd]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hl_pos _).le]
      rw [hprod_l, mul_comm]
    have hsum_le : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * ∏ r : Fin ν, l (γ r)) ≤
        ∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * (1 + 2 * ∑ r : Fin ν, μ (γ r)) :=
      Finset.sum_le_sum fun γ _ =>
        mul_le_mul_of_nonneg_left (hslot (fun r => l (γ r)) (fun r => μ (γ r)) (fun r => hl_pow (γ r)))
          (sq_nonneg _)
    let iν : Fin ν := ⟨0, hν⟩
    have hslot_eq : ∀ r : Fin ν,
        (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * μ (γ r)) =
        ∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * μ (γ iν) := by
      intro r
      let σ : Equiv.Perm (Fin ν) := Equiv.swap iν r
      let eγ : (Fin ν → κ) ≃ (Fin ν → κ) :=
        { toFun := fun γ => γ ∘ σ
          invFun := fun γ => γ ∘ σ.symm
          left_inv := fun γ => funext fun s => congr_arg γ (σ.apply_symm_apply s)
          right_inv := fun γ => funext fun s => congr_arg γ (σ.symm_apply_apply s) }
      refine Fintype.sum_equiv eγ _ _ fun γ => ?_
      change ‖symTensor rest' γ‖ ^ 2 * μ (γ r) = ‖symTensor rest' (γ ∘ σ)‖ ^ 2 * μ (γ (σ iν))
      rw [symTensor_perm_invariant]
      simp [σ]
    have hμ_trace : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * μ (γ iν)) =
        (1 / (2 * P)) * (oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 * oneSlotDensity rest iν).trace.re := by
      let rest_sub := {r : Fin ν // r ≠ iν}
      let hbij : (Fin ν → κ) ≃ κ × (rest_sub → κ) :=
        { toFun := fun γ => (γ iν, fun s => γ s.1)
          invFun := fun z r => if h : r = iν then z.1 else z.2 ⟨r, h⟩
          left_inv := fun γ => by ext r; by_cases h : r = iν <;> simp [h]
          right_inv := fun ⟨k, γ⟩ => Prod.ext (by simp) (by ext s; simp [s.2]) }
      have h1 : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * μ (γ iν)) =
          ∑ k : κ, (oneSlotDensity rest' iν k k).re * μ k := by
        rw [← Fintype.sum_equiv hbij.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        have harg0 : ∀ y : rest_sub → κ, hbij.symm (k, y) iν = k := fun _ => by simp [hbij]
        simp_rw [harg0]
        rw [← Finset.sum_mul]
        congr 1
        simp only [oneSlotDensity, Complex.re_sum]
        refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
        have harg : hbij.symm (k, γ) = fun r => if h : r = iν then k else γ ⟨r, h⟩ := rfl
        rw [harg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h2 : (∑ k : κ, (oneSlotDensity rest' iν k k).re * μ k) =
          (oneSlotDensity rest iν * (U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ)).trace.re := by
        have ha : (∑ k : κ, (oneSlotDensity rest' iν k k).re * μ k) =
            (oneSlotDensity rest' iν * Matrix.diagonal (fun k => (μ k : ℂ))).trace.re := by
          rw [Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.diag, Matrix.mul_diagonal]
          exact (re_mul_ofReal _ _).symm
        rw [ha, oneSlotDensity_mulVec_unitary rest iν U hU2]
        congr 1
        calc
          (Uᴴ * oneSlotDensity rest iν * U * Matrix.diagonal (fun k => (μ k : ℂ))).trace
              = (Uᴴ * (oneSlotDensity rest iν * U * Matrix.diagonal (fun k => (μ k : ℂ)))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (oneSlotDensity rest iν * U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ).trace :=
                Matrix.trace_mul_comm _ _
          _ = (oneSlotDensity rest iν * (U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ)).trace := by
                simp only [Matrix.mul_assoc]
      have hmat : U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ =
          ((1 / (2 * P) : ℝ) : ℂ) • (pairE p q * pairE p q) := by
        rw [hEE]
        calc
          U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ
              = U * (((1 / (2 * P) : ℝ) : ℂ) • Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ))) * Uᴴ := by
                congr 2; ext k₁ k₂
                by_cases h : k₁ = k₂
                · subst h; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply,
                    smul_eq_mul, ← Complex.ofReal_mul, μ]; congr 1; ring
                · simp [h]
          _ = ((1 / (2 * P) : ℝ) : ℂ) • (U * Matrix.diagonal (fun k => ((e k ^ 2 : ℝ) : ℂ)) * Uᴴ) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, h2, hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, re_ofReal_mul,
        Matrix.trace_mul_comm, oneSlotDensity_pair_balanced p q hbal]
    have hrhs_eq : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * (1 + 2 * ∑ r : Fin ν, μ (γ r))) =
        (ν.factorial : ℝ) * (permanent (gramMatrix rest)).re +
          ((ν : ℝ) / P) * (oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 * oneSlotDensity rest iν).trace.re := by
      have hsplit : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * (1 + 2 * ∑ r : Fin ν, μ (γ r))) =
          (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2) +
          2 * ∑ r : Fin ν, ∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2 * μ (γ r) := by
        have h1 : ∀ γ : Fin ν → κ,
            ‖symTensor rest' γ‖ ^ 2 * (1 + 2 * ∑ r : Fin ν, μ (γ r)) =
            ‖symTensor rest' γ‖ ^ 2 + 2 * ∑ r : Fin ν, ‖symTensor rest' γ‖ ^ 2 * μ (γ r) := by
          intro γ; rw [mul_add, mul_one, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, Finset.mul_sum]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2; exact Finset.sum_comm
      rw [hsplit]
      have hterm1 : (∑ γ : Fin ν → κ, ‖symTensor rest' γ‖ ^ 2) =
          (ν.factorial : ℝ) * (permanent (gramMatrix rest)).re := by
        have hg' : gramMatrix rest' = gramMatrix rest := gramMatrix_mulVec_unitary rest U hU2
        rw [← hg', permanent_gramMatrix_eq_real_sum, Complex.ofReal_re]
        simp only [Fintype.card_fin]
        rw [mul_div_cancel₀ _ hfac_pos.ne']
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      rw [hterm1]
      simp_rw [hslot_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hμ_trace]
      congr 1; field_simp [hP.ne']
    have hbound1 : (ν.factorial : ℝ) * (permanent (gramMatrix (fun r => L_half *ᵥ rest r))).re ≤
        (ν.factorial : ℝ) * (permanent (gramMatrix rest)).re +
          ((ν : ℝ) / P) * (oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 * oneSlotDensity rest iν).trace.re :=
      by rw [hper_eq]; exact hsum_le.trans (le_of_eq hrhs_eq)
    have hfock := first_order_fock_cut (0 : Fin 2) iν (![p, q] : Fin 2 → κ → ℂ) rest
    simp only [Fintype.card_fin] at hfock
    have hmul := mul_le_mul_of_nonneg_left hbound1 (div_nonneg hP.le hfac_pos.le)
    have hEqL : P / (ν.factorial : ℝ) * ((ν.factorial : ℝ) *
          (permanent (gramMatrix (fun r => L_half *ᵥ rest r))).re) =
        P * (permanent (gramMatrix (fun r => L_half *ᵥ rest r))).re := by
      field_simp [hfac_pos.ne']
    have hEqR : P / (ν.factorial : ℝ) * ((ν.factorial : ℝ) * (permanent (gramMatrix rest)).re +
          ((ν : ℝ) / P) * (oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 * oneSlotDensity rest iν).trace.re) =
        P * (permanent (gramMatrix rest)).re +
          ((2 : ℝ) * (ν : ℝ) / (((2 : ℕ).factorial : ℝ) * (ν.factorial : ℝ))) *
            (oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 * oneSlotDensity rest iν).trace.re := by
      have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      have hP_ne : P ≠ 0 := hP.ne'
      rw [h2f]; field_simp [hfac_pos.ne', hP_ne]
    rw [hEqL, hEqR] at hmul
    exact hmul.trans hfock
  -- Property 4: HS-Gram Loewner lift (delegated to `wr_fock_lift_gram_aux`)
  · intro J _ f g
    have ha2 : (e i₀ / Real.sqrt (2 * P)) ^ 2 = μ i₀ := by
      dsimp [μ]; rw [div_pow, Real.sq_sqrt h2P_pos.le]
    have hb2 : (e j₀ / Real.sqrt (2 * P)) ^ 2 = μ j₀ := by
      dsimp [μ]; rw [div_pow, Real.sq_sqrt h2P_pos.le]
    have hab : (e i₀ / Real.sqrt (2 * P)) ^ 2 + (e j₀ / Real.sqrt (2 * P)) ^ 2 = 1 := by
      rw [ha2, hb2]
      have hpair : e i₀ ^ 2 + e j₀ ^ 2 = ∑ k : κ, e k ^ 2 := by
        have hsub : ∑ k ∈ ({i₀, j₀} : Finset κ), e k ^ 2 = ∑ k : κ, e k ^ 2 := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hsupp k hk.1 hk.2]; ring
        rw [← hsub, Finset.sum_pair hij]
      dsimp [μ]
      rw [← add_div, hpair, hsum_e2, div_self h2P_pos.ne']
    obtain ⟨g₀, h₀, hg₀, hh₀, hga, hhb, hgain⟩ :=
      hmode hab (by rw [ha2]; exact hl_pow i₀) (by rw [hb2]; exact hl_pow j₀)
    exact wr_fock_lift_gram_aux p q P t hP ht U hU1 hU2 e l hl_ge1 hdiag_E i₀ j₀ hij hsupp
      hsum_e2 g₀ h₀ hg₀ hh₀ hga hhb hgain f g

/-! ### 3. Triangular Pair Rescaling & Twelve Ordered Minorants (`Prop. prop:12-minorants`) -/

private lemma wr_exists_balance_factor {κ : Type*} [Fintype κ]
    (p q : κ → ℂ) (hp : 0 < wrNormSq p) (hq : 0 < wrNormSq q) :
    ∃ α : ℝ, 0 < α ∧
      (∑ c : κ, star ((α • p) c) * (α • p) c) =
      (∑ c : κ, star ((α⁻¹ • q) c) * (α⁻¹ • q) c) := by
  let α : ℝ := Real.sqrt (Real.sqrt (wrNormSq q / wrNormSq p))
  have hα : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hq hp))
  refine ⟨α, hα, ?_⟩
  rw [wr_inner_self_ofReal, wr_inner_self_ofReal]
  congr 1
  rw [wrNormSq_smul, wrNormSq_smul]
  have hα2 : α ^ 2 = Real.sqrt (wrNormSq q / wrNormSq p) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hα4 : (α ^ 2) ^ 2 = wrNormSq q / wrNormSq p := by
    rw [hα2, Real.sq_sqrt (div_nonneg hq.le hp.le)]
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hα_ne]
  have hmul : (α ^ 2) ^ 2 * wrNormSq p = wrNormSq q := by
    rw [hα4, div_mul_cancel₀ _ hp.ne']
  linarith [show α ^ 4 = (α ^ 2) ^ 2 by ring]

private lemma wr_normSq_pos_of_pairP_pos {κ : Type*} [Fintype κ]
    (v : WrSlot → κ → ℂ) (i : Fin 4) (hP : 0 < wrPairP (gramMatrix v) i) :
    0 < wrNormSq (v (i, 0)) ∧ 0 < wrNormSq (v (i, 1)) := by
  have hcs : Complex.normSq (∑ c : κ, star (v (i, 0) c) * v (i, 1) c) ≤
      wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) := by
    let G := gramMatrix (![v (i, 0), v (i, 1)] : Fin 2 → κ → ℂ)
    have hG : G.PosSemidef := gramMatrix_posSemidef _
    let w := ∑ c : κ, star (v (i, 0) c) * v (i, 1) c
    have hq := hG.dotProduct_mulVec_nonneg ![w, -(wrNormSq (v (i, 0)) : ℂ)]
    have hG00 : G 0 0 = (wrNormSq (v (i, 0)) : ℂ) := wr_inner_self_ofReal _
    have hG11 : G 1 1 = (wrNormSq (v (i, 1)) : ℂ) := wr_inner_self_ofReal _
    have hG01 : G 0 1 = w := rfl
    have hG10 : G 1 0 = star w := by
      dsimp [G, gramMatrix, w]; rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [map_mul, Complex.conj_conj, mul_comm]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, hG00, hG11, hG01, hG10] at hq
    have hreal : (star w * ((wrNormSq (v (i, 0)) : ℂ) * w + w * -(wrNormSq (v (i, 0)) : ℂ)) +
        star (-(wrNormSq (v (i, 0)) : ℂ)) * (star w * w + (wrNormSq (v (i, 1)) : ℂ) * -(wrNormSq (v (i, 0)) : ℂ))).re =
        wrNormSq (v (i, 0)) * (wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) - Complex.normSq w) := by
      have hww : star w * w = (Complex.normSq w : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hww]
      have hsn : star (-(wrNormSq (v (i, 0)) : ℂ)) = -(wrNormSq (v (i, 0)) : ℂ) := by
        simp
      rw [hsn]
      have hsimp : star w * ((wrNormSq (v (i, 0)) : ℂ) * w + w * -(wrNormSq (v (i, 0)) : ℂ)) +
          -(wrNormSq (v (i, 0)) : ℂ) * ((Complex.normSq w : ℂ) + (wrNormSq (v (i, 1)) : ℂ) * -(wrNormSq (v (i, 0)) : ℂ)) =
          ((wrNormSq (v (i, 0)) * (wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) - Complex.normSq w) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsimp, Complex.ofReal_re]
    have hnn : 0 ≤ wrNormSq (v (i, 0)) * (wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) - Complex.normSq w) := by
      rw [← hreal]; exact (Complex.nonneg_iff.mp hq).1
    by_cases h0 : wrNormSq (v (i, 0)) = 0
    · have hv0 : ∀ c : κ, v (i, 0) c = 0 := by
        rw [wrNormSq_eq_sum_normSq] at h0
        intro c
        have hc0 : Complex.normSq (v (i, 0) c) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h0 c (Finset.mem_univ c)
        exact Complex.normSq_eq_zero.mp hc0
      have hw0 : w = 0 := by dsimp [w]; simp [hv0]
      change Complex.normSq w ≤ _
      rw [hw0, map_zero, h0, zero_mul]
    · have hpos0 : 0 < wrNormSq (v (i, 0)) := lt_of_le_of_ne (wrNormSq_nonneg _) (Ne.symm h0)
      nlinarith only [hnn, hpos0]
  have hPeq : wrPairP (gramMatrix v) i =
      wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) +
      Complex.normSq (∑ c : κ, star (v (i, 0) c) * v (i, 1) c) := by
    simp only [wrPairP, wrPairW, gramMatrix, norm_mul]
    rw [wr_inner_self_ofReal (v (i, 0)), wr_inner_self_ofReal (v (i, 1)),
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (wrNormSq_nonneg _), Real.norm_of_nonneg (wrNormSq_nonneg _)]
    congr 1
    have hconj : (∑ c : κ, star (v (i, 1) c) * v (i, 0) c) =
        star (∑ c : κ, star (v (i, 0) c) * v (i, 1) c) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
    rw [hconj, norm_star, ← pow_two, Complex.normSq_eq_norm_sq]
  have hprod_pos : 0 < wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) := by linarith
  have h0_nn := wrNormSq_nonneg (v (i, 0))
  have h1_nn := wrNormSq_nonneg (v (i, 1))
  constructor
  · by_contra hle; push Not at hle
    have h0 : wrNormSq (v (i, 0)) = 0 := le_antisymm hle h0_nn
    rw [h0, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
  · by_contra hle; push Not at hle
    have h1 : wrNormSq (v (i, 1)) = 0 := le_antisymm hle h1_nn
    rw [h1, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos

private lemma wr_pair_scale_invariance {κ : Type*} [Fintype κ]
    (v : WrSlot → κ → ℂ) (α : Fin 4 → ℝ) (hα : ∀ i, 0 < α i) :
    let v' : WrSlot → κ → ℂ := fun z => (if z.2 = 0 then α z.1 else (α z.1)⁻¹) • v z
    permanent (gramMatrix v') = permanent (gramMatrix v) ∧
    wrPairW (gramMatrix v') = wrPairW (gramMatrix v) ∧
    (∀ i, wrPairP (gramMatrix v') i = wrPairP (gramMatrix v) i) := by
  intro v'
  let d : WrSlot → ℂ := fun z => ((if z.2 = 0 then α z.1 else (α z.1)⁻¹ : ℝ) : ℂ)
  have hd_star : ∀ z, star (d z) = d z := fun z => by simp [d]
  have hd_0 : ∀ i : Fin 4, d (i, 0) = (α i : ℂ) := fun i => by simp [d]
  have hd_1 : ∀ i : Fin 4, d (i, 1) = (((α i)⁻¹ : ℝ) : ℂ) := fun i => by
    simp [d]
  have hd_pair : ∀ i : Fin 4, d (i, 0) * d (i, 1) = 1 := fun i => by
    rw [hd_0, hd_1, ← Complex.ofReal_mul, mul_inv_cancel₀ (hα i).ne', Complex.ofReal_one]
  have hd_prod : ∏ z : WrSlot, d z = 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fin.prod_univ_two, hd_pair]
  have hG : ∀ z₁ z₂ : WrSlot, gramMatrix v' z₁ z₂ = d z₁ * d z₂ * gramMatrix v z₁ z₂ := by
    intro z₁ z₂
    simp only [gramMatrix, v', Pi.smul_apply, Complex.real_smul, star_mul', d,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hper : permanent (gramMatrix v') = permanent (gramMatrix v) := by
    unfold permanent
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [hG, Finset.prod_mul_distrib]
    rw [hd_prod, one_mul, Fintype.prod_equiv σ (fun z => d (σ z)) d (fun _ => rfl), hd_prod, one_mul]
  have hW : wrPairW (gramMatrix v') = wrPairW (gramMatrix v) := by
    ext i j
    simp only [wrPairW, hG]
    have ht1 : d (i, 0) * d (j, 0) * gramMatrix v (i, 0) (j, 0) *
          (d (i, 1) * d (j, 1) * gramMatrix v (i, 1) (j, 1)) =
        gramMatrix v (i, 0) (j, 0) * gramMatrix v (i, 1) (j, 1) := by
      calc
        _ = (d (i, 0) * d (i, 1)) * (d (j, 0) * d (j, 1)) *
              (gramMatrix v (i, 0) (j, 0) * gramMatrix v (i, 1) (j, 1)) := by ring
        _ = _ := by rw [hd_pair i, hd_pair j, one_mul, one_mul]
    have ht2 : d (i, 0) * d (j, 1) * gramMatrix v (i, 0) (j, 1) *
          (d (i, 1) * d (j, 0) * gramMatrix v (i, 1) (j, 0)) =
        gramMatrix v (i, 0) (j, 1) * gramMatrix v (i, 1) (j, 0) := by
      calc
        _ = (d (i, 0) * d (i, 1)) * (d (j, 0) * d (j, 1)) *
              (gramMatrix v (i, 0) (j, 1) * gramMatrix v (i, 1) (j, 0)) := by ring
        _ = _ := by rw [hd_pair i, hd_pair j, one_mul, one_mul]
    rw [ht1, ht2]
  exact ⟨hper, hW, fun i => by simp only [wrPairP, hW]⟩

private def wrSplit8Equiv (i j k l : Fin 4) (hnd : [i, j, k, l].Nodup) :
    Fin 2 ⊕ Fin 6 ≃ WrSlot := by
  have hij : i ≠ j := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hik : i ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have hil : i ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hjk : j ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hjl : j ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hkl : k ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  let e4f : Fin 4 ≃ Fin 4 :=
    Equiv.ofBijective (![i, j, k, l] : Fin 4 → Fin 4) (by
      have hinj : Function.Injective (![i, j, k, l] : Fin 4 → Fin 4) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
  exact
    { toFun := Sum.elim (fun b => (i, b))
        (![(j, 0), (j, 1), (k, 0), (k, 1), (l, 0), (l, 1)] : Fin 6 → WrSlot)
      invFun := fun z =>
        match e4f.symm z.1 with
        | ⟨0, _⟩ => Sum.inl z.2
        | ⟨1, _⟩ => Sum.inr (if z.2 = 0 then 0 else 1)
        | ⟨2, _⟩ => Sum.inr (if z.2 = 0 then 2 else 3)
        | ⟨3, _⟩ => Sum.inr (if z.2 = 0 then 4 else 5)
      left_inv := by
        have h0 : e4f.symm i = 0 := (Equiv.symm_apply_eq e4f).mpr rfl
        have h1 : e4f.symm j = 1 := (Equiv.symm_apply_eq e4f).mpr rfl
        have h2 : e4f.symm k = 2 := (Equiv.symm_apply_eq e4f).mpr rfl
        have h3 : e4f.symm l = 3 := (Equiv.symm_apply_eq e4f).mpr rfl
        rintro (r | r) <;> fin_cases r <;> simp [h0, h1, h2, h3]
      right_inv := by
        rintro ⟨a, b⟩
        obtain ⟨t, rfl⟩ := e4f.surjective a
        have ht : e4f.symm (e4f t) = t := e4f.symm_apply_apply t
        dsimp only
        rw [ht]
        fin_cases t <;> fin_cases b <;> rfl }

private lemma wr_prod4_of_nodup (f : Fin 4 → ℝ) (i j k l : Fin 4) (hnd : [i, j, k, l].Nodup) :
    (∏ a : Fin 4, f a) = f i * f j * f k * f l := by
  have hij : i ≠ j := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hik : i ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have hil : i ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hjk : j ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hjl : j ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hkl : k ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  let e4f : Fin 4 ≃ Fin 4 :=
    Equiv.ofBijective (![i, j, k, l] : Fin 4 → Fin 4) (by
      have hinj : Function.Injective (![i, j, k, l] : Fin 4 → Fin 4) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
  rw [← Fintype.prod_equiv e4f (fun t => f (e4f t)) f (fun _ => rfl)]
  rw [Fin.prod_univ_four]
  rfl

/-- Proposition `prop:12-minorants` (Eq. (8)): all 12 ordered four-pair minorants. -/
theorem s2WrS4_ordered_minorant (A : WrMatrix) (hA : A.PosSemidef)
    (hP : ∀ a : Fin 4, 0 < wrPairP A a)
    (i j k l : Fin 4) (hnd : [i, j, k, l].Nodup) :
    wrOrdered (wrPairNormalized A i j) (wrPairNormalized A i k) (wrPairNormalized A i l)
      (wrPairNormalized A j k) (wrPairNormalized A j l) (wrPairNormalized A k l) ≤
      (permanent A).re / (∏ a : Fin 4, wrPairP A a) := by
  have hij : i ≠ j := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hik : i ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have hil : i ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hjk : j ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hjl : j ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hkl : k ≠ l := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  obtain ⟨v, hv⟩ := exists_gram_vecs hA
  have hPv : ∀ a : Fin 4, 0 < wrPairP (gramMatrix v) a := fun a => by rw [← hv]; exact hP a
  have hnorm_pos : ∀ a : Fin 4, 0 < wrNormSq (v (a, 0)) ∧ 0 < wrNormSq (v (a, 1)) :=
    fun a => wr_normSq_pos_of_pairP_pos v a (hPv a)
  -- Step 1: Balance pair `i` in identity metric and obtain `L1` (`ν = 6`, `t_6 = 10/11`)
  obtain ⟨αi, hαi_pos, hbal_i⟩ := wr_exists_balance_factor (v (i, 0)) (v (i, 1))
    (hnorm_pos i).1 (hnorm_pos i).2
  let pi0 : WrSlot → ℂ := αi • v (i, 0)
  let qi0 : WrSlot → ℂ := αi⁻¹ • v (i, 1)
  have hPi_eq : (permanent (gramMatrix (![pi0, qi0] : Fin 2 → WrSlot → ℂ))).re = wrPairP A i := by
    rw [wr_pair_permanent_eq, hv]
    have h1 : wrNormSq pi0 * wrNormSq qi0 = wrNormSq (v (i, 0)) * wrNormSq (v (i, 1)) := by
      dsimp [pi0, qi0]
      rw [wrNormSq_smul, wrNormSq_smul]
      field_simp [hαi_pos.ne']
    have h2 : (∑ c : WrSlot, star (pi0 c) * qi0 c) = ∑ c : WrSlot, star (v (i, 0) c) * v (i, 1) c := by
      dsimp [pi0, qi0]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      have hne : (αi : ℂ) ≠ 0 := by exact_mod_cast hαi_pos.ne'
      rw [Complex.ofReal_inv]
      calc
        (αi : ℂ) * (starRingEnd ℂ) (v (i, 0) c) * ((αi : ℂ)⁻¹ * v (i, 1) c)
            = ((αi : ℂ) * (αi : ℂ)⁻¹) * ((starRingEnd ℂ) (v (i, 0) c) * v (i, 1) c) := by ring
        _ = (starRingEnd ℂ) (v (i, 0) c) * v (i, 1) c := by rw [mul_inv_cancel₀ hne, one_mul]
    rw [h1, h2]
    simp only [wrPairP, wrPairW, gramMatrix, norm_mul]
    rw [wr_inner_self_ofReal (v (i, 0)), wr_inner_self_ofReal (v (i, 1)),
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (wrNormSq_nonneg _), Real.norm_of_nonneg (wrNormSq_nonneg _)]
    congr 1
    have hconj : (∑ c : WrSlot, star (v (i, 1) c) * v (i, 0) c) =
        star (∑ c : WrSlot, star (v (i, 0) c) * v (i, 1) c) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
    rw [hconj, norm_star, ← pow_two, Complex.normSq_eq_norm_sq]
  have hPi_pos : 0 < (permanent (gramMatrix (![pi0, qi0] : Fin 2 → WrSlot → ℂ))).re := by
    rw [hPi_eq]; exact hP i
  have : Nontrivial WrSlot := ⟨⟨(0, 0), (0, 1), by decide⟩⟩
  obtain ⟨L1, hL1_herm, hL1_norm, hL1_per, hL1_gram⟩ :=
    wr_fock_lift_core (by decide : 0 < 6) pi0 qi0 hbal_i hPi_pos (10 / 11 : ℝ) (by norm_num)
      (fun l μ h => wr_six_slot_product l μ fun r => by
        have hr := h r; norm_num at hr; exact hr)
      (fun hab hu hv' => wr_six_mode_factors hab (by norm_num at hu; exact hu) (by norm_num at hv'; exact hv'))
  -- Step 2: Balance pair `j` in metric `L1` and obtain `L2` (`ν = 4`, `t_4 = 6/5`)
  have hj0_pos : 0 < wrNormSq (L1 *ᵥ v (j, 0)) := lt_of_lt_of_le (hnorm_pos j).1 (hL1_norm _)
  have hj1_pos : 0 < wrNormSq (L1 *ᵥ v (j, 1)) := lt_of_lt_of_le (hnorm_pos j).2 (hL1_norm _)
  obtain ⟨αj, hαj_pos, hbal_j⟩ := wr_exists_balance_factor (L1 *ᵥ v (j, 0)) (L1 *ᵥ v (j, 1))
    hj0_pos hj1_pos
  let pj1 : WrSlot → ℂ := αj • (L1 *ᵥ v (j, 0))
  let qj1 : WrSlot → ℂ := αj⁻¹ • (L1 *ᵥ v (j, 1))
  have hPj1_pos : 0 < (permanent (gramMatrix (![pj1, qj1] : Fin 2 → WrSlot → ℂ))).re := by
    rw [wr_pair_permanent_eq]
    have h1 : 0 < wrNormSq pj1 := by
      dsimp [pj1]; rw [wrNormSq_smul]; exact mul_pos (pow_pos hαj_pos 2) hj0_pos
    have h2 : 0 < wrNormSq qj1 := by
      dsimp [qj1]; rw [wrNormSq_smul]; exact mul_pos (pow_pos (inv_pos.mpr hαj_pos) 2) hj1_pos
    linarith [mul_pos h1 h2, Complex.normSq_nonneg (∑ c : WrSlot, star (pj1 c) * qj1 c)]
  obtain ⟨L2, hL2_herm, hL2_norm, hL2_per, hL2_gram⟩ :=
    wr_fock_lift_core (by decide : 0 < 4) pj1 qj1 hbal_j hPj1_pos (6 / 5 : ℝ) (by norm_num)
      (fun l μ h => wr_four_slot_product l μ fun r => by
        have hr := h r; norm_num at hr; exact hr)
      (fun hab hu hv' => wr_four_mode_factors hab (by norm_num at hu; exact hu) (by norm_num at hv'; exact hv'))
  -- Step 3: Balance pairs `k` and `l` in composite metric `L2 * L1`
  have hk0_pos : 0 < wrNormSq (L2 *ᵥ (L1 *ᵥ v (k, 0))) :=
    lt_of_lt_of_le (hnorm_pos k).1 ((hL1_norm _).trans (hL2_norm _))
  have hk1_pos : 0 < wrNormSq (L2 *ᵥ (L1 *ᵥ v (k, 1))) :=
    lt_of_lt_of_le (hnorm_pos k).2 ((hL1_norm _).trans (hL2_norm _))
  obtain ⟨αk, hαk_pos, hbal_k⟩ := wr_exists_balance_factor
    (L2 *ᵥ (L1 *ᵥ v (k, 0))) (L2 *ᵥ (L1 *ᵥ v (k, 1))) hk0_pos hk1_pos
  have hl0_pos : 0 < wrNormSq (L2 *ᵥ (L1 *ᵥ v (l, 0))) :=
    lt_of_lt_of_le (hnorm_pos l).1 ((hL1_norm _).trans (hL2_norm _))
  have hl1_pos : 0 < wrNormSq (L2 *ᵥ (L1 *ᵥ v (l, 1))) :=
    lt_of_lt_of_le (hnorm_pos l).2 ((hL1_norm _).trans (hL2_norm _))
  obtain ⟨αl, hαl_pos, hbal_l⟩ := wr_exists_balance_factor
    (L2 *ᵥ (L1 *ᵥ v (l, 0))) (L2 *ᵥ (L1 *ᵥ v (l, 1))) hl0_pos hl1_pos
  -- Assemble the single initial triangular pair rescaling `α : Fin 4 → ℝ`
  let α : Fin 4 → ℝ := fun a =>
    if a = i then αi else if a = j then αj else if a = k then αk else αl
  have hα_pos : ∀ a : Fin 4, 0 < α a := fun a => by
    dsimp [α]; split_ifs <;> assumption
  have hα_i : α i = αi := by simp [α]
  have hα_j : α j = αj := by simp [α, hij.symm]
  have hα_k : α k = αk := by simp [α, hik.symm, hjk.symm]
  have hα_l : α l = αl := by simp [α, hil.symm, hjl.symm, hkl.symm]
  let v' : WrSlot → WrSlot → ℂ := fun z => (if z.2 = 0 then α z.1 else (α z.1)⁻¹) • v z
  obtain ⟨hper_v', hW_v', hP_v'⟩ := wr_pair_scale_invariance v α hα_pos
  rw [← hv] at hper_v' hW_v' hP_v'
  -- Verify `v'` matches the chosen scaled vectors at `i, j, k, l`
  have hv'_i0 : v' (i, 0) = pi0 := by simp [v', pi0, hα_i]
  have hv'_i1 : v' (i, 1) = qi0 := by simp [v', qi0, hα_i]
  have hv'_j0 : L1 *ᵥ v' (j, 0) = pj1 := by
    simp [v', pj1, hα_j, Matrix.mulVec_smul]
  have hv'_j1 : L1 *ᵥ v' (j, 1) = qj1 := by
    simp [v', qj1, hα_j, Matrix.mulVec_smul]
  have hv'_k0 : L2 *ᵥ (L1 *ᵥ v' (k, 0)) = αk • (L2 *ᵥ (L1 *ᵥ v (k, 0))) := by
    simp [v', hα_k, Matrix.mulVec_smul]
  have hv'_k1 : L2 *ᵥ (L1 *ᵥ v' (k, 1)) = αk⁻¹ • (L2 *ᵥ (L1 *ᵥ v (k, 1))) := by
    simp [v', hα_k, Matrix.mulVec_smul]
  have hv'_l0 : L2 *ᵥ (L1 *ᵥ v' (l, 0)) = αl • (L2 *ᵥ (L1 *ᵥ v (l, 0))) := by
    simp [v', hα_l, Matrix.mulVec_smul]
  have hv'_l1 : L2 *ᵥ (L1 *ᵥ v' (l, 1)) = αl⁻¹ • (L2 *ᵥ (L1 *ᵥ v (l, 1))) := by
    simp [v', hα_l, Matrix.mulVec_smul]
  -- Define `S` and `B` on `Fin 3` corresponding to `idx = ![j, k, l]`
  let idx : Fin 3 → Fin 4 := ![j, k, l]
  let f3 : Fin 3 → WrSlot → ℂ := fun r => v' (idx r, 0)
  let g3 : Fin 3 → WrSlot → ℂ := fun r => v' (idx r, 1)
  let C_old : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s => (pairE (f3 r) (g3 r) * pairE (f3 s) (g3 s)).trace.re / 2
  let c_vec : Fin 3 → ℝ := fun r => (pairE (f3 r) (g3 r) * pairE pi0 qi0).trace.re / 2
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    C_old + Matrix.of fun r s => ((10 / 11 : ℝ) / wrPairP A i) * c_vec r * c_vec s
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s => (pairE (L1 *ᵥ f3 r) (L1 *ᵥ g3 r) *
      pairE (L1 *ᵥ f3 s) (L1 *ᵥ g3 s)).trace.re / 2
  have hBS : (B - S).PosSemidef := by
    have h := hL1_gram (Fin 3) f3 g3
    simpa only [hPi_eq, B, S, C_old, c_vec] using h
  have hS_psd : S.PosSemidef :=
    (wr_hs_gram_posSemidef (fun r => pairE (f3 r) (g3 r)) (fun r => pairE_isHermitian _ _)).add
      (wr_hs_rank_one_posSemidef c_vec ((10 / 11 : ℝ) / wrPairP A i)
        (div_nonneg (by norm_num) (hP i).le))
  -- Entrywise dominance `T ≤ S` where `T` uses `wrPairW A`
  have hC_ge_W : ∀ r s : Fin 3, wrPairW A (idx r) (idx s) ≤ C_old r s := fun r s => by
    have h1 := wrPairW_le_pairC (gramMatrix v') (idx r) (idx s)
    rw [hW_v', wrPairC_eq_trace] at h1
    exact h1
  have hc_ge_W : ∀ r : Fin 3, wrPairW A (idx r) i ≤ c_vec r := fun r => by
    have h1 := wrPairW_le_pairC (gramMatrix v') (idx r) i
    rw [hW_v', wrPairC_eq_trace, hv'_i0, hv'_i1] at h1
    exact h1
  have hW_nn : ∀ a b : Fin 4, 0 ≤ wrPairW A a b := fun a b =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  let T : Matrix (Fin 3) (Fin 3) ℝ := fun r s =>
    wrPairW A (idx r) (idx s) + ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A (idx r) i * wrPairW A (idx s) i
  have hT_nn : ∀ r s : Fin 3, 0 ≤ T r s := fun r s =>
    add_nonneg (hW_nn _ _) (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (hP i).le) (hW_nn _ _)) (hW_nn _ _))
  have hT_le_S : ∀ r s : Fin 3, T r s ≤ S r s := fun r s => by
    dsimp only [T, S, Matrix.add_apply, Matrix.of_apply]
    have ht : 0 ≤ (10 / 11 : ℝ) / wrPairP A i := div_nonneg (by norm_num) (hP i).le
    have hm1 : wrPairW A (idx r) i * wrPairW A (idx s) i ≤ c_vec r * c_vec s :=
      mul_le_mul (hc_ge_W r) (hc_ge_W s) (hW_nn _ _) ((hW_nn _ _).trans (hc_ge_W r))
    have hm2 := mul_le_mul_of_nonneg_left hm1 ht
    linarith [hC_ge_W r s]
  have hS00 : 0 < S 0 0 := lt_of_lt_of_le (hP j) (by
    have h1 : wrPairP A j ≤ T 0 0 := by
      change wrPairW A j j ≤ wrPairW A j j + ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A j i * wrPairW A j i
      have hnn : 0 ≤ ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A j i * wrPairW A j i :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (hP i).le) (hW_nn j i)) (hW_nn j i)
      linarith
    exact h1.trans (hT_le_S 0 0))
  have hS11 : 0 < S 1 1 := lt_of_lt_of_le (hP k) (by
    have h1 : wrPairP A k ≤ T 1 1 := by
      change wrPairW A k k ≤ wrPairW A k k + ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A k i * wrPairW A k i
      have hnn : 0 ≤ ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A k i * wrPairW A k i :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (hP i).le) (hW_nn k i)) (hW_nn k i)
      linarith
    exact h1.trans (hT_le_S 1 1))
  have hS22 : 0 < S 2 2 := lt_of_lt_of_le (hP l) (by
    have h1 : wrPairP A l ≤ T 2 2 := by
      change wrPairW A l l ≤ wrPairW A l l + ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A l i * wrPairW A l i
      have hnn : 0 ≤ ((10 / 11 : ℝ) / wrPairP A i) * wrPairW A l i * wrPairW A l i :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (hP i).le) (hW_nn l i)) (hW_nn l i)
      linarith
    exact h1.trans (hT_le_S 2 2))
  have hS01 : 0 ≤ S 0 1 := (hT_nn 0 1).trans (hT_le_S 0 1)
  have hS02 : 0 ≤ S 0 2 := (hT_nn 0 2).trans (hT_le_S 0 2)
  have hS12 : 0 ≤ S 1 2 := (hT_nn 1 2).trans (hT_le_S 1 2)
  have hSp : 0 < S 1 1 * S 2 2 + S 1 2 ^ 2 := by nlinarith only [mul_pos hS11 hS22, sq_nonneg (S 1 2)]
  -- Second lift (`ν = 4`, `t_4 = 6/5`) on the terminal 2 pairs `{k, l}`
  let f2 : Fin 2 → WrSlot → ℂ := ![L1 *ᵥ v' (k, 0), L1 *ᵥ v' (l, 0)]
  let g2 : Fin 2 → WrSlot → ℂ := ![L1 *ᵥ v' (k, 1), L1 *ᵥ v' (l, 1)]
  let m_val : ℝ := (pairE (L2 *ᵥ f2 0) (L2 *ᵥ g2 0) * pairE (L2 *ᵥ f2 0) (L2 *ᵥ g2 0)).trace.re / 2
  let n_val : ℝ := (pairE (L2 *ᵥ f2 1) (L2 *ᵥ g2 1) * pairE (L2 *ᵥ f2 1) (L2 *ᵥ g2 1)).trace.re / 2
  let z_val : ℝ := (pairE (L2 *ᵥ f2 0) (L2 *ᵥ g2 0) * pairE (L2 *ᵥ f2 1) (L2 *ᵥ g2 1)).trace.re / 2
  let F_val : ℝ := (permanent (gramMatrix (Sum.elim
    (![L2 *ᵥ f2 0, L2 *ᵥ g2 0] : Fin 2 → WrSlot → ℂ)
    (![L2 *ᵥ f2 1, L2 *ᵥ g2 1] : Fin 2 → WrSlot → ℂ)))).re
  have hB00_eq : B 0 0 = (permanent (gramMatrix (![pj1, qj1] : Fin 2 → WrSlot → ℂ))).re := by
    dsimp only [B, Matrix.of_apply, f3, g3, idx]
    simp only [Matrix.cons_val_zero, hv'_j0, hv'_j1]
    exact wr_pairE_diag_of_balanced pj1 qj1 hbal_j
  have hnext : ∀ x y : ℝ, wrTailQuadratic B x y +
      ((6 / 5 : ℝ) / B 0 0) * (wrTailCoupling B x y) ^ 2 ≤
      m_val * x ^ 2 + 2 * z_val * x * y + n_val * y ^ 2 := by
    intro x y
    have h4 := hL2_gram (Fin 2) f2 g2
    have hq := h4.dotProduct_mulVec_nonneg (![x, y] : Fin 2 → ℝ)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.of_apply] at hq
    have hB11 : (pairE (f2 0) (g2 0) * pairE (f2 0) (g2 0)).trace.re / 2 = B 1 1 := rfl
    have hB22 : (pairE (f2 1) (g2 1) * pairE (f2 1) (g2 1)).trace.re / 2 = B 2 2 := rfl
    have hB12 : (pairE (f2 0) (g2 0) * pairE (f2 1) (g2 1)).trace.re / 2 = B 1 2 := rfl
    have hB21 : (pairE (f2 1) (g2 1) * pairE (f2 0) (g2 0)).trace.re / 2 = B 1 2 := by
      rw [Matrix.trace_mul_comm]; rfl
    have hB01 : (pairE (f2 0) (g2 0) * pairE pj1 qj1).trace.re / 2 = B 0 1 := by
      rw [Matrix.trace_mul_comm]; dsimp only [B, Matrix.of_apply, f3, g3, idx, f2, g2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv'_j0, hv'_j1]
    have hB02 : (pairE (f2 1) (g2 1) * pairE pj1 qj1).trace.re / 2 = B 0 2 := by
      rw [Matrix.trace_mul_comm]
      change (pairE pj1 qj1 * pairE (L1 *ᵥ v' (l, 0)) (L1 *ᵥ v' (l, 1))).trace.re / 2 =
        (pairE (L1 *ᵥ v' (j, 0)) (L1 *ᵥ v' (j, 1)) * pairE (L1 *ᵥ v' (l, 0)) (L1 *ᵥ v' (l, 1))).trace.re / 2
      rw [hv'_j0, hv'_j1]
    have hz_sym : (pairE (L2 *ᵥ f2 1) (L2 *ᵥ g2 1) * pairE (L2 *ᵥ f2 0) (L2 *ᵥ g2 0)).trace.re / 2 = z_val := by
      dsimp [z_val]; rw [Matrix.trace_mul_comm]
    rw [hB11, hB22, hB12, hB21, hB01, hB02, hz_sym, ← hB00_eq] at hq
    change 0 ≤ x * ((m_val - (B 1 1 + 6 / 5 / B 0 0 * B 0 1 * B 0 1)) * x +
        (z_val - (B 1 2 + 6 / 5 / B 0 0 * B 0 1 * B 0 2)) * y) +
      y * ((z_val - (B 1 2 + 6 / 5 / B 0 0 * B 0 2 * B 0 1)) * x +
        (n_val - (B 2 2 + 6 / 5 / B 0 0 * B 0 2 * B 0 2)) * y) at hq
    unfold wrTailQuadratic wrTailCoupling
    nlinarith only [hq]
  have hend : m_val * n_val + 2 * z_val ^ 2 ≤ F_val := by
    have hbal_k' : (∑ c : WrSlot, star ((L2 *ᵥ f2 0) c) * (L2 *ᵥ f2 0) c) =
        ∑ c : WrSlot, star ((L2 *ᵥ g2 0) c) * (L2 *ᵥ g2 0) c := by
      change (∑ c, star ((L2 *ᵥ (L1 *ᵥ v' (k, 0))) c) * (L2 *ᵥ (L1 *ᵥ v' (k, 0))) c) =
        ∑ c, star ((L2 *ᵥ (L1 *ᵥ v' (k, 1))) c) * (L2 *ᵥ (L1 *ᵥ v' (k, 1))) c
      rw [hv'_k0, hv'_k1]; exact hbal_k
    have hbal_l' : (∑ c : WrSlot, star ((L2 *ᵥ f2 1) c) * (L2 *ᵥ f2 1) c) =
        ∑ c : WrSlot, star ((L2 *ᵥ g2 1) c) * (L2 *ᵥ g2 1) c := by
      change (∑ c, star ((L2 *ᵥ (L1 *ᵥ v' (l, 0))) c) * (L2 *ᵥ (L1 *ᵥ v' (l, 0))) c) =
        ∑ c, star ((L2 *ᵥ (L1 *ᵥ v' (l, 1))) c) * (L2 *ᵥ (L1 *ᵥ v' (l, 1))) c
      rw [hv'_l0, hv'_l1]; exact hbal_l
    have hm_eq : m_val = (permanent (gramMatrix (![L2 *ᵥ f2 0, L2 *ᵥ g2 0] : Fin 2 → WrSlot → ℂ))).re :=
      wr_pairE_diag_of_balanced _ _ hbal_k'
    have hn_eq : n_val = (permanent (gramMatrix (![L2 *ᵥ f2 1, L2 *ᵥ g2 1] : Fin 2 → WrSlot → ℂ))).re :=
      wr_pairE_diag_of_balanced _ _ hbal_l'
    rw [hm_eq, hn_eq]
    exact wr_terminal_balanced_fock (L2 *ᵥ f2 0) (L2 *ᵥ g2 0) (L2 *ᵥ f2 1) (L2 *ᵥ g2 1) hbal_k' hbal_l'
  -- Apply `wr_three_pair_elimination`!
  have helim := wr_three_pair_elimination hS_psd hBS hS00 hS01 hS02 hS12 hSp hnext hend
  -- Chain the two permanent lift inequalities: `wrPairP A i * (B 0 0 * F_val) ≤ (permanent A).re`
  have hlift_chain : wrPairP A i * (B 0 0 * F_val) ≤ (permanent A).re := by
    let rest4 : Fin 4 → WrSlot → ℂ := ![f2 0, g2 0, f2 1, g2 1]
    have hper4_eq : F_val = (permanent (gramMatrix (fun r => L2 *ᵥ rest4 r))).re := by
      let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
        { toFun := Sum.elim (fun r => if r = 0 then 0 else 1) (fun r => if r = 0 then 2 else 3)
          invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
          left_inv := by rintro (r | r) <;> fin_cases r <;> rfl
          right_inv := fun r => by fin_cases r <;> rfl }
      have hvec4 : ∀ x : Fin 2 ⊕ Fin 2,
          Sum.elim (![L2 *ᵥ f2 0, L2 *ᵥ g2 0] : Fin 2 → WrSlot → ℂ)
            (![L2 *ᵥ f2 1, L2 *ᵥ g2 1] : Fin 2 → WrSlot → ℂ) x = L2 *ᵥ rest4 (e4 x) := by
        rintro (r | r) <;> fin_cases r <;> rfl
      have hsub : gramMatrix (Sum.elim (![L2 *ᵥ f2 0, L2 *ᵥ g2 0] : Fin 2 → WrSlot → ℂ)
            (![L2 *ᵥ f2 1, L2 *ᵥ g2 1] : Fin 2 → WrSlot → ℂ)) =
          (gramMatrix (fun r => L2 *ᵥ rest4 r)).submatrix e4 e4 := by
        ext x y; simp only [gramMatrix, Matrix.submatrix_apply, hvec4]
      dsimp [F_val]
      rw [hsub, permanent_congr_equiv e4]
    have hstep2 : B 0 0 * F_val ≤
        (permanent (gramMatrix (Sum.elim (![pj1, qj1] : Fin 2 → WrSlot → ℂ) rest4))).re := by
      rw [hB00_eq, hper4_eq]
      exact hL2_per rest4
    let rest6 : Fin 6 → WrSlot → ℂ := ![v' (j, 0), v' (j, 1), v' (k, 0), v' (k, 1), v' (l, 0), v' (l, 1)]
    have hper6_eq : (permanent (gramMatrix (Sum.elim (![pj1, qj1] : Fin 2 → WrSlot → ℂ) rest4))).re =
        (permanent (gramMatrix (fun r => L1 *ᵥ rest6 r))).re := by
      let e6 : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
        { toFun := Sum.elim (fun r => if r = 0 then 0 else 1)
            (![2, 3, 4, 5] : Fin 4 → Fin 6)
          invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]
          left_inv := by rintro (r | r) <;> fin_cases r <;> rfl
          right_inv := fun r => by fin_cases r <;> rfl }
      have hvec6 : ∀ x : Fin 2 ⊕ Fin 4,
          Sum.elim (![pj1, qj1] : Fin 2 → WrSlot → ℂ) rest4 x = L1 *ᵥ rest6 (e6 x) := by
        rintro (r | r) <;> fin_cases r
        · exact hv'_j0.symm
        · exact hv'_j1.symm
        · rfl
        · rfl
        · rfl
        · rfl
      have hsub : gramMatrix (Sum.elim (![pj1, qj1] : Fin 2 → WrSlot → ℂ) rest4) =
          (gramMatrix (fun r => L1 *ᵥ rest6 r)).submatrix e6 e6 := by
        ext x y; simp only [gramMatrix, Matrix.submatrix_apply, hvec6]
      rw [hsub, permanent_congr_equiv e6]
    have hper8_eq : (permanent (gramMatrix (Sum.elim (![pi0, qi0] : Fin 2 → WrSlot → ℂ) rest6))).re =
        (permanent A).re := by
      let e8 : Fin 2 ⊕ Fin 6 ≃ WrSlot := wrSplit8Equiv i j k l hnd
      have hvec8 : ∀ x : Fin 2 ⊕ Fin 6,
          Sum.elim (![pi0, qi0] : Fin 2 → WrSlot → ℂ) rest6 x = v' (e8 x) := by
        rintro (r | r) <;> fin_cases r
        · exact hv'_i0.symm
        · exact hv'_i1.symm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      have hsub : gramMatrix (Sum.elim (![pi0, qi0] : Fin 2 → WrSlot → ℂ) rest6) =
          (gramMatrix v').submatrix e8 e8 := by
        ext x y; simp only [gramMatrix, Matrix.submatrix_apply, hvec8]
      rw [hsub, permanent_congr_equiv e8, hper_v']
    calc
      wrPairP A i * (B 0 0 * F_val)
          ≤ wrPairP A i * (permanent (gramMatrix (fun r => L1 *ᵥ rest6 r))).re := by
            rw [← hper6_eq]; exact mul_le_mul_of_nonneg_left hstep2 (hP i).le
      _ = (permanent (gramMatrix (![pi0, qi0] : Fin 2 → WrSlot → ℂ))).re *
            (permanent (gramMatrix (fun r => L1 *ᵥ rest6 r))).re := by rw [hPi_eq]
      _ ≤ (permanent (gramMatrix (Sum.elim (![pi0, qi0] : Fin 2 → WrSlot → ℂ) rest6))).re :=
            hL1_per rest6
      _ = (permanent A).re := hper8_eq
  -- Replace `S` by `T` entrywise (polynomial with nonnegative coefficients) and normalize!
  have hT_poly_le :
      T 0 0 * (T 1 1 * T 2 2 + T 1 2 ^ 2) +
        (T 1 1 * T 0 2 ^ 2 + T 2 2 * T 0 1 ^ 2 + 2 * T 0 1 * T 0 2 * T 1 2) +
        (2 / 3 : ℝ) * T 0 0 * T 1 2 ^ 2 ≤
      S 0 0 * (S 1 1 * S 2 2 + S 1 2 ^ 2) +
        (S 1 1 * S 0 2 ^ 2 + S 2 2 * S 0 1 ^ 2 + 2 * S 0 1 * S 0 2 * S 1 2) +
        (2 / 3 : ℝ) * S 0 0 * S 1 2 ^ 2 := by
    have h00 := hT_le_S 0 0; have h11 := hT_le_S 1 1; have h22 := hT_le_S 2 2
    have h01 := hT_le_S 0 1; have h02 := hT_le_S 0 2; have h12 := hT_le_S 1 2
    have n00 := hT_nn 0 0; have n11 := hT_nn 1 1; have n22 := hT_nn 2 2
    have n01 := hT_nn 0 1; have n02 := hT_nn 0 2; have n12 := hT_nn 1 2
    have p1 : T 1 1 * T 2 2 ≤ S 1 1 * S 2 2 := mul_le_mul h11 h22 n22 (n11.trans h11)
    have p2 : T 1 2 ^ 2 ≤ S 1 2 ^ 2 := pow_le_pow_left₀ n12 h12 2
    have p3 : T 0 2 ^ 2 ≤ S 0 2 ^ 2 := pow_le_pow_left₀ n02 h02 2
    have p4 : T 0 1 ^ 2 ≤ S 0 1 ^ 2 := pow_le_pow_left₀ n01 h01 2
    have q1 : T 0 0 * (T 1 1 * T 2 2 + T 1 2 ^ 2) ≤ S 0 0 * (S 1 1 * S 2 2 + S 1 2 ^ 2) :=
      mul_le_mul h00 (add_le_add p1 p2) (add_nonneg (mul_nonneg n11 n22) (sq_nonneg _)) (n00.trans h00)
    have q2 : T 1 1 * T 0 2 ^ 2 ≤ S 1 1 * S 0 2 ^ 2 :=
      mul_le_mul h11 p3 (sq_nonneg _) (n11.trans h11)
    have q3 : T 2 2 * T 0 1 ^ 2 ≤ S 2 2 * S 0 1 ^ 2 :=
      mul_le_mul h22 p4 (sq_nonneg _) (n22.trans h22)
    have q4 : T 0 1 * T 0 2 * T 1 2 ≤ S 0 1 * S 0 2 * S 1 2 :=
      mul_le_mul (mul_le_mul h01 h02 n02 (n01.trans h01)) h12 n12
        (mul_nonneg (n01.trans h01) (n02.trans h02))
    have q5 : T 0 0 * T 1 2 ^ 2 ≤ S 0 0 * S 1 2 ^ 2 :=
      mul_le_mul h00 p2 (sq_nonneg _) (n00.trans h00)
    linarith
  have hmain_raw :
      wrPairP A i * (T 0 0 * (T 1 1 * T 2 2 + T 1 2 ^ 2) +
        (T 1 1 * T 0 2 ^ 2 + T 2 2 * T 0 1 ^ 2 + 2 * T 0 1 * T 0 2 * T 1 2) +
        (2 / 3 : ℝ) * T 0 0 * T 1 2 ^ 2) ≤ (permanent A).re :=
    (mul_le_mul_of_nonneg_left (hT_poly_le.trans helim) (hP i).le).trans hlift_chain
  -- Identify `∏ a : Fin 4, wrPairP A a = wrPairP A i * wrPairP A j * wrPairP A k * wrPairP A l`
  have hprodP : (∏ a : Fin 4, wrPairP A a) =
      wrPairP A i * wrPairP A j * wrPairP A k * wrPairP A l :=
    wr_prod4_of_nodup (wrPairP A) i j k l hnd
  have hprodP_pos : 0 < ∏ a : Fin 4, wrPairP A a := Finset.prod_pos fun a _ => hP a
  -- Symmetry of `wrPairW A` for Hermitian `A`
  have hW_symm : ∀ a b : Fin 4, wrPairW A b a = wrPairW A a b := fun a b => by
    have hH : ∀ x y : WrSlot, ‖A y x‖ = ‖A x y‖ := fun x y => by
      have h := congr_fun (congr_fun hA.isHermitian x) y
      rw [← h, Matrix.conjTranspose_apply, norm_star]
    simp only [wrPairW, norm_mul, hH]; ring
  -- Algebra: dividing by `wrPairP A j * wrPairP A k * wrPairP A l` gives `wrOrdered`!
  have hnorm_id :
      wrOrdered (wrPairNormalized A i j) (wrPairNormalized A i k) (wrPairNormalized A i l)
        (wrPairNormalized A j k) (wrPairNormalized A j l) (wrPairNormalized A k l) *
        (∏ a : Fin 4, wrPairP A a) =
      wrPairP A i * (T 0 0 * (T 1 1 * T 2 2 + T 1 2 ^ 2) +
        (T 1 1 * T 0 2 ^ 2 + T 2 2 * T 0 1 ^ 2 + 2 * T 0 1 * T 0 2 * T 1 2) +
        (2 / 3 : ℝ) * T 0 0 * T 1 2 ^ 2) := by
    rw [hprodP]
    have hT00 : T 0 0 = wrPairP A j * (1 + (10 / 11 : ℝ) * wrPairNormalized A i j ^ 2) := by
      dsimp only [T, idx, wrPairNormalized, Matrix.cons_val_zero]
      change wrPairP A j + 10 / 11 / wrPairP A i * wrPairW A j i * wrPairW A j i = _
      rw [hW_symm i j, div_pow, Real.sq_sqrt (mul_nonneg (hP i).le (hP j).le)]
      have hPi := (hP i).ne'; have hPj := (hP j).ne'
      field_simp [hPi, hPj]
    have hT11 : T 1 1 = wrPairP A k * (1 + (10 / 11 : ℝ) * wrPairNormalized A i k ^ 2) := by
      dsimp only [T, idx, wrPairNormalized, Matrix.cons_val_one, Matrix.cons_val_zero]
      change wrPairP A k + 10 / 11 / wrPairP A i * wrPairW A k i * wrPairW A k i = _
      rw [hW_symm i k, div_pow, Real.sq_sqrt (mul_nonneg (hP i).le (hP k).le)]
      have hPi := (hP i).ne'; have hPk := (hP k).ne'
      field_simp [hPi, hPk]
    have hT22 : T 2 2 = wrPairP A l * (1 + (10 / 11 : ℝ) * wrPairNormalized A i l ^ 2) := by
      dsimp only [T, idx, wrPairNormalized]
      change wrPairP A l + 10 / 11 / wrPairP A i * wrPairW A l i * wrPairW A l i = _
      rw [hW_symm i l, div_pow, Real.sq_sqrt (mul_nonneg (hP i).le (hP l).le)]
      have hPi := (hP i).ne'; have hPl := (hP l).ne'
      field_simp [hPi, hPl]
    have hT01 : T 0 1 = Real.sqrt (wrPairP A j * wrPairP A k) *
        (wrPairNormalized A j k + (10 / 11 : ℝ) * wrPairNormalized A i j * wrPairNormalized A i k) := by
      dsimp [T, idx, wrPairNormalized]
      rw [hW_symm i j, hW_symm i k,
        Real.sqrt_mul (hP j).le, Real.sqrt_mul (hP i).le, Real.sqrt_mul (hP i).le]
      have hsi : Real.sqrt (wrPairP A i) ≠ 0 := (Real.sqrt_pos.mpr (hP i)).ne'
      have hsj : Real.sqrt (wrPairP A j) ≠ 0 := (Real.sqrt_pos.mpr (hP j)).ne'
      have hsk : Real.sqrt (wrPairP A k) ≠ 0 := (Real.sqrt_pos.mpr (hP k)).ne'
      have hPi := (hP i).ne'
      field_simp [hsi, hsj, hsk, hPi]
      rw [Real.sq_sqrt (hP i).le]; ring
    have hT02 : T 0 2 = Real.sqrt (wrPairP A j * wrPairP A l) *
        (wrPairNormalized A j l + (10 / 11 : ℝ) * wrPairNormalized A i j * wrPairNormalized A i l) := by
      dsimp [T, idx, wrPairNormalized]
      rw [hW_symm i j, hW_symm i l,
        Real.sqrt_mul (hP j).le, Real.sqrt_mul (hP i).le, Real.sqrt_mul (hP i).le]
      have hsi : Real.sqrt (wrPairP A i) ≠ 0 := (Real.sqrt_pos.mpr (hP i)).ne'
      have hsj : Real.sqrt (wrPairP A j) ≠ 0 := (Real.sqrt_pos.mpr (hP j)).ne'
      have hsl : Real.sqrt (wrPairP A l) ≠ 0 := (Real.sqrt_pos.mpr (hP l)).ne'
      have hPi := (hP i).ne'
      field_simp [hsi, hsj, hsl, hPi]
      rw [Real.sq_sqrt (hP i).le]; ring
    have hT12 : T 1 2 = Real.sqrt (wrPairP A k * wrPairP A l) *
        (wrPairNormalized A k l + (10 / 11 : ℝ) * wrPairNormalized A i k * wrPairNormalized A i l) := by
      dsimp [T, idx, wrPairNormalized]
      rw [hW_symm i k, hW_symm i l,
        Real.sqrt_mul (hP k).le, Real.sqrt_mul (hP i).le, Real.sqrt_mul (hP i).le]
      have hsi : Real.sqrt (wrPairP A i) ≠ 0 := (Real.sqrt_pos.mpr (hP i)).ne'
      have hsk : Real.sqrt (wrPairP A k) ≠ 0 := (Real.sqrt_pos.mpr (hP k)).ne'
      have hsl : Real.sqrt (wrPairP A l) ≠ 0 := (Real.sqrt_pos.mpr (hP l)).ne'
      have hPi := (hP i).ne'
      field_simp [hsi, hsk, hsl, hPi]
      rw [Real.sq_sqrt (hP i).le]; ring
    rw [hT00, hT11, hT22, hT01, hT02, hT12]
    have hsq_jk : Real.sqrt (wrPairP A j * wrPairP A k) ^ 2 = wrPairP A j * wrPairP A k :=
      Real.sq_sqrt (mul_nonneg (hP j).le (hP k).le)
    have hsq_jl : Real.sqrt (wrPairP A j * wrPairP A l) ^ 2 = wrPairP A j * wrPairP A l :=
      Real.sq_sqrt (mul_nonneg (hP j).le (hP l).le)
    have hsq_kl : Real.sqrt (wrPairP A k * wrPairP A l) ^ 2 = wrPairP A k * wrPairP A l :=
      Real.sq_sqrt (mul_nonneg (hP k).le (hP l).le)
    have htriple : Real.sqrt (wrPairP A j * wrPairP A k) * Real.sqrt (wrPairP A j * wrPairP A l) *
        Real.sqrt (wrPairP A k * wrPairP A l) = wrPairP A j * wrPairP A k * wrPairP A l := by
      rw [Real.sqrt_mul (hP j).le, Real.sqrt_mul (hP j).le, Real.sqrt_mul (hP k).le]
      calc
        _ = (Real.sqrt (wrPairP A j) * Real.sqrt (wrPairP A j)) *
            (Real.sqrt (wrPairP A k) * Real.sqrt (wrPairP A k)) *
            (Real.sqrt (wrPairP A l) * Real.sqrt (wrPairP A l)) := by ring
        _ = wrPairP A j * wrPairP A k * wrPairP A l := by
            rw [Real.mul_self_sqrt (hP j).le, Real.mul_self_sqrt (hP k).le,
              Real.mul_self_sqrt (hP l).le]
    dsimp only [wrOrdered]
    calc
      _ = wrPairP A i * (wrPairP A j * wrPairP A k * wrPairP A l) *
          ((1 + 10 / 11 * wrPairNormalized A i j ^ 2) *
            ((1 + 10 / 11 * wrPairNormalized A i k ^ 2) * (1 + 10 / 11 * wrPairNormalized A i l ^ 2) +
              (wrPairNormalized A k l + 10 / 11 * wrPairNormalized A i k * wrPairNormalized A i l) ^ 2) +
            ((1 + 10 / 11 * wrPairNormalized A i k ^ 2) *
                (wrPairNormalized A j l + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i l) ^ 2 +
              (1 + 10 / 11 * wrPairNormalized A i l ^ 2) *
                (wrPairNormalized A j k + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i k) ^ 2 +
              2 * (wrPairNormalized A j k + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i k) *
                (wrPairNormalized A j l + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i l) *
                (wrPairNormalized A k l + 10 / 11 * wrPairNormalized A i k * wrPairNormalized A i l)) +
            2 / 3 * (1 + 10 / 11 * wrPairNormalized A i j ^ 2) *
              (wrPairNormalized A k l + 10 / 11 * wrPairNormalized A i k * wrPairNormalized A i l) ^ 2) := by
            ring
      _ = _ := by
            simp only [mul_pow, hsq_jk, hsq_jl, hsq_kl]
            have htrip' : 2 * (Real.sqrt (wrPairP A j * wrPairP A k) *
                (wrPairNormalized A j k + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i k)) *
                (Real.sqrt (wrPairP A j * wrPairP A l) *
                (wrPairNormalized A j l + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i l)) *
                (Real.sqrt (wrPairP A k * wrPairP A l) *
                (wrPairNormalized A k l + 10 / 11 * wrPairNormalized A i k * wrPairNormalized A i l)) =
              2 * (wrPairP A j * wrPairP A k * wrPairP A l) *
                (wrPairNormalized A j k + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i k) *
                (wrPairNormalized A j l + 10 / 11 * wrPairNormalized A i j * wrPairNormalized A i l) *
                (wrPairNormalized A k l + 10 / 11 * wrPairNormalized A i k * wrPairNormalized A i l) := by
              rw [← htriple]; ring
            rw [htrip']; ring
  exact (le_div_iff₀ hprodP_pos).mpr (by rw [hnorm_id]; exact hmain_raw)

/-! ### 4. Main Minorant (Eq. (1)) & Unconditional `HasPropertyP s2WrS4` -/

private lemma wrPairNormalized_le_one (A : WrMatrix) (hA : A.PosSemidef)
    (hP : ∀ a : Fin 4, 0 < wrPairP A a) (i j : Fin 4) :
    wrPairNormalized A i j ≤ 1 := by
  obtain ⟨v, hv⟩ := exists_gram_vecs hA
  have hPv : ∀ a : Fin 4, 0 < wrPairP (gramMatrix v) a := fun a => by rw [← hv]; exact hP a
  have hnorm_pos := fun a => wr_normSq_pos_of_pairP_pos v a (hPv a)
  obtain ⟨αi, hαi, hbi⟩ := wr_exists_balance_factor (v (i, 0)) (v (i, 1))
    (hnorm_pos i).1 (hnorm_pos i).2
  obtain ⟨αj, hαj, hbj⟩ := wr_exists_balance_factor (v (j, 0)) (v (j, 1))
    (hnorm_pos j).1 (hnorm_pos j).2
  by_cases hij : i = j
  · subst hij; rw [wrPairNormalized_diag A i (hP i)]
  · let α : Fin 4 → ℝ := fun a => if a = i then αi else if a = j then αj else 1
    have hα_pos : ∀ a, 0 < α a := fun a => by dsimp [α]; split_ifs <;> first | assumption | norm_num
    obtain ⟨_, hW, hP'⟩ := wr_pair_scale_invariance v α hα_pos
    let v' : WrSlot → WrSlot → ℂ := fun z => (if z.2 = 0 then α z.1 else (α z.1)⁻¹) • v z
    let G : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r s =>
        (pairE (v' (![i, j] r, 0)) (v' (![i, j] r, 1)) *
          pairE (v' (![i, j] s, 0)) (v' (![i, j] s, 1))).trace.re / 2
    have hG_psd : G.PosSemidef :=
      wr_hs_gram_posSemidef (fun r => pairE (v' (![i, j] r, 0)) (v' (![i, j] r, 1)))
        (fun _ => pairE_isHermitian _ _)
    have hG00 : G 0 0 = wrPairP A i := by
      have hbi' : (∑ c, star (v' (i, 0) c) * v' (i, 0) c) = ∑ c, star (v' (i, 1) c) * v' (i, 1) c := by
        simpa [v', α, Fin.reduceEq] using hbi
      have h1 := wr_pairE_diag_of_balanced (v' (i, 0)) (v' (i, 1)) hbi'
      have h2 : (permanent (gramMatrix (![v' (i, 0), v' (i, 1)] : Fin 2 → WrSlot → ℂ))).re =
          wrPairP (gramMatrix v') i := by
        rw [wr_pair_permanent_eq]
        simp only [wrPairP, wrPairW, gramMatrix, norm_mul]
        rw [wr_inner_self_ofReal (v' (i, 0)), wr_inner_self_ofReal (v' (i, 1)),
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (wrNormSq_nonneg _), Real.norm_of_nonneg (wrNormSq_nonneg _)]
        congr 1
        have hconj : (∑ c, star (v' (i, 1) c) * v' (i, 0) c) =
            star (∑ c, star (v' (i, 0) c) * v' (i, 1) c) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
        rw [hconj, norm_star, ← pow_two, Complex.normSq_eq_norm_sq]
      rw [hv, ← hP' i]
      exact h1.trans h2
    have hG11 : G 1 1 = wrPairP A j := by
      have hbj' : (∑ c, star (v' (j, 0) c) * v' (j, 0) c) = ∑ c, star (v' (j, 1) c) * v' (j, 1) c := by
        simpa [v', α, Ne.symm hij, Fin.reduceEq] using hbj
      have h1 := wr_pairE_diag_of_balanced (v' (j, 0)) (v' (j, 1)) hbj'
      have h2 : (permanent (gramMatrix (![v' (j, 0), v' (j, 1)] : Fin 2 → WrSlot → ℂ))).re =
          wrPairP (gramMatrix v') j := by
        rw [wr_pair_permanent_eq]
        simp only [wrPairP, wrPairW, gramMatrix, norm_mul]
        rw [wr_inner_self_ofReal (v' (j, 0)), wr_inner_self_ofReal (v' (j, 1)),
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (wrNormSq_nonneg _), Real.norm_of_nonneg (wrNormSq_nonneg _)]
        congr 1
        have hconj : (∑ c, star (v' (j, 1) c) * v' (j, 0) c) =
            star (∑ c, star (v' (j, 0) c) * v' (j, 1) c) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
        rw [hconj, norm_star, ← pow_two, Complex.normSq_eq_norm_sq]
      rw [hv, ← hP' j]
      exact h1.trans h2
    have hG01_ge : wrPairW A i j ≤ G 0 1 := by
      have h1 := wrPairW_le_pairC (gramMatrix v') i j
      rw [hW, ← hv] at h1
      rw [wrPairC_eq_trace] at h1
      exact h1
    have hdet : G 0 1 ^ 2 ≤ G 0 0 * G 1 1 := by
      have hq := hG_psd.dotProduct_mulVec_nonneg ![G 0 1, -G 0 0]
      have hsym : G 1 0 = G 0 1 := by
        dsimp [G, Matrix.of_apply]; rw [Matrix.trace_mul_comm]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial, hsym] at hq
      have hG00_pos : 0 < G 0 0 := by rw [hG00]; exact hP i
      nlinarith only [hq, hG00_pos]
    rw [hG00, hG11] at hdet
    have hW_nn : 0 ≤ wrPairW A i j := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : wrPairW A i j ^ 2 ≤ wrPairP A i * wrPairP A j :=
      (pow_le_pow_left₀ hW_nn hG01_ge 2).trans hdet
    have hle : wrPairW A i j ≤ Real.sqrt (wrPairP A i * wrPairP A j) := by
      calc
        wrPairW A i j = Real.sqrt (wrPairW A i j ^ 2) := (Real.sqrt_sq hW_nn).symm
        _ ≤ Real.sqrt (wrPairP A i * wrPairP A j) := Real.sqrt_le_sqrt hsq
    exact (div_le_one (Real.sqrt_pos.mpr (mul_pos (hP i) (hP j)))).mpr hle

/-- Eq. (1): main four-pair minorant with explicit positive slack `(2/99)X + (1/12)T + (1/2178)V`. -/
theorem s2WrS4_main_minorant (A : WrMatrix) (hA : A.PosSemidef)
    (hP : ∀ i : Fin 4, 0 < wrPairP A i) :
    let w := wrPairNormalized A
    let a := w 0 1
    let b := w 0 2
    let c := w 0 3
    let d := w 1 2
    let e := w 1 3
    let f := w 2 3
    wrPerm4Poly a b c d e f + (2 / 99 : ℝ) * wrX a b c d e f +
      (1 / 12 : ℝ) * wrT a b c d e f + (1 / 2178 : ℝ) * wrV a b c d e f ≤
      (permanent A).re / (∏ i : Fin 4, wrPairP A i) := by
  have hw0 : ∀ i j, 0 ≤ wrPairNormalized A i j := fun i j =>
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hw1 : ∀ i j, wrPairNormalized A i j ≤ 1 := fun i j =>
    wrPairNormalized_le_one A hA hP i j
  have hsym : ∀ i j, wrPairNormalized A j i = wrPairNormalized A i j := fun i j => by
    have hH : ∀ x y : WrSlot, ‖A y x‖ = ‖A x y‖ := fun x y => by
      have h := congr_fun (congr_fun hA.isHermitian x) y
      rw [← h, Matrix.conjTranspose_apply, norm_star]
    simp only [wrPairNormalized, wrPairW, norm_mul, hH]
    congr 1
    · ring
    · rw [mul_comm]
  exact wr_average_ordered (wrPairNormalized A) ((permanent A).re / (∏ i : Fin 4, wrPairP A i))
    hw0 hw1 hsym (fun i j k l hnd => s2WrS4_ordered_minorant A hA hP i j k l hnd)

private lemma wr_perm4_eq_wrPerm4Poly (w : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ i, w i i = 1) (hs : ∀ i j, w j i = w i j) :
    (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, w i (π i)) =
      wrPerm4Poly (w 0 1) (w 0 2) (w 0 3) (w 1 2) (w 1 3) (w 2 3) := by
  let S4_list : List (Equiv.Perm (Fin 4)) :=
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
  have hnd : S4_list.Nodup := by decide
  have hcard : S4_list.toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [List.toFinset_card_of_nodup hnd]; decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = S4_list.toFinset :=
    (Finset.eq_univ_of_card _ hcard).symm
  rw [huniv, List.sum_toFinset _ hnd]
  simp only [S4_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, hd, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3,
    wrPerm4Poly, wrX, wrT, wrDisjoint, wrCycles]
  ring

/-- Unconditional pure-analytic proof of `HasPropertyP s2WrS4` for ALL 8×8 complex PSD matrices. -/
theorem hasPropertyP_s2WrS4 : HasPropertyP s2WrS4 := by
  intro A hA
  by_cases hP : ∀ i : Fin 4, 0 < wrPairP A i
  · have hmain := s2WrS4_main_minorant A hA hP
    have hw0 : ∀ i j, 0 ≤ wrPairNormalized A i j := fun i j =>
      div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
    have hX_nn : 0 ≤ wrX (wrPairNormalized A 0 1) (wrPairNormalized A 0 2) (wrPairNormalized A 0 3)
        (wrPairNormalized A 1 2) (wrPairNormalized A 1 3) (wrPairNormalized A 2 3) := by
      dsimp only [wrX]; positivity
    have hT_nn : 0 ≤ wrT (wrPairNormalized A 0 1) (wrPairNormalized A 0 2) (wrPairNormalized A 0 3)
        (wrPairNormalized A 1 2) (wrPairNormalized A 1 3) (wrPairNormalized A 2 3) := by
      dsimp only [wrT]
      have a0 := hw0 0 1; have b0 := hw0 0 2; have c0 := hw0 0 3
      have d0 := hw0 1 2; have e0 := hw0 1 3; have f0 := hw0 2 3
      positivity
    have hV_nn : 0 ≤ wrV (wrPairNormalized A 0 1) (wrPairNormalized A 0 2) (wrPairNormalized A 0 3)
        (wrPairNormalized A 1 2) (wrPairNormalized A 1 3) (wrPairNormalized A 2 3) := by
      dsimp only [wrV]; positivity
    have hperm_le : (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, wrPairNormalized A i (π i)) ≤
        (permanent A).re / (∏ i : Fin 4, wrPairP A i) := by
      have hsym : ∀ i j, wrPairNormalized A j i = wrPairNormalized A i j := fun i j => by
        have hH : ∀ x y : WrSlot, ‖A y x‖ = ‖A x y‖ := fun x y => by
          have h := congr_fun (congr_fun hA.isHermitian x) y
          rw [← h, Matrix.conjTranspose_apply, norm_star]
        simp only [wrPairNormalized, wrPairW, norm_mul, hH]
        congr 1
        · ring
        · congr 1; rw [mul_comm]
      rw [wr_perm4_eq_wrPerm4Poly (wrPairNormalized A) (fun i => wrPairNormalized_diag A i (hP i)) hsym]
      linarith
    have habs := s2WrS4_abs_row_bound_of_minorant A hP hperm_le
    exact posSemidef_of_abs_row_sum s2WrS4 hA habs
  · push Not at hP
    obtain ⟨i, hi⟩ := hP
    have hi0 : wrPairP A i = 0 :=
      le_antisymm hi (add_nonneg (norm_nonneg _) (norm_nonneg _))
    obtain ⟨v, hv⟩ := exists_gram_vecs hA
    have hzero_vec : wrNormSq (v (i, 0)) = 0 ∨ wrNormSq (v (i, 1)) = 0 := by
      by_contra hboth
      push Not at hboth
      have h0 : 0 < wrNormSq (v (i, 0)) := lt_of_le_of_ne (wrNormSq_nonneg _) (Ne.symm hboth.1)
      have h1 : 0 < wrNormSq (v (i, 1)) := lt_of_le_of_ne (wrNormSq_nonneg _) (Ne.symm hboth.2)
      have hpos : 0 < wrPairP A i := by
        rw [hv]
        simp only [wrPairP, wrPairW, gramMatrix, norm_mul]
        rw [wr_inner_self_ofReal (v (i, 0)), wr_inner_self_ofReal (v (i, 1)),
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (wrNormSq_nonneg _), Real.norm_of_nonneg (wrNormSq_nonneg _)]
        linarith [mul_pos h0 h1, norm_nonneg (∑ c, star (v (i, 0) c) * v (i, 1) c),
          mul_nonneg (norm_nonneg (∑ c, star (v (i, 0) c) * v (i, 1) c))
            (norm_nonneg (∑ c, star (v (i, 1) c) * v (i, 0) c))]
      linarith
    have hrow_zero : ∃ z₀ : WrSlot, ∀ y : WrSlot, A z₀ y = 0 := by
      rcases hzero_vec with h0 | h1
      · refine ⟨(i, 0), fun y => ?_⟩
        rw [hv, gramMatrix]
        rw [wrNormSq_eq_sum_normSq] at h0
        refine Finset.sum_eq_zero fun c _ => ?_
        have hc : v (i, 0) c = 0 := Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h0 c (Finset.mem_univ c))
        simp [hc]
      · refine ⟨(i, 1), fun y => ?_⟩
        rw [hv, gramMatrix]
        rw [wrNormSq_eq_sum_normSq] at h1
        refine Finset.sum_eq_zero fun c _ => ?_
        have hc : v (i, 1) c = 0 := Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h1 c (Finset.mem_univ c))
        simp [hc]
    obtain ⟨z₀, hz₀⟩ := hrow_zero
    have hper0 : permanent A = 0 := by
      unfold permanent
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ z₀) (hz₀ (σ z₀))
    have horb0 : orbitGram s2WrS4 A = 0 := by
      ext g h
      unfold orbitGram
      exact Finset.prod_eq_zero (Finset.mem_univ (g.1.symm z₀)) (by simp [hz₀])
    rw [hper0, horb0, zero_smul, sub_zero]
    exact Matrix.PosSemidef.zero

end LiebSolvable
end
