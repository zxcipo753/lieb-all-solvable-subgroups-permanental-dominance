module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.FirstOrderFockCut
public import LiebSolvable.FrameInduction
public import LiebSolvable.FrameInductionStep2
public import LiebSolvable.FrameInductionStep3
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# FrameInductionClosure: Complete Unconditional Pass 18 Frame-Operator Induction

Closes 100% end-to-end with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms:
- `hasPropertyP_wreath_S1`
- `hasPropertyP_wreath_induction` (`2^(b-1) ≤ 1 + a*(b-1)`)
- `hasPropertyP_wreath_S2` (`a ≥ 1`)
- `hasPropertyP_wreath_S3` (`a ≥ 2`)
- `hasPropertyP_wreath_S4` (`a ≥ 3`)
-/

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-! ### 1. Transport of `HasPropertyP` Across Equivalences & `wreathSubgroup L 1` -/

theorem hasPropertyP_congr_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (H₁ : Subgroup (Equiv.Perm ι₁)) (H₂ : Subgroup (Equiv.Perm ι₂))
    (hmem : ∀ g : Equiv.Perm ι₂, g ∈ H₂ ↔ e.trans (g.trans e.symm) ∈ H₁) :
    HasPropertyP H₁ → HasPropertyP H₂ := by
  intro hH₁ A hA
  let B : Matrix ι₁ ι₁ ℂ := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have h1 := hH₁ B hB
  let eH : H₂ ≃ H₁ :=
    { toFun := fun g => ⟨e.trans (g.1.trans e.symm), (hmem g.1).mp g.2⟩
      invFun := fun h => ⟨e.symm.trans (h.1.trans e), (hmem _).mpr (by
        have hEq : e.trans ((e.symm.trans (h.1.trans e)).trans e.symm) = h.1 := by
          ext x; simp
        simp [hEq])⟩
      left_inv := fun g => Subtype.ext (Equiv.ext fun y => by simp)
      right_inv := fun h => Subtype.ext (Equiv.ext fun x => by simp) }
  have hper : permanent B = permanent A := permanent_congr_equiv e A
  have hsub : (permanent A • (1 : Matrix H₂ H₂ ℂ) - orbitGram H₂ A) =
      (permanent B • (1 : Matrix H₁ H₁ ℂ) - orbitGram H₁ B).submatrix eH eH := by
    ext g k
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, hper, eH.injective.eq_iff]
    congr 1
    unfold orbitGram
    exact (Fintype.prod_equiv e (fun x => B ((eH g).1 x) ((eH k).1 x))
      (fun y => A (g.1 y) (k.1 y)) fun x => by
        simp [B, eH, Matrix.submatrix_apply]).symm
  rw [hsub]
  exact h1.submatrix eH

theorem hasPropertyP_wreath_S1 {a : ℕ} (L : Subgroup (Equiv.Perm (Fin a)))
    (hL : HasPropertyP L) : HasPropertyP (wreathSubgroup L 1) := by
  let e : Fin a ≃ Fin 1 × Fin a :=
    { toFun := fun j => (0, j)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, j⟩ => by fin_cases i; rfl }
  refine hasPropertyP_congr_equiv e L (wreathSubgroup L 1) ?_ hL
  intro g
  constructor
  · rintro ⟨π, τ, hg⟩
    have hEq : e.trans (g.trans e.symm) = (τ 0).1 := by
      apply Equiv.ext; intro j
      change (g (0, j)).2 = (τ 0).1 j
      rw [hg 0 j]
    rw [hEq]
    exact (τ 0).2
  · intro hg
    refine ⟨1, fun _ => ⟨e.trans (g.trans e.symm), hg⟩, fun i j => ?_⟩
    fin_cases i
    have hfst : (g (0, j)).1 = 0 := Subsingleton.elim _ _
    exact Prod.ext hfst rfl

/-! ### 2. Multi-Factor Tensor Operators & Monotonicity -/

def tensorFamilyOp {J ξ : Type*} [Fintype J] (M : J → Matrix ξ ξ ℂ) :
    Matrix (J → ξ) (J → ξ) ℂ :=
  fun x y => ∏ j : J, M j (x j) (y j)

def tensorOp (α : Type*) {κ : Type*} [Fintype α] (M : Matrix κ κ ℂ) :
    Matrix (α → κ) (α → κ) ℂ :=
  tensorFamilyOp (fun _ : α => M)

lemma tensorFamilyOp_one {J ξ : Type*} [Fintype J] [DecidableEq J] [DecidableEq ξ] :
    tensorFamilyOp (fun _ : J => (1 : Matrix ξ ξ ℂ)) = 1 := by
  ext x y
  unfold tensorFamilyOp
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ j : J, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma tensorFamilyOp_conjTranspose {J ξ : Type*} [Fintype J] (M : J → Matrix ξ ξ ℂ) :
    (tensorFamilyOp M)ᴴ = tensorFamilyOp (fun j => (M j)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorFamilyOp, star_prod]

lemma tensorFamilyOp_mul {J ξ : Type*} [Fintype J] [DecidableEq J] [Fintype ξ]
    (M N : J → Matrix ξ ξ ℂ) :
    tensorFamilyOp M * tensorFamilyOp N = tensorFamilyOp (fun j => M j * N j) := by
  ext x y
  simp only [Matrix.mul_apply, tensorFamilyOp]
  have h1 : (∏ j : J, ∑ z : ξ, M j (x j) z * N j z (y j)) =
      ∑ f : J → ξ, ∏ j : J, M j (x j) (f j) * N j (f j) (y j) :=
    Fintype.prod_sum (fun j z => M j (x j) z * N j z (y j))
  rw [h1]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorFamilyOp_diagonal {J ξ : Type*} [Fintype J] [DecidableEq J] [DecidableEq ξ]
    (d : J → ξ → ℂ) :
    tensorFamilyOp (fun j => Matrix.diagonal (d j)) =
      Matrix.diagonal (fun x : J → ξ => ∏ j : J, d j (x j)) := by
  ext x y
  unfold tensorFamilyOp
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.diagonal_apply, hxy, ↓reduceIte]
    have hex : ∃ j : J, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma tensorFamilyOp_posSemidef {J ξ : Type*} [Fintype J] [DecidableEq J] [Fintype ξ]
    {M : J → Matrix ξ ξ ℂ} (hM : ∀ j, (M j).PosSemidef) :
    (tensorFamilyOp M).PosSemidef := by
  choose R hR using fun j => exists_gram_factor (hM j)
  have hEq : tensorFamilyOp M = (tensorFamilyOp R)ᴴ * tensorFamilyOp R := by
    rw [tensorFamilyOp_conjTranspose, tensorFamilyOp_mul]
    congr 1; funext j; exact hR j
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tensorFamilyOp_sub_posSemidef {J ξ : Type*} [Fintype J] [DecidableEq J] [Fintype ξ]
    {M N : J → Matrix ξ ξ ℂ}
    (hM : ∀ j, (M j).PosSemidef) (hNM : ∀ j, (N j - M j).PosSemidef) :
    (tensorFamilyOp N - tensorFamilyOp M).PosSemidef := by
  have hN : ∀ j, (N j).PosSemidef := fun j => by
    have hEq : N j = M j + (N j - M j) := by abel
    rw [hEq]; exact (hM j).add (hNM j)
  suffices ∀ s : Finset J,
      (tensorFamilyOp (fun j => if j ∈ s then N j else M j) - tensorFamilyOp M).PosSemidef by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, sub_self]
    exact Matrix.PosSemidef.zero
  | @insert j₀ s hj₀ ih =>
    let F : J → Matrix ξ ξ ℂ := fun j =>
      if j = j₀ then (N j₀ - M j₀) else if j ∈ s then N j else M j
    have hF : (tensorFamilyOp F).PosSemidef := by
      apply tensorFamilyOp_posSemidef
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [F, hNM]
      · simp only [F, hj, ↓reduceIte]
        split_ifs
        · exact hN j
        · exact hM j
    have hdiff : tensorFamilyOp (fun j => if j ∈ insert j₀ s then N j else M j) -
        tensorFamilyOp (fun j => if j ∈ s then N j else M j) = tensorFamilyOp F := by
      ext x y
      simp only [Matrix.sub_apply, tensorFamilyOp]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest1 : ∏ j ∈ Finset.univ.erase j₀, (if j ∈ insert j₀ s then N j else M j) (x j) (y j) =
          ∏ j ∈ Finset.univ.erase j₀, F j (x j) (y j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [F, hne]
      have hrest2 : ∏ j ∈ Finset.univ.erase j₀, (if j ∈ s then N j else M j) (x j) (y j) =
          ∏ j ∈ Finset.univ.erase j₀, F j (x j) (y j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [F, hne]
      rw [hrest1, hrest2, ← sub_mul]
      congr 1
      simp [F, hj₀]
    have hEq : tensorFamilyOp (fun j => if j ∈ insert j₀ s then N j else M j) - tensorFamilyOp M =
        tensorFamilyOp F +
        (tensorFamilyOp (fun j => if j ∈ s then N j else M j) - tensorFamilyOp M) := by
      rw [← hdiff]; abel
    rw [hEq]
    exact hF.add ih

lemma isClosed_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed {M : Matrix ι ι ℂ | M.PosSemidef} := by
  have hh : IsClosed {M : Matrix ι ι ℂ | M.IsHermitian} := by
    change IsClosed {M : Matrix ι ι ℂ | Mᴴ = M}
    apply isClosed_eq _ continuous_id
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun M : Matrix ι ι ℂ => star (M j i))
    fun_prop
  have hq (x : ι → ℂ) : IsClosed {M : Matrix ι ι ℂ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    have hc : Continuous (fun M : Matrix ι ι ℂ => star x ⬝ᵥ (M *ᵥ x)) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact isClosed_le continuous_const hc
  have he : {M : Matrix ι ι ℂ | M.PosSemidef} =
      {M : Matrix ι ι ℂ | M.IsHermitian} ∩ ⋂ x : ι → ℂ, {M : Matrix ι ι ℂ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [he]
  exact hh.inter (isClosed_iInter hq)

/-! ### 3. Unitary Transformation of `gramMatrix`, `symTensor`, `oneSlotDensity`, and Diagonal Scaling -/

lemma gramMatrix_mulVec_unitary {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : α → κ → ℂ) (U : Matrix κ κ ℂ) (hU : U * Uᴴ = 1) :
    gramMatrix (fun i => Uᴴ *ᵥ u i) = gramMatrix u := by
  ext i j
  simp only [gramMatrix, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  calc
    (∑ k : κ, star (∑ a : κ, star (U a k) * u i a) * ∑ b : κ, star (U b k) * u j b)
        = ∑ a : κ, ∑ b : κ, star (u i a) * (∑ k : κ, U a k * star (U b k)) * u j b := by
          simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a : κ, ∑ b : κ, star (u i a) * (1 : Matrix κ κ ℂ) a b * u j b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have h1 : (∑ k : κ, U a k * star (U b k)) = (U * Uᴴ) a b := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [h1, hU]
    _ = ∑ a : κ, star (u i a) * u j a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Matrix.one_apply]

lemma symTensor_mulVec_diagonal {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (u : α → κ → ℂ) (d : κ → ℂ) (γ : α → κ) :
    symTensor (fun i => Matrix.diagonal d *ᵥ u i) γ =
      (∏ i : α, d (γ i)) * symTensor u γ := by
  unfold symTensor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.mulVec_diagonal, Finset.prod_mul_distrib]

lemma symTensor_mulVec_matrix {α κ : Type*} [Fintype α] [Fintype κ]
    (u : α → κ → ℂ) (M : Matrix κ κ ℂ) (γ : α → κ) :
    symTensor (fun i => M *ᵥ u i) γ =
      (tensorOp α M *ᵥ symTensor u) γ := by
  simp only [symTensor, Matrix.mulVec, dotProduct, tensorOp, tensorFamilyOp]
  trans ∑ σ : Equiv.Perm α, ∑ δ : α → κ, ∏ i : α, M (γ i) (δ i) * u (σ i) (δ i)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    exact Fintype.prod_sum (fun i a => M (γ i) a * u (σ i) a)
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) fun δ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]

lemma oneSlotDensity_mulVec_unitary {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ]
    (u : α → κ → ℂ) (i₀ : α) (U : Matrix κ κ ℂ) (hU2 : U * Uᴴ = 1) :
    oneSlotDensity (fun i => Uᴴ *ᵥ u i) i₀ = Uᴴ * oneSlotDensity u i₀ * U := by
  let rest := {i : α // i ≠ i₀}
  let V : Matrix κ (rest → κ) ℂ :=
    fun a γ => symTensor u (fun i => if h : i = i₀ then a else γ ⟨i, h⟩)
  let V' : Matrix κ (rest → κ) ℂ :=
    fun a γ => symTensor (fun i => Uᴴ *ᵥ u i) (fun i => if h : i = i₀ then a else γ ⟨i, h⟩)
  let W : Matrix (rest → κ) (rest → κ) ℂ := fun δ γ => ∏ r : rest, Uᴴ (γ r) (δ r)
  have hV : oneSlotDensity u i₀ = V * Vᴴ := by
    ext a b; rw [Matrix.mul_apply]
    exact Finset.sum_congr (by ext; simp) fun γ _ => by rw [Matrix.conjTranspose_apply]
  have hV' : oneSlotDensity (fun i => Uᴴ *ᵥ u i) i₀ = V' * V'ᴴ := by
    ext a b; rw [Matrix.mul_apply]
    exact Finset.sum_congr (by ext; simp) fun γ _ => by rw [Matrix.conjTranspose_apply]
  have hV'_eq : V' = Uᴴ * V * W := by
    ext a γ
    dsimp [V']
    rw [symTensor_mulVec_matrix]
    simp only [Matrix.mulVec, dotProduct, tensorOp, tensorFamilyOp]
    let hbij : (α → κ) ≃ κ × (rest → κ) :=
      { toFun := fun f => (f i₀, fun r => f r.1)
        invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun f => by ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun ⟨a, γ⟩ => Prod.ext (by simp) (by ext r; simp [r.2]) }
    have hsplit : (∑ δ : α → κ,
          (∏ i : α, Uᴴ (if h : i = i₀ then a else γ ⟨i, h⟩) (δ i)) * symTensor u δ) =
        ∑ p : κ × (rest → κ),
          Uᴴ a p.1 * (∏ r : rest, Uᴴ (γ r) (p.2 r)) * V p.1 p.2 := by
      refine Fintype.sum_equiv hbij _ _ fun δ => ?_
      have hprod : (∏ i : α, Uᴴ (if h : i = i₀ then a else γ ⟨i, h⟩) (δ i)) =
          Uᴴ a (δ i₀) * ∏ r : rest, Uᴴ (γ r) (δ r.1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp
        · refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
            (fun i hi => by
              have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
              simp [hne])
      have hsym : symTensor u δ = V (δ i₀) (fun r => δ r.1) := by
        dsimp [V]; congr 1; ext i; by_cases h : i = i₀ <;> simp [h]
      have h1 : (hbij δ).1 = δ i₀ := rfl
      have h2 : (hbij δ).2 = fun r => δ r.1 := rfl
      rw [hprod, hsym, h1, h2]
    trans ∑ p : κ × (rest → κ), Uᴴ a p.1 * (∏ r : rest, Uᴴ (γ r) (p.2 r)) * V p.1 p.2
    · exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans hsplit
    rw [Fintype.sum_prod_type]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext; simp) fun δ' _ => ?_
    dsimp [W]; ring
  have hWW : W * Wᴴ = 1 := by
    ext δ₁ δ₂
    rw [Matrix.mul_apply]
    have hterm : ∀ γ : rest → κ, W δ₁ γ * Wᴴ γ δ₂ =
        (∏ r : rest, Uᴴ (γ r) (δ₁ r)) * ∏ r : rest, star (Uᴴ (γ r) (δ₂ r)) := by
      intro γ
      rw [Matrix.conjTranspose_apply]
      dsimp [W]
      rw [map_prod]
    simp_rw [hterm]
    have hprod_sum : (∑ γ : rest → κ, (∏ r : rest, Uᴴ (γ r) (δ₁ r)) *
          ∏ r : rest, star (Uᴴ (γ r) (δ₂ r))) =
        ∏ r : rest, ∑ c : κ, Uᴴ c (δ₁ r) * star (Uᴴ c (δ₂ r)) := by
      trans ∑ γ : rest → κ, ∏ r : rest, Uᴴ (γ r) (δ₁ r) * star (Uᴴ (γ r) (δ₂ r))
      · refine Finset.sum_congr rfl fun γ _ => (Finset.prod_mul_distrib).symm
      · exact (Fintype.prod_sum (fun r c => Uᴴ c (δ₁ r) * star (Uᴴ c (δ₂ r)))).symm
    rw [(Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans hprod_sum]
    have hentry : ∀ r : rest, (∑ c : κ, Uᴴ c (δ₁ r) * star (Uᴴ c (δ₂ r))) =
        (1 : Matrix κ κ ℂ) (δ₂ r) (δ₁ r) := by
      intro r
      have h1 : (∑ c : κ, Uᴴ c (δ₁ r) * star (Uᴴ c (δ₂ r))) = (U * Uᴴ) (δ₂ r) (δ₁ r) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.conjTranspose_apply, star_star, mul_comm]
      rw [h1, hU2]
    simp_rw [hentry]
    by_cases hEq : δ₁ = δ₂
    · subst hEq; simp
    · simp only [Matrix.one_apply, hEq, ↓reduceIte]
      have hex : ∃ r : rest, δ₁ r ≠ δ₂ r := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr.symm])
  rw [hV', hV'_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    Uᴴ * V * W * (Wᴴ * (Vᴴ * U)) = Uᴴ * V * (W * Wᴴ) * Vᴴ * U := by
      simp only [Matrix.mul_assoc]
    _ = Uᴴ * (V * Vᴴ) * U := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * oneSlotDensity u i₀ * U := by rw [hV]

/-- Exact diagonal-scaling permanent bound in an orthonormal basis `U`:
    for any nonempty `α` (`i₀ : α`), `u : α → κ → ℂ`, unitary `U`, and nonnegative `f : κ → ℝ`,
    with `d k = (f k)^(1 / |α|)` and `Dhalf = U * diag(√d) * Uᴴ`:
    `(per (gram (Dhalf *ᵥ u))).re ≤ (1 / |α|!) * (oneSlotDensity u i₀ * (U * diag(f) * Uᴴ)).trace.re`. -/
lemma permanent_diag_scaled_le {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]
    (i₀ : α) (u : α → κ → ℂ) (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    let d : κ → ℝ := fun k => (f k) ^ (1 / (Fintype.card α : ℝ))
    let Dhalf : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ
    (permanent (gramMatrix (fun i => Dhalf *ᵥ u i))).re ≤
      (1 / ((Fintype.card α).factorial : ℝ)) *
        (oneSlotDensity u i₀ * (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ)).trace.re := by
  intro d Dhalf
  let u' : α → κ → ℂ := fun i => Uᴴ *ᵥ u i
  let sd : κ → ℂ := fun k => (Real.sqrt (d k) : ℂ)
  have hd_nn : ∀ k, 0 ≤ d k := fun k => Real.rpow_nonneg (hf k) _
  have hgram : gramMatrix (fun i => Dhalf *ᵥ u i) =
      gramMatrix (fun i => Matrix.diagonal sd *ᵥ u' i) := by
    have hrot := gramMatrix_mulVec_unitary (fun i => Dhalf *ᵥ u i) U hU2
    rw [← hrot]
    congr 1; funext i
    dsimp [Dhalf, u', sd]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmul : Uᴴ * (U * Matrix.diagonal sd * Uᴴ) = Matrix.diagonal sd * Uᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [hmul]
  rw [hgram]
  have hfac_pos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) := by positivity
  have hper_eq : ((Fintype.card α).factorial : ℝ) *
        (permanent (gramMatrix (fun i => Matrix.diagonal sd *ᵥ u' i))).re =
      ∑ γ : α → κ, ‖symTensor u' γ‖ ^ 2 * ∏ i : α, d (γ i) := by
    rw [permanent_gramMatrix_eq_real_sum, Complex.ofReal_re, mul_div_cancel₀ _ hfac_pos.ne']
    refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
    rw [symTensor_mulVec_diagonal, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    have hprod_d : ∏ i : α, ‖sd (γ i)‖ ^ 2 = ∏ i : α, d (γ i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [sd]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hd_nn _)]
    rw [hprod_d, mul_comm]
  have hamgm : (∑ γ : α → κ, ‖symTensor u' γ‖ ^ 2 * ∏ i : α, d (γ i)) ≤
      ∑ γ : α → κ, ‖symTensor u' γ‖ ^ 2 * f (γ i₀) :=
    frame_symmetric_word_amgm i₀ (fun γ => ‖symTensor u' γ‖ ^ 2) f
      (fun _ => sq_nonneg _)
      (fun σ γ => by rw [symTensor_perm_invariant]) hf
  have htrace_eq : (∑ γ : α → κ, ‖symTensor u' γ‖ ^ 2 * f (γ i₀)) =
      (oneSlotDensity u i₀ * (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ)).trace.re := by
    let rest := {i : α // i ≠ i₀}
    let hbij : (α → κ) ≃ κ × (rest → κ) :=
      { toFun := fun g => (g i₀, fun r => g r.1)
        invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
        left_inv := fun g => by ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun ⟨a, γ⟩ => Prod.ext (by simp) (by ext r; simp [r.2]) }
    have h1 : (∑ γ : α → κ, ‖symTensor u' γ‖ ^ 2 * f (γ i₀)) =
        ∑ k : κ, (oneSlotDensity u' i₀ k k).re * f k := by
      rw [← Fintype.sum_equiv hbij.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg0 : ∀ y : rest → κ, hbij.symm (k, y) i₀ = k := fun _ => by simp [hbij]
      simp_rw [harg0]
      rw [← Finset.sum_mul]
      congr 1
      simp only [oneSlotDensity, Complex.re_sum]
      refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
      have harg : hbij.symm (k, γ) = fun i => if h : i = i₀ then k else γ ⟨i, h⟩ := rfl
      rw [harg]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : (∑ k : κ, (oneSlotDensity u' i₀ k k).re * f k) =
        (oneSlotDensity u' i₀ * Matrix.diagonal (fun k => (f k : ℂ))).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.diag, Matrix.mul_diagonal]
      exact (re_mul_ofReal _ _).symm
    have h3 : (oneSlotDensity u' i₀ * Matrix.diagonal (fun k => (f k : ℂ))).trace =
        (oneSlotDensity u i₀ * (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ)).trace := by
      rw [oneSlotDensity_mulVec_unitary u i₀ U hU2]
      calc
        (Uᴴ * oneSlotDensity u i₀ * U * Matrix.diagonal (fun k => (f k : ℂ))).trace
            = (Uᴴ * (oneSlotDensity u i₀ * U * Matrix.diagonal (fun k => (f k : ℂ)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (oneSlotDensity u i₀ * U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (oneSlotDensity u i₀ * (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
  have hle : ((Fintype.card α).factorial : ℝ) *
        (permanent (gramMatrix (fun i => Matrix.diagonal sd *ᵥ u' i))).re ≤
      (oneSlotDensity u i₀ * (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ)).trace.re := by
    rw [hper_eq, ← htrace_eq]; exact hamgm
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀ hfac_pos).mpr (by linarith)

/-! ### 4. Rank Bound `|{k | 0 < λ k}| ≤ a` for the 1-Slot Reduced Density Matrix -/

lemma oneSlotDensity_mulVec_mem_span {a : ℕ} (ha : 0 < a) {κ : Type*} [Fintype κ]
    (q_vec : Fin a → κ → ℂ) (x : κ → ℂ) :
    oneSlotDensity q_vec ⟨0, ha⟩ *ᵥ x ∈ Submodule.span ℂ (Set.range q_vec) := by
  let i₀ : Fin a := ⟨0, ha⟩
  let rest := {i : Fin a // i ≠ i₀}
  let coef : Fin a → ℂ := fun j =>
    ∑ γ : rest → κ,
      (∑ σ : Equiv.Perm (Fin a),
        if σ i₀ = j then ∏ r : rest, q_vec (σ r.1) (γ r) else 0) *
      ∑ b : κ, star (symTensor q_vec (fun i => if h : i = i₀ then b else γ ⟨i, h⟩)) * x b
  have hEq : oneSlotDensity q_vec i₀ *ᵥ x = ∑ j : Fin a, coef j • q_vec j := by
    ext α
    simp only [Matrix.mulVec, dotProduct, oneSlotDensity, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coef]
    have hsym_split : ∀ γ : rest → κ,
        symTensor q_vec (fun i => if h : i = i₀ then α else γ ⟨i, h⟩) =
        ∑ j : Fin a, (∑ σ : Equiv.Perm (Fin a),
          if σ i₀ = j then ∏ r : rest, q_vec (σ r.1) (γ r) else 0) * q_vec j α := by
      intro γ
      unfold symTensor
      have hterm : ∀ σ : Equiv.Perm (Fin a),
          (∏ i : Fin a, q_vec (σ i) (if h : i = i₀ then α else γ ⟨i, h⟩)) =
          (∏ r : rest, q_vec (σ r.1) (γ r)) * q_vec (σ i₀) α := by
        intro σ
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), mul_comm]
        congr 1
        refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [hne])
      simp_rw [hterm]
      trans ∑ j : Fin a, ∑ σ : Equiv.Perm (Fin a),
          (if σ i₀ = j then (∏ r : rest, q_vec (σ r.1) (γ r)) * q_vec j α else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
        rw [Finset.sum_ite_eq]
        simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
        split_ifs <;> simp
    trans ∑ γ : rest → κ, symTensor q_vec (fun i => if h : i = i₀ then α else γ ⟨i, h⟩) *
        ∑ b : κ, star (symTensor q_vec (fun i => if h : i = i₀ then b else γ ⟨i, h⟩)) * x b
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (by ext; simp) fun γ _ => Finset.sum_congr rfl fun b _ => by ring
    · simp_rw [hsym_split, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
      refine Finset.sum_congr (by ext; simp) fun σ _ => by ring
  rw [hEq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma oneSlotDensity_pos_eig_card_le {a : ℕ} (ha : 0 < a) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q_vec : Fin a → κ → ℂ) (c₀ : ℝ) (_hc₀ : 0 < c₀)
    (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (lam : κ → ℝ)
    (hspec : (c₀ : ℂ) • oneSlotDensity q_vec ⟨0, ha⟩ =
      U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) :
    (Finset.univ.filter (fun k : κ => 0 < lam k)).card ≤ a := by
  let s := Finset.univ.filter (fun k : κ => 0 < lam k)
  let V : Submodule ℂ (κ → ℂ) := Submodule.span ℂ (Set.range q_vec)
  let col : s → (κ → ℂ) := fun k α => U α k.1
  have hcol_mem : ∀ k : s, col k ∈ V := by
    intro k
    have hlam_pos : 0 < lam k.1 := (Finset.mem_filter.mp k.2).2
    have hmul : ((c₀ : ℂ) • oneSlotDensity q_vec ⟨0, ha⟩) *ᵥ col k =
        (lam k.1 : ℂ) • col k := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : Uᴴ *ᵥ col k = Pi.single (M := fun _ => ℂ) k.1 1 := by
        ext j
        have hEq : (Uᴴ *ᵥ col k) j = (Uᴴ * U) j k.1 := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, col]
        rw [hEq, hU1, Matrix.one_apply, Pi.single_apply]
      rw [h1]
      have h2 : Matrix.diagonal (fun j => (lam j : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) k.1 1 =
          (lam k.1 : ℂ) • Pi.single (M := fun _ => ℂ) k.1 1 := by
        ext j
        by_cases hjk : j = k.1
        · subst hjk; simp [Matrix.mulVec_diagonal]
        · simp [Matrix.mulVec_diagonal, hjk]
      rw [h2, Matrix.mulVec_smul]
      congr 1
      ext α
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, col]
    have hmem1 : oneSlotDensity q_vec ⟨0, ha⟩ *ᵥ col k ∈ V :=
      oneSlotDensity_mulVec_mem_span ha q_vec (col k)
    have hmem2 : (lam k.1 : ℂ) • col k ∈ V := by
      rw [← hmul, Matrix.smul_mulVec]
      exact Submodule.smul_mem V _ hmem1
    have hne : (lam k.1 : ℂ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
    have hEq : col k = (lam k.1 : ℂ)⁻¹ • ((lam k.1 : ℂ) • col k) := by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hEq]
    exact Submodule.smul_mem V _ hmem2
  have hli : LinearIndependent ℂ (fun k : s => (⟨col k, hcol_mem k⟩ : V)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hzero : (∑ j : s, g j • col j) = 0 := by
      have hval := congr_arg Subtype.val hg
      simpa using hval
    have hinner : (Uᴴ *ᵥ (∑ j : s, g j • col j)) k.1 = 0 := by rw [hzero]; simp
    have hlhs : (Uᴴ *ᵥ (∑ j : s, g j • col j)) k.1 = g k := by
      rw [Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hunit : ∀ j : s, (Uᴴ *ᵥ col j) k.1 = if k.1 = j.1 then 1 else 0 := by
        intro j
        have h1 : (Uᴴ *ᵥ col j) k.1 = (Uᴴ * U) k.1 j.1 := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, col]
        rw [h1, hU1, Matrix.one_apply]
      simp_rw [hunit]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : k.1 ≠ j.1 := fun h => hjk (Subtype.ext h.symm)
        simp [hne]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hlhs, hinner]
  have hcard1 : Fintype.card s ≤ Module.finrank ℂ V :=
    hli.fintype_card_le_finrank
  have hcard2 : Module.finrank ℂ V ≤ a := by
    have hspan : V = Submodule.span ℂ ((Finset.univ.image q_vec : Finset (κ → ℂ)) : Set (κ → ℂ)) := by
      simp [V]
    rw [hspan]
    calc
      Module.finrank ℂ (Submodule.span ℂ ((Finset.univ.image q_vec : Finset (κ → ℂ)) : Set (κ → ℂ)))
          ≤ ((Finset.univ.image q_vec : Finset (κ → ℂ)) : Set (κ → ℂ)).toFinset.card :=
            finrank_span_le_card _
      _ = (Finset.univ.image q_vec).card := by simp
      _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
      _ = a := by simp
  have hscard : Fintype.card s = s.card := Fintype.card_coe s
  change s.card ≤ a
  omega

/-! ### 5. Wreath-Product Fiber Equivalence (`Fin (m + 1) × L × wreathSubgroup L m`) -/

def finZeroSucc {m : ℕ} : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some r => r.succ
  invFun := Fin.cases none some
  left_inv := by rintro (_ | r) <;> rfl
  right_inv := fun i => Fin.cases rfl (fun _ => rfl) i

def slotEquiv {m : ℕ} (j : Fin (m + 1)) : Option (Fin m) ≃ Fin (m + 1) :=
  finZeroSucc.trans (Equiv.swap (0 : Fin (m + 1)) j)

lemma slotEquiv_none {m : ℕ} (j : Fin (m + 1)) : slotEquiv j none = j := by
  simp [slotEquiv, finZeroSucc]

lemma slotEquiv_symm_self {m : ℕ} (j : Fin (m + 1)) : (slotEquiv j).symm j = none := by
  conv_lhs => rw [← slotEquiv_none j]
  exact (slotEquiv j).symm_apply_apply none

def permFixNoneEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  let j := π.symm 0
  let ψ : Equiv.Perm (Option (Fin m)) :=
    (slotEquiv j).trans (π.trans finZeroSucc.symm)
  have hnone : ψ none = none := by
    simp [ψ, j, slotEquiv_none, finZeroSucc]
  have hsome : ∀ r : Fin m, ∃ s : Fin m, ψ (some r) = some s := fun r => by
    cases h : ψ (some r) with
    | none =>
      have hinj : some r = none := ψ.injective (h.trans hnone.symm)
      exact nomatch hinj
    | some s => exact ⟨s, rfl⟩
  have hsome_inv : ∀ s : Fin m, ∃ r : Fin m, ψ.symm (some s) = some r := fun s => by
    cases h : ψ.symm (some s) with
    | none =>
      have h1 : some s = ψ none := by rw [← h, ψ.apply_symm_apply]
      rw [hnone] at h1
      exact nomatch h1
    | some r => exact ⟨r, rfl⟩
  { toFun := fun r => (hsome r).choose
    invFun := fun s => (hsome_inv s).choose
    left_inv := fun r => by
      have h1 := (hsome r).choose_spec
      have h2 := (hsome_inv (hsome r).choose).choose_spec
      have h3 : some ((hsome_inv (hsome r).choose).choose) = some r := by
        rw [← h2, ← h1, ψ.symm_apply_apply]
      exact Option.some.inj h3
    right_inv := fun s => by
      have h1 := (hsome_inv s).choose_spec
      have h2 := (hsome (hsome_inv s).choose).choose_spec
      have h3 : some ((hsome (hsome_inv s).choose).choose) = some s := by
        rw [← h2, ← h1, ψ.apply_symm_apply]
      exact Option.some.inj h3 }

lemma permFixNoneEquiv_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (r : Fin m) :
    π (slotEquiv (π.symm 0) (some r)) = (permFixNoneEquiv π r).succ := by
  let j := π.symm 0
  let ψ : Equiv.Perm (Option (Fin m)) :=
    (slotEquiv j).trans (π.trans finZeroSucc.symm)
  have hnone : ψ none = none := by simp [ψ, j, slotEquiv_none, finZeroSucc]
  have hsome : ∀ x : Fin m, ∃ s : Fin m, ψ (some x) = some s := fun x => by
    cases h : ψ (some x) with
    | none =>
      have hinj : some x = none := ψ.injective (h.trans hnone.symm)
      exact nomatch hinj
    | some s => exact ⟨s, rfl⟩
  have hspec : ψ (some r) = some (permFixNoneEquiv π r) := (hsome r).choose_spec
  have hfin := congr_arg finZeroSucc hspec
  have hlhs : finZeroSucc (ψ (some r)) = π (slotEquiv j (some r)) := by
    dsimp [ψ]; exact finZeroSucc.apply_symm_apply _
  rw [hlhs] at hfin
  exact hfin

def permOfFiber {m : ℕ} (j : Fin (m + 1)) (π' : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (slotEquiv j).symm.trans ((Equiv.optionCongr π').trans finZeroSucc)

lemma permOfFiber_root {m : ℕ} (j : Fin (m + 1)) (π' : Equiv.Perm (Fin m)) :
    permOfFiber j π' j = 0 := by
  simp [permOfFiber, slotEquiv_symm_self, finZeroSucc]

lemma permOfFiber_symm_zero {m : ℕ} (j : Fin (m + 1)) (π' : Equiv.Perm (Fin m)) :
    (permOfFiber j π').symm 0 = j := by
  apply (permOfFiber j π').injective
  rw [(permOfFiber j π').apply_symm_apply, permOfFiber_root]

lemma permOfFiber_some {m : ℕ} (j : Fin (m + 1)) (π' : Equiv.Perm (Fin m)) (r : Fin m) :
    permOfFiber j π' (slotEquiv j (some r)) = (π' r).succ := by
  simp [permOfFiber, finZeroSucc]

lemma permFixNoneEquiv_permOfFiber {m : ℕ} (j : Fin (m + 1)) (π' : Equiv.Perm (Fin m)) :
    permFixNoneEquiv (permOfFiber j π') = π' := by
  apply Equiv.ext; intro r
  have h1 := permFixNoneEquiv_apply (permOfFiber j π') r
  rw [permOfFiber_symm_zero, permOfFiber_some] at h1
  exact Fin.succ_injective _ h1.symm

lemma permOfFiber_permFixNoneEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    permOfFiber (π.symm 0) (permFixNoneEquiv π) = π := by
  apply Equiv.ext; intro i
  obtain ⟨o, rfl⟩ := (slotEquiv (π.symm 0)).surjective i
  cases o with
  | none =>
    rw [slotEquiv_none, permOfFiber_root, π.apply_symm_apply]
  | some r =>
    rw [permOfFiber_some, ← permFixNoneEquiv_apply]

def wreathElem {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))}
    (π : Equiv.Perm (Fin b)) (τ : Fin b → L) : wreathSubgroup L b :=
  ⟨{ toFun := fun p => (π p.1, (τ p.1).1 p.2)
     invFun := fun p => (π.symm p.1, (τ (π.symm p.1)).1.symm p.2)
     left_inv := fun ⟨i, k⟩ => by simp
     right_inv := fun ⟨i, k⟩ => by simp },
   ⟨π, τ, fun _ _ => rfl⟩⟩

def wreathPerm {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))}
    (g : wreathSubgroup L b) : Equiv.Perm (Fin b) := g.2.choose

def wreathFib {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))}
    (g : wreathSubgroup L b) : Fin b → L := g.2.choose_spec.choose

lemma wreathPerm_spec {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))}
    (g : wreathSubgroup L b) (i : Fin b) (k : Fin a) :
    g.1 (i, k) = (wreathPerm g i, (wreathFib g i).1 k) :=
  g.2.choose_spec.choose_spec i k

lemma wreath_data_unique {a b : ℕ} (ha : 0 < a) {L : Subgroup (Equiv.Perm (Fin a))}
    {g : Equiv.Perm (Fin b × Fin a)}
    {π₁ π₂ : Equiv.Perm (Fin b)} {τ₁ τ₂ : Fin b → L}
    (h₁ : ∀ i k, g (i, k) = (π₁ i, (τ₁ i : Equiv.Perm (Fin a)) k))
    (h₂ : ∀ i k, g (i, k) = (π₂ i, (τ₂ i : Equiv.Perm (Fin a)) k)) :
    π₁ = π₂ ∧ τ₁ = τ₂ := by
  constructor
  · apply Equiv.ext; intro i
    exact congr_arg Prod.fst ((h₁ i ⟨0, ha⟩).symm.trans (h₂ i ⟨0, ha⟩))
  · funext i
    apply Subtype.ext
    apply Equiv.ext; intro k
    exact congr_arg Prod.snd ((h₁ i k).symm.trans (h₂ i k))

lemma wreathPerm_wreathElem {a b : ℕ} (ha : 0 < a) {L : Subgroup (Equiv.Perm (Fin a))}
    (π : Equiv.Perm (Fin b)) (τ : Fin b → L) :
    wreathPerm (wreathElem (L := L) π τ) = π :=
  (wreath_data_unique ha (wreathPerm_spec (wreathElem (L := L) π τ)) (fun _ _ => rfl)).1

lemma wreathFib_wreathElem {a b : ℕ} (ha : 0 < a) {L : Subgroup (Equiv.Perm (Fin a))}
    (π : Equiv.Perm (Fin b)) (τ : Fin b → L) :
    wreathFib (wreathElem (L := L) π τ) = τ :=
  (wreath_data_unique ha (wreathPerm_spec (wreathElem (L := L) π τ)) (fun _ _ => rfl)).2

def wreathFiberEquiv {a m : ℕ} (ha : 0 < a) (L : Subgroup (Equiv.Perm (Fin a))) :
    wreathSubgroup L (m + 1) ≃ Fin (m + 1) × L × wreathSubgroup L m where
  toFun g :=
    let j := (wreathPerm g).symm 0
    (j, wreathFib g j,
      wreathElem (permFixNoneEquiv (wreathPerm g)) (fun r => wreathFib g (slotEquiv j (some r))))
  invFun p :=
    wreathElem (permOfFiber p.1 (wreathPerm p.2.2)) (fun i =>
      match (slotEquiv p.1).symm i with
      | none => p.2.1
      | some r => wreathFib p.2.2 r)
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext; rintro ⟨i, k⟩
    dsimp only
    rw [wreathPerm_wreathElem ha, wreathFib_wreathElem ha, permOfFiber_permFixNoneEquiv,
      wreathPerm_spec g i k]
    apply Prod.ext
    · rfl
    · obtain ⟨o, rfl⟩ := (slotEquiv ((wreathPerm g).symm 0)).surjective i
      cases o with
      | none => simp [wreathElem, slotEquiv_none, slotEquiv_symm_self]
      | some r => simp [wreathElem]
  right_inv := by
    rintro ⟨j, σ, h'⟩
    dsimp only
    rw [wreathPerm_wreathElem ha, wreathFib_wreathElem ha, permOfFiber_symm_zero,
      permFixNoneEquiv_permOfFiber, slotEquiv_symm_self]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Subtype.ext
    apply Equiv.ext; rintro ⟨r, k⟩
    simp [wreathElem, wreathPerm_spec h' r k]

lemma wreathFiberEquiv_symm_root {a m : ℕ} (ha : 0 < a) (L : Subgroup (Equiv.Perm (Fin a)))
    (j : Fin (m + 1)) (σ : L) (h' : wreathSubgroup L m) (k : Fin a) :
    ((wreathFiberEquiv ha L).symm (j, σ, h')).1 (j, k) = (0, σ.1 k) := by
  simp [wreathFiberEquiv, wreathElem, permOfFiber_root, slotEquiv_symm_self]

lemma wreathFiberEquiv_symm_rest {a m : ℕ} (ha : 0 < a) (L : Subgroup (Equiv.Perm (Fin a)))
    (j : Fin (m + 1)) (σ : L) (h' : wreathSubgroup L m) (r : Fin m) (k : Fin a) :
    ((wreathFiberEquiv ha L).symm (j, σ, h')).1 (slotEquiv j (some r), k) =
      ((h'.1 (r, k)).1.succ, (h'.1 (r, k)).2) := by
  change (wreathElem (permOfFiber j (wreathPerm h')) (fun i =>
    match (slotEquiv j).symm i with | none => σ | some r => wreathFib h' r)).1
    (slotEquiv j (some r), k) = _
  dsimp only [wreathElem, Equiv.coe_fn_mk]
  rw [permOfFiber_some, Equiv.symm_apply_apply, wreathPerm_spec h' r k]

/-! ### 6. Frame Matrix Operator Scaling & Root-Cell Operator Bound -/

def frameMat {α κ : Type*} [Fintype α] (H : Subgroup (Equiv.Perm α))
    (v : α → κ → ℂ) : Matrix (α → κ) H ℂ :=
  fun x g => ∏ i : α, v (g.1 i) (x i)

lemma frameMat_gram {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (H : Subgroup (Equiv.Perm α)) (v : α → κ → ℂ) :
    (frameMat H v)ᴴ * frameMat H v = orbitGram H (gramMatrix v) := by
  ext g h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMat, orbitGram, gramMatrix,
    star_prod]
  trans ∑ x : α → κ, ∏ i : α, star (v (g.1 i) (x i)) * v (h.1 i) (x i)
  · refine Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
  · exact (Fintype.prod_sum (fun i c => star (v (g.1 i) c) * v (h.1 i) c)).symm

lemma frameMat_mulVec {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (H : Subgroup (Equiv.Perm α)) (v : α → κ → ℂ) (M : Matrix κ κ ℂ) :
    frameMat H (fun i => M *ᵥ v i) = tensorOp α M * frameMat H v := by
  ext x g
  simp only [frameMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, tensorOp, tensorFamilyOp]
  trans ∑ y : α → κ, ∏ i : α, M (x i) (y i) * v (g.1 i) (y i)
  · exact Fintype.prod_sum (fun i c => M (x i) c * v (g.1 i) c)
  · refine Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib

lemma posSemidef_real_smul {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • M).PosSemidef := by
  classical
  let d : ℂ := ↑(Real.sqrt r)
  let E : Matrix ι ι ℂ := d • 1
  have hd : d * d = (r : ℂ) := by
    dsimp only [d]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have hE : Eᴴ = E := by simp [E, d, Matrix.conjTranspose_smul]
  have h := hM.mul_mul_conjTranspose_same E
  rw [hE] at h
  simpa only [E, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hd] using h

lemma frameMat_scaled_bound {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ]
    {H : Subgroup (Equiv.Perm α)} (hH : HasPropertyP H)
    (v : α → κ → ℂ) (M N : Matrix κ κ ℂ) (hMN : M * N = 1) :
    (((permanent (gramMatrix (fun i => N *ᵥ v i))).re : ℂ) • tensorOp α (M * Mᴴ) -
      frameMat H v * (frameMat H v)ᴴ).PosSemidef := by
  let v' : α → κ → ℂ := fun i => N *ᵥ v i
  have hv : (fun i => M *ᵥ v' i) = v := by
    funext i; dsimp [v']; rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  have hgram : (permanent (gramMatrix v') • (1 : Matrix H H ℂ) -
      (frameMat H v')ᴴ * frameMat H v').PosSemidef := by
    rw [frameMat_gram]
    exact hH (gramMatrix v') (gramMatrix_posSemidef v')
  have hper_re : permanent (gramMatrix v') = ((permanent (gramMatrix v')).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [permanent_im_eq_zero (gramMatrix_posSemidef v')]
  rw [hper_re] at hgram
  have hframe := (gram_bound_iff_frame_bound (frameMat H v')
    (permanent_re_nonneg (gramMatrix_posSemidef v'))).mp hgram
  have hconj := hframe.mul_mul_conjTranspose_same (tensorOp α M)
  have hL : tensorOp α M * (frameMat H v' * (frameMat H v')ᴴ) * (tensorOp α M)ᴴ =
      frameMat H v * (frameMat H v)ᴴ := by
    have hmul : tensorOp α M * frameMat H v' = frameMat H v := by
      rw [← frameMat_mulVec, hv]
    calc
      tensorOp α M * (frameMat H v' * (frameMat H v')ᴴ) * (tensorOp α M)ᴴ
          = (tensorOp α M * frameMat H v') * (tensorOp α M * frameMat H v')ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = frameMat H v * (frameMat H v)ᴴ := by rw [hmul]
  have hR : tensorOp α M * (((permanent (gramMatrix v')).re : ℂ) • (1 : Matrix (α → κ) (α → κ) ℂ)) *
      (tensorOp α M)ᴴ =
      ((permanent (gramMatrix v')).re : ℂ) • tensorOp α (M * Mᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, tensorOp,
      tensorFamilyOp_conjTranspose, tensorFamilyOp_mul]
  have hEq : tensorOp α M * (((permanent (gramMatrix v')).re : ℂ) • (1 : Matrix (α → κ) (α → κ) ℂ) -
      frameMat H v' * (frameMat H v')ᴴ) * (tensorOp α M)ᴴ =
      ((permanent (gramMatrix v')).re : ℂ) • tensorOp α (M * Mᴴ) -
      frameMat H v * (frameMat H v)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hR, hL]
  rwa [hEq] at hconj

private lemma posDef_diag_re_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosDef) (i : κ) : 0 < (A i i).re := by
  have hx : (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ≠ 0 := by
    intro h; have := congr_fun h i; simp at this
  have hpos := hA.dotProduct_mulVec_pos hx
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply] at hpos
  have hsimp : (∑ x : κ, star (if x = i then (1 : ℂ) else 0) *
      ∑ y : κ, A x y * (if y = i then (1 : ℂ) else 0)) = A i i := by
    simp
  rw [hsimp] at hpos
  exact (Complex.lt_def.mp hpos).1

private lemma posDef_submatrix_permanent_pos {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq α] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosDef) (f : α → κ) :
    0 < (permanent (A.submatrix f f)).re := by
  have hprod : 0 < ∏ i : α, ((A.submatrix f f) i i).re :=
    Finset.prod_pos fun i _ => posDef_diag_re_pos hA (f i)
  exact lt_of_lt_of_le hprod (marcus_permanent_ineq (hA.posSemidef.submatrix f))

private lemma unit_diag_mul_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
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

private lemma unit_diag_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (d : κ → ℝ) :
    (U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext k j
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private lemma unit_diag_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (hU2 : U * Uᴴ = 1) :
    U * Matrix.diagonal (fun _ : κ => (1 : ℂ)) * Uᴴ = 1 := by
  rw [Matrix.diagonal_one, Matrix.mul_one, hU2]

/-- Root-cell operator inequality `B ⪯ I - (1 - v) A₀` via `ε`-regularization + closedness. -/
private lemma wreath_root_operator_bound {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Subgroup (Equiv.Perm (Fin a))) (hL : HasPropertyP L)
    (q_vec : Fin a → κ → ℂ) (hPq : 0 < (permanent (gramMatrix q_vec)).re)
    (c : ℝ) (hc : 0 < c)
    (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (lam : κ → ℝ) (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : ∑ k, lam k = 1)
    (hspec : ((1 / ((a.factorial : ℝ) * (permanent (gramMatrix q_vec)).re) : ℝ) : ℂ) •
      oneSlotDensity q_vec ⟨0, ha⟩ = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) :
    let Pq := (permanent (gramMatrix q_vec)).re
    let Q₀ := frameMat L q_vec
    let A₀ : Matrix (Fin a → κ) (Fin a → κ) ℂ := ((Pq⁻¹ : ℝ) : ℂ) • (Q₀ * Q₀ᴴ)
    let T_inv : Matrix κ κ ℂ :=
      U * Matrix.diagonal (fun k => (((1 + c * lam k) ^ (-(1 : ℝ) / ((m * a : ℕ) : ℝ)) : ℝ) : ℂ)) * Uᴴ
    let B : Matrix (Fin a → κ) (Fin a → κ) ℂ := tensorOp (Fin a) T_inv
    let v : ℝ := (1 + c / (a : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))
    ((1 - ((1 - v : ℝ) : ℂ) • A₀) - B).PosSemidef := by
  intro Pq Q₀ A₀ T_inv B v
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc₀ : 0 < 1 / ((a.factorial : ℝ) * Pq) := by positivity
  have hrank : (Finset.univ.filter (fun k : κ => 0 < lam k)).card ≤ a :=
    oneSlotDensity_pos_eig_card_le ha q_vec (1 / ((a.factorial : ℝ) * Pq)) hc₀ U hU1 lam hspec
  have hv_lt : v < 1 := by
    dsimp [v]
    have hbase : 1 < 1 + c / (a : ℝ) := lt_add_of_pos_right 1 (div_pos hc haR)
    have hexp : -(1 : ℝ) / (m : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hmR
    calc
      (1 + c / (a : ℝ)) ^ (-(1 : ℝ) / (m : ℝ)) < (1 + c / (a : ℝ)) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hbase hexp
      _ = 1 := Real.rpow_zero _
  have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv_lt
  have hstep : ∀ ε : ℝ, 0 < ε →
      ((((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
        ((1 - v : ℝ) : ℂ) • A₀) - B).PosSemidef := by
    intro ε hε
    let z : κ → ℝ := fun k => (1 + c * lam k) ^ (-(1 : ℝ) / (m : ℝ))
    have hz_pos : ∀ k, 0 < z k := fun k =>
      Real.rpow_pos_of_pos (by linarith [mul_nonneg hc.le (hlam_nn k)]) _
    have hz_le : ∀ k, z k ≤ 1 := fun k => by
      dsimp [z]
      have hbase : 1 ≤ 1 + c * lam k := by linarith [mul_nonneg hc.le (hlam_nn k)]
      have hexp : -(1 : ℝ) / (m : ℝ) ≤ 0 := (div_neg_of_neg_of_pos (by norm_num) hmR).le
      calc
        (1 + c * lam k) ^ (-(1 : ℝ) / (m : ℝ)) ≤ (1 + c * lam k) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase hexp
        _ = 1 := Real.rpow_zero _
    let g : κ → ℝ := fun k => (1 - z k) + ε
    have hg_pos : ∀ k, 0 < g k := fun k => by dsimp [g]; linarith [hz_le k]
    let s : κ → ℝ := fun k => (g k) ^ (1 / (a : ℝ))
    let sinv : κ → ℝ := fun k => (g k)⁻¹ ^ (1 / (a : ℝ))
    have hs_pos : ∀ k, 0 < s k := fun k => Real.rpow_pos_of_pos (hg_pos k) _
    have hs_mul_sinv : ∀ k, s k * sinv k = 1 := fun k => by
      dsimp [s, sinv]
      rw [← Real.mul_rpow (hg_pos k).le (inv_nonneg.mpr (hg_pos k).le),
        mul_inv_cancel₀ (hg_pos k).ne', Real.one_rpow]
    let S_op : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (s k : ℂ)) * Uᴴ
    let M : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (s k) : ℂ)) * Uᴴ
    let N : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (sinv k) : ℂ)) * Uᴴ
    have hMN : M * N = 1 := by
      rw [unit_diag_mul_diag U hU1]
      have hd : (fun k => (Real.sqrt (s k) : ℂ) * (Real.sqrt (sinv k) : ℂ)) = fun _ => 1 := by
        funext k
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hs_pos k).le, hs_mul_sinv k, Real.sqrt_one]
        rfl
      rw [hd, unit_diag_one U hU2]
    have hMM : M * Mᴴ = S_op := by
      rw [unit_diag_conjTranspose U, unit_diag_mul_diag U hU1]
      apply congr_arg (fun d => U * Matrix.diagonal d * Uᴴ)
      funext k
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs_pos k).le]
    -- Upper bound on `A₀`: `(1 - v) • A₀ ⪯ tensorOp (Fin a) S_op`
    have hA₀_le : (tensorOp (Fin a) S_op - ((1 - v : ℝ) : ℂ) • A₀).PosSemidef := by
      have hsc := frameMat_scaled_bound hL q_vec M N hMN
      rw [hMM] at hsc
      have hper_le : (permanent (gramMatrix (fun i => N *ᵥ q_vec i))).re ≤
          Pq / (1 - v) := by
        have hdiag_le := permanent_diag_scaled_le ⟨0, ha⟩ q_vec U hU1 hU2
          (fun k => (g k)⁻¹) (fun k => inv_nonneg.mpr (hg_pos k).le)
        simp only [Fintype.card_fin] at hdiag_le
        have htrace_eq : (1 / (a.factorial : ℝ)) *
              (oneSlotDensity q_vec ⟨0, ha⟩ *
                (U * Matrix.diagonal (fun k => (((g k)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace.re =
            Pq * ∑ k : κ, lam k / g k := by
          have ho : oneSlotDensity q_vec ⟨0, ha⟩ =
              (((a.factorial : ℝ) * Pq : ℝ) : ℂ) •
                (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) := by
            rw [← hspec, smul_smul, ← Complex.ofReal_mul]
            have hne : (a.factorial : ℝ) * Pq ≠ 0 := by positivity
            rw [mul_one_div_cancel hne, Complex.ofReal_one, one_smul]
          rw [ho, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            unit_diag_mul_diag U hU1]
          have htr_u : (U * Matrix.diagonal (fun k => (lam k : ℂ) * (((g k)⁻¹ : ℝ) : ℂ)) * Uᴴ).trace =
              ∑ k : κ, ((lam k / g k : ℝ) : ℂ) := by
            calc
              (U * Matrix.diagonal (fun k => (lam k : ℂ) * (((g k)⁻¹ : ℝ) : ℂ)) * Uᴴ).trace
                  = (Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ) * (((g k)⁻¹ : ℝ) : ℂ)))).trace :=
                    Matrix.trace_mul_comm _ _
              _ = ((Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ) * (((g k)⁻¹ : ℝ) : ℂ))).trace := by
                    rw [Matrix.mul_assoc]
              _ = (Matrix.diagonal (fun k => (lam k : ℂ) * (((g k)⁻¹ : ℝ) : ℂ))).trace := by
                    rw [hU1, Matrix.one_mul]
              _ = ∑ k : κ, ((lam k / g k : ℝ) : ℂ) := by
                    rw [Matrix.trace_diagonal]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← Complex.ofReal_mul, div_eq_mul_inv]
          rw [htr_u, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hfac_ne : (a.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac_ne]
        have hratio := frame_density_ratio_regularized_le lam ha hm hc hε.le
          hlam_nn hlam_sum hrank
        have h1 : (permanent (gramMatrix (fun i => N *ᵥ q_vec i))).re ≤ Pq * ∑ k, lam k / g k := by
          have hN_eq : N = U * Matrix.diagonal (fun k => (Real.sqrt (((g k)⁻¹) ^ (1 / (a : ℝ))) : ℂ)) * Uᴴ := rfl
          rw [hN_eq]
          exact hdiag_le.trans (le_of_eq htrace_eq)
        have h2 : Pq * ∑ k, lam k / g k ≤ Pq * (1 / (1 - v)) :=
          mul_le_mul_of_nonneg_left hratio hPq.le
        simpa [div_eq_mul_inv] using h1.trans h2
      have hS_psd : (tensorOp (Fin a) S_op).PosSemidef := by
        apply tensorFamilyOp_posSemidef; intro _
        rw [← hMM]
        have hEq : M * Mᴴ = (Mᴴ)ᴴ * Mᴴ := by rw [Matrix.conjTranspose_conjTranspose]
        rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self Mᴴ
      have hdiff_nn : 0 ≤ Pq / (1 - v) - (permanent (gramMatrix (fun i => N *ᵥ q_vec i))).re :=
        sub_nonneg.mpr hper_le
      have h1 : (((Pq / (1 - v) : ℝ) : ℂ) • tensorOp (Fin a) S_op - Q₀ * Q₀ᴴ).PosSemidef := by
        have hEq : ((Pq / (1 - v) : ℝ) : ℂ) • tensorOp (Fin a) S_op - Q₀ * Q₀ᴴ =
            (((Pq / (1 - v) - (permanent (gramMatrix (fun i => N *ᵥ q_vec i))).re : ℝ) : ℂ) •
              tensorOp (Fin a) S_op) +
            (((permanent (gramMatrix (fun i => N *ᵥ q_vec i))).re : ℂ) • tensorOp (Fin a) S_op -
              Q₀ * Q₀ᴴ) := by
          rw [Complex.ofReal_sub, sub_smul]; abel
        rw [hEq]
        exact (posSemidef_real_smul hS_psd hdiff_nn).add hsc
      have h2 := posSemidef_real_smul h1 (div_nonneg h1mv_pos.le hPq.le)
      have hEq2 : (((1 - v) / Pq : ℝ) : ℂ) •
          (((Pq / (1 - v) : ℝ) : ℂ) • tensorOp (Fin a) S_op - Q₀ * Q₀ᴴ) =
          tensorOp (Fin a) S_op - ((1 - v : ℝ) : ℂ) • A₀ := by
        dsimp only [A₀]
        rw [smul_sub, smul_smul, smul_smul]
        congr 1
        · rw [← Complex.ofReal_mul]
          have hPq_ne : Pq ≠ 0 := hPq.ne'
          have hc1 : (1 - v) / Pq * (Pq / (1 - v)) = 1 := by
            field_simp [hPq_ne, h1mv_pos.ne']
          rw [hc1, Complex.ofReal_one, one_smul]
        · rw [← Complex.ofReal_mul]
          exact congr_arg (fun r : ℝ => (r : ℂ) • (Q₀ * Q₀ᴴ)) (div_eq_mul_inv (1 - v) Pq)
      rwa [hEq2] at h2
    -- Lower bound: `tensorOp (Fin a) S_op + B ⪯ (1 + ε) • 1`
    have hSB_le : (((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
        tensorOp (Fin a) S_op - B).PosSemidef := by
      let Ua := tensorOp (Fin a) U
      let t_eig : κ → ℝ := fun k => (1 + c * lam k) ^ (-(1 : ℝ) / ((m * a : ℕ) : ℝ))
      have ht_eq : ∀ k, t_eig k = (z k) ^ (1 / (a : ℝ)) := fun k => by
        dsimp [t_eig, z]
        rw [← Real.rpow_mul (by linarith [mul_nonneg hc.le (hlam_nn k)])]
        congr 1; push_cast; field_simp [hmR.ne', haR.ne']
      let d_gap : (Fin a → κ) → ℝ := fun γ =>
        (1 + ε) - (∏ r : Fin a, s (γ r)) - (∏ r : Fin a, t_eig (γ r))
      have hd_nn : ∀ γ : Fin a → κ, 0 ≤ d_gap γ := fun γ => by
        dsimp [d_gap]
        have h1pe : 0 < 1 + ε := by linarith
        let w : Fin a → ℝ := fun r => z (γ r) / (1 + ε)
        have hw0 : ∀ r, 0 ≤ w r := fun r => div_nonneg (hz_pos _).le h1pe.le
        have hw1 : ∀ r, w r ≤ 1 := fun r => (div_le_one h1pe).mpr (by linarith [hz_le (γ r)])
        have hcomp := frame_complement_products_le_one ha w hw0 hw1
        have h1mw : ∀ r, 1 - w r = g (γ r) / (1 + ε) := fun r => by
          dsimp [w, g]; field_simp [h1pe.ne']; ring
        have hp1 : (∏ r : Fin a, (1 - w r) ^ (1 / (a : ℝ))) =
            (∏ r : Fin a, s (γ r)) / (1 + ε) := by
          simp_rw [h1mw]
          have hdiv : ∀ r : Fin a, (g (γ r) / (1 + ε)) ^ (1 / (a : ℝ)) =
              s (γ r) / (1 + ε) ^ (1 / (a : ℝ)) := fun r =>
            Real.div_rpow (hg_pos _).le h1pe.le _
          simp_rw [hdiv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h1pe.le,
            one_div_mul_cancel haR.ne', Real.rpow_one]
        have hp2 : (∏ r : Fin a, (w r) ^ (1 / (a : ℝ))) =
            (∏ r : Fin a, t_eig (γ r)) / (1 + ε) := by
          have hdiv : ∀ r : Fin a, (w r) ^ (1 / (a : ℝ)) =
              t_eig (γ r) / (1 + ε) ^ (1 / (a : ℝ)) := fun r => by
            dsimp [w]; rw [ht_eq]; exact Real.div_rpow (hz_pos _).le h1pe.le _
          simp_rw [hdiv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h1pe.le,
            one_div_mul_cancel haR.ne', Real.rpow_one]
        rw [hp1, hp2] at hcomp
        have hmul := mul_le_mul_of_nonneg_right hcomp h1pe.le
        rw [add_mul, div_mul_cancel₀ _ h1pe.ne', div_mul_cancel₀ _ h1pe.ne', one_mul] at hmul
        linarith
      have hD_psd : (Matrix.diagonal (fun γ : Fin a → κ => (d_gap γ : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun γ => by exact_mod_cast hd_nn γ
      have hconj := hD_psd.mul_mul_conjTranspose_same Ua
      have hUa_one : Ua * Uaᴴ = 1 := by
        dsimp [Ua, tensorOp]
        rw [tensorFamilyOp_conjTranspose, tensorFamilyOp_mul]
        simp_rw [hU2]; exact tensorFamilyOp_one
      have hS_diag : tensorOp (Fin a) S_op =
          Ua * Matrix.diagonal (fun γ => ((∏ r : Fin a, s (γ r) : ℝ) : ℂ)) * Uaᴴ := by
        have hprodC : (fun γ : Fin a → κ => ((∏ r : Fin a, s (γ r) : ℝ) : ℂ)) =
            fun γ => ∏ r : Fin a, (s (γ r) : ℂ) := by funext γ; exact Complex.ofReal_prod _ _
        rw [hprodC]
        dsimp [Ua, tensorOp, S_op]
        rw [tensorFamilyOp_conjTranspose,
          ← tensorFamilyOp_diagonal (d := fun (_ : Fin a) k => (s k : ℂ)),
          tensorFamilyOp_mul, tensorFamilyOp_mul]
      have hB_diag : B =
          Ua * Matrix.diagonal (fun γ => ((∏ r : Fin a, t_eig (γ r) : ℝ) : ℂ)) * Uaᴴ := by
        have hprodC : (fun γ : Fin a → κ => ((∏ r : Fin a, t_eig (γ r) : ℝ) : ℂ)) =
            fun γ => ∏ r : Fin a, (t_eig (γ r) : ℂ) := by funext γ; exact Complex.ofReal_prod _ _
        rw [hprodC]
        dsimp [Ua, B, tensorOp, T_inv, t_eig]
        rw [tensorFamilyOp_conjTranspose,
          ← tensorFamilyOp_diagonal (d := fun (_ : Fin a) k => (t_eig k : ℂ)),
          tensorFamilyOp_mul, tensorFamilyOp_mul]
      have hEq : Ua * Matrix.diagonal (fun γ => (d_gap γ : ℂ)) * Uaᴴ =
          ((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
            tensorOp (Fin a) S_op - B := by
        have hD_eq : Matrix.diagonal (fun γ : Fin a → κ => (d_gap γ : ℂ)) =
            ((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
              Matrix.diagonal (fun γ => ((∏ r : Fin a, s (γ r) : ℝ) : ℂ)) -
              Matrix.diagonal (fun γ => ((∏ r : Fin a, t_eig (γ r) : ℝ) : ℂ)) := by
          ext γ₁ γ₂
          by_cases h : γ₁ = γ₂
          · subst h; simp [d_gap]
          · simp [h]
        rw [hD_eq, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUa_one, ← hS_diag, ← hB_diag]
      rwa [hEq] at hconj
    have hsum : (((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
          ((1 - v : ℝ) : ℂ) • A₀) - B =
        (((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
          tensorOp (Fin a) S_op - B) +
        (tensorOp (Fin a) S_op - ((1 - v : ℝ) : ℂ) • A₀) := by abel
    rw [hsum]
    exact hSB_le.add hA₀_le
  -- Pass to the limit `ε → 0⁺` via closedness of the PSD cone
  let path : ℝ → Matrix (Fin a → κ) (Fin a → κ) ℂ := fun ε =>
    (((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin a → κ) (Fin a → κ) ℂ) -
      ((1 - v : ℝ) : ℂ) • A₀) - B
  have hcont : Continuous path := by dsimp [path]; fun_prop
  let K : Set ℝ := {ε | (path ε).PosSemidef}
  have hK : IsClosed K := isClosed_posSemidef.preimage hcont
  have hsub : Set.Ioi (0 : ℝ) ⊆ K := fun ε hε => hstep ε hε
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hlim : (path 0).PosSemidef := (closure_minimal hsub hK) h0
  simpa [path] using hlim

/-- Multiaffine corner operator bound: if `0 ⪯ A₀ ⪯ I` and `2^m ≤ 1 + a*m`, then
    `∑ j, (A₀)_{(j)} ∏_{i ≠ j} (I - (1 - v) A₀)_{(i)} ⪯ I`. -/
private lemma wreath_corner_sum_bound {a m : ℕ} (hm : 0 < m)
    (hcond : 2 ^ m ≤ 1 + a * m)
    {ξ : Type*} [Fintype ξ] [DecidableEq ξ]
    {A₀ : Matrix ξ ξ ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : (1 - A₀).PosSemidef) :
    let v : ℝ := (1 + (a : ℝ) * m) ^ (-(1 : ℝ) / (m : ℝ))
    (1 - ∑ j : Fin (m + 1),
      tensorFamilyOp (fun i : Fin (m + 1) =>
        if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀)).PosSemidef := by
  intro v
  have hH : A₀.IsHermitian := hA₀.isHermitian
  let W : Matrix ξ ξ ℂ := hH.eigenvectorUnitary.1
  let z : ξ → ℝ := hH.eigenvalues
  have hW1 : Wᴴ * W = 1 := by
    dsimp [W]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hW2 : W * Wᴴ = 1 := by
    dsimp [W]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : A₀ = W * Matrix.diagonal (fun x => (z x : ℂ)) * Wᴴ := by
    dsimp [W, z]; rw [← Matrix.star_eq_conjTranspose]
    simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hz : ∀ x : ξ, z x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨hA₀.eigenvalues_nonneg x, ?_⟩
    have hconj := hA₁.mul_mul_conjTranspose_same Wᴴ
    have hdiag : (Wᴴ * (1 - A₀) * (Wᴴ)ᴴ) x x = ((1 - z x : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hW1, hspec]
      have hmul : Wᴴ * (W * Matrix.diagonal (fun y => (z y : ℂ)) * Wᴴ) * W =
          Matrix.diagonal (fun y => (z y : ℂ)) := by
        calc
          Wᴴ * (W * Matrix.diagonal (fun y => (z y : ℂ)) * Wᴴ) * W
              = (Wᴴ * W) * Matrix.diagonal (fun y => (z y : ℂ)) * (Wᴴ * W) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun y => (z y : ℂ)) := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
      rw [hmul]; simp
    have hnn : (0 : ℂ) ≤ ((1 - z x : ℝ) : ℂ) := by
      rw [← hdiag]; exact hconj.diag_nonneg
    have hreal : (0 : ℝ) ≤ 1 - z x := by exact_mod_cast hnn
    linarith
  let Wtot : Matrix (Fin (m + 1) → ξ) (Fin (m + 1) → ξ) ℂ :=
    tensorFamilyOp (fun _ : Fin (m + 1) => W)
  have hWtot_one : Wtot * Wtotᴴ = 1 := by
    dsimp [Wtot]; rw [tensorFamilyOp_conjTranspose, tensorFamilyOp_mul]
    simp_rw [hW2]; exact tensorFamilyOp_one
  let eig_sum : (Fin (m + 1) → ξ) → ℝ := fun f =>
    frameSlotSum v (fun i => z (f i)) Finset.univ
  have heig_le : ∀ f, 0 ≤ 1 - eig_sum f := fun f =>
    sub_nonneg.mpr (frameSlotSum_of_threshold hm hcond (fun i => z (f i)) (fun i => hz (f i)) Finset.univ)
  have hD_psd : (Matrix.diagonal (fun f : Fin (m + 1) → ξ => ((1 - eig_sum f : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun f => by exact_mod_cast heig_le f
  have hconj := hD_psd.mul_mul_conjTranspose_same Wtot
  have hterm : ∀ j : Fin (m + 1),
      tensorFamilyOp (fun i : Fin (m + 1) =>
        if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀) =
      Wtot * Matrix.diagonal (fun f : Fin (m + 1) → ξ =>
        ((z (f j) * ∏ i ∈ Finset.univ.erase j, (1 - (1 - v) * z (f i)) : ℝ) : ℂ)) * Wtotᴴ := by
    intro j
    have hfac : ∀ i : Fin (m + 1),
        (if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀) =
        W * Matrix.diagonal (fun x : ξ =>
          ((if i = j then z x else 1 - (1 - v) * z x : ℝ) : ℂ)) * Wᴴ := by
      intro i
      by_cases hij : i = j
      · simp [hij, hspec]
      · simp only [hij, ↓reduceIte]
        have h1 : (1 : Matrix ξ ξ ℂ) = W * Matrix.diagonal (fun _ => (1 : ℂ)) * Wᴴ :=
          (unit_diag_one W hW2).symm
        have h2 : ((1 - v : ℝ) : ℂ) • A₀ =
            W * Matrix.diagonal (fun x => (((1 - v) * z x : ℝ) : ℂ)) * Wᴴ := by
          rw [hspec]
          calc
            ((1 - v : ℝ) : ℂ) • (W * Matrix.diagonal (fun x => (z x : ℂ)) * Wᴴ)
                = W * (((1 - v : ℝ) : ℂ) • Matrix.diagonal (fun x => (z x : ℂ))) * Wᴴ := by
                  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
            _ = W * Matrix.diagonal (fun x => (((1 - v) * z x : ℝ) : ℂ)) * Wᴴ := by
                  congr 2; ext x y
                  by_cases hxy : x = y
                  · subst hxy; simp
                  · simp [hxy]
        rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext x y
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
    have hEq1 : tensorFamilyOp (fun i : Fin (m + 1) =>
          if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀) =
        Wtot * Matrix.diagonal (fun f : Fin (m + 1) → ξ =>
          ∏ i : Fin (m + 1), ((if i = j then z (f i) else 1 - (1 - v) * z (f i) : ℝ) : ℂ)) * Wtotᴴ := by
      dsimp [Wtot]
      rw [tensorFamilyOp_conjTranspose,
        ← tensorFamilyOp_diagonal (d := fun i x => ((if i = j then z x else 1 - (1 - v) * z x : ℝ) : ℂ)),
        tensorFamilyOp_mul, tensorFamilyOp_mul]
      congr 1; funext i; exact hfac i
    rw [hEq1]
    apply congr_arg (fun d => Wtot * Matrix.diagonal d * Wtotᴴ)
    funext f
    rw [← Complex.ofReal_prod]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hne]
  have hsum_eq : (∑ j : Fin (m + 1),
        tensorFamilyOp (fun i : Fin (m + 1) =>
          if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀)) =
      Wtot * Matrix.diagonal (fun f => (eig_sum f : ℂ)) * Wtotᴴ := by
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext f₁ f₂
    by_cases h : f₁ = f₂
    · subst h
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, ↓reduceIte, eig_sum, frameSlotSum]
      rw [Complex.ofReal_sum]
    · simp [Matrix.sum_apply, h]
  have hfinal : Wtot * Matrix.diagonal (fun f => ((1 - eig_sum f : ℝ) : ℂ)) * Wtotᴴ =
      1 - ∑ j : Fin (m + 1),
        tensorFamilyOp (fun i : Fin (m + 1) =>
          if i = j then A₀ else 1 - ((1 - v : ℝ) : ℂ) • A₀) := by
    rw [hsum_eq]
    have hD_sub : Matrix.diagonal (fun f : Fin (m + 1) → ξ => ((1 - eig_sum f : ℝ) : ℂ)) =
        (1 : Matrix (Fin (m + 1) → ξ) (Fin (m + 1) → ξ) ℂ) -
        Matrix.diagonal (fun f => (eig_sum f : ℂ)) := by
      ext f₁ f₂
      by_cases h : f₁ = f₂
      · subst h; simp
      · simp [h]
    rw [hD_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWtot_one]
  rwa [hfinal] at hconj

/-! ### 7. Pass 18 Frame-Operator Induction Theorem & Wreath Corollaries -/

private lemma wreath_fock_permanent_bound {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v_vec : (Fin (m + 1) × Fin a) → κ → ℂ)
    (hPq : 0 < (permanent (gramMatrix (fun k : Fin a => v_vec (0, k)))).re)
    (U : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (lam : κ → ℝ) (hlam_nn : ∀ k, 0 ≤ lam k)
    (hspec : ((1 / ((a.factorial : ℝ) * (permanent (gramMatrix (fun k : Fin a => v_vec (0, k)))).re) : ℝ) : ℂ) •
      oneSlotDensity (fun k : Fin a => v_vec (0, k)) ⟨0, ha⟩ =
      U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) :
    let q_vec : Fin a → κ → ℂ := fun k => v_vec (0, k)
    let p_vec : (Fin m × Fin a) → κ → ℂ := fun p => v_vec (p.1.succ, p.2)
    let n : ℕ := m * a
    let c : ℝ := (a : ℝ) * (n : ℝ)
    let T_half : Matrix κ κ ℂ :=
      U * Matrix.diagonal (fun k => (Real.sqrt ((1 + c * lam k) ^ (1 / (n : ℝ))) : ℂ)) * Uᴴ
    (permanent (gramMatrix q_vec)).re *
      (permanent (gramMatrix (fun i => T_half *ᵥ p_vec i))).re ≤
      (permanent (gramMatrix v_vec)).re := by
  intro q_vec p_vec n c T_half
  let Pq : ℝ := (permanent (gramMatrix q_vec)).re
  let c₀ : ℝ := 1 / ((a.factorial : ℝ) * Pq)
  let ρq : Matrix κ κ ℂ := (c₀ : ℂ) • oneSlotDensity q_vec ⟨0, ha⟩
  have hc : 0 < c := by dsimp [c, n]; positivity
  let j₀ : Fin m × Fin a := (⟨0, hm⟩, ⟨0, ha⟩)
  have hdiag := permanent_diag_scaled_le j₀ p_vec U hU1 hU2
    (fun k => 1 + c * lam k) (fun k => by linarith [mul_nonneg hc.le (hlam_nn k)])
  have hcard_p : Fintype.card (Fin m × Fin a) = n := by simp [n]
  rw [hcard_p] at hdiag
  have hmat : U * Matrix.diagonal (fun k => ((1 + c * lam k : ℝ) : ℂ)) * Uᴴ =
      1 + (c : ℂ) • ρq := by
    have h1 : (1 : Matrix κ κ ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ :=
      (unit_diag_one U hU2).symm
    have h2 : (c : ℂ) • ρq = U * Matrix.diagonal (fun k => ((c * lam k : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [ρq]; rw [hspec]
      calc
        (c : ℂ) • (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ)
            = U * ((c : ℂ) • Matrix.diagonal (fun k => (lam k : ℂ))) * Uᴴ := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = U * Matrix.diagonal (fun k => ((c * lam k : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext k₁ k₂
              by_cases h : k₁ = k₂
              · subst h; simp
              · simp [h]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext k₁ k₂
    by_cases h : k₁ = k₂
    · subst h; simp
    · simp [h]
  rw [hmat, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, re_ofReal_mul, oneSlotDensity_trace,
    hcard_p] at hdiag
  have hper_p_re : ((n.factorial : ℂ) * permanent (gramMatrix p_vec)).re =
      (n.factorial : ℝ) * (permanent (gramMatrix p_vec)).re := by
    have h1 : (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) := by simp
    rw [h1, re_ofReal_mul]
  rw [hper_p_re] at hdiag
  have hfock := first_order_fock_cut ⟨0, ha⟩ j₀ q_vec p_vec
  rw [Fintype.card_fin, hcard_p] at hfock
  have hsum_per : permanent (gramMatrix (Sum.elim q_vec p_vec)) = permanent (gramMatrix v_vec) := by
    let eSplit : Fin a ⊕ (Fin m × Fin a) ≃ Fin (m + 1) × Fin a :=
      { toFun := Sum.elim (fun k => (0, k)) (fun p => (p.1.succ, p.2))
        invFun := fun x =>
          match finZeroSucc.symm x.1 with
          | none => Sum.inl x.2
          | some r => Sum.inr (r, x.2)
        left_inv := by
          rintro (k | ⟨r, k⟩)
          · simp [finZeroSucc]
          · simp [finZeroSucc]
        right_inv := fun ⟨i, k⟩ => by
          refine Fin.cases ?_ ?_ i <;> simp [finZeroSucc] }
    have hsub : gramMatrix (Sum.elim q_vec p_vec) = (gramMatrix v_vec).submatrix eSplit eSplit := by
      ext x y
      cases x <;> cases y <;> rfl
    rw [hsub]
    exact permanent_congr_equiv eSplit (gramMatrix v_vec)
  rw [hsum_per] at hfock
  have htr_comm : (oneSlotDensity p_vec j₀ * ρq).trace.re =
      c₀ * (oneSlotDensity q_vec ⟨0, ha⟩ * oneSlotDensity p_vec j₀).trace.re := by
    dsimp only [ρq]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, re_ofReal_mul, Matrix.trace_mul_comm]
  rw [htr_comm] at hdiag
  have hmul_Pq := mul_le_mul_of_nonneg_left hdiag hPq.le
  have hlhs_simp : Pq * ((1 / (n.factorial : ℝ)) *
        ((n.factorial : ℝ) * (permanent (gramMatrix p_vec)).re +
          c * (c₀ * (oneSlotDensity q_vec ⟨0, ha⟩ * oneSlotDensity p_vec j₀).trace.re))) =
      Pq * (permanent (gramMatrix p_vec)).re +
        ((a : ℝ) * (n : ℝ) / ((a.factorial : ℝ) * (n.factorial : ℝ))) *
          (oneSlotDensity q_vec ⟨0, ha⟩ * oneSlotDensity p_vec j₀).trace.re := by
    dsimp only [c, c₀]
    have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
    have hPq_ne : Pq ≠ 0 := hPq.ne'
    field_simp
  rw [hlhs_simp] at hmul_Pq
  exact hmul_Pq.trans hfock

private lemma wreath_fiber_frame_bound {a m : ℕ} (ha : 0 < a)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Subgroup (Equiv.Perm (Fin a)))
    (v_vec : (Fin (m + 1) × Fin a) → κ → ℂ)
    (Pq PpT : ℝ) (hPq : 0 < Pq)
    (B : Matrix (Fin a → κ) (Fin a → κ) ℂ)
    (hR₀_bound :
      ((PpT : ℂ) • tensorFamilyOp (fun _ : Fin m => B) -
        ((frameMat (wreathSubgroup L m) (fun p => v_vec (p.1.succ, p.2))).submatrix
          ((Equiv.curry (Fin m) (Fin a) κ).symm) id) *
        ((frameMat (wreathSubgroup L m) (fun p => v_vec (p.1.succ, p.2))).submatrix
          ((Equiv.curry (Fin m) (Fin a) κ).symm) id)ᴴ).PosSemidef) :
    let ξ := Fin a → κ
    let Ξ := Fin (m + 1) → ξ
    let Q₀ : Matrix ξ L ℂ := frameMat L (fun k => v_vec (0, k))
    let A₀ : Matrix ξ ξ ℂ := ((Pq⁻¹ : ℝ) : ℂ) • (Q₀ * Q₀ᴴ)
    let V_tot : Matrix Ξ (wreathSubgroup L (m + 1)) ℂ :=
      fun x g => ∏ i : Fin (m + 1), ∏ k : Fin a, v_vec (g.1 (i, k)) (x i k)
    (((Pq * PpT : ℝ) : ℂ) •
      (∑ j : Fin (m + 1), tensorFamilyOp (fun i : Fin (m + 1) => if i = j then A₀ else B)) -
      V_tot * V_totᴴ).PosSemidef := by
  intro ξ Ξ Q₀ A₀ V_tot
  let p_vec : (Fin m × Fin a) → κ → ℂ := fun p => v_vec (p.1.succ, p.2)
  let curryEquiv : (Fin m → ξ) ≃ (Fin m × Fin a → κ) := (Equiv.curry (Fin m) (Fin a) κ).symm
  let R₀ : Matrix (Fin m → ξ) (wreathSubgroup L m) ℂ :=
    (frameMat (wreathSubgroup L m) p_vec).submatrix curryEquiv id
  let Q_fib : Fin (m + 1) → Matrix Ξ L ℂ := fun j x σ => Q₀ (x j) σ
  let R_fib : Fin (m + 1) → Matrix Ξ (wreathSubgroup L m) ℂ :=
    fun j x h' => R₀ (fun r => x (slotEquiv j (some r))) h'
  have hfib_col : ∀ j σ h' x,
      V_tot x ((wreathFiberEquiv ha L).symm (j, σ, h')) = Q_fib j x σ * R_fib j x h' := by
    intro j σ h' x
    dsimp only [V_tot, Q_fib, R_fib, Q₀, R₀, frameMat, Matrix.submatrix_apply, id, curryEquiv]
    rw [← Fintype.prod_equiv (slotEquiv j)
      (fun o => ∏ k : Fin a, v_vec (((wreathFiberEquiv ha L).symm (j, σ, h')).1 (slotEquiv j o, k))
        (x (slotEquiv j o) k))
      (fun i => ∏ k : Fin a, v_vec (((wreathFiberEquiv ha L).symm (j, σ, h')).1 (i, k)) (x i k))
      fun _ => rfl]
    rw [Fintype.prod_option]
    congr 1
    · rw [slotEquiv_none]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [wreathFiberEquiv_symm_root]
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun k _ => ?_
      rw [wreathFiberEquiv_symm_rest]; rfl
  let M_term : Fin (m + 1) → Matrix Ξ Ξ ℂ := fun j =>
    tensorFamilyOp (fun i : Fin (m + 1) => if i = j then A₀ else B)
  let F_term : Fin (m + 1) → Matrix Ξ Ξ ℂ := fun j =>
    Matrix.of fun x y => (Q_fib j * (Q_fib j)ᴴ) x y * (R_fib j * (R_fib j)ᴴ) x y
  have hsplit : ((Pq * PpT : ℝ) : ℂ) • (∑ j : Fin (m + 1), M_term j) - V_tot * V_totᴴ =
      ∑ j : Fin (m + 1), (((Pq * PpT : ℝ) : ℂ) • M_term j - F_term j) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Finset.mul_sum, Finset.sum_sub_distrib, F_term, Matrix.of_apply]
    rw [frame_sum_of_product_fibers (wreathFiberEquiv ha L) V_tot Q_fib R_fib hfib_col x y]
  rw [hsplit]
  have hsum_psd : ∀ (s : Finset (Fin (m + 1))),
      (∑ j ∈ s, (((Pq * PpT : ℝ) : ℂ) • M_term j - F_term j)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix Ξ Ξ ℂ).PosSemidef)
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine Matrix.PosSemidef.add ?_ ih
      let spl : Ξ → ξ × (Fin m → ξ) := fun x => (x j, fun r => x (slotEquiv j (some r)))
      have hQ₀_psd : (Q₀ * Q₀ᴴ).PosSemidef := by
        have hEq : Q₀ * Q₀ᴴ = (Q₀ᴴ)ᴴ * Q₀ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
        rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self Q₀ᴴ
      have hkron := (posSemidef_kronecker hQ₀_psd hR₀_bound).submatrix spl
      have hEq_j : ((Q₀ * Q₀ᴴ) ⊗ₖ ((PpT : ℂ) • tensorFamilyOp (fun _ : Fin m => B) -
            R₀ * R₀ᴴ)).submatrix spl spl =
          ((Pq * PpT : ℝ) : ℂ) • M_term j - F_term j := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, spl, M_term, F_term, Matrix.of_apply, tensorFamilyOp]
        have hQ_eq : (Q_fib j * (Q_fib j)ᴴ) x y = (Q₀ * Q₀ᴴ) (x j) (y j) := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        have hR_eq : (R_fib j * (R_fib j)ᴴ) x y =
            (R₀ * R₀ᴴ) (fun r => x (slotEquiv j (some r))) (fun r => y (slotEquiv j (some r))) := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        have hprod_B : (∏ i : Fin (m + 1), (if i = j then A₀ else B) (x i) (y i)) =
            A₀ (x j) (y j) * ∏ r : Fin m, B (x (slotEquiv j (some r))) (y (slotEquiv j (some r))) := by
          rw [← Fintype.prod_equiv (slotEquiv j)
            (fun o => (if slotEquiv j o = j then A₀ else B) (x (slotEquiv j o)) (y (slotEquiv j o)))
            (fun i => (if i = j then A₀ else B) (x i) (y i))
            fun _ => rfl]
          rw [Fintype.prod_option, slotEquiv_none]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          have hne : slotEquiv j (some r) ≠ j := by
            intro h
            have h1 : some r = none := (slotEquiv j).injective (h.trans (slotEquiv_none j).symm)
            exact nomatch h1
          simp [hne]
        rw [hQ_eq, hR_eq, hprod_B]
        dsimp only [A₀, tensorFamilyOp]
        rw [mul_sub, Complex.ofReal_mul]
        congr 1
        have hPq_ne : (Pq : ℂ) ≠ 0 := by exact_mod_cast hPq.ne'
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
        field_simp [hPq_ne]
      rwa [hEq_j] at hkron
  exact hsum_psd Finset.univ

theorem hasPropertyP_wreath_step {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hcond : 2 ^ m ≤ 1 + a * m)
    (L : Subgroup (Equiv.Perm (Fin a)))
    (hL : HasPropertyP L)
    (hprev : HasPropertyP (wreathSubgroup L m)) :
    HasPropertyP (wreathSubgroup L (m + 1)) := by
  apply frame_hasPropertyP_of_posDef
  intro A hA
  let κ := Fin (m + 1) × Fin a
  let ξ := Fin a → κ
  let Ξ := Fin (m + 1) → ξ
  obtain ⟨v_vec, hv_eq⟩ := exists_gram_vecs hA.posSemidef
  let q_vec : Fin a → κ → ℂ := fun k => v_vec (0, k)
  let p_vec : (Fin m × Fin a) → κ → ℂ := fun p => v_vec (p.1.succ, p.2)
  have hAq : gramMatrix q_vec = A.submatrix (fun k => (0, k)) (fun k => (0, k)) := by
    rw [hv_eq]; rfl
  have hPq : 0 < (permanent (gramMatrix q_vec)).re := by
    rw [hAq]; exact posDef_submatrix_permanent_pos hA _
  let Pq : ℝ := (permanent (gramMatrix q_vec)).re
  let n : ℕ := m * a
  let c : ℝ := (a : ℝ) * (n : ℝ)
  have hc : 0 < c := by dsimp [c, n]; positivity
  let c₀ : ℝ := 1 / ((a.factorial : ℝ) * Pq)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let ρq : Matrix κ κ ℂ := (c₀ : ℂ) • oneSlotDensity q_vec ⟨0, ha⟩
  have hρq_psd : ρq.PosSemidef := posSemidef_real_smul (oneSlotDensity_posSemidef q_vec ⟨0, ha⟩) hc₀.le
  have hρq_herm : ρq.IsHermitian := hρq_psd.isHermitian
  let U : Matrix κ κ ℂ := hρq_herm.eigenvectorUnitary.1
  let lam : κ → ℝ := hρq_herm.eigenvalues
  have hU1 : Uᴴ * U = 1 := by
    dsimp [U]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hρq_herm.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := by
    dsimp [U]; rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hρq_herm.eigenvectorUnitary
  have hspec : ρq = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    dsimp [U, lam]; rw [← Matrix.star_eq_conjTranspose]
    simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hρq_herm.spectral_theorem
  have hlam_nn : ∀ k, 0 ≤ lam k := hρq_psd.eigenvalues_nonneg
  have hlam_sum : ∑ k : κ, lam k = 1 := by
    have htr1 : ρq.trace = ((∑ k : κ, lam k : ℝ) : ℂ) := by
      rw [hspec, Complex.ofReal_sum]
      calc
        (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ).trace
            = (Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ)))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ))).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (lam k : ℂ))).trace := by rw [hU1, Matrix.one_mul]
        _ = ∑ k : κ, (lam k : ℂ) := Matrix.trace_diagonal _
    have htr2 : ρq.trace = 1 := by
      dsimp only [ρq]
      rw [Matrix.trace_smul, smul_eq_mul, oneSlotDensity_trace]
      simp only [Fintype.card_fin]
      have hper_real : permanent (gramMatrix q_vec) = (Pq : ℂ) := by
        apply Complex.ext
        · rfl
        · simp [permanent_im_eq_zero (gramMatrix_posSemidef q_vec)]
      rw [hper_real]
      dsimp only [c₀]
      have hPqC : (Pq : ℂ) ≠ 0 := by exact_mod_cast hPq.ne'
      have hfaC : ((a.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < a.factorial).ne'
      push_cast
      field_simp [hPqC, hfaC]
    have hEq : ((∑ k : κ, lam k : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [← htr1, htr2]; simp
    exact_mod_cast hEq
  -- Step 1: Scaling operator `T = (1 + c ρq)^(1/n)` and permanent bound `Pq * PpT ≤ (permanent A).re`
  let t_pos : κ → ℝ := fun k => (1 + c * lam k) ^ (1 / (n : ℝ))
  let t_neg : κ → ℝ := fun k => (1 + c * lam k) ^ (-(1 : ℝ) / (n : ℝ))
  have ht_neg_gt : ∀ k, 0 < t_neg k := fun k =>
    Real.rpow_pos_of_pos (by linarith [mul_nonneg hc.le (hlam_nn k)]) _
  have ht_mul : ∀ k, t_neg k * t_pos k = 1 := fun k => by
    dsimp [t_neg, t_pos]
    rw [← Real.rpow_add (by linarith [mul_nonneg hc.le (hlam_nn k)])]
    have h0 : -(1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero]
  let T_half : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (t_pos k) : ℂ)) * Uᴴ
  let T_inv_half : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (Real.sqrt (t_neg k) : ℂ)) * Uᴴ
  let T_inv : Matrix κ κ ℂ := U * Matrix.diagonal (fun k => (t_neg k : ℂ)) * Uᴴ
  have hT_mul : T_inv_half * T_half = 1 := by
    rw [unit_diag_mul_diag U hU1]
    have hd : (fun k => (Real.sqrt (t_neg k) : ℂ) * (Real.sqrt (t_pos k) : ℂ)) = fun _ => 1 := by
      funext k
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (ht_neg_gt k).le, ht_mul k, Real.sqrt_one]
      rfl
    rw [hd, unit_diag_one U hU2]
  have hT_sq : T_inv_half * T_inv_halfᴴ = T_inv := by
    rw [unit_diag_conjTranspose U, unit_diag_mul_diag U hU1]
    apply congr_arg (fun d => U * Matrix.diagonal d * Uᴴ)
    funext k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht_neg_gt k).le]
  let PpT : ℝ := (permanent (gramMatrix (fun i => T_half *ᵥ p_vec i))).re
  have hPpT_nn : 0 ≤ PpT := permanent_re_nonneg (gramMatrix_posSemidef _)
  have hPqPpT_le : Pq * PpT ≤ (permanent A).re := by
    rw [hv_eq]
    exact wreath_fock_permanent_bound ha hm v_vec hPq U hU1 hU2 lam hlam_nn hspec
  -- Step 2: Root-cell operator inequality `B ⪯ I - (1 - v) A₀`
  let Q₀ : Matrix ξ L ℂ := frameMat L q_vec
  let A₀ : Matrix ξ ξ ℂ := ((Pq⁻¹ : ℝ) : ℂ) • (Q₀ * Q₀ᴴ)
  let B : Matrix ξ ξ ℂ := tensorOp (Fin a) T_inv
  let v_thr : ℝ := (1 + (a : ℝ) * m) ^ (-(1 : ℝ) / (m : ℝ))
  have hA₀_psd : A₀.PosSemidef := by
    apply posSemidef_real_smul _ (inv_nonneg.mpr hPq.le)
    have hEq : Q₀ * Q₀ᴴ = (Q₀ᴴ)ᴴ * Q₀ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self Q₀ᴴ
  have hA₀_le_one : (1 - A₀).PosSemidef := by
    have h1 := frameMat_scaled_bound hL q_vec 1 1 (Matrix.mul_one 1)
    simp only [Matrix.one_mulVec, Matrix.conjTranspose_one, Matrix.mul_one, tensorOp,
      tensorFamilyOp_one] at h1
    have h2 := posSemidef_real_smul h1 (inv_nonneg.mpr hPq.le)
    have hEq : ((Pq⁻¹ : ℝ) : ℂ) • ((Pq : ℂ) • (1 : Matrix ξ ξ ℂ) - Q₀ * Q₀ᴴ) = 1 - A₀ := by
      dsimp only [A₀]
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hPq.ne',
        Complex.ofReal_one, one_smul]
    rwa [hEq] at h2
  have hB_psd : B.PosSemidef := by
    apply tensorFamilyOp_posSemidef; intro _
    rw [← hT_sq]
    have hEq : T_inv_half * T_inv_halfᴴ = (T_inv_halfᴴ)ᴴ * T_inv_halfᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self T_inv_halfᴴ
  have hB_le : ((1 - ((1 - v_thr : ℝ) : ℂ) • A₀) - B).PosSemidef := by
    have hca : c / (a : ℝ) = (a : ℝ) * m := by
      dsimp only [c, n]; push_cast
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp [ha_ne]
    have hroot := wreath_root_operator_bound ha hm L hL q_vec hPq c hc U hU1 hU2 lam
      hlam_nn hlam_sum hspec
    dsimp only at hroot
    rwa [hca] at hroot
  -- Step 3: Complementary block operator bound on `Fin m → ξ`
  let curryEquiv : (Fin m → ξ) ≃ (Fin m × Fin a → κ) := (Equiv.curry (Fin m) (Fin a) κ).symm
  let R₀ : Matrix (Fin m → ξ) (wreathSubgroup L m) ℂ :=
    (frameMat (wreathSubgroup L m) p_vec).submatrix curryEquiv id
  have hR₀_bound : ((PpT : ℂ) • tensorFamilyOp (fun _ : Fin m => B) - R₀ * R₀ᴴ).PosSemidef := by
    have hsc := frameMat_scaled_bound hprev p_vec T_inv_half T_half hT_mul
    rw [hT_sq] at hsc
    have hsub := hsc.submatrix curryEquiv
    have hEq : ((PpT : ℂ) • tensorOp (Fin m × Fin a) T_inv -
          frameMat (wreathSubgroup L m) p_vec * (frameMat (wreathSubgroup L m) p_vec)ᴴ).submatrix
          curryEquiv curryEquiv =
        (PpT : ℂ) • tensorFamilyOp (fun _ : Fin m => B) - R₀ * R₀ᴴ := by
      ext y₁ y₂
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      congr 1
      dsimp only [tensorOp, tensorFamilyOp, B, curryEquiv, Equiv.curry_symm_apply]
      exact Fintype.prod_prod_type _
    rwa [hEq] at hsub
  -- Step 4: Fiber decomposition + corner bound
  let H := wreathSubgroup L (m + 1)
  let V_tot : Matrix Ξ H ℂ := fun x g => ∏ i : Fin (m + 1), ∏ k : Fin a, v_vec (g.1 (i, k)) (x i k)
  have hV_gram : V_totᴴ * V_tot = orbitGram H A := by
    ext g h
    have h1 : (V_totᴴ * V_tot) g h =
        ((frameMat H v_vec)ᴴ * frameMat H v_vec) g h := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Fintype.sum_equiv (Equiv.curry (Fin (m + 1)) (Fin a) κ).symm _ _ fun x => ?_
      dsimp only [V_tot, frameMat, Equiv.curry_symm_apply]
      have hprod : (∏ i : Fin (m + 1), ∏ k : Fin a, v_vec (g.1 (i, k)) (x i k)) =
          ∏ p : Fin (m + 1) × Fin a, v_vec (g.1 p) (x p.1 p.2) :=
        (Fintype.prod_prod_type (fun p : Fin (m + 1) × Fin a => v_vec (g.1 p) (x p.1 p.2))).symm
      have hprod' : (∏ i : Fin (m + 1), ∏ k : Fin a, v_vec (h.1 (i, k)) (x i k)) =
          ∏ p : Fin (m + 1) × Fin a, v_vec (h.1 p) (x p.1 p.2) :=
        (Fintype.prod_prod_type (fun p : Fin (m + 1) × Fin a => v_vec (h.1 p) (x p.1 p.2))).symm
      rw [hprod, hprod']
      simp only [Equiv.curry_symm_apply, Function.uncurry]
    rw [h1, frameMat_gram, ← hv_eq]
  let M_term : Fin (m + 1) → Matrix Ξ Ξ ℂ := fun j =>
    tensorFamilyOp (fun i : Fin (m + 1) => if i = j then A₀ else B)
  let N_term : Fin (m + 1) → Matrix Ξ Ξ ℂ := fun j =>
    tensorFamilyOp (fun i : Fin (m + 1) => if i = j then A₀ else 1 - ((1 - v_thr : ℝ) : ℂ) • A₀)
  have hVV_le_M : (((Pq * PpT : ℝ) : ℂ) • (∑ j : Fin (m + 1), M_term j) - V_tot * V_totᴴ).PosSemidef :=
    wreath_fiber_frame_bound ha L v_vec Pq PpT hPq B hR₀_bound
  have hM_le_N : ((∑ j : Fin (m + 1), N_term j) - ∑ j : Fin (m + 1), M_term j).PosSemidef := by
    rw [← Finset.sum_sub_distrib]
    have hsum_psd : ∀ s : Finset (Fin (m + 1)), (∑ j ∈ s, (N_term j - M_term j)).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix Ξ Ξ ℂ).PosSemidef)
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        refine Matrix.PosSemidef.add ?_ ih
        apply tensorFamilyOp_sub_posSemidef
        · intro i; by_cases hij : i = j <;> simp [hij, hA₀_psd, hB_psd]
        · intro i
          by_cases hij : i = j
          · simp [hij, Matrix.PosSemidef.zero]
          · simp only [hij, ↓reduceIte]; exact hB_le
    exact hsum_psd Finset.univ
  have hN_le_one : (1 - ∑ j : Fin (m + 1), N_term j).PosSemidef :=
    wreath_corner_sum_bound hm hcond hA₀_psd hA₀_le_one
  have hM_le_one : (1 - ∑ j : Fin (m + 1), M_term j).PosSemidef := by
    have hEq : (1 : Matrix Ξ Ξ ℂ) - ∑ j, M_term j =
        (1 - ∑ j, N_term j) + ((∑ j, N_term j) - ∑ j, M_term j) := by abel
    rw [hEq]; exact hN_le_one.add hM_le_N
  have hV_frame : (((permanent A).re : ℂ) • (1 : Matrix Ξ Ξ ℂ) - V_tot * V_totᴴ).PosSemidef := by
    have h1 := posSemidef_real_smul hM_le_one (mul_nonneg hPq.le hPpT_nn)
    have h2 : (((permanent A).re - Pq * PpT : ℝ) : ℂ) • (1 : Matrix Ξ Ξ ℂ) =
        (((permanent A).re : ℂ) • 1) - (((Pq * PpT : ℝ) : ℂ) • 1) := by
      rw [Complex.ofReal_sub, sub_smul]
    have h3 : ((((permanent A).re - Pq * PpT : ℝ) : ℂ) • (1 : Matrix Ξ Ξ ℂ)).PosSemidef :=
      posSemidef_real_smul Matrix.PosSemidef.one (sub_nonneg.mpr hPqPpT_le)
    have hEq : ((permanent A).re : ℂ) • (1 : Matrix Ξ Ξ ℂ) - V_tot * V_totᴴ =
        (((permanent A).re - Pq * PpT : ℝ) : ℂ) • (1 : Matrix Ξ Ξ ℂ) +
        (((Pq * PpT : ℝ) : ℂ) • (1 - ∑ j, M_term j)) +
        (((Pq * PpT : ℝ) : ℂ) • (∑ j, M_term j) - V_tot * V_totᴴ) := by
      rw [h2, smul_sub]; abel
    rw [hEq]
    exact (h3.add h1).add hVV_le_M
  have hgram := (gram_bound_iff_frame_bound V_tot (permanent_re_nonneg hA.posSemidef)).mpr hV_frame
  rw [hV_gram] at hgram
  have hper_eq : permanent A = ((permanent A).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [permanent_im_eq_zero hA.posSemidef]
  rwa [hper_eq]

theorem hasPropertyP_wreath_induction {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hcond : 2 ^ (b - 1) ≤ 1 + a * (b - 1))
    (L : Subgroup (Equiv.Perm (Fin a)))
    (hL : HasPropertyP L)
    (hprev : HasPropertyP (wreathSubgroup L (b - 1))) :
    HasPropertyP (wreathSubgroup L b) := by
  cases b with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    have ha0 : 0 < a := by omega
    simpa using hasPropertyP_wreath_step ha0 hm (by simpa using hcond) L hL (by simpa using hprev)

theorem hasPropertyP_wreath_S2 {a : ℕ} (ha : 1 ≤ a)
    (L : Subgroup (Equiv.Perm (Fin a))) (hL : HasPropertyP L) :
    HasPropertyP (wreathSubgroup L 2) :=
  (frame_small_blocks_of_induction L (hasPropertyP_wreath_S1 L hL)
    (fun ha' hb' hcond' hprev' => hasPropertyP_wreath_induction ha' hb' hcond' L hL hprev')).1 ha

theorem hasPropertyP_wreath_S3 {a : ℕ} (ha : 2 ≤ a)
    (L : Subgroup (Equiv.Perm (Fin a))) (hL : HasPropertyP L) :
    HasPropertyP (wreathSubgroup L 3) :=
  (frame_small_blocks_of_induction L (hasPropertyP_wreath_S1 L hL)
    (fun ha' hb' hcond' hprev' => hasPropertyP_wreath_induction ha' hb' hcond' L hL hprev')).2.1 ha

theorem hasPropertyP_wreath_S4 {a : ℕ} (ha : 3 ≤ a)
    (L : Subgroup (Equiv.Perm (Fin a))) (hL : HasPropertyP L) :
    HasPropertyP (wreathSubgroup L 4) :=
  (frame_small_blocks_of_induction L (hasPropertyP_wreath_S1 L hL)
    (fun ha' hb' hcond' hprev' => hasPropertyP_wreath_induction ha' hb' hcond' L hL hprev')).2.2 ha

end LiebSolvable
end
