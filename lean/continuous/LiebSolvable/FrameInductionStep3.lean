module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.FirstOrderFockCut
public import LiebSolvable.FrameInduction
public import LiebSolvable.FrameInductionStep2
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-!
This is a partial, untested module. It gives the symmetric-slot AM–GM
estimate, the permutation identity for contraction against dual vectors,
a regularized spectral ratio bound, and the frame sum for a specified
product-fiber equivalence.

The unitary scaling identity for `oneSlotDensity`, the construction of the
wreath-fiber equivalence, and the root-cell operator bound remain unproved
here. The five requested closure theorems therefore remain outstanding.
-/

theorem frame_symmetric_word_amgm
    {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (i₀ : α) (w : (α → κ) → ℝ) (f : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hperm : ∀ (σ : Equiv.Perm α) (x : α → κ), w (x ∘ σ) = w x)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ x : α → κ, w x * ∏ i : α, f (x i) ^ (1 / (Fintype.card α : ℝ))) ≤
      ∑ x : α → κ, w x * f (x i₀) := by
  classical
  have : Nonempty α := ⟨i₀⟩
  let r : ℝ := 1 / (Fintype.card α : ℝ)
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card α))
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hsum : (∑ _i : α, r) = 1 := by
    simp [r, nsmul_eq_mul, hn]
  have ham (x : α → κ) :
      (∏ i : α, f (x i) ^ r) ≤ ∑ i : α, r * f (x i) := by
    apply Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : α => r) (fun i => f (x i))
    all_goals first | exact hsum | exact fun _ _ => hr | exact fun i _ => hf (x i)
  have hslot (i : α) :
      (∑ x : α → κ, w x * f (x i)) = ∑ x : α → κ, w x * f (x i₀) := by
    let σ : Equiv.Perm α := Equiv.swap i₀ i
    let e : (α → κ) ≃ (α → κ) :=
      { toFun := fun x => x ∘ σ
        invFun := fun x => x ∘ σ.symm
        left_inv := fun x => funext fun j => congrArg x (σ.apply_symm_apply j)
        right_inv := fun x => funext fun j => congrArg x (σ.symm_apply_apply j) }
    apply Fintype.sum_equiv e
    intro x
    change w x * f (x i) = w (x ∘ σ) * f (x (σ i₀))
    simp only [hperm σ x, σ, Equiv.swap_apply_left]
  calc
    _ ≤ ∑ x : α → κ, w x * ∑ i : α, r * f (x i) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ham x) (hw x)
    _ = ∑ i : α, r * ∑ x : α → κ, w x * f (x i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = (∑ _i : α, r) * ∑ x : α → κ, w x * f (x i₀) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t : ℝ => r * t) (hslot i)
    _ = _ := by rw [hsum, one_mul]

/-- Fixing the dual vector at every slot except `i₀` selects a single
permutation. Its coefficient in the contracted sum is one. -/
theorem frame_dual_permutation_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) (σ₀ : Equiv.Perm α) (M : Matrix α α ℂ)
    (hM : ∀ i, i ≠ i₀ → ∀ j, M i j = if j = σ₀ i then 1 else 0) :
    (∑ σ : Equiv.Perm α, ∏ i : α, M i (σ i)) = M i₀ (σ₀ i₀) := by
  classical
  have agree (σ : Equiv.Perm α) (h : ∀ i, i ≠ i₀ → σ i = σ₀ i) :
      σ = σ₀ := by
    apply Equiv.ext
    intro i
    by_cases hi : i = i₀
    · subst i
      let j := σ₀.symm (σ i₀)
      have hval : σ₀ j = σ i₀ := σ₀.apply_symm_apply _
      have hj : j = i₀ := by
        by_contra hne
        exact hne (σ.injective ((h j hne).trans hval))
      exact hval.symm.trans (congrArg (fun t => σ₀ t) hj)
    · exact h i hi
  calc
    _ = ∏ i : α, M i (σ₀ i) := by
      refine Finset.sum_eq_single σ₀ ?_ ?_
      · intro σ _ hσ
        by_contra hprod
        apply hσ
        apply agree σ
        intro i hi
        by_contra hij
        have hz : M i (σ i) = 0 := by simp [hM i hi, hij]
        exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      · intro h
        exact (h (Finset.mem_univ σ₀)).elim
    _ = M i₀ (σ₀ i₀) := by
      refine Finset.prod_eq_single i₀ ?_ ?_
      · intro i _ hi
        simp [hM i hi]
      · intro h
        exact (h (Finset.mem_univ i₀)).elim

theorem frame_density_ratio_regularized_le
    {κ : Type*} [Fintype κ] {a m : ℕ} {c ε : ℝ}
    (mass : κ → ℝ) (ha : 0 < a) (hm : 0 < m) (hc : 0 < c) (hε : 0 ≤ ε)
    (hmass : ∀ k, 0 ≤ mass k) (htrace : ∑ k, mass k = 1)
    (hrank : (Finset.univ.filter (fun k => 0 < mass k)).card ≤ a) :
    (∑ k, mass k / ((1 - (1 + c * mass k) ^ (-(1 : ℝ) / (m : ℝ))) + ε)) ≤
      1 / (1 - (1 + c / (a : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
  classical
  let s := Finset.univ.filter (fun k => 0 < mass k)
  have hpos (k : κ) (hk : k ∈ s) : 0 < mass k :=
    (Finset.mem_filter.mp hk).2
  have hzero (k : κ) (hk : k ∉ s) : mass k = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hmass k)
    intro h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have htr : ∑ k ∈ s, mass k = 1 := by
    calc
      _ = ∑ k : κ, mass k :=
        Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => hzero k hk)
      _ = 1 := htrace
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hden (k : κ) (hk : k ∈ s) :
      0 < 1 - (1 + c * mass k) ^ (-(1 : ℝ) / (m : ℝ)) := by
    apply sub_pos.mpr
    have hb : 1 < 1 + c * mass k := lt_add_of_pos_right _ (mul_pos hc (hpos k hk))
    have he : -(1 : ℝ) / (m : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hm'
    calc
      _ < (1 + c * mass k) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb he
      _ = 1 := Real.rpow_zero _
  calc
    _ = ∑ k ∈ s, mass k / ((1 - (1 + c * mass k) ^ (-(1 : ℝ) / (m : ℝ))) + ε) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro k _ hk
      rw [hzero k hk, zero_div]
    _ ≤ ∑ k ∈ s, mass k / (1 - (1 + c * mass k) ^ (-(1 : ℝ) / (m : ℝ))) :=
      Finset.sum_le_sum fun k hk =>
        div_le_div_of_nonneg_left (hmass k) (hden k hk) (le_add_of_nonneg_right hε)
    _ ≤ _ := frame_density_ratio_sum_le s mass ha hm hc hrank hpos htr

theorem frame_sum_of_product_fibers
    {ξ H J K L : Type*} [Fintype H] [Fintype J] [Fintype K] [Fintype L]
    (e : H ≃ J × K × L) (V : Matrix ξ H ℂ)
    (Q : J → Matrix ξ K ℂ) (R : J → Matrix ξ L ℂ)
    (hcol : ∀ j k l x, V x (e.symm (j, k, l)) = Q j x k * R j x l)
    (x y : ξ) :
    (V * Vᴴ) x y =
      ∑ j : J, (Q j * (Q j)ᴴ) x y * (R j * (R j)ᴴ) x y := by
  classical
  calc
    _ = ∑ p : J × K × L, V x (e.symm p) * star (V y (e.symm p)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Fintype.sum_equiv e
      intro h
      simp
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        hcol, star_mul]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring

end LiebSolvable
end
