module

public import LiebSolvable.LiebCore

@[expose] public section

/-!
# LiebBaselines: Correlation Reduction, Universal Cycle Bound, and Regular/Abelian P(H)

Establishes with zero `sorry` on top of `LiebSolvable.LiebCore`:
1. Zero-row reduction (`posSemidef_eq_zero_of_diag_zero`) and diagonal congruence
   (`hasPropertyP_of_correlation`).
2. Correlation off-diagonal bound (`norm_entry_le_one_of_correlation`).
3. Universal airtight cycle permanent inequality for all `ℓ ≥ 2` (`cycle_permanent_ge`),
   fixing the `ℓ = 3` / `ℓ = 5` cases cleanly via `det ≥ 0` + Lieb's 1966 block permanent.
4. `HasPropertyP H` for every regular permutation subgroup `H ≤ S_ι` (`hasPropertyP_regular`),
   plus base cases `hasPropertyP_S1` and `hasPropertyP_S2`.
-/

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-! ### 1. Zero-Row Reduction and Diagonal-Congruence Normalization -/

/-- If `A` is complex Hermitian PSD and `A i i = 0`, then row `i` and column `i` vanish. -/
lemma posSemidef_eq_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {i : ι} (hii : A i i = 0) (j : ι) :
    A i j = 0 ∧ A j i = 0 := by
  rcases exists_gram_vecs hA with ⟨u, rfl⟩
  have hzero : ∀ α : ι, u i α = 0 := by
    have hsum : ∑ α : ι, ‖u i α‖ ^ 2 = 0 := by
      have hre : (gramMatrix u i i).re = 0 := by rw [hii]; simp
      have hnorm : (gramMatrix u i i).re = ∑ α : ι, ‖u i α‖ ^ 2 := by
        simp only [gramMatrix, Complex.re_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      linarith
    intro α
    have hsq : ‖u i α‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖u i a‖)).mp hsum α (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  constructor
  · simp [gramMatrix, hzero]
  · simp [gramMatrix, hzero]

/-- For a unit-diagonal PSD correlation matrix, every entry has modulus at most `1`. -/
lemma norm_entry_le_one_of_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (i j : ι) :
    ‖A i j‖ ≤ 1 := by
  rcases exists_gram_vecs hA with ⟨u, rfl⟩
  have hnorm_sq : ∀ k, ∑ α : ι, ‖u k α‖ ^ 2 = 1 := by
    intro k
    have h1 := congr_arg Complex.re (hdiag k)
    simp only [gramMatrix, Complex.re_sum, Complex.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcs : ‖∑ α : ι, star (u i α) * u j α‖ ≤
      Real.sqrt (∑ α : ι, ‖u i α‖ ^ 2) * Real.sqrt (∑ α : ι, ‖u j α‖ ^ 2) := by
    calc
      ‖∑ α : ι, star (u i α) * u j α‖
          ≤ ∑ α : ι, ‖star (u i α) * u j α‖ := norm_sum_le _ _
      _ = ∑ α : ι, ‖u i α‖ * ‖u j α‖ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [norm_mul, Complex.star_def, Complex.norm_conj]
      _ ≤ Real.sqrt (∑ α : ι, ‖u i α‖ ^ 2) * Real.sqrt (∑ α : ι, ‖u j α‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h1 : ‖gramMatrix u i j‖ ≤ Real.sqrt 1 * Real.sqrt 1 := by
    simpa only [gramMatrix, hnorm_sq] using hcs
  simpa using h1

lemma permanent_diag_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (d : ι → ℂ) :
    permanent (diagonal d * A * diagonal d) = (∏ i : ι, d i ^ 2) * permanent A := by
  unfold permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hentry : ∀ i : ι, (diagonal d * A * diagonal d) i (σ i) = d i * A i (σ i) * d (σ i) := by
    intro i
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp_rw [hentry, Finset.prod_mul_distrib]
  have hperm : ∏ i : ι, d (σ i) = ∏ i : ι, d i :=
    Fintype.prod_equiv σ _ _ fun _ => rfl
  rw [hperm]
  have hsq : (∏ i : ι, d i ^ 2) = (∏ i : ι, d i) * (∏ i : ι, d i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => sq (d i)
  rw [hsq]
  ring

lemma orbitGram_diag_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι)) (A : Matrix ι ι ℂ) (d : ι → ℂ) :
    orbitGram H (diagonal d * A * diagonal d) = (∏ i : ι, d i ^ 2) • orbitGram H A := by
  ext h k
  simp only [orbitGram, Matrix.smul_apply, smul_eq_mul]
  have hentry : ∀ i : ι, (diagonal d * A * diagonal d) (h.1 i) (k.1 i) =
      d (h.1 i) * A (h.1 i) (k.1 i) * d (k.1 i) := by
    intro i
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp_rw [hentry, Finset.prod_mul_distrib]
  have hp1 : ∏ i : ι, d (h.1 i) = ∏ i : ι, d i := Fintype.prod_equiv h.1 _ _ fun _ => rfl
  have hp2 : ∏ i : ι, d (k.1 i) = ∏ i : ι, d i := Fintype.prod_equiv k.1 _ _ fun _ => rfl
  rw [hp1, hp2]
  have hsq : (∏ i : ι, d i ^ 2) = (∏ i : ι, d i) * (∏ i : ι, d i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => sq (d i)
  rw [hsq]
  ring

/-- To prove `HasPropertyP H`, it suffices to prove it for all unit-diagonal correlation matrices. -/
theorem hasPropertyP_of_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι))
    (hcorr : ∀ A : Matrix ι ι ℂ, A.PosSemidef → (∀ i, A i i = 1) →
      (permanent A • (1 : Matrix H H ℂ) - orbitGram H A).PosSemidef) :
    HasPropertyP H := by
  intro A hA
  by_cases hzero : ∃ i : ι, A i i = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    have hrow : ∀ j, A i₀ j = 0 := fun j => (posSemidef_eq_zero_of_diag_zero hA hi₀ j).1
    have hper0 : permanent A = 0 := by
      unfold permanent
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hrow (σ i₀))
    have horb0 : orbitGram H A = 0 := by
      ext h k
      simp only [orbitGram, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ (h.1⁻¹ i₀)) ?_
      have hact : h.1 (h.1⁻¹ i₀) = i₀ := h.1.apply_symm_apply i₀
      rw [hact]
      exact hrow _
    rw [hper0, zero_smul, horb0, sub_self]
    exact Matrix.PosSemidef.zero
  · push Not at hzero
    have hpos : ∀ i : ι, 0 < (A i i).re := by
      intro i
      have hnn := Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))
      have hne : (A i i).re ≠ 0 := by
        intro hre0
        apply hzero i
        exact Complex.ext hre0 hnn.2.symm
      exact lt_of_le_of_ne hnn.1 (Ne.symm hne)
    let r : ι → ℝ := fun i => Real.sqrt (A i i).re
    have hr_pos : ∀ i, 0 < r i := fun i => Real.sqrt_pos.mpr (hpos i)
    let d : ι → ℂ := fun i => ((r i)⁻¹ : ℝ)
    let D : Matrix ι ι ℂ := diagonal d
    let B : Matrix ι ι ℂ := D * A * D
    have hD_herm : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, d]
      · simp [D, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
    have hB_psd : B.PosSemidef := by
      have h1 : (Dᴴ * A * D).PosSemidef := hA.conjTranspose_mul_mul_same D
      rwa [hD_herm] at h1
    have hB_diag : ∀ i, B i i = 1 := by
      intro i
      have hA_eq : A i i = ((A i i).re : ℂ) := by
        have hnn := Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))
        exact Complex.ext rfl hnn.2.symm
      simp only [B, D, d, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hA_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hcalc : (r i)⁻¹ * (A i i).re * (r i)⁻¹ = 1 := by
        have hsq : r i * r i = (A i i).re := Real.mul_self_sqrt (le_of_lt (hpos i))
        have hne : r i ≠ 0 := ne_of_gt (hr_pos i)
        field_simp [hne]
        linarith
      rw [hcalc, Complex.ofReal_one]
    have hB_ok := hcorr B hB_psd hB_diag
    -- Undo diagonal congruence: A = E * B * E where E = diagonal (r i)
    let e : ι → ℂ := fun i => (r i : ℂ)
    let E : Matrix ι ι ℂ := diagonal e
    have hA_eq : A = E * B * E := by
      ext i j
      simp only [B, E, D, e, d, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hmul : ∀ k, (r k : ℂ) * ((r k)⁻¹ : ℝ) = 1 := by
        intro k
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hr_pos k)), Complex.ofReal_one]
      calc
        A i j = ((r i : ℂ) * ((r i)⁻¹ : ℝ)) * A i j * ((((r j)⁻¹ : ℝ) : ℂ) * (r j : ℂ)) := by
          rw [hmul i, mul_comm (((r j)⁻¹ : ℝ) : ℂ) (r j : ℂ), hmul j, one_mul, mul_one]
        _ = (r i : ℂ) * ((((r i)⁻¹ : ℝ) : ℂ) * A i j * (((r j)⁻¹ : ℝ) : ℂ)) * (r j : ℂ) := by ring
    have hc_nn : (0 : ℂ) ≤ ∏ i : ι, e i ^ 2 := by
      have hEq : (∏ i : ι, e i ^ 2) = ((∏ i : ι, r i ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [e]
      rw [hEq, Complex.nonneg_iff]
      exact ⟨Finset.prod_nonneg fun i _ => sq_nonneg (r i), rfl⟩
    rw [hA_eq, permanent_diag_congruence, orbitGram_diag_congruence]
    have hEqM : ((∏ i : ι, e i ^ 2) * permanent B) • (1 : Matrix H H ℂ) -
        (∏ i : ι, e i ^ 2) • orbitGram H B =
        (∏ i : ι, e i ^ 2) • (permanent B • (1 : Matrix H H ℂ) - orbitGram H B) := by
      ext h k
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hEqM]
    exact hB_ok.smul hc_nn

/-! ### 2. Base Cases `S_1` and `S_2` -/

theorem hasPropertyP_S1 : HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 1))) := by
  apply hasPropertyP_of_correlation
  intro A hA hdiag
  apply posSemidef_of_abs_row_sum _ hA
  have h1 : ∀ g : (⊤ : Subgroup (Equiv.Perm (Fin 1))), g = 1 := fun g =>
    Subtype.ext (Subsingleton.elim g.1 1)
  have hcard : (Finset.univ : Finset (⊤ : Subgroup (Equiv.Perm (Fin 1)))) = {1} := by
    ext g; simp [h1 g]
  rw [hcard, Finset.sum_singleton]
  simp [permWeight, permanent, hdiag]

lemma mem_perm_fin2 (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · left
    apply Equiv.ext; intro x
    fin_cases x
    · exact h0
    · exact h1
  · right
    apply Equiv.ext; intro x
    fin_cases x
    · exact h0.trans (Equiv.swap_apply_left (0 : Fin 2) 1).symm
    · exact h1.trans (Equiv.swap_apply_right (0 : Fin 2) 1).symm
  · exact absurd (h0.trans h1.symm) h01

theorem hasPropertyP_S2 : HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  apply hasPropertyP_of_correlation
  intro A hA hdiag
  apply posSemidef_of_abs_row_sum _ hA
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
    intro h
    have := Equiv.congr_fun h 0
    simp [sw] at this
  have h10 : A 1 0 = star (A 0 1) := by
    have h := congr_fun (congr_fun hA.isHermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hper : (permanent A).re = 1 + ‖A 0 1‖ ^ 2 := by
    have hsum_eq : permanent A = ∑ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 2))), ∏ i : Fin 2, A i (σ i) :=
      Finset.sum_congr (by ext σ; simp [mem_perm_fin2, sw]) fun _ _ => rfl
    rw [hsum_eq, Finset.sum_pair hne]
    simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, hdiag, mul_one,
      sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, Complex.add_re, Complex.one_re]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), ‖permWeight A g.1‖ = 1 + ‖A 0 1‖ ^ 2 := by
    have hbij : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), ‖permWeight A g.1‖ =
        ∑ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 2))), ‖permWeight A σ‖ := by
      calc
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 2))), ‖permWeight A g.1‖
            = ∑ σ : Equiv.Perm (Fin 2), ‖permWeight A σ‖ :=
              Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _) _ _ fun _ => rfl
        _ = ∑ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 2))), ‖permWeight A σ‖ :=
              Finset.sum_congr (by ext σ; simp [mem_perm_fin2, sw]) fun _ _ => rfl
    rw [hbij, Finset.sum_pair hne]
    simp only [permWeight, Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, hdiag, mul_one, norm_one,
      sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, norm_mul, Complex.star_def,
      Complex.norm_conj, sq]
  linarith

/-! ### 3. Universal Airtight Cycle Permanent Bound (`ℓ ≥ 2`) -/

/-- Exact `2×2` principal minor permanent lower bound on a correlation matrix:
    `1 + ‖A i j‖^2 ≤ (per A).re` for distinct `i ≠ j`. -/
lemma permanent_ge_one_add_sq_of_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hdiag : ∀ k, A k k = 1) {i j : ι} (hij : i ≠ j) :
    1 + ‖A i j‖ ^ 2 ≤ (permanent A).re := by
  let S : Finset ι := {i, j}
  have hlieb := lieb_block_permanent_finset hA S
  have hmarcus : 1 ≤ (permanent (A.submatrix (Subtype.val : {k // k ∉ S} → ι) Subtype.val)).re := by
    have hm := marcus_permanent_ineq (hA.submatrix (Subtype.val : {k // k ∉ S} → ι))
    simpa [hdiag] using hm
  let e : Fin 2 ≃ {k // k ∈ S} :=
    { toFun := fun k => if k = 0 then ⟨i, Finset.mem_insert_self i {j}⟩
                        else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      invFun := fun x => if x.1 = i then 0 else 1
      left_inv := fun k => by fin_cases k <;> simp [hij.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · have hx'' : x = j := Finset.mem_singleton.mp hx'
          subst hx''; simp [hij.symm] }
  have hS_per : (permanent (A.submatrix (Subtype.val : {k // k ∈ S} → ι) Subtype.val)).re =
      1 + ‖A i j‖ ^ 2 := by
    rw [← permanent_congr_equiv e]
    let M2 : Matrix (Fin 2) (Fin 2) ℂ :=
      (A.submatrix (Subtype.val : {k // k ∈ S} → ι) Subtype.val).submatrix e e
    have hM2_psd : M2.PosSemidef := (hA.submatrix _).submatrix e
    have h10 : M2 1 0 = star (M2 0 1) := by
      have h := congr_fun (congr_fun hM2_psd.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro h; have := Equiv.congr_fun h 0; simp [sw] at this
    change (permanent M2).re = 1 + ‖A i j‖ ^ 2
    have hsum_eq : permanent M2 = ∑ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 2))), ∏ k : Fin 2, M2 k (σ k) :=
      Finset.sum_congr (by ext σ; simp [mem_perm_fin2, sw]) fun _ _ => rfl
    rw [hsum_eq, Finset.sum_pair hne]
    have hd0 : M2 0 0 = 1 := by simp [M2, e, hdiag]
    have hd1 : M2 1 1 = 1 := by simp [M2, e, hdiag]
    have h01 : M2 0 1 = A i j := by simp [M2, e]
    simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, hd0, hd1, mul_one,
      sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, h01, Complex.add_re, Complex.one_re]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hS_per] at hlieb
  have hnn : 0 ≤ 1 + ‖A i j‖ ^ 2 := by positivity
  nlinarith

/-- Iterated Lieb 1966 inequality for a matching of `m` pairwise-disjoint pairs in `ι`:
    `∏ r : Fin m, (1 + ‖A (p r).1 (p r).2‖^2) ≤ (per A).re`. -/
lemma permanent_ge_prod_matching : ∀ {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ}, A.PosSemidef → (∀ k, A k k = 1) →
    ∀ (p : Fin m → ι × ι),
    (∀ r, (p r).1 ≠ (p r).2) →
    (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint ({(p r₁).1, (p r₁).2} : Finset ι) {(p r₂).1, (p r₂).2}) →
    ∏ r : Fin m, (1 + ‖A (p r).1 (p r).2‖ ^ 2) ≤ (permanent A).re
  | 0, _, _, _, _, hA, hdiag, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hm := marcus_permanent_ineq hA
    simpa [hdiag] using hm
  | k + 1, ι, _, _, A, hA, hdiag, p, hneq, hdisj => by
    let S : Finset ι := {(p 0).1, (p 0).2}
    have hlieb := lieb_block_permanent_finset hA S
    have hS_per : 1 + ‖A (p 0).1 (p 0).2‖ ^ 2 ≤
        (permanent (A.submatrix (Subtype.val : {x // x ∈ S} → ι) Subtype.val)).re := by
      have hpair := permanent_ge_one_add_sq_of_pair
        (A := A.submatrix (Subtype.val : {x // x ∈ S} → ι) Subtype.val)
        (hA.submatrix _) (fun x => hdiag x.1)
        (i := ⟨(p 0).1, Finset.mem_insert_self _ _⟩)
        (j := ⟨(p 0).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        (by intro h; exact hneq 0 (congr_arg Subtype.val h))
      simpa using hpair
    have hnotS : ∀ r : Fin k, (p r.succ).1 ∉ S ∧ (p r.succ).2 ∉ S := by
      intro r
      have hd := Finset.disjoint_left.mp (hdisj r.succ 0 (Fin.succ_ne_zero r))
      exact ⟨hd (Finset.mem_insert_self _ _), hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    let p' : Fin k → {x // x ∉ S} × {x // x ∉ S} :=
      fun r => (⟨(p r.succ).1, (hnotS r).1⟩, ⟨(p r.succ).2, (hnotS r).2⟩)
    have hih := permanent_ge_prod_matching
      (m := k) (A := A.submatrix (Subtype.val : {x // x ∉ S} → ι) Subtype.val)
      (hA.submatrix _) (fun x => hdiag x.1) p'
      (fun r h => hneq r.succ (congr_arg Subtype.val h))
      (fun r₁ r₂ hr => by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x.1 ∈ ({(p r₁.succ).1, (p r₁.succ).2} : Finset ι) := by
          rcases Finset.mem_insert.mp hx1 with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h2 : x.1 ∈ ({(p r₂.succ).1, (p r₂.succ).2} : Finset ι) := by
          rcases Finset.mem_insert.mp hx2 with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp (hdisj r₁.succ r₂.succ (by intro h; exact hr (Fin.succ_injective _ h))) h1 h2)
    rw [Fin.prod_univ_succ]
    have hnn1 : 0 ≤ 1 + ‖A (p 0).1 (p 0).2‖ ^ 2 := by positivity
    have hmul : (1 + ‖A (p 0).1 (p 0).2‖ ^ 2) *
        (∏ r : Fin k, (1 + ‖A (p r.succ).1 (p r.succ).2‖ ^ 2)) ≤
        (permanent (A.submatrix (Subtype.val : {x // x ∈ S} → ι) Subtype.val)).re *
        (permanent (A.submatrix (Subtype.val : {x // x ∉ S} → ι) Subtype.val)).re :=
      mul_le_mul hS_per (by simpa [p'] using hih)
        (Finset.prod_nonneg fun _ _ => by positivity) (le_trans hnn1 hS_per)
    exact le_trans hmul hlieb

lemma fin_prod_le_one {m : ℕ} (x : Fin m → ℝ) (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r ≤ 1) :
    ∏ r : Fin m, x r ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have hih := ih (fun r => x r.succ) (fun r => hx0 r.succ) (fun r => hx1 r.succ)
    have hnn : 0 ≤ ∏ r : Fin k, x r.succ := Finset.prod_nonneg fun r _ => hx0 r.succ
    nlinarith [hx0 0, hx1 0]

/-- Elementary product-expansion bound: for `x : Fin m → ℝ` with `x r ∈ [0, 1]`,
    `1 + (2^m - 1) * ∏ r, x r ≤ ∏ r, (1 + x r)`. -/
lemma one_add_pow_two_sub_one_mul_prod_le {m : ℕ} (x : Fin m → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r ≤ 1) :
    1 + ((2 : ℝ) ^ m - 1) * ∏ r : Fin m, x r ≤ ∏ r : Fin m, (1 + x r) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun r => x r.succ) (fun r => hx0 r.succ) (fun r => hx1 r.succ)
    set P := ∏ r : Fin k, x r.succ
    set Q := ∏ r : Fin k, (1 + x r.succ)
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun r _ => hx0 r.succ
    have hP1 : P ≤ 1 := fin_prod_le_one (fun r => x r.succ) (fun r => hx0 r.succ) (fun r => hx1 r.succ)
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hx0' := hx0 0
    have hx1' := hx1 0
    -- (1 + x0) Q ≥ (1 + x0)(1 + (2^k - 1) P) = 1 + x0 + (2^k - 1) P + (2^k - 1) x0 P
    -- ≥ 1 + x0 P + (2^k - 1) x0 P + (2^k - 1) x0 P = 1 + (2^{k+1} - 1) x0 P
    have hstep1 : (1 + x 0) * (1 + ((2 : ℝ) ^ k - 1) * P) ≤ (1 + x 0) * Q :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hstep2 : 1 + ((2 : ℝ) ^ (k + 1) - 1) * (x 0 * P) ≤
        (1 + x 0) * (1 + ((2 : ℝ) ^ k - 1) * P) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hx0' (sub_nonneg.mpr hP1),
        mul_nonneg (sub_nonneg.mpr h2k) (mul_nonneg (sub_nonneg.mpr hx1') hP0)]
    exact le_trans hstep2 hstep1

/-- Elementary `k^r - 1` product bound for equal-length disjoint cycles:
    for `k ≥ 2`, `x : Fin r → ℝ` in `[0, 1]`, `1 + (k^r - 1) * ∏ j, x j ≤ ∏ j, (1 + (k - 1) * x j)`. -/
lemma one_add_pow_sub_one_mul_prod_le {r : ℕ} (k : ℝ) (hk : 1 ≤ k) (x : Fin r → ℝ)
    (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    1 + (k ^ r - 1) * ∏ j : Fin r, x j ≤ ∏ j : Fin r, (1 + (k - 1) * x j) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun j => x j.succ) (fun j => hx0 j.succ) (fun j => hx1 j.succ)
    set P := ∏ j : Fin m, x j.succ
    set Q := ∏ j : Fin m, (1 + (k - 1) * x j.succ)
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun j _ => hx0 j.succ
    have hP1 : P ≤ 1 := fin_prod_le_one (fun j => x j.succ) (fun j => hx0 j.succ) (fun j => hx1 j.succ)
    have hkm : (1 : ℝ) ≤ k ^ m := one_le_pow₀ hk
    have hstep1 : (1 + (k - 1) * x 0) * (1 + (k ^ m - 1) * P) ≤ (1 + (k - 1) * x 0) * Q :=
      mul_le_mul_of_nonneg_left hih (by nlinarith [hx0 0])
    have hstep2 : 1 + (k ^ (m + 1) - 1) * (x 0 * P) ≤
        (1 + (k - 1) * x 0) * (1 + (k ^ m - 1) * P) := by
      rw [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (hx0 0) (sub_nonneg.mpr hP1)),
        mul_nonneg (sub_nonneg.mpr hkm) (mul_nonneg (sub_nonneg.mpr (hx1 0)) hP0)]
    exact le_trans hstep2 hstep1

/-- Sharp 3-vertex correlation permanent lower bound: `1 + 2 * ‖A 0 1 * A 1 2 * A 2 0‖ ≤ (per A).re`
    and `1 + 3 * ‖A 0 1‖^2 * ‖A 1 2‖^2 ≤ (per A).re`. -/
lemma permanent_fin3_bounds {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (1 + 2 * ‖A 0 1 * A 1 2 * A 2 0‖ ≤ (permanent A).re) ∧
    (1 + 3 * ‖A 0 1‖ ^ 2 * ‖A 1 2‖ ^ 2 ≤ (permanent A).re) := by
  have h01 : A 1 0 = star (A 0 1) := by
    have h := congr_fun (congr_fun hA.isHermitian.eq 1) 0; simpa [Matrix.conjTranspose_apply] using h.symm
  have h12 : A 2 1 = star (A 1 2) := by
    have h := congr_fun (congr_fun hA.isHermitian.eq 2) 1; simpa [Matrix.conjTranspose_apply] using h.symm
  have h20 : A 0 2 = star (A 2 0) := by
    have h := congr_fun (congr_fun hA.isHermitian.eq 0) 2; simpa [Matrix.conjTranspose_apply] using h.symm
  set x0 : ℝ := ‖A 0 1‖ ^ 2
  set x1 : ℝ := ‖A 1 2‖ ^ 2
  set x2 : ℝ := ‖A 2 0‖ ^ 2
  set z : ℂ := A 0 1 * A 1 2 * A 2 0
  have hx0_nn : 0 ≤ x0 := sq_nonneg _
  have hx1_nn : 0 ≤ x1 := sq_nonneg _
  have hx2_nn : 0 ≤ x2 := sq_nonneg _
  have hx0_le : x0 ≤ 1 := by
    have h := norm_entry_le_one_of_correlation hA hdiag 0 1
    nlinarith [norm_nonneg (A 0 1)]
  have hx1_le : x1 ≤ 1 := by
    have h := norm_entry_le_one_of_correlation hA hdiag 1 2
    nlinarith [norm_nonneg (A 1 2)]
  have hx2_le : x2 ≤ 1 := by
    have h := norm_entry_le_one_of_correlation hA hdiag 2 0
    nlinarith [norm_nonneg (A 2 0)]
  have hz_sq : ‖z‖ ^ 2 = x0 * x1 * x2 := by
    simp only [z, x0, x1, x2, norm_mul]; ring
  have hdet_nn : 0 ≤ (A.det).re := (Complex.nonneg_iff.mp hA.det_nonneg).1
  have hdet_eq : (A.det).re = 1 - x0 - x1 - x2 + 2 * z.re := by
    rw [Matrix.det_fin_three]
    simp only [hdiag, h01, h12, h20]
    have hmc : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmc' : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [mul_comm, hmc]
    have hstarz : star (A 0 1) * star (A 1 2) * star (A 2 0) = star z := by
      simp only [z, star_mul']
    have hexp : 1 * 1 * 1 - 1 * (A 1 2 * star (A 1 2)) - A 0 1 * (star (A 0 1) * 1) +
        A 0 1 * (A 1 2 * A 2 0) + star (A 2 0) * (star (A 0 1) * star (A 1 2)) -
        star (A 2 0) * (1 * A 2 0) =
        1 - (x0 : ℂ) - (x1 : ℂ) - (x2 : ℂ) + (z + star z) := by
      have h1 : A 1 2 * star (A 1 2) = (x1 : ℂ) := hmc (A 1 2)
      have h2 : A 0 1 * star (A 0 1) = (x0 : ℂ) := hmc (A 0 1)
      have h3 : star (A 2 0) * A 2 0 = (x2 : ℂ) := hmc' (A 2 0)
      have h4 : star (A 2 0) * (star (A 0 1) * star (A 1 2)) = star z := by
        rw [← hstarz]; ring
      have h5 : A 0 1 * (A 1 2 * A 2 0) = z := by simp only [z]; ring
      linear_combination -h1 - h2 - h3 + h4 + h5
    have hre : (1 - (x0 : ℂ) - (x1 : ℂ) - (x2 : ℂ) + (z + star z)).re =
        1 - x0 - x1 - x2 + 2 * z.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.star_def, Complex.conj_re]
      ring
    rw [← hre]
    congr 1
    ring_nf at hexp ⊢
    exact hexp
  have hper_eq : (permanent A).re = 1 + x0 + x1 + x2 + 2 * z.re := by
    let p0 : Equiv.Perm (Fin 3) := 1
    let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hp0v : p0 0 = 0 ∧ p0 1 = 1 ∧ p0 2 = 2 := ⟨rfl, rfl, rfl⟩
    have hp1v : p1 0 = 1 ∧ p1 1 = 0 ∧ p1 2 = 2 :=
      ⟨Equiv.swap_apply_left 0 1, Equiv.swap_apply_right 0 1,
       Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩
    have hp2v : p2 0 = 0 ∧ p2 1 = 2 ∧ p2 2 = 1 :=
      ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
       Equiv.swap_apply_left 1 2, Equiv.swap_apply_right 1 2⟩
    have hp3v : p3 0 = 2 ∧ p3 1 = 1 ∧ p3 2 = 0 :=
      ⟨Equiv.swap_apply_left 0 2,
       Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
       Equiv.swap_apply_right 0 2⟩
    have hp4v : p4 0 = 1 ∧ p4 1 = 2 ∧ p4 2 = 0 :=
      ⟨by change p1 (p2 0) = 1; rw [hp2v.1, hp1v.1],
       by change p1 (p2 1) = 2; rw [hp2v.2.1, hp1v.2.2],
       by change p1 (p2 2) = 0; rw [hp2v.2.2, hp1v.2.1]⟩
    have hp5v : p5 0 = 2 ∧ p5 1 = 0 ∧ p5 2 = 1 :=
      ⟨by change p2 (p1 0) = 2; rw [hp1v.1, hp2v.2.1],
       by change p2 (p1 1) = 0; rw [hp1v.2.1, hp2v.1],
       by change p2 (p1 2) = 1; rw [hp1v.2.2, hp2v.2.2]⟩
    have hmem3 : ∀ σ : Equiv.Perm (Fin 3),
        σ = p0 ∨ σ = p1 ∨ σ = p2 ∨ σ = p3 ∨ σ = p4 ∨ σ = p5 := by
      intro σ
      have h01' : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h02' : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
      have h12' : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
      have hp_eq : ∀ (q : Equiv.Perm (Fin 3)),
          σ 0 = q 0 → σ 1 = q 1 → σ 2 = q 2 → σ = q := fun q e0 e1 e2 => by
        apply Equiv.ext; intro i; fin_cases i <;> assumption
      have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
      have h2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
      rcases h0 with h0 | h0 | h0
      · rcases h1 with h1 | h1 | h1
        · exact absurd (h0.trans h1.symm) h01'
        · rcases h2 with h2 | h2 | h2
          · exact absurd (h0.trans h2.symm) h02'
          · exact absurd (h1.trans h2.symm) h12'
          · exact Or.inl (hp_eq p0 (h0.trans hp0v.1.symm) (h1.trans hp0v.2.1.symm) (h2.trans hp0v.2.2.symm))
        · rcases h2 with h2 | h2 | h2
          · exact absurd (h0.trans h2.symm) h02'
          · exact Or.inr (Or.inr (Or.inl (hp_eq p2 (h0.trans hp2v.1.symm) (h1.trans hp2v.2.1.symm) (h2.trans hp2v.2.2.symm))))
          · exact absurd (h1.trans h2.symm) h12'
      · rcases h1 with h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) h12'
          · exact absurd (h0.trans h2.symm) h02'
          · exact Or.inr (Or.inl (hp_eq p1 (h0.trans hp1v.1.symm) (h1.trans hp1v.2.1.symm) (h2.trans hp1v.2.2.symm)))
        · exact absurd (h0.trans h1.symm) h01'
        · rcases h2 with h2 | h2 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hp_eq p4 (h0.trans hp4v.1.symm) (h1.trans hp4v.2.1.symm) (h2.trans hp4v.2.2.symm))))))
          · exact absurd (h0.trans h2.symm) h02'
          · exact absurd (h1.trans h2.symm) h12'
      · rcases h1 with h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) h12'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hp_eq p5 (h0.trans hp5v.1.symm) (h1.trans hp5v.2.1.symm) (h2.trans hp5v.2.2.symm))))))
          · exact absurd (h0.trans h2.symm) h02'
        · rcases h2 with h2 | h2 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hp_eq p3 (h0.trans hp3v.1.symm) (h1.trans hp3v.2.1.symm) (h2.trans hp3v.2.2.symm)))))
          · exact absurd (h1.trans h2.symm) h12'
          · exact absurd (h0.trans h2.symm) h02'
        · exact absurd (h0.trans h1.symm) h01'
    have hsum_eq : permanent A = ∑ σ ∈ ({p0, p1, p2, p3, p4, p5} : Finset (Equiv.Perm (Fin 3))),
        ∏ i : Fin 3, A i (σ i) :=
      Finset.sum_congr (by ext σ; simp [hmem3 σ]) fun _ _ => rfl
    rw [hsum_eq]
    have hne : ∀ (q r : Equiv.Perm (Fin 3)), (q 0 ≠ r 0 ∨ q 1 ≠ r 1) → q ≠ r := fun q r h hEq => by
      subst hEq; rcases h with h | h <;> exact h rfl
    have h01_ne : p0 ≠ p1 := hne _ _ (Or.inl (by rw [hp0v.1, hp1v.1]; decide))
    have h02_ne : p0 ≠ p2 := hne _ _ (Or.inr (by rw [hp0v.2.1, hp2v.2.1]; decide))
    have h03_ne : p0 ≠ p3 := hne _ _ (Or.inl (by rw [hp0v.1, hp3v.1]; decide))
    have h04_ne : p0 ≠ p4 := hne _ _ (Or.inl (by rw [hp0v.1, hp4v.1]; decide))
    have h05_ne : p0 ≠ p5 := hne _ _ (Or.inl (by rw [hp0v.1, hp5v.1]; decide))
    have h12_ne : p1 ≠ p2 := hne _ _ (Or.inl (by rw [hp1v.1, hp2v.1]; decide))
    have h13_ne : p1 ≠ p3 := hne _ _ (Or.inl (by rw [hp1v.1, hp3v.1]; decide))
    have h14_ne : p1 ≠ p4 := hne _ _ (Or.inr (by rw [hp1v.2.1, hp4v.2.1]; decide))
    have h15_ne : p1 ≠ p5 := hne _ _ (Or.inl (by rw [hp1v.1, hp5v.1]; decide))
    have h23_ne : p2 ≠ p3 := hne _ _ (Or.inl (by rw [hp2v.1, hp3v.1]; decide))
    have h24_ne : p2 ≠ p4 := hne _ _ (Or.inl (by rw [hp2v.1, hp4v.1]; decide))
    have h25_ne : p2 ≠ p5 := hne _ _ (Or.inl (by rw [hp2v.1, hp5v.1]; decide))
    have h34_ne : p3 ≠ p4 := hne _ _ (Or.inl (by rw [hp3v.1, hp4v.1]; decide))
    have h35_ne : p3 ≠ p5 := hne _ _ (Or.inr (by rw [hp3v.2.1, hp5v.2.1]; decide))
    have h45_ne : p4 ≠ p5 := hne _ _ (Or.inl (by rw [hp4v.1, hp5v.1]; decide))
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h01_ne, h02_ne, h03_ne, h04_ne, h05_ne, h12_ne, h13_ne, h14_ne, h15_ne,
      h23_ne, h24_ne, h25_ne, h34_ne, h35_ne, h45_ne, or_self, not_false_eq_true]
    have hp0 : (∏ i : Fin 3, A i (p0 i)) = 1 := by
      rw [Fin.prod_univ_three, hp0v.1, hp0v.2.1, hp0v.2.2, hdiag, hdiag, hdiag]; ring
    have hp1 : (∏ i : Fin 3, A i (p1 i)) = (x0 : ℂ) := by
      rw [Fin.prod_univ_three, hp1v.1, hp1v.2.1, hp1v.2.2, hdiag, h01, mul_one]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hp2 : (∏ i : Fin 3, A i (p2 i)) = (x1 : ℂ) := by
      rw [Fin.prod_univ_three, hp2v.1, hp2v.2.1, hp2v.2.2, hdiag, h12, one_mul]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hp3 : (∏ i : Fin 3, A i (p3 i)) = (x2 : ℂ) := by
      rw [Fin.prod_univ_three, hp3v.1, hp3v.2.1, hp3v.2.2, hdiag, h20, mul_one, mul_comm]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hp4 : (∏ i : Fin 3, A i (p4 i)) = z := by
      rw [Fin.prod_univ_three, hp4v.1, hp4v.2.1, hp4v.2.2]
    have hp5 : (∏ i : Fin 3, A i (p5 i)) = star z := by
      rw [Fin.prod_univ_three, hp5v.1, hp5v.2.1, hp5v.2.2, h01, h12, h20]
      simp only [z, star_mul']
      ring
    rw [hp0, hp1, hp2, hp3, hp4, hp5]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
    ring
  have hper_ge_2s : 2 * (x0 + x1 + x2) ≤ (permanent A).re := by linarith
  have hre_ge : -‖z‖ ≤ z.re := by
    have := Complex.abs_re_le_norm z
    linarith [neg_le_of_abs_le this]
  -- Bound 1: 1 + 2 * ‖z‖ ≤ (per A).re
  constructor
  · set s := x0 + x1 + x2
    set r := ‖z‖
    have hr0 : 0 ≤ r := norm_nonneg z
    have hr1 : r ≤ 1 := by
      have hx01 : x0 * x1 ≤ 1 := by nlinarith only [hx0_nn, hx0_le, hx1_nn, hx1_le]
      have hsq1 : r ^ 2 ≤ 1 := by
        rw [hz_sq]
        have hx01_nn : 0 ≤ x0 * x1 := mul_nonneg hx0_nn hx1_nn
        nlinarith only [hx01_nn, hx01, hx2_nn, hx2_le]
      nlinarith only [hr0, hsq1]
    -- AM-GM: (s/3)^3 ≥ x0 * x1 * x2 = r^2
    have hamgm : r ^ 2 ≤ (s / 3) ^ 3 := by
      rw [hz_sq]
      have h3 : 27 * (x0 * x1 * x2) ≤ (x0 + x1 + x2) ^ 3 := by
        have ha : 0 ≤ (x0 - x1) ^ 2 * (x0 + x1 + 7 * x2) := by positivity
        have hb : 0 ≤ (x1 - x2) ^ 2 * (x1 + x2 + 7 * x0) := by positivity
        have hc : 0 ≤ (x2 - x0) ^ 2 * (x2 + x0 + 7 * x1) := by positivity
        have hid : 2 * ((x0 + x1 + x2) ^ 3 - 27 * (x0 * x1 * x2)) =
            (x0 - x1) ^ 2 * (x0 + x1 + 7 * x2) +
            (x1 - x2) ^ 2 * (x1 + x2 + 7 * x0) +
            (x2 - x0) ^ 2 * (x2 + x0 + 7 * x1) := by ring
        linarith
      linarith
    by_cases hrc : r ≤ 1 / 4
    · -- s ≥ 4 r: check (4r/3)^3 ≤ r^2 since 64 r / 27 ≤ 64 / 108 < 1!
      have hs_ge : 4 * r ≤ s := by
        by_contra hlt
        push Not at hlt
        have hlt3 : (s / 3) ^ 3 < (4 * r / 3) ^ 3 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
        have h64 : (4 * r / 3) ^ 3 ≤ r ^ 2 := by
          have h1 : 0 ≤ r ^ 2 * (27 - 64 * r) := mul_nonneg (sq_nonneg r) (by linarith)
          have hid : 27 * (r ^ 2 - (4 * r / 3) ^ 3) = r ^ 2 * (27 - 64 * r) := by ring
          linarith
        linarith
      linarith
    · -- r > 1/4: 2 s ≥ 1 + 2 r since ((1 + 2r)/6)^3 ≤ r^2 on [1/4, 1]!
      push Not at hrc
      have hs_ge : (1 + 2 * r) / 2 ≤ s := by
        by_contra hlt
        push Not at hlt
        have hlt3 : (s / 3) ^ 3 < ((1 + 2 * r) / 6) ^ 3 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
        have hpoly : ((1 + 2 * r) / 6) ^ 3 ≤ r ^ 2 := by
          have h1 : 0 ≤ 8 * r ^ 2 * (1 - r) := mul_nonneg (by positivity) (by linarith)
          have h2 : 0 ≤ (4 * r - 1) * (49 * r + 1) := mul_nonneg (by linarith) (by linarith)
          have h3 : 0 ≤ 39 * r := by linarith
          have hid : 216 * (r ^ 2 - ((1 + 2 * r) / 6) ^ 3) =
              8 * r ^ 2 * (1 - r) + (4 * r - 1) * (49 * r + 1) + 39 * r := by ring
          linarith
        linarith
      linarith
  -- Bound 2: 1 + 3 * x0 * x1 ≤ (per A).re
  · set u := Real.sqrt (x0 * x1)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = x0 * x1 := Real.sq_sqrt (mul_nonneg hx0_nn hx1_nn)
    have hu1 : u ≤ 1 := by
      have hsq1 : u ^ 2 ≤ 1 := by rw [hu_sq]; nlinarith only [hx0_nn, hx0_le, hx1_nn, hx1_le]
      nlinarith only [hu0, hsq1]
    have hsum_ge : 2 * u ≤ x0 + x1 := by
      have : (Real.sqrt x0 - Real.sqrt x1) ^ 2 ≥ 0 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hx0_nn, Real.sq_sqrt hx1_nn, mul_assoc, ← Real.sqrt_mul hx0_nn] at this
      linarith
    have hper_ge1 : 1 + x0 + x1 - x0 * x1 ≤ (permanent A).re := by
      have hsq : 0 ≤ (Real.sqrt x2 - u) ^ 2 := sq_nonneg _
      have hprod : 2 * ‖z‖ ≤ 2 * u * Real.sqrt x2 := by
        have hreq : ‖z‖ = u * Real.sqrt x2 := by
          have hsqeq : ‖z‖ ^ 2 = (u * Real.sqrt x2) ^ 2 := by
            rw [mul_pow, hu_sq, Real.sq_sqrt hx2_nn, hz_sq]
          nlinarith only [hsqeq, norm_nonneg z, mul_nonneg hu0 (Real.sqrt_nonneg x2)]
        linarith
      rw [sub_sq, Real.sq_sqrt hx2_nn, hu_sq] at hsq
      linarith
    by_cases huc : u ≤ 1 / 3
    · nlinarith only [hper_ge1, hsum_ge, hu_sq, hu0, huc]
    · push Not at huc
      -- 2(x0 + x1) ≥ 4 u ≥ 1 + 3 u^2 on [1/3, 1] since (1 - u)(3u - 1) ≥ 0
      nlinarith only [hper_ge_2s, hsum_ge, hx2_nn, hu_sq, mul_nonneg (sub_nonneg.mpr hu1) (by linarith : 0 ≤ 3 * u - 1)]

/-- Elementary 5-variable AM-GM proved purely algebraically via 8-variable forward-backward padding. -/
lemma amgm_five {a0 a1 a2 a3 a4 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) :
    a0 * a1 * a2 * a3 * a4 ≤ ((a0 + a1 + a2 + a3 + a4) / 5) ^ 5 := by
  set m := (a0 + a1 + a2 + a3 + a4) / 5 with hm_def
  have hm : 0 ≤ m := by linarith
  by_cases hm0 : m = 0
  · have ha0 : a0 = 0 := by linarith
    simp [ha0, hm0]
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have h12 : 4 * (a0 * a1) ≤ (a0 + a1) ^ 2 := by nlinarith only [sq_nonneg (a0 - a1)]
    have h34 : 4 * (a2 * a3) ≤ (a2 + a3) ^ 2 := by nlinarith only [sq_nonneg (a2 - a3)]
    have h5m : 4 * (a4 * m) ≤ (a4 + m) ^ 2 := by nlinarith only [sq_nonneg (a4 - m)]
    have hmm : 4 * (m * m) ≤ (m + m) ^ 2 := by nlinarith only [sq_nonneg m]
    have hA : 16 * (a0 * a1 * a2 * a3) ≤ ((a0 + a1) * (a2 + a3)) ^ 2 := by
      have := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith
    have hB : 16 * (a4 * m * m * m) ≤ ((a4 + m) * (m + m)) ^ 2 := by
      have := mul_le_mul h5m hmm (by positivity) (by positivity)
      linarith
    have hA2 : 4 * ((a0 + a1) * (a2 + a3)) ≤ (a0 + a1 + a2 + a3) ^ 2 := by
      nlinarith only [sq_nonneg ((a0 + a1) - (a2 + a3))]
    have hB2 : 4 * ((a4 + m) * (m + m)) ≤ (a4 + 3 * m) ^ 2 := by
      nlinarith only [sq_nonneg ((a4 + m) - (m + m))]
    have hA3 : 256 * (a0 * a1 * a2 * a3) ≤ (a0 + a1 + a2 + a3) ^ 4 := by
      have hsq : (4 * ((a0 + a1) * (a2 + a3))) ^ 2 ≤ ((a0 + a1 + a2 + a3) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA2 2
      linarith
    have hB3 : 256 * (a4 * m * m * m) ≤ (a4 + 3 * m) ^ 4 := by
      have hsq : (4 * ((a4 + m) * (m + m))) ^ 2 ≤ ((a4 + 3 * m) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB2 2
      linarith
    have hC : 4 * ((a0 + a1 + a2 + a3) * (a4 + 3 * m)) ≤ (8 * m) ^ 2 := by
      have hsum : (a0 + a1 + a2 + a3) + (a4 + 3 * m) = 8 * m := by linarith
      have hid : (8 * m) ^ 2 - 4 * ((a0 + a1 + a2 + a3) * (a4 + 3 * m)) =
          ((a0 + a1 + a2 + a3) - (a4 + 3 * m)) ^ 2 := by
        rw [← hsum]; ring
      linarith [sq_nonneg ((a0 + a1 + a2 + a3) - (a4 + 3 * m))]
    have hC4 : (4 * ((a0 + a1 + a2 + a3) * (a4 + 3 * m))) ^ 4 ≤ ((8 * m) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hC 4
    have hprod : (256 * (a0 * a1 * a2 * a3)) * (256 * (a4 * m * m * m)) ≤
        (a0 + a1 + a2 + a3) ^ 4 * (a4 + 3 * m) ^ 4 :=
      mul_le_mul hA3 hB3 (by positivity) (by positivity)
    have h8 : a0 * a1 * a2 * a3 * a4 * m ^ 3 ≤ m ^ 8 := by linarith
    have hm3 : 0 < m ^ 3 := pow_pos hmpos 3
    have hdiff : 0 ≤ (m ^ 5 - a0 * a1 * a2 * a3 * a4) * m ^ 3 := by linarith
    have hge : 0 ≤ m ^ 5 - a0 * a1 * a2 * a3 * a4 := nonneg_of_mul_nonneg_left hdiff hm3
    linarith

/-- Helper: `2^m ≥ 2*m + 1` for all `m ≥ 3`. -/
lemma two_pow_ge_two_mul_add_one {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have : k = 2 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

/-- Universal airtight cycle permanent bound for every cycle length `ℓ ≥ 2`:
    for every `ℓ × ℓ` PSD correlation matrix `A`,
    `1 + (ℓ - 1) * ‖∏ k : Fin ℓ, A k ⟨(k.1 + 1) % ℓ, _⟩‖ ≤ (permanent A).re`. -/
theorem cycle_permanent_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {A : Matrix (Fin ℓ) (Fin ℓ) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    1 + ((ℓ : ℝ) - 1) *
      ‖∏ k : Fin ℓ, A k ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩‖ ≤ (permanent A).re := by
  have hℓpos : 0 < ℓ := by omega
  let next : Fin ℓ → Fin ℓ := fun k => ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ hℓpos⟩
  let e : Fin ℓ → ℝ := fun k => ‖A k (next k)‖ ^ 2
  set f : ℝ := ‖∏ k : Fin ℓ, A k (next k)‖
  have he0 : ∀ k, 0 ≤ e k := fun k => sq_nonneg _
  have he1 : ∀ k, e k ≤ 1 := fun k => by
    have h := norm_entry_le_one_of_correlation hA hdiag k (next k)
    nlinarith [norm_nonneg (A k (next k))]
  have hf0 : 0 ≤ f := norm_nonneg _
  have hf_sq : f ^ 2 = ∏ k : Fin ℓ, e k := by
    simp only [f, e, norm_prod, Finset.prod_pow]
  have hf1 : f ≤ 1 := by
    have hsq1 : f ^ 2 ≤ 1 := by
      rw [hf_sq]
      exact fin_prod_le_one e he0 he1
    nlinarith only [hf0, hsq1]
  by_cases h2 : ℓ = 2
  · subst h2
    have h10 : A 1 0 = star (A 0 1) := by
      have h := congr_fun (congr_fun hA.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hf_eq : f = ‖A 0 1‖ ^ 2 := by
      simp only [f, Fin.prod_univ_two, next, norm_mul]
      change ‖A 0 1‖ * ‖A 1 0‖ = ‖A 0 1‖ ^ 2
      rw [h10, Complex.star_def, Complex.norm_conj, sq]
    have hpair := permanent_ge_one_add_sq_of_pair hA hdiag (by decide : (0 : Fin 2) ≠ 1)
    norm_num
    linarith
  · by_cases h3 : ℓ = 3
    · subst h3
      have hf_eq : f = ‖A 0 1 * A 1 2 * A 2 0‖ := by
        simp only [f, Fin.prod_univ_three, next]
        rfl
      have h3b := (permanent_fin3_bounds hA hdiag).1
      norm_num
      linarith
    · by_cases h5 : ℓ = 5
      · subst h5
        -- For each rotation s : Fin 5, apply Lieb 1966 on {s, s+1, s+2} vs {s+3, s+4}
        have hrot : ∀ s : Fin 5,
            1 + 3 * e s * e (next s) + e (next (next (next s))) ≤ (permanent A).re := by
          intro s
          let v : Fin 5 → Fin 5 := fun j => ⟨(s.1 + j.1) % 5, Nat.mod_lt _ (by omega)⟩
          have hv_inj : Function.Injective v := by
            intro a b hab
            have hval := congr_arg Fin.val hab
            dsimp [v] at hval
            ext; omega
          let S : Finset (Fin 5) := {v 0, v 1, v 2}
          have hlieb := lieb_block_permanent_finset hA S
          -- 3x3 block on S
          let e3 : Fin 3 ≃ {x // x ∈ S} :=
            { toFun := fun j =>
                match j with
                | 0 => ⟨v 0, by simp [S]⟩
                | 1 => ⟨v 1, by simp [S]⟩
                | 2 => ⟨v 2, by simp [S]⟩
              invFun := fun x =>
                if x.1 = v 0 then 0 else if x.1 = v 1 then 1 else 2
              left_inv := fun j => by
                fin_cases j
                · simp
                · have hne : v 1 ≠ v 0 := fun h => absurd (hv_inj h) (by decide)
                  simp [hne]
                · have hne0 : v 2 ≠ v 0 := fun h => absurd (hv_inj h) (by decide)
                  have hne1 : v 2 ≠ v 1 := fun h => absurd (hv_inj h) (by decide)
                  simp [hne0, hne1]
              right_inv := fun ⟨x, hx⟩ => by
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · simp
                · have hne : v 1 ≠ v 0 := fun h => absurd (hv_inj h) (by decide)
                  simp [hne]
                · have hne0 : v 2 ≠ v 0 := fun h => absurd (hv_inj h) (by decide)
                  have hne1 : v 2 ≠ v 1 := fun h => absurd (hv_inj h) (by decide)
                  simp [hne0, hne1] }
          have hS3 : 1 + 3 * e s * e (next s) ≤
              (permanent (A.submatrix (Subtype.val : {x // x ∈ S} → Fin 5) Subtype.val)).re := by
            rw [← permanent_congr_equiv e3]
            have h3b := (permanent_fin3_bounds
              (A := (A.submatrix (Subtype.val : {x // x ∈ S} → Fin 5) Subtype.val).submatrix e3 e3)
              ((hA.submatrix _).submatrix e3) (fun j => hdiag (e3 j).1)).2
            have hv0 : v 0 = s := by ext; simp [v]
            have hv1 : v 1 = next s := by ext; simp [v, next]
            have hv2 : v 2 = next (next s) := by ext; dsimp [v, next]; omega
            simpa [e3, e, hv0, hv1, hv2] using h3b
          -- 2x2 block on Sᶜ containing v 3 and v 4
          have hv3_not : v 3 ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by decide),
              fun h => absurd (hv_inj h) (by decide),
              fun h => absurd (hv_inj h) (by decide)⟩
          have hv4_not : v 4 ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by decide),
              fun h => absurd (hv_inj h) (by decide),
              fun h => absurd (hv_inj h) (by decide)⟩
          have hSc2 : 1 + e (next (next (next s))) ≤
              (permanent (A.submatrix (Subtype.val : {x // x ∉ S} → Fin 5) Subtype.val)).re := by
            have h2b := permanent_ge_one_add_sq_of_pair
              (A := A.submatrix (Subtype.val : {x // x ∉ S} → Fin 5) Subtype.val)
              (hA.submatrix _) (fun x => hdiag x.1)
              (i := ⟨v 3, hv3_not⟩) (j := ⟨v 4, hv4_not⟩)
              (fun h => absurd (hv_inj (congr_arg Subtype.val h)) (by decide))
            have hv3 : v 3 = next (next (next s)) := by ext; dsimp [v, next]; omega
            have hv4 : v 4 = next (next (next (next s))) := by ext; dsimp [v, next]; omega
            simpa [e, hv3, hv4] using h2b
          have hmul : (1 + 3 * e s * e (next s)) * (1 + e (next (next (next s)))) ≤
              (permanent A).re := by
            have hnn1 : 0 ≤ 1 + 3 * e s * e (next s) := by
              nlinarith only [he0 s, he0 (next s)]
            have hnn2 : 0 ≤ 1 + e (next (next (next s))) := by
              linarith [he0 (next (next (next s)))]
            have h1 := mul_le_mul hS3 hSc2 hnn2 (le_trans hnn1 hS3)
            exact le_trans h1 hlieb
          have h3nn : 0 ≤ 3 * e s * e (next s) * e (next (next (next s))) :=
            mul_nonneg (mul_nonneg (by linarith [he0 s]) (he0 (next s))) (he0 (next (next (next s))))
          linarith
        -- Average over s = 0, 1, 2, 3, 4 and apply 5-variable AM-GM
        have hsum : 5 + 3 * (e 0 * e 1 + e 1 * e 2 + e 2 * e 3 + e 3 * e 4 + e 4 * e 0) +
            (e 0 + e 1 + e 2 + e 3 + e 4) ≤ 5 * (permanent A).re := by
          have r0 := hrot 0
          have r1 := hrot 1
          have r2 := hrot 2
          have r3 := hrot 3
          have r4 := hrot 4
          have hn0 : next 0 = 1 := rfl
          have hn1 : next 1 = 2 := rfl
          have hn2 : next 2 = 3 := rfl
          have hn3 : next 3 = 4 := rfl
          have hn4 : next 4 = 0 := rfl
          simp only [hn0, hn1, hn2, hn3, hn4] at r0 r1 r2 r3 r4
          linarith
        have hprod_e : e 0 * e 1 * e 2 * e 3 * e 4 = f ^ 2 := by
          rw [hf_sq, Fin.prod_univ_five]
        have hf5_2 : f ^ 5 ≤ f ^ 2 := by
          have h3' : f ^ 3 ≤ 1 := by
            have : f ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hf0 hf1 3
            simpa using this
          nlinarith only [h3', sq_nonneg f]
        have hf5_4 : f ^ 5 ≤ f ^ 4 := by
          nlinarith only [hf1, pow_nonneg hf0 4]
        have ham1 : 5 * f ≤ e 0 + e 1 + e 2 + e 3 + e 4 := by
          have ham := amgm_five (he0 0) (he0 1) (he0 2) (he0 3) (he0 4)
          rw [hprod_e] at ham
          have hpow : f ^ 5 ≤ ((e 0 + e 1 + e 2 + e 3 + e 4) / 5) ^ 5 := le_trans hf5_2 ham
          by_contra hlt
          push Not at hlt
          have hlt5 : ((e 0 + e 1 + e 2 + e 3 + e 4) / 5) ^ 5 < f ^ 5 :=
            pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
          linarith
        have ham2 : 5 * f ≤ e 0 * e 1 + e 1 * e 2 + e 2 * e 3 + e 3 * e 4 + e 4 * e 0 := by
          have ham := amgm_five (mul_nonneg (he0 0) (he0 1)) (mul_nonneg (he0 1) (he0 2))
            (mul_nonneg (he0 2) (he0 3)) (mul_nonneg (he0 3) (he0 4)) (mul_nonneg (he0 4) (he0 0))
          have hprod2 : (e 0 * e 1) * (e 1 * e 2) * (e 2 * e 3) * (e 3 * e 4) * (e 4 * e 0) =
              f ^ 4 := by
            have : (e 0 * e 1) * (e 1 * e 2) * (e 2 * e 3) * (e 3 * e 4) * (e 4 * e 0) =
                (e 0 * e 1 * e 2 * e 3 * e 4) ^ 2 := by ring
            rw [this, hprod_e]; ring
          rw [hprod2] at ham
          have hpow : f ^ 5 ≤ ((e 0 * e 1 + e 1 * e 2 + e 2 * e 3 + e 3 * e 4 + e 4 * e 0) / 5) ^ 5 :=
            le_trans hf5_4 ham
          by_contra hlt
          push Not at hlt
          have hlt5 : ((e 0 * e 1 + e 1 * e 2 + e 2 * e 3 + e 3 * e 4 + e 4 * e 0) / 5) ^ 5 < f ^ 5 :=
            pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
          linarith
        norm_num
        linarith
      · -- General case: ℓ = 4 or ℓ ≥ 6. Let m = ℓ / 2, so 2^m - 1 ≥ ℓ - 1 and 2*m ≤ ℓ.
        set m : ℕ := ℓ / 2
        have h2m_le : 2 * m ≤ ℓ := Nat.mul_div_le ℓ 2
        have hm_pow : ℓ ≤ 2 ^ m := by
          by_cases h4 : ℓ = 4
          · subst h4; norm_num [m]
          · have h6 : 6 ≤ ℓ := by omega
            have hm3 : 3 ≤ m := by omega
            have hge := two_pow_ge_two_mul_add_one hm3
            omega
        let shift : Fin ℓ → ℕ → Fin ℓ := fun s t => ⟨(s.1 + t) % ℓ, Nat.mod_lt _ hℓpos⟩
        let Q : Fin ℓ → ℝ := fun s => ∏ r : Fin m, e (shift s (2 * r.1))
        have hQ_nn : ∀ s, 0 ≤ Q s := fun s => Finset.prod_nonneg fun r _ => he0 _
        -- Matching bound for each shift s : Fin ℓ
        have hshift_bound : ∀ s : Fin ℓ, 1 + ((2 : ℝ) ^ m - 1) * Q s ≤ (permanent A).re := by
          intro s
          let p : Fin m → Fin ℓ × Fin ℓ := fun r => (shift s (2 * r.1), shift s (2 * r.1 + 1))
          have hp_neq : ∀ r : Fin m, (p r).1 ≠ (p r).2 := by
            intro r h
            have hval : (s.1 + 2 * r.1) % ℓ = (s.1 + (2 * r.1 + 1)) % ℓ := congr_arg Fin.val h
            have hmeq : Nat.ModEq ℓ (s.1 + 2 * r.1 + 0) (s.1 + 2 * r.1 + 1) := by
              change (s.1 + 2 * r.1 + 0) % ℓ = (s.1 + 2 * r.1 + 1) % ℓ
              simpa [add_assoc] using hval
            have h01 : Nat.ModEq ℓ 0 1 := Nat.ModEq.add_left_cancel' (s.1 + 2 * r.1) hmeq
            change 0 % ℓ = 1 % ℓ at h01
            rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at h01
            omega
          have hp_disj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
              Disjoint ({(p r₁).1, (p r₁).2} : Finset (Fin ℓ)) {(p r₂).1, (p r₂).2} := by
            intro r₁ r₂ hne
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hmod_inj : ∀ a b : ℕ, a < ℓ → b < ℓ →
                (s.1 + a) % ℓ = (s.1 + b) % ℓ → a = b := by
              intro a b ha hb hab
              have hmeq : Nat.ModEq ℓ a b := Nat.ModEq.add_left_cancel' s.1 hab
              change a % ℓ = b % ℓ at hmeq
              rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmeq
              exact hmeq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · have := hmod_inj (2 * r₁.1) (2 * r₂.1) (by omega) (by omega) (congr_arg Fin.val h)
              exact hne (Fin.ext (by omega))
            · have := hmod_inj (2 * r₁.1) (2 * r₂.1 + 1) (by omega) (by omega) (congr_arg Fin.val h)
              omega
            · have := hmod_inj (2 * r₁.1 + 1) (2 * r₂.1) (by omega) (by omega) (congr_arg Fin.val h)
              omega
            · have := hmod_inj (2 * r₁.1 + 1) (2 * r₂.1 + 1) (by omega) (by omega) (congr_arg Fin.val h)
              exact hne (Fin.ext (by omega))
          have hmatch := permanent_ge_prod_matching hA hdiag p hp_neq hp_disj
          have hnext_eq : ∀ r : Fin m, (p r).2 = next (p r).1 := by
            intro r; ext; dsimp [p, shift, next]
            rw [Nat.mod_add_mod, add_assoc]
          have hprod_eq : ∏ r : Fin m, (1 + ‖A (p r).1 (p r).2‖ ^ 2) =
              ∏ r : Fin m, (1 + e (shift s (2 * r.1))) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [hnext_eq r]
          rw [hprod_eq] at hmatch
          have h2m := one_add_pow_two_sub_one_mul_prod_le
            (fun r : Fin m => e (shift s (2 * r.1))) (fun r => he0 _) (fun r => he1 _)
          exact le_trans h2m hmatch
        -- Product of Q s over all s : Fin ℓ equals f^(2*m) ≥ f^ℓ, so ∃ s₀, f ≤ Q s₀!
        have hprodQ : ∏ s : Fin ℓ, Q s = f ^ (2 * m) := by
          calc
            ∏ s : Fin ℓ, Q s
                = ∏ r : Fin m, ∏ s : Fin ℓ, e (shift s (2 * r.1)) := Finset.prod_comm
            _ = ∏ r : Fin m, ∏ k : Fin ℓ, e k := by
                refine Finset.prod_congr rfl fun r _ => ?_
                have hinj : Function.Injective (fun s : Fin ℓ => shift s (2 * r.1)) := by
                  intro s₁ s₂ h
                  have hval : (s₁.1 + 2 * r.1) % ℓ = (s₂.1 + 2 * r.1) % ℓ := congr_arg Fin.val h
                  have hmeq : Nat.ModEq ℓ s₁.1 s₂.1 := Nat.ModEq.add_right_cancel' (2 * r.1) hval
                  change s₁.1 % ℓ = s₂.1 % ℓ at hmeq
                  rw [Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2] at hmeq
                  exact Fin.ext hmeq
                let bij : Fin ℓ ≃ Fin ℓ :=
                  Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
                exact Fintype.prod_equiv bij _ _ fun _ => rfl
            _ = ∏ _r : Fin m, f ^ 2 := by
                refine Finset.prod_congr rfl fun _ _ => hf_sq.symm
            _ = (f ^ 2) ^ m := by simp
            _ = f ^ (2 * m) := by rw [pow_mul]
        have hexists : ∃ s₀ : Fin ℓ, f ≤ Q s₀ := by
          by_contra hall
          push Not at hall
          have hlt_aux : ∀ (n : ℕ), 0 < n → ∀ (g : Fin n → ℝ),
              (∀ i, 0 ≤ g i) → (∀ i, g i < f) → ∏ i : Fin n, g i < f ^ n := by
            intro n hn
            induction n with
            | zero => omega
            | succ k ihk =>
              intro g hg0 hgf
              rw [Fin.prod_univ_succ, pow_succ']
              by_cases hk0 : k = 0
              · subst hk0; simp [hgf 0]
              · have hrec := ihk (by omega) (fun i => g i.succ) (fun i => hg0 i.succ) (fun i => hgf i.succ)
                have hprod_nn : 0 ≤ ∏ i : Fin k, g i.succ := Finset.prod_nonneg fun i _ => hg0 i.succ
                have hf_pos : 0 < f := lt_of_le_of_lt (hg0 0) (hgf 0)
                calc
                  g 0 * ∏ i : Fin k, g i.succ
                      ≤ f * ∏ i : Fin k, g i.succ := mul_le_mul_of_nonneg_right (le_of_lt (hgf 0)) hprod_nn
                  _ < f * f ^ k := mul_lt_mul_of_pos_left hrec hf_pos
          have hlt : ∏ s : Fin ℓ, Q s < f ^ ℓ := hlt_aux ℓ hℓpos Q hQ_nn hall
          rw [hprodQ] at hlt
          have hmono : f ^ ℓ ≤ f ^ (2 * m) := by
            have hk : ℓ = 2 * m + (ℓ - 2 * m) := by omega
            rw [hk, pow_add]
            have hle1 : f ^ (ℓ - 2 * m) ≤ 1 := by
              have := pow_le_pow_left₀ hf0 hf1 (ℓ - 2 * m)
              simpa using this
            nlinarith only [hle1, pow_nonneg hf0 (2 * m)]
          linarith
        rcases hexists with ⟨s₀, hs₀⟩
        have hb := hshift_bound s₀
        have hm_pow_r : (ℓ : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm_pow
        have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
          linarith
        nlinarith only [hb, hs₀, hm_pow_r, h2m_ge1, hf0]

/-! ### 4. Semiregular, Regular, and Abelian Transitive Subgroups Satisfy `HasPropertyP` -/

/-- Strong-induction bound for any power-free permutation `g` of order `k ≥ 2`:
    `1 + (|ι| - 1) * ‖permWeight A g‖ ≤ (permanent A).re`. -/
lemma permanent_ge_of_power_free_perm :
    ∀ (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      {A : Matrix ι ι ℂ}, A.PosSemidef → (∀ i, A i i = 1) →
      ∀ (g : Equiv.Perm ι) (k : ℕ), 2 ≤ k → g ^ k = 1 →
      (∀ t : ℕ, 0 < t → t < k → ∀ i : ι, (g ^ t) i ≠ i) →
      Fintype.card ι = N →
      1 + ((N : ℝ) - 1) * ‖permWeight A g‖ ≤ (permanent A).re := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro ι _ _ A hA hdiag g k hk hgk hfree hcard
    by_cases hN0 : N = 0
    · subst hN0
      have hm := marcus_permanent_ineq hA
      have hm1 : 1 ≤ (permanent A).re := by simpa [hdiag] using hm
      have hnn : 0 ≤ ‖permWeight A g‖ := norm_nonneg _
      norm_num; linarith
    · by_cases hN1 : N = 1
      · exfalso
        have hpos : 0 < Fintype.card ι := by omega
        rcases Fintype.card_pos_iff.mp hpos with ⟨i₀⟩
        have huniq : ∀ x : ι, x = i₀ := by
          intro x
          have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim x i₀
        have hfix : (g ^ 1) i₀ = i₀ := huniq _
        exact hfree 1 (by omega) (by omega) i₀ hfix
      · have hpos : 0 < Fintype.card ι := by omega
        rcases Fintype.card_pos_iff.mp hpos with ⟨i₀⟩
        -- Orbit S of i₀ under ⟨g⟩ has exact size k
        let orbitFun : Fin k → ι := fun t => (g ^ t.1) i₀
        have horb_inj : Function.Injective orbitFun := by
          intro a b hab
          by_contra hne
          have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by omega
          rcases hlt_or with hlt | hlt
          · have hstep : (g ^ (b.1 - a.1)) ((g ^ a.1) i₀) = (g ^ a.1) i₀ := by
              have hmul : (g ^ (b.1 - a.1) * g ^ a.1) i₀ = (g ^ b.1) i₀ := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
              simpa [orbitFun, Equiv.Perm.mul_apply, hab] using hmul
            exact hfree (b.1 - a.1) (by omega) (by omega) _ hstep
          · have hstep : (g ^ (a.1 - b.1)) ((g ^ b.1) i₀) = (g ^ b.1) i₀ := by
              have hmul : (g ^ (a.1 - b.1) * g ^ b.1) i₀ = (g ^ a.1) i₀ := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
              simpa [orbitFun, Equiv.Perm.mul_apply, hab] using hmul
            exact hfree (a.1 - b.1) (by omega) (by omega) _ hstep
        let S : Finset ι := Finset.univ.image orbitFun
        have hS_card : S.card = k := by
          rw [Finset.card_image_of_injective _ horb_inj, Finset.card_fin]
        have hS_step : ∀ t : Fin k,
            g (orbitFun t) = orbitFun ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          intro t
          dsimp [orbitFun]
          have h1 : g ((g ^ t.1) i₀) = (g ^ (t.1 + 1)) i₀ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [h1]
          by_cases ht : t.1 + 1 < k
          · simp [Nat.mod_eq_of_lt ht]
          · have heq : t.1 + 1 = k := by omega
            simp [heq, hgk]
        have hS_inv : ∀ x, x ∈ S → g x ∈ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          rw [hS_step t]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hS_inv_symm : ∀ x, x ∈ S → g⁻¹ x ∈ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          let t' : Fin k :=
            if ht0 : t.1 = 0 then ⟨k - 1, by omega⟩ else ⟨t.1 - 1, by omega⟩
          have hnext : g (orbitFun t') = orbitFun t := by
            rw [hS_step t']
            congr 1; ext; dsimp [t']
            split_ifs with ht0
            · simp only [ht0]
              rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
            · rw [Nat.sub_add_cancel (by omega : 1 ≤ t.1), Nat.mod_eq_of_lt t.2]
          have hinv : g⁻¹ (orbitFun t) = orbitFun t' := by
            rw [← hnext]
            exact g.symm_apply_apply _
          rw [hinv]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        -- Bijection Fin k ≃ {x // x ∈ S}
        let eS : Fin k ≃ {x // x ∈ S} :=
          Equiv.ofBijective (fun t => ⟨orbitFun t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
            ⟨fun a b h => horb_inj (congr_arg Subtype.val h),
             fun ⟨x, hx⟩ => by
               rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
               exact ⟨t, rfl⟩⟩
        -- Apply cycle_permanent_ge on A[S]
        let AS : Matrix {x // x ∈ S} {x // x ∈ S} ℂ := A.submatrix Subtype.val Subtype.val
        let AK : Matrix (Fin k) (Fin k) ℂ := AS.submatrix eS eS
        have hAK_cyc := cycle_permanent_ge hk ((hA.submatrix _).submatrix eS) (fun t => hdiag (eS t).1)
        have hAS_per : (permanent AS).re = (permanent AK).re :=
          congr_arg Complex.re (permanent_congr_equiv eS AS).symm
        let a : ℝ := ‖∏ x : {x // x ∈ S}, A x.1 (g x.1)‖
        have ha_eq : a = ‖∏ t : Fin k, AK t ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩‖ := by
          dsimp [a, AK, AS]
          congr 1
          calc
            (∏ x ∈ S.attach, A x.1 (g x.1))
                = ∏ x : {x // x ∈ S}, A x.1 (g x.1) := Finset.prod_congr (by ext x; simp) fun _ _ => rfl
            _ = ∏ t : Fin k, A (eS t).1 (g (eS t).1) :=
                (Fintype.prod_equiv eS (fun t => A (eS t).1 (g (eS t).1))
                  (fun x : {x // x ∈ S} => A x.1 (g x.1)) (fun _ => rfl)).symm
            _ = ∏ t : Fin k, A (eS t).1 (eS ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := by
                refine Finset.prod_congr rfl fun t _ => ?_
                change A (orbitFun t) (g (orbitFun t)) =
                  A (orbitFun t) (orbitFun ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
                rw [hS_step t]
        have ha0 : 0 ≤ a := norm_nonneg _
        have ha1 : a ≤ 1 := by
          dsimp [a]
          rw [norm_prod]
          have hfin : (∏ x : {x // x ∈ S}, ‖A x.1 (g x.1)‖) =
              ∏ t : Fin k, ‖A (eS t).1 (g (eS t).1)‖ := by
            have h1 := (Fintype.prod_equiv eS (fun t => ‖A (eS t).1 (g (eS t).1)‖)
              (fun x : {x // x ∈ S} => ‖A x.1 (g x.1)‖) (fun _ => rfl)).symm
            exact (Finset.prod_congr (by ext x; simp) fun _ _ => rfl).trans h1
          have hgoal : (∏ x : {x // x ∈ S}, ‖A x.1 (g x.1)‖) ≤ 1 := by
            rw [hfin]
            exact fin_prod_le_one _ (fun _ => norm_nonneg _)
              (fun _ => norm_entry_le_one_of_correlation hA hdiag _ _)
          exact (Finset.prod_congr (by ext x; simp) fun _ _ => rfl).trans_le hgoal
        have hAS_ge : 1 + ((k : ℝ) - 1) * a ≤ (permanent AS).re := by
          rw [hAS_per, ha_eq]; exact hAK_cyc
        -- Restrict g to Sᶜ
        have hSc_inv : ∀ x, x ∉ S → g x ∉ S := fun x hx hgx => by
          have : x = g⁻¹ (g x) := (g.symm_apply_apply x).symm
          rw [this] at hx
          exact hx (hS_inv_symm _ hgx)
        have hSc_inv_symm : ∀ x, x ∉ S → g⁻¹ x ∉ S := fun x hx hgx => by
          have : x = g (g⁻¹ x) := (g.apply_symm_apply x).symm
          rw [this] at hx
          exact hx (hS_inv _ hgx)
        let g' : Equiv.Perm {x // x ∉ S} :=
          { toFun := fun x => ⟨g x.1, hSc_inv x.1 x.2⟩
            invFun := fun x => ⟨g⁻¹ x.1, hSc_inv_symm x.1 x.2⟩
            left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
            right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1) }
        have hg'_pow : ∀ n : ℕ, ∀ x : {x // x ∉ S}, ((g' ^ n) x).1 = (g ^ n) x.1 := by
          intro n
          induction n with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
            change g (((g' ^ m) x).1) = g ((g ^ m) x.1)
            rw [ihm x]
        have hg'_k : g' ^ k = 1 := by
          apply Equiv.ext; intro x; apply Subtype.ext
          rw [hg'_pow k x, hgk]; rfl
        have hg'_free : ∀ t : ℕ, 0 < t → t < k → ∀ x : {x // x ∉ S}, (g' ^ t) x ≠ x := by
          intro t ht0 htk x hEq
          exact hfree t ht0 htk x.1 (by rw [← hg'_pow t x, hEq])
        -- Split permWeight A g = (∏ x ∈ S) * (∏ x ∉ S)
        let ASc : Matrix {x // x ∉ S} {x // x ∉ S} ℂ := A.submatrix Subtype.val Subtype.val
        let b : ℝ := ‖permWeight ASc g'‖
        have hb0 : 0 ≤ b := norm_nonneg _
        have hw_split : ‖permWeight A g‖ = a * b := by
          have hprod_split : permWeight A g =
              (∏ x : {x // x ∈ S}, A x.1 (g x.1)) * permWeight ASc g' := by
            unfold permWeight ASc
            rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i => i ∈ S)]
            congr 1
            · calc
                ∏ x ∈ Finset.univ.filter (fun i => i ∈ S), A x (g x)
                    = ∏ x ∈ S, A x (g x) := Finset.prod_congr (by ext x; simp) fun _ _ => rfl
                _ = ∏ x ∈ S.attach, A x.1 (g x.1) := (Finset.prod_attach S fun x => A x (g x)).symm
                _ = ∏ x : {x // x ∈ S}, A x.1 (g x.1) :=
                    Finset.prod_congr (by ext x; simp) fun _ _ => rfl
            · calc
                ∏ x ∈ Finset.univ.filter (fun i => i ∉ S), A x (g x)
                    = ∏ x ∈ Sᶜ, A x (g x) := Finset.prod_congr (by ext x; simp) fun _ _ => rfl
                _ = ∏ x ∈ Sᶜ.attach, A x.1 (g x.1) := (Finset.prod_attach Sᶜ fun x => A x (g x)).symm
                _ = ∏ x : {x // x ∉ S}, A x.1 (g x.1) := by
                    refine Finset.prod_bij (fun x _ => ⟨x.1, Finset.mem_compl.mp x.2⟩)
                      (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : {z // z ∉ S} → ι) h))
                      (fun y _ => ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_attach _ _, rfl⟩)
                      (fun _ _ => rfl)
          rw [hprod_split, norm_mul]
        -- Compute card of Sᶜ
        set N' : ℕ := Fintype.card {x // x ∉ S}
        have hN_sum : k + N' = N := by
          have h1 : S.card + Fintype.card {x // x ∉ S} = Fintype.card ι := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe]
            exact Nat.add_sub_of_le (Finset.card_le_univ S)
          omega
        have hlieb := lieb_block_permanent_finset hA S
        by_cases hN'0 : N' = 0
        · -- Single cycle covering all of ι: N = k, b = 1
          have hNk : N = k := by omega
          have hb1 : b = 1 := by
            have hempty : IsEmpty {x // x ∉ S} := Fintype.card_eq_zero_iff.mp hN'0
            simp [b, permWeight]
          have hSc1 : 1 ≤ (permanent ASc).re := by
            have hm := marcus_permanent_ineq (hA.submatrix (Subtype.val : {x // x ∉ S} → ι))
            simpa [ASc, hdiag] using hm
          rw [hw_split, hb1, mul_one, hNk]
          have hAS_nn : 0 ≤ 1 + ((k : ℝ) - 1) * a := by
            have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith only [hk_r, ha0]
          have hmul : (1 + ((k : ℝ) - 1) * a) * 1 ≤ (permanent AS).re * (permanent ASc).re :=
            mul_le_mul hAS_ge hSc1 (by norm_num) (le_trans hAS_nn hAS_ge)
          linarith
        · -- Multiple cycles: N' ≥ 2, apply strong IH on ASc
          have hN'2 : 2 ≤ N' := by
            by_contra hlt
            have hN'1 : N' = 1 := by omega
            have hpos' : 0 < Fintype.card {x // x ∉ S} := by omega
            rcases Fintype.card_pos_iff.mp hpos' with ⟨x₀⟩
            have hsub : Subsingleton {x // x ∉ S} :=
              Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact hg'_free 1 (by omega) (by omega) x₀ (Subsingleton.elim _ _)
          have hih := ih N' (by omega) (hA.submatrix (Subtype.val : {x // x ∉ S} → ι))
            (fun x => hdiag x.1) g' k hk hg'_k hg'_free rfl
          have hb1 : b ≤ 1 := by
            dsimp [b, permWeight, ASc]
            rw [norm_prod]
            let eSc : Fin N' ≃ {x // x ∉ S} := (Fintype.equivFin _).symm
            rw [← Fintype.prod_equiv eSc _ _ fun _ => rfl]
            exact fin_prod_le_one _ (fun _ => norm_nonneg _)
              (fun _ => norm_entry_le_one_of_correlation hA hdiag _ _)
          have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hN'_r : (2 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'2
          have hN_r : (N : ℝ) = (k : ℝ) + (N' : ℝ) := by exact_mod_cast hN_sum.symm
          have hAS_nn : 0 ≤ 1 + ((k : ℝ) - 1) * a := by nlinarith only [hk_r, ha0]
          have hSc_nn : 0 ≤ 1 + ((N' : ℝ) - 1) * b := by nlinarith only [hN'_r, hb0]
          have hmul : (1 + ((k : ℝ) - 1) * a) * (1 + ((N' : ℝ) - 1) * b) ≤
              (permanent AS).re * (permanent ASc).re :=
            mul_le_mul hAS_ge hih hSc_nn (le_trans hAS_nn hAS_ge)
          have halg : 1 + ((k : ℝ) + (N' : ℝ) - 1) * (a * b) ≤
              (1 + ((k : ℝ) - 1) * a) * (1 + ((N' : ℝ) - 1) * b) := by
            have h1 := mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 1) (mul_nonneg ha0 (sub_nonneg.mpr hb1))
            have h2 := mul_nonneg (by linarith : 0 ≤ (N' : ℝ) - 1) (mul_nonneg (sub_nonneg.mpr ha1) hb0)
            have h3 := mul_nonneg (by nlinarith only [hk_r, hN'_r] : 0 ≤ ((k : ℝ) - 1) * ((N' : ℝ) - 1) - 1) (mul_nonneg ha0 hb0)
            linarith only [h1, h2, h3]
          rw [hw_split, hN_r]
          exact le_trans halg (le_trans hmul hlieb)

/-- Every semiregular permutation subgroup `H ≤ S_ι` (every nonidentity `g ∈ H` is fixed-point-free)
    satisfies `HasPropertyP H`. In particular, every regular subgroup satisfies `HasPropertyP H`. -/
theorem hasPropertyP_semiregular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι))
    (hfree : ∀ g ∈ H, g ≠ 1 → ∀ i : ι, g i ≠ i) :
    HasPropertyP H := by
  apply hasPropertyP_of_correlation
  intro A hA hdiag
  apply posSemidef_of_abs_row_sum H hA
  by_cases hcard : Fintype.card ι ≤ 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have h1 : ∀ g : H, g = 1 := fun g => Subtype.ext (Subsingleton.elim g.1 1)
    have huniv : (Finset.univ : Finset H) = {1} := by ext g; simp [h1 g]
    rw [huniv, Finset.sum_singleton]
    have hm := marcus_permanent_ineq hA
    have hperm1 : ‖permWeight A (1 : Equiv.Perm ι)‖ = 1 := by simp [permWeight, hdiag]
    simpa [hdiag, hperm1] using hm
  · have hN2 : 2 ≤ Fintype.card ι := by omega
    have hpos : 0 < Fintype.card ι := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨i₀⟩
    -- Injectivity of h ↦ h.1 i₀ gives |H| ≤ |ι|
    have hH_le : Fintype.card H ≤ Fintype.card ι := by
      refine Fintype.card_le_of_injective (fun h : H => h.1 i₀) ?_
      intro h₁ h₂ heq
      by_contra hne
      have hmem : (h₂⁻¹ * h₁).1 ∈ H := (h₂⁻¹ * h₁).2
      have hne1 : (h₂⁻¹ * h₁).1 ≠ 1 := by
        intro h1
        apply hne
        have : h₂⁻¹ * h₁ = 1 := Subtype.ext h1
        exact (inv_mul_eq_one.mp this).symm
      have hfix : (h₂⁻¹ * h₁).1 i₀ = i₀ := by
        dsimp at heq
        change h₂.1⁻¹ (h₁.1 i₀) = i₀
        rw [heq]
        exact h₂.1.symm_apply_apply i₀
      exact hfree _ hmem hne1 i₀ hfix
    -- Bound each nonidentity g ∈ H
    have hbound_ne : ∀ g : H, g ≠ 1 →
        ((Fintype.card ι : ℝ) - 1) * ‖permWeight A g.1‖ ≤ (permanent A).re - 1 := by
      intro g hg
      have hg1 : g.1 ≠ 1 := fun h => hg (Subtype.ext h)
      set k := orderOf g.1
      have hk_pos : 0 < k := orderOf_pos g.1
      have hk_ne1 : k ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      have hk2 : 2 ≤ k := by omega
      have hgk : g.1 ^ k = 1 := pow_orderOf_eq_one g.1
      have hpf : ∀ t : ℕ, 0 < t → t < k → ∀ i : ι, (g.1 ^ t) i ≠ i := by
        intro t ht0 htk i
        have hmem : g.1 ^ t ∈ H := H.pow_mem g.2 t
        have hne1 : g.1 ^ t ≠ 1 := by
          intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          have hle := Nat.le_of_dvd ht0 hdvd
          omega
        exact hfree _ hmem hne1 i
      have hstep := permanent_ge_of_power_free_perm (Fintype.card ι) hA hdiag g.1 k hk2 hgk hpf rfl
      linarith
    -- Sum over H = {1} ∪ (H \ {1})
    have hsplit : ∑ g : H, ‖permWeight A g.1‖ =
        1 + ∑ g ∈ Finset.univ.erase (1 : H), ‖permWeight A g.1‖ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H))]
      have h1 : ‖permWeight A (1 : Equiv.Perm ι)‖ = 1 := by simp [permWeight, hdiag]
      rw [Subgroup.coe_one, h1]
    have hsum_ne : ((Fintype.card ι : ℝ) - 1) *
        ∑ g ∈ Finset.univ.erase (1 : H), ‖permWeight A g.1‖ ≤
        ((Fintype.card H : ℝ) - 1) * ((permanent A).re - 1) := by
      rw [Finset.mul_sum]
      calc
        ∑ g ∈ Finset.univ.erase (1 : H), ((Fintype.card ι : ℝ) - 1) * ‖permWeight A g.1‖
            ≤ ∑ _g ∈ Finset.univ.erase (1 : H), ((permanent A).re - 1) := by
              refine Finset.sum_le_sum fun g hg => hbound_ne g (Finset.ne_of_mem_erase hg)
        _ = ((Finset.univ.erase (1 : H)).card : ℝ) * ((permanent A).re - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card H : ℝ) - 1) * ((permanent A).re - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos
              rw [Nat.cast_sub hH1, Nat.cast_one]
    have hper1 : 0 ≤ (permanent A).re - 1 := by
      have hm := marcus_permanent_ineq hA
      have hm1 : 1 ≤ (permanent A).re := by simpa [hdiag] using hm
      linarith
    have hH_le_r : (Fintype.card H : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hH_le
    have hN_sub_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN2
      linarith
    have hle_mul : ((Fintype.card ι : ℝ) - 1) *
        ∑ g ∈ Finset.univ.erase (1 : H), ‖permWeight A g.1‖ ≤
        ((Fintype.card ι : ℝ) - 1) * ((permanent A).re - 1) :=
      le_trans hsum_ne (mul_le_mul_of_nonneg_right (by linarith) hper1)
    have hsum_le : ∑ g ∈ Finset.univ.erase (1 : H), ‖permWeight A g.1‖ ≤ (permanent A).re - 1 :=
      le_of_mul_le_mul_left hle_mul hN_sub_pos
    linarith

/-- Every abelian transitive permutation subgroup `H ≤ S_ι` is regular (hence semiregular)
    and therefore satisfies `HasPropertyP H`. -/
theorem hasPropertyP_abelian_transitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Equiv.Perm ι))
    (hab : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (htrans : ∀ i j : ι, ∃ h ∈ H, h i = j) :
    HasPropertyP H := by
  apply hasPropertyP_semiregular H
  intro g hg hne i hgi
  apply hne
  apply Equiv.ext; intro j
  rcases htrans i j with ⟨h, hh, rfl⟩
  have hcomm : g (h i) = h (g i) := by
    have := Equiv.congr_fun (hab g hg h hh) i
    simpa [Equiv.Perm.mul_apply] using this
  rw [hcomm, hgi]
  rfl

end LiebSolvable
end
