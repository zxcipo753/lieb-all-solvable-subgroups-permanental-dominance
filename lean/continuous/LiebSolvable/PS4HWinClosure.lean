module

public import LiebSolvable.PS4HWinPiece1
public import LiebSolvable.PS4HWinPiece3a
public import LiebSolvable.PS4HWinCertInteriorA
public import LiebSolvable.PS4HWinCertKrem
public import LiebSolvable.FrameInductionClosure
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-!
# PS4HWinClosure: Complete Zero-Lavi Closure of `P(S_4)` on the Singular Window `W_4`

Combines the four blind-refereed pieces covering the entire singular correlation window
`W_4 = {E ∈ ℂ^{4×4} : E ⪰ 0, E_{ii} = 1, det(E) = 0, 2 < λ_max(E) < 3}`:
- **Piece 1** (`PS4HWinPiece1`): `min(cut01, cut02, cut03) ≤ 1/5` (computer-free algebra).
- **Piece 2** (`PS4HWinCertInteriorA`): `min_i vdeg(E, i) ≥ 1/5` and `min cut ≥ 1/5`
  (exact-integer `G48`-averaged SOS certificate, pure-kernel checked).
- **Piece 3a** (`PS4HWinPiece3a`): `vdeg(E, 0) = min_i vdeg(E, i) ≤ 1/5`, `min cut ≥ 1/5`,
  and `6 r₀ tr(N(G)) < det(N(G)|1^⊥)` (computer-free Fock-space Schur theorem).
- **Piece 3b** (`PS4HWinCertKrem`): `vdeg(E, 0) = min_i vdeg(E, i) ≤ 1/5`, `min cut ≥ 1/5`,
  and `6 r₀ tr(N(G)) ≥ det(N(G)|1^⊥)` (exact-integer `G12`-averaged SOS certificate,
  pure-kernel checked).

Discharges the sole remaining hypothesis `hwin` of `hasPropertyP_S4_of_std31_window`, yielding
unconditional `theorem hasPropertyP_S4 : HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 4)))`
and its immediate subgroup and wreath-product corollaries.
-/

private lemma vdeg_submatrix_perm (E : MatN 4) (σ : PermN 4) (i : Fin 4) :
    vdeg (E.submatrix σ σ) i = vdeg E (σ i) := by
  unfold vdeg
  exact Finset.sum_equiv σ (fun j => by simp [σ.injective.eq_iff]) (fun _ _ => rfl)

private lemma cut01_submatrix_perm_mem {E : MatN 4} (hH : E.IsHermitian) (σ : PermN 4) :
    cut01 (E.submatrix σ σ) = cut01 E ∨
    cut01 (E.submatrix σ σ) = cut02 E ∨
    cut01 (E.submatrix σ σ) = cut03 E := by
  have hnorm_symm : ∀ a b : Fin 4, ‖E a b‖ = ‖E b a‖ := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    have hba : E b a = star (E a b) := by simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hba, norm_star]
  have hsq_symm : ∀ a b : Fin 4, ‖E a b‖ ^ 2 = ‖E b a‖ ^ 2 := fun a b => by rw [hnorm_symm]
  have hcanon : ∀ a b : Fin 4, ‖E a b‖ ^ 2 =
      if a.val ≤ b.val then ‖E a b‖ ^ 2 else ‖E b a‖ ^ 2 := fun a b => by
    split_ifs <;> [rfl; exact hsq_symm a b]
  have hc1 : cut01 E = ‖E 0 2‖ ^ 2 + ‖E 0 3‖ ^ 2 + ‖E 1 2‖ ^ 2 + ‖E 1 3‖ ^ 2 := rfl
  have hc2 : cut02 E = ‖E 0 1‖ ^ 2 + ‖E 0 3‖ ^ 2 + ‖E 1 2‖ ^ 2 + ‖E 2 3‖ ^ 2 := by
    simp only [cut02, cut22, hsq_symm 2 1]
  have hc3 : cut03 E = ‖E 0 1‖ ^ 2 + ‖E 0 2‖ ^ 2 + ‖E 1 3‖ ^ 2 + ‖E 2 3‖ ^ 2 := by
    simp only [cut03, cut22, hsq_symm 3 1, hsq_symm 3 2]
  have fin4_c : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by
    fin_cases x <;> simp
  have hcut : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut01 E ∨
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut02 E ∨
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut03 E := by
    intro a b c d hab hac had hbc hbd hcd
    rw [hcanon a c, hcanon a d, hcanon b c, hcanon b d]
    rcases fin4_c a with rfl | rfl | rfl | rfl <;>
    rcases fin4_c b with rfl | rfl | rfl | rfl <;>
    rcases fin4_c c with rfl | rfl | rfl | rfl <;>
    rcases fin4_c d with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; first | exact hab rfl | exact hac rfl | exact had rfl |
          exact hbc rfl | exact hbd rfl | exact hcd rfl)
      | (left; rw [hc1]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; (try ring); done)
      | (right; left; rw [hc2]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; (try ring); done)
      | (right; right; rw [hc3]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; try ring)
  simp only [cut01, cut22, Matrix.submatrix_apply]
  exact hcut (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

private lemma cut_ge_submatrix {E : MatN 4} (hH : E.IsHermitian)
    (hc1 : 1 / 5 ≤ cut01 E) (hc2 : 1 / 5 ≤ cut02 E) (hc3 : 1 / 5 ≤ cut03 E) (σ : PermN 4) :
    1 / 5 ≤ cut01 (E.submatrix σ σ) ∧
    1 / 5 ≤ cut02 (E.submatrix σ σ) ∧
    1 / 5 ≤ cut03 (E.submatrix σ σ) := by
  have h1 : 1 / 5 ≤ cut01 (E.submatrix σ σ) := by
    rcases cut01_submatrix_perm_mem hH σ with h | h | h <;> rw [h] <;> assumption
  have h2 : 1 / 5 ≤ cut02 (E.submatrix σ σ) := by
    let τ : PermN 4 := σ * Equiv.swap 1 2
    have heq : cut02 (E.submatrix σ σ) = cut01 (E.submatrix τ τ) := by
      have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have h1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have h2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      simp only [cut01, cut02, cut22, τ, Matrix.submatrix_apply, Equiv.Perm.mul_apply,
        h0, h1', h2', h3]
    rw [heq]
    rcases cut01_submatrix_perm_mem hH τ with h | h | h <;> rw [h] <;> assumption
  have h3 : 1 / 5 ≤ cut03 (E.submatrix σ σ) := by
    let τ : PermN 4 := σ * Equiv.swap 1 3
    have heq : cut03 (E.submatrix σ σ) = cut01 (E.submatrix τ τ) := by
      have h0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
      have h1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
      have h2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
      have h3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
      simp only [cut01, cut03, cut22, τ, Matrix.submatrix_apply, Equiv.Perm.mul_apply,
        h0, h1', h2', h3]
      ring
    rw [heq]
    rcases cut01_submatrix_perm_mem hH τ with h | h | h <;> rw [h] <;> assumption
  exact ⟨h1, h2, h3⟩

/-- **Complete Window Theorem (`hwin`)**: For every singular `4×4` correlation matrix
    `E ∈ W_4` with `2 < λ_max(E) < 3`, the `(3,1)` Fourier block deficit is PSD. -/
theorem std31_window_posSemidef
    (E : Matrix (Fin 4) (Fin 4) ℂ) (hE : E.PosSemidef)
    (hdiag : ∀ i, E i i = 1) (hdet : E.det = 0)
    (hgt2 : ∃ i, (2 : ℝ) < hE.isHermitian.eigenvalues i)
    (hlt3 : ∀ i, hE.isHermitian.eigenvalues i < (3 : ℝ)) :
    (permanent E • 1 - fourierBlock std31Rep E).PosSemidef := by
  have hW : IsW4 E := ⟨hE, hdiag, hdet, hgt2, hlt3⟩
  by_cases hcut : cut01 E ≤ 1 / 5 ∨ cut02 E ≤ 1 / 5 ∨ cut03 E ≤ 1 / 5
  · exact std31_deficit_posSemidef_of_coordDeficit (piece1_coordDeficit_posSemidef hW hcut)
  · push Not at hcut
    obtain ⟨hc1', hc2', hc3'⟩ := hcut
    have hc1 : 1 / 5 ≤ cut01 E := le_of_lt hc1'
    have hc2 : 1 / 5 ≤ cut02 E := le_of_lt hc2'
    have hc3 : 1 / 5 ≤ cut03 E := le_of_lt hc3'
    by_cases hv : ∀ i : Fin 4, 1 / 5 ≤ vdeg E i
    · exact piece2_interiorA_posSemidef hW hv hc1 hc2 hc3
    · push Not at hv
      obtain ⟨i1, hi1⟩ := hv
      obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
        (fun i => vdeg E i) Finset.univ_nonempty
      have hi0_le : vdeg E i0 ≤ 1 / 5 := le_trans (hi0_min i1 (Finset.mem_univ _)) (le_of_lt hi1)
      -- Permute the minimum-degree vertex `i0` to index `0`
      let σ : PermN 4 := Equiv.swap 0 i0
      let E' : MatN 4 := E.submatrix σ σ
      have hW' : IsW4 E' := hW.submatrix σ
      have hr0' : vdeg E' 0 ≤ 1 / 5 := by
        rw [vdeg_submatrix_perm]; simpa [σ] using hi0_le
      have hmin' : ∀ i : Fin 4, vdeg E' 0 ≤ vdeg E' i := by
        intro i
        rw [vdeg_submatrix_perm, vdeg_submatrix_perm]
        simpa [σ] using hi0_min (σ i) (Finset.mem_univ _)
      have ⟨hc1'', hc2'', hc3''⟩ := cut_ge_submatrix hE.isHermitian hc1 hc2 hc3 σ
      let G' : MatN 3 := E'.submatrix Fin.succ Fin.succ
      have hG' : G'.PosSemidef := hW'.psd.submatrix Fin.succ
      have hr0_nn : 0 ≤ vdeg E' 0 := by
        unfold vdeg; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr0_eq : vdeg E' 0 = ‖E' 0 1‖ ^ 2 + ‖E' 0 2‖ ^ 2 + ‖E' 0 3‖ ^ 2 := by
        unfold vdeg
        rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
        simp [add_assoc]
      have hD' : (permanent E' • 1 - fourierBlock std31Rep E').PosSemidef := by
        rcases piece3_spectral_dichotomy hG' hr0_nn with hgrem | hspec
        · exact piece3b_krem_posSemidef hW' hr0' hmin' hc1'' hc2'' hc3'' hgrem
        · rw [hr0_eq] at hspec
          exact std31_deficit_posSemidef_of_coordDeficit
            (piece3a_coordDeficit_posSemidef hW'.psd hW'.diag_one hspec)
      have hN' : (coordDeficit 4 E').PosSemidef := coordDeficit_posSemidef_of_std31 hD'
      rw [show E' = E.submatrix σ σ from rfl, coordDeficit_submatrix] at hN'
      have hN : (coordDeficit 4 E).PosSemidef := by
        have hback : coordDeficit 4 E =
            ((coordDeficit 4 E).submatrix σ σ).submatrix σ.symm σ.symm := by
          ext i j; simp
        rw [hback]
        exact hN'.submatrix σ.symm
      exact std31_deficit_posSemidef_of_coordDeficit hN

/-- **Unconditional `P(S_4)`**: Complete zero-Lavi permanental dominance for the full
    symmetric group `S_4` on all complex Hermitian PSD matrices. -/
theorem hasPropertyP_S4 : HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 4))) :=
  hasPropertyP_S4_of_std31_window std31_window_posSemidef

/-- **Unconditional `P(A_4)`**: Alternating group `A_4 ≤ S_4` inherits Property (P). -/
theorem hasPropertyP_A4 : HasPropertyP (alternatingGroup (Fin 4)) :=
  hasPropertyP_of_le (le_top : alternatingGroup (Fin 4) ≤ ⊤) hasPropertyP_S4

/-- **Unconditional `P(S_4 ≀ S_2)`**: Wreath product over `S_2` via Frame-Operator Induction. -/
theorem hasPropertyP_S4_wreath_S2 :
    HasPropertyP (wreathSubgroup (⊤ : Subgroup (Equiv.Perm (Fin 4))) 2) :=
  hasPropertyP_wreath_S2 (by omega) ⊤ hasPropertyP_S4

/-- **Unconditional `P(S_4 ≀ S_3)`**: Wreath product over `S_3` via Frame-Operator Induction. -/
theorem hasPropertyP_S4_wreath_S3 :
    HasPropertyP (wreathSubgroup (⊤ : Subgroup (Equiv.Perm (Fin 4))) 3) :=
  hasPropertyP_wreath_S3 (by omega) ⊤ hasPropertyP_S4

/-- **Unconditional `P(S_4 ≀ S_4)`**: Wreath product over `S_4` via Frame-Operator Induction. -/
theorem hasPropertyP_S4_wreath_S4 :
    HasPropertyP (wreathSubgroup (⊤ : Subgroup (Equiv.Perm (Fin 4))) 4) :=
  hasPropertyP_wreath_S4 (by omega) ⊤ hasPropertyP_S4

/-- **Unconditional `P(S_3 ≀ S_4)`**: Wreath product `S_3 ≀ S_4` via Frame-Operator Induction. -/
theorem hasPropertyP_S3_wreath_S4 :
    HasPropertyP (wreathSubgroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) 4) :=
  hasPropertyP_wreath_S4 (by omega) ⊤ hasPropertyP_S3

end LiebSolvable
end
