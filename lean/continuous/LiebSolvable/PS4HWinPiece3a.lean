module

public import LiebSolvable.PS4HWinCommon

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-!
# PS4HWinPiece3a: Computer-Free Fock-Space Proof on the Singleton Collar (`Piece 3a`)

Establishes:
1. `piece3a_coordDeficit_posSemidef`: For any `4×4` complex Hermitian PSD correlation matrix `E`
   with `G = E[{1,2,3}]` and `r₀ = |E₀₁|² + |E₀₂|² + |E₀₃|²`, if
   `w* N(G) w ≥ 6 r₀ ‖w‖²` for every `w ⊥ 1₃`, then `N(E) ⪰ 0`.
2. `piece3_spectral_dichotomy`: For any `3×3` complex Hermitian PSD correlation matrix `G` and
   `r₀ ≥ 0`, either `6 r₀ tr(N(G)) - 3 det(N(G)_{01}) ≥ 0` (routing to Piece 3b `K_rem`) or
   `w* N(G) w ≥ 6 r₀ ‖w‖²` for all `w ⊥ 1₃` (routing to Piece 3a).
-/

/-- Explicit list of all 6 permutations of `Fin 3`. -/
private def s3List : List (PermN 3) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1]

private lemma s3List_nodup : s3List.Nodup := by decide

private lemma sum_perm3 {M : Type*} [AddCommMonoid M] (f : PermN 3 → M) :
    ∑ g : PermN 3, f g = (s3List.map f).sum := by
  have huniv : (Finset.univ : Finset (PermN 3)) = s3List.toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup s3List_nodup]
    decide
  rw [huniv, List.sum_toFinset _ s3List_nodup]

/-- Explicit list of all 24 permutations of `Fin 4`. -/
private def s4List : List (PermN 4) :=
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

private lemma s4List_nodup : s4List.Nodup := by decide

private lemma sum_perm4 {M : Type*} [AddCommMonoid M] (f : PermN 4 → M) :
    ∑ g : PermN 4, f g = (s4List.map f).sum := by
  have huniv : (Finset.univ : Finset (PermN 4)) = s4List.toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup s4List_nodup]
    decide
  rw [huniv, List.sum_toFinset _ s4List_nodup]

private lemma star_mul_eq_norm_sq_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_eq_norm_sq_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_eq_norm_sq_c]

/-- Standard Euclidean inner product on `Fin 4 × Fin 4 → ℂ` (conjugate-linear in first arg). -/
private def ip44 (X Y : Fin 4 × Fin 4 → ℂ) : ℂ :=
  ∑ p : Fin 4 × Fin 4, star (X p) * Y p

private lemma ip44_self_eq_real (X : Fin 4 × Fin 4 → ℂ) :
    ip44 X X = ((∑ p : Fin 4 × Fin 4, ‖X p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ip44, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => star_mul_eq_norm_sq_c (X p)

private lemma ip44_self_re_nonneg (X : Fin 4 × Fin 4 → ℂ) : 0 ≤ (ip44 X X).re := by
  rw [ip44_self_eq_real, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma ip44_sub (X Y : Fin 4 × Fin 4 → ℂ) :
    ip44 (fun p => X p - Y p) (fun p => X p - Y p) =
      ip44 X X - ip44 X Y - ip44 Y X + ip44 Y Y := by
  simp only [ip44, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma ip44_sum_smul_bound (w : Fin 3 → ℂ) (V : Fin 3 → Fin 4 × Fin 4 → ℂ) :
    (ip44 (fun p => ∑ i : Fin 3, w i * V i p) (fun p => ∑ i : Fin 3, w i * V i p)).re ≤
      (∑ i : Fin 3, ‖w i‖ ^ 2) * (∑ i : Fin 3, (ip44 (V i) (V i)).re) := by
  rw [ip44_self_eq_real, Complex.ofReal_re]
  have hterm : ∀ p : Fin 4 × Fin 4,
      ‖∑ i : Fin 3, w i * V i p‖ ^ 2 ≤ (∑ i : Fin 3, ‖w i‖ ^ 2) * (∑ i : Fin 3, ‖V i p‖ ^ 2) := by
    intro p
    have htri : ‖∑ i : Fin 3, w i * V i p‖ ≤ ∑ i : Fin 3, ‖w i‖ * ‖V i p‖ := by
      calc
        ‖∑ i : Fin 3, w i * V i p‖ ≤ ∑ i : Fin 3, ‖w i * V i p‖ := norm_sum_le _ _
        _ = ∑ i : Fin 3, ‖w i‖ * ‖V i p‖ := by simp_rw [norm_mul]
    have hsq : ‖∑ i : Fin 3, w i * V i p‖ ^ 2 ≤ (∑ i : Fin 3, ‖w i‖ * ‖V i p‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ i : Fin 3, w i * V i p)]
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖V i p‖))
  calc
    ∑ p : Fin 4 × Fin 4, ‖∑ i : Fin 3, w i * V i p‖ ^ 2
        ≤ ∑ p : Fin 4 × Fin 4, (∑ i : Fin 3, ‖w i‖ ^ 2) * (∑ i : Fin 3, ‖V i p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => hterm p
    _ = (∑ i : Fin 3, ‖w i‖ ^ 2) * ∑ p : Fin 4 × Fin 4, ∑ i : Fin 3, ‖V i p‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (∑ i : Fin 3, ‖w i‖ ^ 2) * ∑ i : Fin 3, (ip44 (V i) (V i)).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ip44_self_eq_real, Complex.ofReal_re]

private lemma ip44_prod_pair (a b c d : Fin 4 → ℂ) :
    ip44 (fun p => a p.1 * b p.2) (fun p => c p.1 * d p.2) =
      (∑ α : Fin 4, star (a α) * c α) * (∑ β : Fin 4, star (b β) * d β) := by
  simp only [ip44, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => by ring

/-- Complementary pair indices in `{1, 2, 3}` (as `Fin 3` indices shifted by `+1`). -/
private def compA3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def compB3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

private def fockIpT (E : MatN 4) (i l : Fin 3) : ℂ :=
  star (E 0 i.succ) * E 0 l.succ *
    (E (compA3 i).succ (compA3 l).succ * E (compB3 i).succ (compB3 l).succ +
     E (compA3 i).succ (compB3 l).succ * E (compB3 i).succ (compA3 l).succ)

private def fockIpB (E : MatN 4) (i l : Fin 3) : ℂ :=
  E i.succ l.succ *
    (star (E 0 (compA3 i).succ) * E 0 (compA3 l).succ * E (compB3 i).succ (compB3 l).succ +
     star (E 0 (compA3 i).succ) * E 0 (compB3 l).succ * E (compB3 i).succ (compA3 l).succ +
     star (E 0 (compB3 i).succ) * E 0 (compA3 l).succ * E (compA3 i).succ (compB3 l).succ +
     star (E 0 (compB3 i).succ) * E 0 (compB3 l).succ * E (compA3 i).succ (compA3 l).succ)

private lemma fock_H00 {E : MatN 4} (hHerm : E.IsHermitian) (hd : ∀ i, E i i = 1) :
    (coordDeficit 4 E).map star 0 0 = ∑ i : Fin 3, ∑ l : Fin 3, fockIpT E i l := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hHerm.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hper4 : permanent E = (s4List.map (permWeight E)).sum := by
    rw [← sum_permWeight_eq_permanent, sum_perm4]
  have hcf4 : coordFourier 4 E 0 0 =
      (s4List.map fun g => if g 0 = 0 then permWeight E g else 0).sum := by
    rw [coordFourier_apply, sum_perm4]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Matrix.map_apply, coordDeficit, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, hper4, hcf4, Fin.sum_univ_three, fockIpT,
    compA3, compB3, hs0, hs1, hs2, s4List, permWeight, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, star_add, star_sub, star_mul',
    star_zero, star_one, hst, hd]
  ring

private lemma fock_Hi0 {E : MatN 4} (hHerm : E.IsHermitian) (hd : ∀ i, E i i = 1) (i : Fin 3) :
    (coordDeficit 4 E).map star i.succ 0 = -(∑ l : Fin 3, fockIpT E i l) := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hHerm.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hcf4 : ∀ a b : Fin 4, coordFourier 4 E a b =
      (s4List.map fun g => if g b = a then permWeight E g else 0).sum := fun a b => by
    rw [coordFourier_apply, sum_perm4]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
  · simp only [Matrix.map_apply, coordDeficit, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hcf4, Fin.sum_univ_three, fockIpT, compA3, compB3,
      hs0, hs1, hs2, s4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, star_add, star_sub, star_mul', star_zero, star_one,
      hst, hd]
    ring

private lemma fock_H0l {E : MatN 4} (hHerm : E.IsHermitian) (hd : ∀ i, E i i = 1) (l : Fin 3) :
    (coordDeficit 4 E).map star 0 l.succ = -(∑ i : Fin 3, fockIpT E i l) := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hHerm.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hcf4 : ∀ a b : Fin 4, coordFourier 4 E a b =
      (s4List.map fun g => if g b = a then permWeight E g else 0).sum := fun a b => by
    rw [coordFourier_apply, sum_perm4]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  rcases hl with rfl | rfl | rfl <;>
  · simp only [Matrix.map_apply, coordDeficit, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hcf4, Fin.sum_univ_three, fockIpT, compA3, compB3,
      hs0, hs1, hs2, s4List, permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, star_add, star_sub, star_mul', star_zero, star_one,
      hst, hd]
    ring

set_option maxHeartbeats 800000 in
private lemma fock_Hil {E : MatN 4} (hHerm : E.IsHermitian) (hd : ∀ i, E i i = 1) (i l : Fin 3) :
    (coordDeficit 4 E).map star i.succ l.succ =
      (coordDeficit 3 (E.submatrix Fin.succ Fin.succ)).map star i l +
      (if i = l then ∑ a : Fin 3, ∑ b : Fin 3, fockIpT E a b else 0) -
      fockIpB E i l := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hHerm.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hper4 : permanent E = (s4List.map (permWeight E)).sum := by
    rw [← sum_permWeight_eq_permanent, sum_perm4]
  have hper3 : permanent (E.submatrix Fin.succ Fin.succ) =
      (s3List.map (permWeight (E.submatrix Fin.succ Fin.succ))).sum := by
    rw [← sum_permWeight_eq_permanent, sum_perm3]
  have hcf4 : ∀ a b : Fin 4, coordFourier 4 E a b =
      (s4List.map fun g => if g b = a then permWeight E g else 0).sum := fun a b => by
    rw [coordFourier_apply, sum_perm4]
  have hcf3 : ∀ a b : Fin 3, coordFourier 3 (E.submatrix Fin.succ Fin.succ) a b =
      (s3List.map fun g => if g b = a then permWeight (E.submatrix Fin.succ Fin.succ) g else 0).sum := fun a b => by
    rw [coordFourier_apply, sum_perm3]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
  · simp only [Matrix.map_apply, coordDeficit, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.submatrix_apply, smul_eq_mul, hper4, hcf4, hper3, hcf3,
      Fin.sum_univ_three, fockIpT, fockIpB, compA3, compB3, hs0, hs1, hs2, s4List, s3List,
      permWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      Fin.prod_univ_three, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, star_add, star_sub, star_mul', star_zero, star_one,
      hst, hd]
    ring

/-- **Piece 3a**: Computer-free Fock-space Schur theorem on the singleton collar. -/
theorem piece3a_coordDeficit_posSemidef {E : MatN 4} (hE : E.PosSemidef)
    (hd : ∀ i, E i i = 1)
    (hspec : ∀ w : Fin 3 → ℂ, w 0 + w 1 + w 2 = 0 →
      (6 * (‖E 0 1‖ ^ 2 + ‖E 0 2‖ ^ 2 + ‖E 0 3‖ ^ 2)) * (∑ i : Fin 3, ‖w i‖ ^ 2) ≤
        (star w ⬝ᵥ (coordDeficit 3 (E.submatrix Fin.succ Fin.succ) *ᵥ w)).re) :
    (coordDeficit 4 E).PosSemidef := by
  let G : MatN 3 := E.submatrix Fin.succ Fin.succ
  let H : MatN 4 := (coordDeficit 4 E).map star
  rw [← posSemidef_map_star_iff (coordDeficit 4 E)]
  change H.PosSemidef
  have hH_herm : H.IsHermitian := by
    have hN := coordDeficit_isHermitian hE.isHermitian
    ext i j
    have hij := congr_fun (congr_fun hN.eq i) j
    simp only [H, Matrix.conjTranspose_apply, Matrix.map_apply] at hij ⊢
    exact congrArg star hij
  rcases exists_gram_vecs hE with ⟨u, hu⟩
  have hE_eq : ∀ a b : Fin 4, E a b = ∑ α : Fin 4, star (u a α) * u b α := fun a b => by
    simpa [gramMatrix] using congr_fun (congr_fun hu a) b
  let γ : Fin 3 → ℂ := fun i => E 0 i.succ
  let T : Fin 3 → Fin 4 × Fin 4 → ℂ := fun i p =>
    γ i * (u (compA3 i).succ p.1 * u (compB3 i).succ p.2 +
           u (compB3 i).succ p.1 * u (compA3 i).succ p.2)
  let V0 : Fin 4 × Fin 4 → ℂ := fun p => ∑ i : Fin 3, T i p
  let B : Fin 3 → Fin 4 × Fin 4 → ℂ := fun i p =>
    u i.succ p.1 * (γ (compA3 i) * u (compB3 i).succ p.2 +
                    γ (compB3 i) * u (compA3 i).succ p.2)
  have h_ipT : ∀ i l : Fin 3, ip44 (T i) (T l) = 2 * fockIpT E i l := by
    intro i l
    have hsplit : ∀ p : Fin 4 × Fin 4,
        star (T i p) * T l p =
          star (γ i) * γ l *
            (star (u (compA3 i).succ p.1 * u (compB3 i).succ p.2) *
               (u (compA3 l).succ p.1 * u (compB3 l).succ p.2) +
             star (u (compA3 i).succ p.1 * u (compB3 i).succ p.2) *
               (u (compB3 l).succ p.1 * u (compA3 l).succ p.2) +
             star (u (compB3 i).succ p.1 * u (compA3 i).succ p.2) *
               (u (compA3 l).succ p.1 * u (compB3 l).succ p.2) +
             star (u (compB3 i).succ p.1 * u (compA3 i).succ p.2) *
               (u (compB3 l).succ p.1 * u (compA3 l).succ p.2)) := by
      intro p
      simp only [T, star_mul', star_add]
      ring
    simp only [ip44, hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    change star (γ i) * γ l * (ip44 _ _ + ip44 _ _ + ip44 _ _ + ip44 _ _) = 2 * fockIpT E i l
    simp only [ip44_prod_pair, ← hE_eq, fockIpT, γ]
    ring
  have h_ipB : ∀ i l : Fin 3, ip44 (B i) (B l) = fockIpB E i l := by
    intro i l
    have hsplit : ∀ p : Fin 4 × Fin 4,
        star (B i p) * B l p =
          star (γ (compA3 i)) * γ (compA3 l) *
            (star (u i.succ p.1 * u (compB3 i).succ p.2) * (u l.succ p.1 * u (compB3 l).succ p.2)) +
          star (γ (compA3 i)) * γ (compB3 l) *
            (star (u i.succ p.1 * u (compB3 i).succ p.2) * (u l.succ p.1 * u (compA3 l).succ p.2)) +
          star (γ (compB3 i)) * γ (compA3 l) *
            (star (u i.succ p.1 * u (compA3 i).succ p.2) * (u l.succ p.1 * u (compB3 l).succ p.2)) +
          star (γ (compB3 i)) * γ (compB3 l) *
            (star (u i.succ p.1 * u (compA3 i).succ p.2) * (u l.succ p.1 * u (compA3 l).succ p.2)) := by
      intro p
      simp only [B, star_mul', star_add]
      ring
    simp only [ip44, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ * ip44 _ _ + _ * ip44 _ _ + _ * ip44 _ _ + _ * ip44 _ _ = fockIpB E i l
    simp only [ip44_prod_pair, ← hE_eq, fockIpB, γ]
    ring
  have hV0_sum : ip44 V0 V0 = ∑ i : Fin 3, ∑ l : Fin 3, ip44 (T i) (T l) := by
    simp only [ip44, V0, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hTV0 : ∀ i : Fin 3, ip44 (T i) V0 = ∑ l : Fin 3, ip44 (T i) (T l) := by
    intro i
    simp only [ip44, V0, Finset.mul_sum]
    exact Finset.sum_comm
  have hV0T : ∀ l : Fin 3, ip44 V0 (T l) = ∑ i : Fin 3, ip44 (T i) (T l) := by
    intro l
    simp only [ip44, V0, star_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hH00' : H 0 0 = (1 / 2 : ℂ) * ip44 V0 V0 := by
    dsimp only [H]
    rw [fock_H00 hE.isHermitian hd, hV0_sum]
    simp only [h_ipT, ← Finset.mul_sum]
    ring
  have hHi0' : ∀ i : Fin 3, H i.succ 0 = -((1 / 2 : ℂ) * ip44 (T i) V0) := by
    intro i
    dsimp only [H]
    rw [fock_Hi0 hE.isHermitian hd i, hTV0 i]
    simp only [h_ipT, ← Finset.mul_sum]
    ring
  have hH0l' : ∀ l : Fin 3, H 0 l.succ = -((1 / 2 : ℂ) * ip44 V0 (T l)) := by
    intro l
    dsimp only [H]
    rw [fock_H0l hE.isHermitian hd l, hV0T l]
    simp only [h_ipT, ← Finset.mul_sum]
    ring
  have hHil' : ∀ i l : Fin 3,
      H i.succ l.succ = (coordDeficit 3 G).map star i l +
        (if i = l then (1 / 2 : ℂ) * ip44 V0 V0 else 0) - ip44 (B i) (B l) := by
    intro i l
    dsimp only [H]
    rw [fock_Hil hE.isHermitian hd i l, h_ipB i l]
    have hV : (1 / 2 : ℂ) * ip44 V0 V0 = ∑ a : Fin 3, ∑ b : Fin 3, fockIpT E a b := by
      rw [hV0_sum]
      simp only [h_ipT, ← Finset.mul_sum]
      ring
    by_cases hil : i = l <;> simp only [hil, ↓reduceIte, hV, G]
  -- Norm bounds: ∑ (1/2) ‖T i‖² ≤ 2 r₀ and ∑ ‖B i‖² ≤ 4 r₀
  let r0 : ℝ := ‖E 0 1‖ ^ 2 + ‖E 0 2‖ ^ 2 + ‖E 0 3‖ ^ 2
  have hT_bound : ∑ i : Fin 3, (1 / 2 : ℝ) * (ip44 (T i) (T i)).re ≤ 2 * r0 := by
    have h1 : ∀ i : Fin 3, (1 / 2 : ℝ) * (ip44 (T i) (T i)).re ≤ 2 * ‖γ i‖ ^ 2 := by
      intro i
      rw [h_ipT i i]
      simp only [fockIpT, hd, one_mul]
      have hji : E (compB3 i).succ (compA3 i).succ = star (E (compA3 i).succ (compB3 i).succ) := by
        have h := congr_fun (congr_fun hE.isHermitian.eq (compB3 i).succ) (compA3 i).succ
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hji, star_mul_eq_norm_sq_c (E 0 i.succ), mul_star_eq_norm_sq_c]
      have hre : (2 * (((‖E 0 i.succ‖ ^ 2 : ℝ) : ℂ) *
          (1 + ((‖E (compA3 i).succ (compB3 i).succ‖ ^ 2 : ℝ) : ℂ)))).re =
          2 * (‖E 0 i.succ‖ ^ 2 * (1 + ‖E (compA3 i).succ (compB3 i).succ‖ ^ 2)) := by
        norm_cast
      rw [hre]
      have hle1 : ‖E (compA3 i).succ (compB3 i).succ‖ ^ 2 ≤ 1 := norm_sq_entry_le_one hE hd _ _
      nlinarith [sq_nonneg ‖E 0 i.succ‖]
    calc
      ∑ i : Fin 3, (1 / 2 : ℝ) * (ip44 (T i) (T i)).re ≤ ∑ i : Fin 3, 2 * ‖γ i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
      _ = 2 * r0 := by simp [Fin.sum_univ_three, r0, γ]; ring
  have hB_bound : ∑ i : Fin 3, (ip44 (B i) (B i)).re ≤ 4 * r0 := by
    have h1 : ∀ i : Fin 3, (ip44 (B i) (B i)).re ≤ 2 * (‖γ (compA3 i)‖ ^ 2 + ‖γ (compB3 i)‖ ^ 2) := by
      intro i
      rw [h_ipB i i]
      simp only [fockIpB, hd, one_mul, mul_one]
      have hji : E (compA3 i).succ (compB3 i).succ = star (E (compB3 i).succ (compA3 i).succ) := by
        have h := congr_fun (congr_fun hE.isHermitian.eq (compA3 i).succ) (compB3 i).succ
        simpa [Matrix.conjTranspose_apply] using h.symm
      let cross : ℂ := star (E 0 (compA3 i).succ) * E 0 (compB3 i).succ *
        E (compB3 i).succ (compA3 i).succ
      have hcross_conj : star (E 0 (compB3 i).succ) * E 0 (compA3 i).succ *
          E (compA3 i).succ (compB3 i).succ = star cross := by
        simp only [cross, hji, star_mul', star_star]
        ring
      rw [star_mul_eq_norm_sq_c (E 0 (compA3 i).succ),
        star_mul_eq_norm_sq_c (E 0 (compB3 i).succ)]
      have hEq' : ((‖E 0 (compA3 i).succ‖ ^ 2 : ℝ) : ℂ) +
          star (E 0 (compA3 i).succ) * E 0 (compB3 i).succ * E (compB3 i).succ (compA3 i).succ +
          star (E 0 (compB3 i).succ) * E 0 (compA3 i).succ * E (compA3 i).succ (compB3 i).succ +
          ((‖E 0 (compB3 i).succ‖ ^ 2 : ℝ) : ℂ) =
          ((‖E 0 (compA3 i).succ‖ ^ 2 : ℝ) : ℂ) + cross + star cross +
          ((‖E 0 (compB3 i).succ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hcross_conj]
      rw [hEq']
      have hsum : (((‖E 0 (compA3 i).succ‖ ^ 2 : ℝ) : ℂ) + cross + star cross +
          ((‖E 0 (compB3 i).succ‖ ^ 2 : ℝ) : ℂ)).re =
          ‖E 0 (compA3 i).succ‖ ^ 2 + 2 * cross.re + ‖E 0 (compB3 i).succ‖ ^ 2 := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
        ring
      rw [hsum]
      have hcr : cross.re ≤ ‖E 0 (compA3 i).succ‖ * ‖E 0 (compB3 i).succ‖ := by
        calc
          cross.re ≤ ‖cross‖ := Complex.re_le_norm _
          _ = ‖E 0 (compA3 i).succ‖ * ‖E 0 (compB3 i).succ‖ *
              ‖E (compB3 i).succ (compA3 i).succ‖ := by
              simp [cross]
          _ ≤ ‖E 0 (compA3 i).succ‖ * ‖E 0 (compB3 i).succ‖ * 1 := by
              exact mul_le_mul_of_nonneg_left (norm_entry_le_one hE hd _ _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖E 0 (compA3 i).succ‖ * ‖E 0 (compB3 i).succ‖ := mul_one _
      nlinarith [sq_nonneg (‖E 0 (compA3 i).succ‖ - ‖E 0 (compB3 i).succ‖)]
    calc
      ∑ i : Fin 3, (ip44 (B i) (B i)).re
          ≤ ∑ i : Fin 3, 2 * (‖γ (compA3 i)‖ ^ 2 + ‖γ (compB3 i)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => h1 i
      _ = 4 * r0 := by
            simp [Fin.sum_univ_three, compA3, compB3, r0, γ]
            ring
  -- Prove H.PosSemidef via shifted test vector `(z0, w)` with `w 0 + w 1 + w 2 = 0`
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_herm fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hH_herm x).symm⟩
  let c : ℂ := -((x 1 + x 2 + x 3) / 3)
  let x' : Fin 4 → ℂ := x + fun _ => c
  have hshift : star x ⬝ᵥ (H *ᵥ x) = star x' ⬝ᵥ (H *ᵥ x') := by
    have hNshift := quadForm_coordDeficit_shift (E.map star) x c
    rw [coordDeficit_map_star] at hNshift
    exact hNshift.symm
  rw [hshift]
  let z0 : ℂ := x' 0
  let w : Fin 3 → ℂ := fun i => x' i.succ
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    change x' 1 + x' 2 + x' 3 = 0
    simp only [x', c, Pi.add_apply]
    ring
  -- Complete the square in H
  let S_T : Fin 4 × Fin 4 → ℂ := fun p => ∑ i : Fin 3, w i * T i p
  let S_B : Fin 4 × Fin 4 → ℂ := fun p => ∑ i : Fin 3, w i * B i p
  have hquad_decomp : star x' ⬝ᵥ (H *ᵥ x') =
      (1 / 2 : ℂ) * ip44 (fun p => z0 * V0 p - S_T p) (fun p => z0 * V0 p - S_T p)
      - (1 / 2 : ℂ) * ip44 S_T S_T
      + (1 / 2 : ℂ) * ip44 V0 V0 * (∑ i : Fin 3, star (w i) * w i)
      + star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w)
      - ip44 S_B S_B := by
    have hLHS : star x' ⬝ᵥ (H *ᵥ x') =
        star z0 * H 0 0 * z0 +
        (∑ i : Fin 3, star (w i) * H i.succ 0 * z0) +
        (∑ l : Fin 3, star z0 * H 0 l.succ * w l) +
        (∑ i : Fin 3, ∑ l : Fin 3, star (w i) * H i.succ l.succ * w l) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_succ, z0, w]
      simp only [Finset.mul_sum, mul_add, mul_assoc]
      ring
    have h1 : ip44 (fun p => z0 * V0 p) (fun p => z0 * V0 p) = star z0 * z0 * ip44 V0 V0 := by
      simp only [ip44, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : ip44 (fun p => z0 * V0 p) S_T = ∑ l : Fin 3, star z0 * ip44 V0 (T l) * w l := by
      simp only [ip44, S_T, star_mul', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h3 : ip44 S_T (fun p => z0 * V0 p) = ∑ i : Fin 3, star (w i) * ip44 (T i) V0 * z0 := by
      simp only [ip44, S_T, star_sum, star_mul', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h4 : ip44 S_B S_B = ∑ i : Fin 3, ∑ l : Fin 3, star (w i) * ip44 (B i) (B l) * w l := by
      simp only [ip44, S_B, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul, star_mul']
      refine Finset.sum_congr rfl fun p _ => by ring
    have h5 : star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w) =
        ∑ i : Fin 3, ∑ l : Fin 3, star (w i) * (coordDeficit 3 G).map star i l * w l := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    have hdiag_sum : ∑ i : Fin 3, ∑ l : Fin 3,
        star (w i) * (if i = l then (1 / 2 : ℂ) * ip44 V0 V0 else 0) * w l =
        (1 / 2 : ℂ) * ip44 V0 V0 * (∑ i : Fin 3, star (w i) * w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm, mul_left_comm]
      · intro l _ hli; simp [Ne.symm hli]
      · simp
    have hHi0_sum : ∑ i : Fin 3, star (w i) * H i.succ 0 * z0 =
        -((1 / 2 : ℂ) * ip44 S_T (fun p => z0 * V0 p)) := by
      rw [h3, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hHi0' i]; ring
    have hH0l_sum : ∑ l : Fin 3, star z0 * H 0 l.succ * w l =
        -((1 / 2 : ℂ) * ip44 (fun p => z0 * V0 p) S_T) := by
      rw [h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hH0l' l]; ring
    have hHil_sum : ∑ i : Fin 3, ∑ l : Fin 3, star (w i) * H i.succ l.succ * w l =
        star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w) +
        (1 / 2 : ℂ) * ip44 V0 V0 * (∑ i : Fin 3, star (w i) * w i) -
        ip44 S_B S_B := by
      simp_rw [hHil', mul_sub, sub_mul, mul_add, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      rw [← h5, hdiag_sum, ← h4]
    rw [hLHS, ip44_sub, h1, hH00', hHi0_sum, hH0l_sum, hHil_sum]
    ring
  rw [hquad_decomp]
  -- Evaluate real part of each of the 5 terms
  have hterm1 : 0 ≤ ((1 / 2 : ℂ) * ip44 (fun p => z0 * V0 p - S_T p) (fun p => z0 * V0 p - S_T p)).re := by
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr, re_ofReal_mul]
    exact mul_nonneg (by norm_num) (ip44_self_re_nonneg _)
  have hterm3 : 0 ≤ ((1 / 2 : ℂ) * ip44 V0 V0 * (∑ i : Fin 3, star (w i) * w i)).re := by
    rw [ip44_self_eq_real]
    have hw_sq : ∑ i : Fin 3, star (w i) * w i = ((∑ i : Fin 3, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => star_mul_eq_norm_sq_c (w i)
    rw [hw_sq]
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr]
    norm_cast
    exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hterm2 : ((1 / 2 : ℂ) * ip44 S_T S_T).re ≤ 2 * r0 * (∑ i : Fin 3, ‖w i‖ ^ 2) := by
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr, re_ofReal_mul]
    have hcs := ip44_sum_smul_bound w T
    have hmul : (1 / 2 : ℝ) * (ip44 S_T S_T).re ≤
        (∑ i : Fin 3, ‖w i‖ ^ 2) * (∑ i : Fin 3, (1 / 2 : ℝ) * (ip44 (T i) (T i)).re) := by
      rw [← Finset.mul_sum]
      nlinarith
    have hnn : 0 ≤ ∑ i : Fin 3, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hT_bound]
  have hterm5 : (ip44 S_B S_B).re ≤ 4 * r0 * (∑ i : Fin 3, ‖w i‖ ^ 2) := by
    have hcs := ip44_sum_smul_bound w B
    have hnn : 0 ≤ ∑ i : Fin 3, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hB_bound]
  have hterm4 : 6 * r0 * (∑ i : Fin 3, ‖w i‖ ^ 2) ≤
      (star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w)).re := by
    have hsw_sum : star (w 0) + star (w 1) + star (w 2) = 0 := by
      rw [← star_add, ← star_add, hw_sum, star_zero]
    have hsp := hspec (star w) hsw_sum
    have hnorm_eq : ∑ i : Fin 3, ‖star (w i)‖ ^ 2 = ∑ i : Fin 3, ‖w i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp
    have hconj_eq : (star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w)).re =
        (star (star w) ⬝ᵥ (coordDeficit 3 G *ᵥ star w)).re := by
      have hq : star w ⬝ᵥ ((coordDeficit 3 G).map star *ᵥ w) =
          star (star (star w) ⬝ᵥ (coordDeficit 3 G *ᵥ star w)) := by
        simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
          star_star, Finset.mul_sum]
      rw [hq, Complex.star_def, Complex.conj_re]
    rw [hconj_eq]
    simpa [hnorm_eq, r0, G] using hsp
  simp only [Complex.sub_re, Complex.add_re]
  linarith

/-- Restricted trace invariant `tr(N(G)|1^⊥) = tr(N(G))`. -/
def trNG (G : MatN 3) : ℂ :=
  coordDeficit 3 G 0 0 + coordDeficit 3 G 1 1 + coordDeficit 3 G 2 2

/-- Restricted determinant invariant `det(N(G)|1^⊥) = 3 det(N(G)_{01})`. -/
def detNG (G : MatN 3) : ℂ :=
  3 * (coordDeficit 3 G 0 0 * coordDeficit 3 G 1 1 -
       coordDeficit 3 G 0 1 * coordDeficit 3 G 1 0)

lemma trNG_eq_trace_std21 (G : MatN 3) :
    trNG G = (permanent G • 1 - fourierBlock std21Rep G).trace := by
  rw [std21_deficit_eq]
  have htr : (v21ᴴ * coordDeficit 3 G * v21).trace =
      ((v21 * v21ᴴ) * coordDeficit 3 G).trace := by
    calc
      (v21ᴴ * coordDeficit 3 G * v21).trace = (v21 * (v21ᴴ * coordDeficit 3 G)).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((v21 * v21ᴴ) * coordDeficit 3 G).trace := by rw [Matrix.mul_assoc]
  rw [htr, v21_proj, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, onesMat_mul_coordDeficit,
    smul_zero, sub_zero]
  simp [trNG, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

lemma detNG_eq_det_std21 (G : MatN 3) :
    detNG G = (permanent G • 1 - fourierBlock std21Rep G).det := by
  rw [std21_deficit_eq]
  let N := coordDeficit 3 G
  have hrow : ∀ i : Fin 3, N i 0 + N i 1 + N i 2 = 0 := fun i => by
    have h := congr_fun (congr_fun (coordDeficit_mul_onesMat G) i) 0
    simpa [N, Matrix.mul_apply, onesMat, Fin.sum_univ_three] using h
  have hcol : ∀ j : Fin 3, N 0 j + N 1 j + N 2 j = 0 := fun j => by
    have h := congr_fun (congr_fun (onesMat_mul_coordDeficit G) 0) j
    simpa [N, Matrix.mul_apply, onesMat, Fin.sum_univ_three] using h
  have h02 : N 0 2 = -(N 0 0 + N 0 1) := by linear_combination hrow 0
  have h12 : N 1 2 = -(N 1 0 + N 1 1) := by linear_combination hrow 1
  have h20 : N 2 0 = -(N 0 0 + N 1 0) := by linear_combination hcol 0
  have h21 : N 2 1 = -(N 0 1 + N 1 1) := by linear_combination hcol 1
  have h22 : N 2 2 = N 0 0 + N 0 1 + N 1 0 + N 1 1 := by
    linear_combination hrow 2 - hcol 0 - hcol 1
  change 3 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) = (v21ᴴ * N * v21).det
  have hM : ∀ p q : Fin 2, (v21ᴴ * N * v21) p q =
      ∑ i : Fin 3, ∑ j : Fin 3, star (v21 i p) * N i j * v21 j q := fun p q => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hv00 : v21 0 0 = a21 := rfl
  have hv01 : v21 0 1 = b21 := rfl
  have hv10 : v21 1 0 = -a21 := rfl
  have hv11 : v21 1 1 = b21 := rfl
  have hv20 : v21 2 0 = 0 := rfl
  have hv21 : v21 2 1 = -(2 * b21) := rfl
  rw [Matrix.det_fin_two, hM 0 0, hM 1 1, hM 0 1, hM 1 0]
  simp only [Fin.sum_univ_three, hv00, hv01, hv10, hv11, hv20, hv21, star_neg, star_mul',
    star_zero, a21_star, b21_star, h02, h12, h20, h21, h22]
  have ha : a21 ^ 2 = (1 / 2 : ℂ) := a21_sq
  have hb : b21 ^ 2 = (1 / 6 : ℂ) := b21_sq
  have hstar2 : star (2 : ℂ) = 2 := by simp
  rw [hstar2]
  ring_nf
  rw [ha, hb]
  ring

/-- **Piece 3 spectral dichotomy**: bridges Piece 3a and Piece 3b (`K_rem`) without eigenvalues. -/
theorem piece3_spectral_dichotomy {G : MatN 3} (hG : G.PosSemidef) {r0 : ℝ} (hr0 : 0 ≤ r0) :
    (0 ≤ 6 * r0 * (trNG G).re - (detNG G).re) ∨
      (∀ w : Fin 3 → ℂ, w 0 + w 1 + w 2 = 0 →
        6 * r0 * (∑ i : Fin 3, ‖w i‖ ^ 2) ≤ (star w ⬝ᵥ (coordDeficit 3 G *ᵥ w)).re) := by
  by_cases hg : 0 ≤ 6 * r0 * (trNG G).re - (detNG G).re
  · exact Or.inl hg
  · right
    push Not at hg
    let Q : MatN 2 := permanent G • 1 - fourierBlock std21Rep G
    have hQ : Q.PosSemidef :=
      fourierBlock_le_of_orbitGram_le std21Rep std21Rep_unitary (hasPropertyP_S3 G hG)
    have htr : trNG G = Q 0 0 + Q 1 1 := by
      rw [trNG_eq_trace_std21]
      simp [Q, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
    have hdet : detNG G = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := by
      rw [detNG_eq_det_std21, Matrix.det_fin_two]
    have ha_im : (Q 0 0).im = 0 := by
      have h := congr_fun (congr_fun hQ.isHermitian.eq 0) 0
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
    have hd_im : (Q 1 1).im = 0 := by
      have h := congr_fun (congr_fun hQ.isHermitian.eq 1) 1
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
    have h10 : Q 1 0 = star (Q 0 1) := by
      have h := congr_fun (congr_fun hQ.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    let a : ℝ := (Q 0 0).re
    let d : ℝ := (Q 1 1).re
    let b : ℂ := Q 0 1
    have ha_eq : Q 0 0 = (a : ℂ) := Complex.ext rfl ha_im
    have hd_eq : Q 1 1 = (d : ℂ) := Complex.ext rfl hd_im
    have ha_nn : 0 ≤ a := by
      have h0 := hQ.dotProduct_mulVec_nonneg (Pi.single 0 1)
      have hval : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ (Q *ᵥ Pi.single 0 1) = Q 0 0 := by
        simp [dotProduct, mulVec, Pi.single_apply]
      rw [hval] at h0
      exact (Complex.nonneg_iff.mp h0).1
    have hd_nn : 0 ≤ d := by
      have h1 := hQ.dotProduct_mulVec_nonneg (Pi.single 1 1)
      have hval : star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ (Q *ᵥ Pi.single 1 1) = Q 1 1 := by
        simp [dotProduct, mulVec, Pi.single_apply]
      rw [hval] at h1
      exact (Complex.nonneg_iff.mp h1).1
    have htr_re : (trNG G).re = a + d := by rw [htr, ha_eq, hd_eq]; simp
    have hdet_re : (detNG G).re = a * d - ‖b‖ ^ 2 := by
      rw [hdet, ha_eq, hd_eq, h10]
      rw [mul_star_eq_norm_sq_c (Q 0 1)]
      norm_cast
    rw [htr_re, hdet_re] at hg
    have hdet_gt : 0 < a * d - ‖b‖ ^ 2 := by nlinarith
    have had_pos : 0 < a + d := by nlinarith [sq_nonneg ‖b‖]
    have hsum_gt : 24 * r0 < a + d := by
      have h1 : 4 * (a * d - ‖b‖ ^ 2) ≤ (a + d) ^ 2 := by nlinarith [sq_nonneg (a - d), sq_nonneg ‖b‖]
      nlinarith
    have hshift_det : 0 < (a - 6 * r0) * (d - 6 * r0) - ‖b‖ ^ 2 := by nlinarith [sq_nonneg r0]
    have hshift_sum : 0 < (a - 6 * r0) + (d - 6 * r0) := by linarith
    have ha_gt : 0 < a - 6 * r0 := by nlinarith [sq_nonneg ‖b‖]
    have hQ2 : ∀ y : Fin 2 → ℂ,
        6 * r0 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) ≤ (star y ⬝ᵥ (Q *ᵥ y)).re := by
      intro y
      have hqy : (star y ⬝ᵥ (Q *ᵥ y)).re =
          a * ‖y 0‖ ^ 2 + 2 * (star (y 0) * b * y 1).re + d * ‖y 1‖ ^ 2 := by
        have hexp : star y ⬝ᵥ (Q *ᵥ y) =
            (a : ℂ) * (star (y 0) * y 0) + star (y 0) * b * y 1 +
            star (star (y 0) * b * y 1) + (d : ℂ) * (star (y 1) * y 1) := by
          simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_two, ha_eq, hd_eq, h10, b,
            star_mul', star_star]
          ring
        rw [hexp, star_mul_eq_norm_sq_c (y 0), star_mul_eq_norm_sq_c (y 1)]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re,
          re_ofReal_mul]
        ring
      rw [hqy]
      have hcr : -(‖b‖ * ‖y 0‖ * ‖y 1‖) ≤ (star (y 0) * b * y 1).re := by
        have h1 : ‖star (y 0) * b * y 1‖ = ‖b‖ * ‖y 0‖ * ‖y 1‖ := by
          simp only [norm_mul, Complex.star_def, Complex.norm_conj]; ring
        have h2 := neg_le_of_abs_le (Complex.abs_re_le_norm (star (y 0) * b * y 1))
        linarith
      have hprod : 0 ≤ (a - 6 * r0) * ((a - 6 * r0) * ‖y 0‖ ^ 2 - 2 * ‖b‖ * ‖y 0‖ * ‖y 1‖ +
          (d - 6 * r0) * ‖y 1‖ ^ 2) := by
        nlinarith [sq_nonneg ((a - 6 * r0) * ‖y 0‖ - ‖b‖ * ‖y 1‖), sq_nonneg ‖y 1‖]
      have hnonneg : 0 ≤ (a - 6 * r0) * ‖y 0‖ ^ 2 - 2 * ‖b‖ * ‖y 0‖ * ‖y 1‖ +
          (d - 6 * r0) * ‖y 1‖ ^ 2 := by
        nlinarith
      linarith
    intro w hw
    let y : Fin 2 → ℂ := v21ᴴ *ᵥ w
    have hvy : v21 *ᵥ y = w := by
      have hones : onesMat 3 *ᵥ w = 0 := by
        ext i; simp [mulVec, dotProduct, onesMat, Fin.sum_univ_three, hw]
      calc
        v21 *ᵥ y = (v21 * v21ᴴ) *ᵥ w := by simp [y, Matrix.mulVec_mulVec]
        _ = (1 - (1 / 3 : ℂ) • onesMat 3) *ᵥ w := by rw [v21_proj]
        _ = w := by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hones]
    have hquad_eq : star w ⬝ᵥ (coordDeficit 3 G *ᵥ w) = star y ⬝ᵥ (Q *ᵥ y) := by
      calc
        star w ⬝ᵥ (coordDeficit 3 G *ᵥ w)
            = star (v21 *ᵥ y) ⬝ᵥ (coordDeficit 3 G *ᵥ (v21 *ᵥ y)) := by rw [hvy]
        _ = (star y ᵥ* v21ᴴ) ⬝ᵥ (coordDeficit 3 G *ᵥ (v21 *ᵥ y)) := by
              rw [Matrix.star_mulVec]
        _ = star y ⬝ᵥ ((v21ᴴ * coordDeficit 3 G * v21) *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
                Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        _ = star y ⬝ᵥ (Q *ᵥ y) := by rw [← std21_deficit_eq]
    have hnorm_eq : ∑ i : Fin 3, ‖w i‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := by
      have hc : ((∑ i : Fin 3, ‖w i‖ ^ 2 : ℝ) : ℂ) = ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star w ⬝ᵥ w = ((∑ i : Fin 3, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => star_mul_eq_norm_sq_c (w i)
        have h2 : star y ⬝ᵥ y = ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.ofReal_add]
          rw [star_mul_eq_norm_sq_c (y 0), star_mul_eq_norm_sq_c (y 1)]
        rw [← h1, ← h2, ← hvy]
        calc
          star (v21 *ᵥ y) ⬝ᵥ (v21 *ᵥ y) = (star y ᵥ* v21ᴴ) ⬝ᵥ (v21 *ᵥ y) := by
            rw [Matrix.star_mulVec]
          _ = star y ⬝ᵥ ((v21ᴴ * v21) *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
          _ = star y ⬝ᵥ y := by rw [v21_orth, Matrix.one_mulVec]
      exact_mod_cast hc
    rw [hquad_eq, hnorm_eq]
    exact hQ2 y

end LiebSolvable
