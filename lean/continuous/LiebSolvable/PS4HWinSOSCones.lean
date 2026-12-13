module

public import LiebSolvable.PS4HWinSOSTables
public import LiebSolvable.PS4HWinPiece3a

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

namespace LiebSolvable

/-!
# PS4HWinSOSCones: Monomial Evaluation, 14 PSD Cones, and Polynomial Table Soundness

Connects the exact integer polynomial tables in `PS4HWinSOSTables.lean` to the complex Hermitian
PSD matrices and scalar invariants on `W_4`, `Interior A`, and `K_rem`.
-/

/-- Powers of 16 for base-16 monomial digit packing (`0 ≤ i < 12`). -/
def pow16 : Nat → Nat
  | 0 => 1
  | 1 => 16
  | 2 => 256
  | 3 => 4096
  | 4 => 65536
  | 5 => 1048576
  | 6 => 16777216
  | 7 => 268435456
  | 8 => 4294967296
  | 9 => 68719476736
  | 10 => 1099511627776
  | 11 => 17592186044416
  | _ => 0

/-- Digit `i` (`0 ≤ i < 12`) of a base-16 packed monomial. -/
def monDigit (m : Nat) (i : Nat) : Nat := (m / pow16 i) % 16

/-- Complex conjugation on packed monomials (swaps lower 6 digits with upper 6 digits). -/
def monConj (m : Nat) : Nat := (m % 16777216) * 16777216 + m / 16777216

/-- Checks that `m < 16^12` and every base-16 digit is `≤ b`. -/
def monBounded (b : Nat) (m : Nat) : Bool :=
  (m < 281474976710656) &&
  (monDigit m 0 ≤ b) && (monDigit m 1 ≤ b) && (monDigit m 2 ≤ b) &&
  (monDigit m 3 ≤ b) && (monDigit m 4 ≤ b) && (monDigit m 5 ≤ b) &&
  (monDigit m 6 ≤ b) && (monDigit m 7 ≤ b) && (monDigit m 8 ≤ b) &&
  (monDigit m 9 ≤ b) && (monDigit m 10 ≤ b) && (monDigit m 11 ≤ b)

/-- All `detEPoly` monomials have digits `≤ 2`. -/
theorem detEPoly_bounded : detEPoly.all (fun p => monBounded 2 p.1) = true := by decide

/-- All `conePoly` monomials have digits `≤ 2`. -/
theorem conePoly_bounded :
    ([ConeId.one, .E, .threeSubE, .E3E, .L2E, .L2_3E, .t2, .d2, .d3, .v0_5, .c22_5,
      .r0_ub_5, .r1_r0, .g_rem].all fun c =>
      (List.range (coneDim c)).all fun u =>
        (List.range (coneDim c)).all fun v =>
          (conePoly c u v).all fun p => monBounded 2 p.1) = true := by decide

noncomputable section

/-- The 6 upper-triangular edges of a `4×4` matrix in order `(01, 02, 03, 12, 13, 23)`. -/
def edges6 (E : MatN 4) : Fin 6 → ℂ
  | 0 => E 0 1
  | 1 => E 0 2
  | 2 => E 0 3
  | 3 => E 1 2
  | 4 => E 1 3
  | 5 => E 2 3

/-- Evaluate a base-16 packed monomial on `z : Fin 6 → ℂ`. -/
def monEval (z : Fin 6 → ℂ) (m : Nat) : ℂ :=
  z 0 ^ (m % 16) * z 1 ^ ((m / 16) % 16) * z 2 ^ ((m / 256) % 16) *
  z 3 ^ ((m / 4096) % 16) * z 4 ^ ((m / 65536) % 16) * z 5 ^ ((m / 1048576) % 16) *
  star (z 0) ^ ((m / 16777216) % 16) * star (z 1) ^ ((m / 268435456) % 16) *
  star (z 2) ^ ((m / 4294967296) % 16) * star (z 3) ^ ((m / 68719476736) % 16) *
  star (z 4) ^ ((m / 1099511627776) % 16) * star (z 5) ^ ((m / 17592186044416) % 16)

/-- Evaluate a sparse monomial polynomial `List (Nat × Int)` on `z : Fin 6 → ℂ`. -/
def monPolyEval (z : Fin 6 → ℂ) (p : List (Nat × Int)) : ℂ :=
  (p.map fun t => (t.2 : ℂ) * monEval z t.1).sum

/-- Evaluate a matrix-entry key `k = m * 9 + a * 3 + b` on `(z, ξ)`. -/
def keyEval (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (k : Nat) : ℂ :=
  monEval z (k / 9) * star (ξ ⟨(k % 9) / 3, by omega⟩) * ξ ⟨k % 3, by omega⟩

/-- Evaluate a sparse matrix-entry polynomial `List (Nat × Int)` on `(z, ξ)`. -/
def polyEval (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (p : List (Nat × Int)) : ℂ :=
  (p.map fun t => (t.2 : ℂ) * keyEval z ξ t.1).sum

lemma keyEval_mk (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (m : Nat) (a b : Fin 3) :
    keyEval z ξ (m * 9 + a.val * 3 + b.val) = monEval z m * star (ξ a) * ξ b := by
  have h1 : (m * 9 + a.val * 3 + b.val) / 9 = m := by omega
  have h2 : ((m * 9 + a.val * 3 + b.val) % 9) / 3 = a.val := by omega
  have h3 : (m * 9 + a.val * 3 + b.val) % 3 = b.val := by omega
  simp only [keyEval, h1, h2, h3, Fin.eta]

lemma monEval_zero (z : Fin 6 → ℂ) : monEval z 0 = 1 := by
  simp [monEval]

private lemma digit_lt16_pow (i : Nat) (hi : i < 12) : pow16 i = 16 ^ i := by
  interval_cases i <;> decide

private lemma base16_digit_add_aux : ∀ (n m1 m2 : Nat),
    (∀ j < n, (m1 / 16 ^ j) % 16 + (m2 / 16 ^ j) % 16 < 16) →
    (m1 + m2) / 16 ^ n = m1 / 16 ^ n + m2 / 16 ^ n
  | 0, m1, m2, _ => by simp
  | n + 1, m1, m2, h => by
    have ih := base16_digit_add_aux n m1 m2 (fun j hj => h j (by omega))
    have hstep : (m1 / 16 ^ n) % 16 + (m2 / 16 ^ n) % 16 < 16 := h n (by omega)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    omega

lemma monEval_add (z : Fin 6 → ℂ) {b1 b2 m1 m2 : Nat}
    (h1 : monBounded b1 m1 = true) (h2 : monBounded b2 m2 = true) (hb : b1 + b2 < 16) :
    monEval z (m1 + m2) = monEval z m1 * monEval z m2 := by
  have hd : ∀ i < 12, (m1 / 16 ^ i) % 16 + (m2 / 16 ^ i) % 16 < 16 := by
    intro i hi
    have hb1 : monDigit m1 i ≤ b1 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h1
      interval_cases i <;> simp_all
    have hb2 : monDigit m2 i ≤ b2 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h2
      interval_cases i <;> simp_all
    simp only [monDigit, digit_lt16_pow i hi] at hb1 hb2
    omega
  have hdig : ∀ i < 12, ((m1 + m2) / 16 ^ i) % 16 = (m1 / 16 ^ i) % 16 + (m2 / 16 ^ i) % 16 := by
    intro i hi
    have hdiv := base16_digit_add_aux i m1 m2 (fun j hj => hd j (by omega))
    rw [hdiv]
    have hlt := hd i hi
    omega
  have d0 := hdig 0 (by decide)
  have d1 := hdig 1 (by decide)
  have d2 := hdig 2 (by decide)
  have d3 := hdig 3 (by decide)
  have d4 := hdig 4 (by decide)
  have d5 := hdig 5 (by decide)
  have d6 := hdig 6 (by decide)
  have d7 := hdig 7 (by decide)
  have d8 := hdig 8 (by decide)
  have d9 := hdig 9 (by decide)
  have d10 := hdig 10 (by decide)
  have d11 := hdig 11 (by decide)
  norm_num only at d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  simp only [Nat.div_one] at d0
  simp only [monEval, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, pow_add]
  ring

private lemma monDigit_monConj {m : Nat} (hm : m < 281474976710656) (i : Nat) (hi : i < 12) :
    (monConj m / 16 ^ i) % 16 =
      if i < 6 then (m / 16 ^ (i + 6)) % 16 else (m / 16 ^ (i - 6)) % 16 := by
  unfold monConj
  have h16_6 : (16777216 : Nat) = 16 ^ 6 := by decide
  have h16_12 : (281474976710656 : Nat) = 16 ^ 6 * 16 ^ 6 := by decide
  set lo := m % 16 ^ 6
  set hi6 := m / 16 ^ 6
  have hlo : lo < 16 ^ 6 := Nat.mod_lt _ (by positivity)
  have hhi : hi6 < 16 ^ 6 := by
    rw [h16_12] at hm
    exact Nat.div_lt_of_lt_mul hm
  rw [h16_6]
  split_ifs with h6
  · have h6split : 16 ^ 6 = 16 ^ (6 - i) * 16 ^ i := by
      rw [← pow_add, show 6 - i + i = 6 by omega]
    have hdiv : (lo * 16 ^ 6 + hi6) / 16 ^ i = lo * 16 ^ (6 - i) + hi6 / 16 ^ i := by
      rw [h6split, ← mul_assoc, mul_comm (lo * 16 ^ (6 - i)), Nat.mul_add_div (by positivity)]
    have hdvd : 16 ∣ lo * 16 ^ (6 - i) := by
      have hpos : 1 ≤ 6 - i := by omega
      obtain ⟨k, hk⟩ : ∃ k, 6 - i = k + 1 := ⟨6 - i - 1, by omega⟩
      rw [hk, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left 16 _) lo
    rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_mod]
    have hhi_div : hi6 / 16 ^ i = m / 16 ^ (i + 6) := by
      dsimp only [hi6]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm 6 i]
    rw [hhi_div]
  · have hisplit : 16 ^ i = 16 ^ 6 * 16 ^ (i - 6) := by
      rw [← pow_add, show 6 + (i - 6) = i by omega]
    have hdiv1 : (lo * 16 ^ 6 + hi6) / 16 ^ 6 = lo := by
      rw [mul_comm lo, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hhi, add_zero]
    have hdiv : (lo * 16 ^ 6 + hi6) / 16 ^ i = lo / 16 ^ (i - 6) := by
      rw [hisplit, ← Nat.div_div_eq_div_mul, hdiv1]
    rw [hdiv]
    -- Show `(m % 16^6) / 16^(i-6) % 16 = (m / 16^(i-6)) % 16`
    have hrem : 16 ^ 6 = 16 ^ (i - 6) * (16 * 16 ^ (11 - i)) := by
      rw [← pow_succ', ← pow_add, show (i - 6) + (11 - i + 1) = 6 by omega]
    set q := m / 16 ^ 6
    have hm_eq : m = q * 16 ^ 6 + lo := by
      rw [mul_comm]; exact (Nat.div_add_mod m (16 ^ 6)).symm
    have hdiv_m : m / 16 ^ (i - 6) = q * (16 * 16 ^ (11 - i)) + lo / 16 ^ (i - 6) := by
      conv_lhs => rw [hm_eq, hrem]
      rw [show q * (16 ^ (i - 6) * (16 * 16 ^ (11 - i))) =
        16 ^ (i - 6) * (q * (16 * 16 ^ (11 - i))) by ring]
      rw [Nat.mul_add_div (by positivity)]
    have hdvd : 16 ∣ q * (16 * 16 ^ (11 - i)) :=
      dvd_mul_of_dvd_right (dvd_mul_right 16 _) _
    rw [hdiv_m, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, zero_add, Nat.mod_mod]

lemma monEval_conj (z : Fin 6 → ℂ) {b m : Nat} (hm : monBounded b m = true) :
    monEval z (monConj m) = star (monEval z m) := by
  have hlt : m < 281474976710656 := by
    simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at hm
    omega
  have h0 := monDigit_monConj hlt 0 (by decide)
  have h1 := monDigit_monConj hlt 1 (by decide)
  have h2 := monDigit_monConj hlt 2 (by decide)
  have h3 := monDigit_monConj hlt 3 (by decide)
  have h4 := monDigit_monConj hlt 4 (by decide)
  have h5 := monDigit_monConj hlt 5 (by decide)
  have h6 := monDigit_monConj hlt 6 (by decide)
  have h7 := monDigit_monConj hlt 7 (by decide)
  have h8 := monDigit_monConj hlt 8 (by decide)
  have h9 := monDigit_monConj hlt 9 (by decide)
  have h10 := monDigit_monConj hlt 10 (by decide)
  have h11 := monDigit_monConj hlt 11 (by decide)
  norm_num only [ite_true, ite_false] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [Nat.div_one] at h0 h6
  simp only [monEval, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    star_mul', star_pow, star_star]
  ring

lemma monBounded_conj {b m : Nat} (hm : monBounded b m = true) :
    monBounded b (monConj m) = true := by
  have hlt : m < 281474976710656 := by
    simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at hm; omega
  have hlt_c : monConj m < 281474976710656 := by
    unfold monConj
    have h1 : m % 16777216 < 16777216 := Nat.mod_lt _ (by decide)
    have h2 : m / 16777216 < 16777216 := by omega
    omega
  have hdig : ∀ i < 12, monDigit (monConj m) i ≤ b := by
    intro i hi
    simp only [monDigit, digit_lt16_pow i hi, monDigit_monConj hlt i hi]
    have hm' : ∀ j < 12, (m / 16 ^ j) % 16 ≤ b := by
      intro j hj
      have hb : monDigit m j ≤ b := by
        simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at hm
        interval_cases j <;> simp_all
      simpa [monDigit, digit_lt16_pow j hj] using hb
    split_ifs with h6
    · exact hm' (i + 6) (by omega)
    · exact hm' (i - 6) (by omega)
  simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt_c, hdig 0 (by decide)⟩, hdig 1 (by decide)⟩,
    hdig 2 (by decide)⟩, hdig 3 (by decide)⟩, hdig 4 (by decide)⟩,
    hdig 5 (by decide)⟩, hdig 6 (by decide)⟩, hdig 7 (by decide)⟩,
    hdig 8 (by decide)⟩, hdig 9 (by decide)⟩, hdig 10 (by decide)⟩,
    hdig 11 (by decide)⟩

lemma monBounded_add {b1 b2 m1 m2 : Nat}
    (h1 : monBounded b1 m1 = true) (h2 : monBounded b2 m2 = true) (hb : b1 + b2 < 16) :
    monBounded (b1 + b2) (m1 + m2) = true := by
  have hd : ∀ i < 12, (m1 / 16 ^ i) % 16 + (m2 / 16 ^ i) % 16 < 16 := by
    intro i hi
    have hb1 : monDigit m1 i ≤ b1 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h1
      interval_cases i <;> simp_all
    have hb2 : monDigit m2 i ≤ b2 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h2
      interval_cases i <;> simp_all
    simp only [monDigit, digit_lt16_pow i hi] at hb1 hb2
    omega
  have hdiv12 := base16_digit_add_aux 12 m1 m2 hd
  have hlt1 : m1 < 281474976710656 := by
    simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h1; omega
  have hlt2 : m2 < 281474976710656 := by
    simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
  have hlt_sum : m1 + m2 < 281474976710656 := by
    have h12 : (16 : Nat) ^ 12 = 281474976710656 := by decide
    rw [h12] at hdiv12
    have hz1 : m1 / 281474976710656 = 0 := Nat.div_eq_of_lt hlt1
    have hz2 : m2 / 281474976710656 = 0 := Nat.div_eq_of_lt hlt2
    rw [hz1, hz2] at hdiv12
    omega
  have hdig : ∀ i < 12, monDigit (m1 + m2) i ≤ b1 + b2 := by
    intro i hi
    have hdiv := base16_digit_add_aux i m1 m2 (fun j hj => hd j (by omega))
    have hb1 : monDigit m1 i ≤ b1 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h1
      interval_cases i <;> simp_all
    have hb2 : monDigit m2 i ≤ b2 := by
      simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq] at h2
      interval_cases i <;> simp_all
    simp only [monDigit, digit_lt16_pow i hi] at hb1 hb2 ⊢
    rw [hdiv]
    omega
  simp only [monBounded, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt_sum, hdig 0 (by decide)⟩, hdig 1 (by decide)⟩,
    hdig 2 (by decide)⟩, hdig 3 (by decide)⟩, hdig 4 (by decide)⟩,
    hdig 5 (by decide)⟩, hdig 6 (by decide)⟩, hdig 7 (by decide)⟩,
    hdig 8 (by decide)⟩, hdig 9 (by decide)⟩, hdig 10 (by decide)⟩,
    hdig 11 (by decide)⟩

/-- Increasing-pair indexing for `Λ²(M)` on `Fin 4`. -/
def edgePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Second exterior power `Λ²(M)` of a `4×4` complex matrix (`6×6` matrix of signed `2×2` minors). -/
def exterior2 (M : MatN 4) : MatN 6 :=
  Matrix.of fun a b =>
    M (edgePair a).1 (edgePair b).1 * M (edgePair a).2 (edgePair b).2 -
    M (edgePair a).1 (edgePair b).2 * M (edgePair a).2 (edgePair b).1

/-- Every PSD `4×4` matrix has PSD second exterior power `Λ²(M)`. -/
theorem exterior2_posSemidef {M : MatN 4} (hM : M.PosSemidef) :
    (exterior2 M).PosSemidef := by
  rcases exists_gram_vecs hM with ⟨u, hu⟩
  have hM_eq : ∀ i j : Fin 4, M i j = ∑ α : Fin 4, star (u i α) * u j α := fun i j => by
    simpa [gramMatrix] using congr_fun (congr_fun hu i) j
  let w : Fin 6 → (Fin 4 × Fin 4 → ℂ) := fun a p =>
    u (edgePair a).1 p.1 * u (edgePair a).2 p.2 - u (edgePair a).2 p.1 * u (edgePair a).1 p.2
  have hgram : gramMatrix w = (2 : ℂ) • exterior2 M := by
    ext a b
    simp only [gramMatrix, Matrix.smul_apply, smul_eq_mul, exterior2, Matrix.of_apply, w,
      Fintype.sum_prod_type]
    have h1 : ∀ p q r s : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4,
          star (u p α * u q β) * (u r α * u s β) = M p r * M q s := fun p q r s => by
      simp only [hM_eq, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hexp : ∀ α β : Fin 4,
        star (u (edgePair a).1 α * u (edgePair a).2 β - u (edgePair a).2 α * u (edgePair a).1 β) *
        (u (edgePair b).1 α * u (edgePair b).2 β - u (edgePair b).2 α * u (edgePair b).1 β) =
        star (u (edgePair a).1 α * u (edgePair a).2 β) * (u (edgePair b).1 α * u (edgePair b).2 β) -
        star (u (edgePair a).1 α * u (edgePair a).2 β) * (u (edgePair b).2 α * u (edgePair b).1 β) -
        star (u (edgePair a).2 α * u (edgePair a).1 β) * (u (edgePair b).1 α * u (edgePair b).2 β) +
        star (u (edgePair a).2 α * u (edgePair a).1 β) * (u (edgePair b).2 α * u (edgePair b).1 β) := by
      intro α β; simp only [star_sub]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
    ring
  have h2 : ((1 / 2 : ℂ) • gramMatrix w) = exterior2 M := by
    rw [hgram, smul_smul]; norm_num
  rw [← h2]
  have hpsd := gramMatrix_posSemidef w
  let s : ℂ := ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)
  have hs : s * s = (1 / 2 : ℂ) := by
    dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hS : (s • (1 : MatN 6))ᴴ = s • 1 := by simp [s, Matrix.conjTranspose_smul]
  have hc := hpsd.mul_mul_conjTranspose_same (s • (1 : MatN 6))
  rw [hS] at hc
  simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hs] using hc

/-- The semantic complex PSD matrix for each of the 14 cones. -/
def coneMat (E : MatN 4) : (c : ConeId) → Matrix (Fin (coneDim c)) (Fin (coneDim c)) ℂ
  | .one => Matrix.of fun _ _ => 1
  | .E => E
  | .threeSubE => (3 : ℂ) • (1 : MatN 4) - E
  | .E3E => E * ((3 : ℂ) • (1 : MatN 4) - E)
  | .L2E => exterior2 E
  | .L2_3E => exterior2 ((3 : ℂ) • (1 : MatN 4) - E)
  | .t2 => Matrix.of fun _ _ => (E * E).trace - 6
  | .d2 => Matrix.of fun _ _ => -(((2 : ℂ) • (1 : MatN 4) - E).det)
  | .d3 => Matrix.of fun _ _ => ((3 : ℂ) • (1 : MatN 4) - E).det
  | .v0_5 => Matrix.of fun _ _ => 5 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0) - 1
  | .c22_5 => Matrix.of fun _ _ =>
      5 * (E 0 2 * E 2 0 + E 0 3 * E 3 0 + E 1 2 * E 2 1 + E 1 3 * E 3 1) - 1
  | .r0_ub_5 => Matrix.of fun _ _ => 1 - 5 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0)
  | .r1_r0 => Matrix.of fun _ _ =>
      (E 1 0 * E 0 1 + E 1 2 * E 2 1 + E 1 3 * E 3 1) -
      (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0)
  | .g_rem => Matrix.of fun _ _ =>
      6 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0) * trNG (E.submatrix Fin.succ Fin.succ) -
      detNG (E.submatrix Fin.succ Fin.succ)

private def conesS4List : List (PermN 4) :=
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

private lemma conesS4List_nodup : conesS4List.Nodup := by decide

private lemma cones_sum_perm4 {M : Type*} [AddCommMonoid M] (f : PermN 4 → M) :
    ∑ g : PermN 4, f g = (conesS4List.map f).sum := by
  have huniv : (Finset.univ : Finset (PermN 4)) = conesS4List.toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup conesS4List_nodup]
    decide
  rw [huniv, List.sum_toFinset _ conesS4List_nodup]

private def conesS3List : List (PermN 3) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1]

private lemma conesS3List_nodup : conesS3List.Nodup := by decide

private lemma cones_sum_perm3 {M : Type*} [AddCommMonoid M] (f : PermN 3 → M) :
    ∑ g : PermN 3, f g = (conesS3List.map f).sum := by
  have huniv : (Finset.univ : Finset (PermN 3)) = conesS3List.toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup conesS3List_nodup]
    decide
  rw [huniv, List.sum_toFinset _ conesS3List_nodup]

private lemma det4_expand (M : MatN 4) :
    M.det = (conesS4List.map fun g =>
      ((Equiv.Perm.sign g : ℤ) : ℂ) * ∏ i : Fin 4, M (g i) i).sum := by
  rw [Matrix.det_apply, cones_sum_perm4]
  simp only [Units.smul_def, zsmul_eq_mul]

/-- Fast evaluation of a concrete literal monomial on `z : Fin 6 → ℂ`. -/
private lemma monEval_expand (z : Fin 6 → ℂ) (m : Nat) :
    monEval z m =
      z 0 ^ (m % 16) * z 1 ^ ((m / 16) % 16) * z 2 ^ ((m / 256) % 16) *
      z 3 ^ ((m / 4096) % 16) * z 4 ^ ((m / 65536) % 16) * z 5 ^ ((m / 1048576) % 16) *
      star (z 0) ^ ((m / 16777216) % 16) * star (z 1) ^ ((m / 268435456) % 16) *
      star (z 2) ^ ((m / 4294967296) % 16) * star (z 3) ^ ((m / 68719476736) % 16) *
      star (z 4) ^ ((m / 1099511627776) % 16) * star (z 5) ^ ((m / 17592186044416) % 16) := rfl

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

set_option maxHeartbeats 800000 in
/-- Exact evaluation of `detEPoly` on any Hermitian correlation matrix `E`. -/
theorem detEPoly_eval_eq {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1) :
    monPolyEval (edges6 E) detEPoly = E.det := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  rw [det4_expand]
  conv_lhs =>
    dsimp only [detEPoly]
    simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monEval_expand]
    norm_num
    simp only [← Complex.star_def, edges6, hst]
  conv_rhs =>
    simp only [conesS4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte, map_mul, map_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
      Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, hd]
  ring

set_option maxHeartbeats 800000 in
private lemma conePoly_d2_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1) :
    monPolyEval (edges6 E) (conePoly .d2 0 0) = -(((2 : ℂ) • (1 : MatN 4) - E).det) := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  rw [det4_expand]
  conv_lhs =>
    dsimp only [conePoly, conePoly_d2]
    simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monEval_expand]
    norm_num
    simp only [← Complex.star_def, edges6, hst]
  conv_rhs =>
    simp only [conesS4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
      map_mul, map_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
      Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, hd]
  ring

set_option maxHeartbeats 800000 in
private lemma conePoly_d3_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1) :
    monPolyEval (edges6 E) (conePoly .d3 0 0) = ((3 : ℂ) • (1 : MatN 4) - E).det := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  rw [det4_expand]
  conv_lhs =>
    dsimp only [conePoly, conePoly_d3]
    simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monEval_expand]
    norm_num
    simp only [← Complex.star_def, edges6, hst]
  conv_rhs =>
    simp only [conesS4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
      map_mul, map_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
      Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, hd]
  ring

set_option maxHeartbeats 800000 in
private lemma conePoly_grem_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1) :
    monPolyEval (edges6 E) (conePoly .g_rem 0 0) =
      6 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0) * trNG (E.submatrix Fin.succ Fin.succ) -
      detNG (E.submatrix Fin.succ Fin.succ) := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hper3 : permanent (E.submatrix Fin.succ Fin.succ) =
      (conesS3List.map (permWeight (E.submatrix Fin.succ Fin.succ))).sum := by
    rw [← sum_permWeight_eq_permanent, cones_sum_perm3]
  have hcf3 : ∀ a b : Fin 3, coordFourier 3 (E.submatrix Fin.succ Fin.succ) a b =
      (conesS3List.map fun g =>
        if g b = a then permWeight (E.submatrix Fin.succ Fin.succ) g else 0).sum :=
    fun a b => by rw [coordFourier_apply, cones_sum_perm3]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  conv_lhs =>
    dsimp only [conePoly, conePoly_g_rem]
    simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monEval_expand]
    norm_num
    simp only [← Complex.star_def, edges6, hst]
  conv_rhs =>
    simp only [trNG, detNG, coordDeficit, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, hper3, hcf3, conesS3List, permWeight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_three,
      Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
      hs0, hs1, hs2, hd]
  ring

set_option maxHeartbeats 800000 in
private lemma conePoly_E3E_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (u v : Fin 4) :
    monPolyEval (edges6 E) (conePoly .E3E u.val v.val) = (E * ((3 : ℂ) • (1 : MatN 4) - E)) u v := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have h3 : (3 : Fin 4).val = 3 := rfl
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
  · conv_lhs =>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
      dsimp [conePoly, conePoly_E3E]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    conv_rhs =>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte, smul_eq_mul, hd]
    ring

set_option maxHeartbeats 1200000 in
private lemma conePoly_L2E_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (u v : Fin 6) :
    monPolyEval (edges6 E) (conePoly .L2E u.val v.val) = exterior2 E u v := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · conv_lhs =>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, h5]
      dsimp [conePoly, conePoly_L2E]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    conv_rhs =>
      simp only [exterior2, edgePair, Matrix.of_apply, hd]
    ring

set_option maxHeartbeats 1200000 in
private lemma conePoly_L2_3E_eval {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (u v : Fin 6) :
    monPolyEval (edges6 E) (conePoly .L2_3E u.val v.val) =
      exterior2 ((3 : ℂ) • (1 : MatN 4) - E) u v := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · conv_lhs =>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, h5]
      dsimp [conePoly, conePoly_L2_3E]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    conv_rhs =>
      simp only [exterior2, edgePair, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul, hd]
    ring

/-- Exact evaluation of every entry of all 14 cone polynomials on any Hermitian correlation matrix `E`. -/
theorem conePoly_eval_eq {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (c : ConeId) (u v : Fin (coneDim c)) :
    monPolyEval (edges6 E) (conePoly c u.val v.val) = coneMat E c u v := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have h4_3 : (3 : Fin 4).val = 3 := rfl
  cases c with
  | one =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .one 0 0) = 1
    dsimp only [conePoly, conePoly_one]
    simp [monPolyEval, monEval]
  | E =>
    dsimp only [coneDim] at u v
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    · conv_lhs =>
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h4_3]
        dsimp [conePoly, conePoly_E]
        simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          monEval_expand]
        norm_num
        simp only [← Complex.star_def, edges6, hst]
      simp [coneMat, hd]
  | threeSubE =>
    dsimp only [coneDim] at u v
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    · conv_lhs =>
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h4_3]
        dsimp [conePoly, conePoly_threeSubE]
        simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          monEval_expand]
        norm_num
        simp only [← Complex.star_def, edges6, hst]
      simp only [coneMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq,
        ↓reduceIte, smul_eq_mul, hd]
      ring
  | E3E => exact conePoly_E3E_eval hH hd u v
  | L2E => exact conePoly_L2E_eval hH hd u v
  | L2_3E => exact conePoly_L2_3E_eval hH hd u v
  | t2 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .t2 0 0) = (E * E).trace - 6
    conv_lhs =>
      dsimp only [conePoly, conePoly_t2]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, hd]
    ring
  | d2 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    exact conePoly_d2_eval hH hd
  | d3 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    exact conePoly_d3_eval hH hd
  | v0_5 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .v0_5 0 0) =
      5 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0) - 1
    conv_lhs =>
      dsimp only [conePoly, conePoly_v0_5]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    ring
  | c22_5 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .c22_5 0 0) =
      5 * (E 0 2 * E 2 0 + E 0 3 * E 3 0 + E 1 2 * E 2 1 + E 1 3 * E 3 1) - 1
    conv_lhs =>
      dsimp only [conePoly, conePoly_c22_5]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    ring
  | r0_ub_5 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .r0_ub_5 0 0) =
      1 - 5 * (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0)
    conv_lhs =>
      dsimp only [conePoly, conePoly_r0_ub_5]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    ring
  | r1_r0 =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    change monPolyEval (edges6 E) (conePoly .r1_r0 0 0) =
      (E 1 0 * E 0 1 + E 1 2 * E 2 1 + E 1 3 * E 3 1) -
      (E 0 1 * E 1 0 + E 0 2 * E 2 0 + E 0 3 * E 3 0)
    conv_lhs =>
      dsimp only [conePoly, conePoly_r1_r0]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    ring
  | g_rem =>
    dsimp only [coneDim] at u v
    have hu : u = 0 := Fin.eq_zero u; have hv : v = 0 := Fin.eq_zero v
    subst hu; subst hv
    exact conePoly_grem_eval hH hd

private def target4D31Entry (a b : Nat) : List (Nat × Int) :=
  target4D31Poly.filterMap fun (k, c) =>
    if (k % 9) / 3 == a && k % 3 == b then some (k / 9, c) else none

private def target4D31EntrySpec : Nat → Nat → List (Nat × Int)
  | 0, 0 => [(268435472, 4), (268439553, 4), (4294967552, 4), (4295032833, 4), (4296015888, 4), (4296019969, 4), (68719480832, 4), (68736253968, 4), (73014448384, 8), (73014509584, 8), (1099511693312, 4), (1099512680448, 4), (1099528405248, 4), (1099529453584, 4), (1099780067584, 8), (1099780128784, 8), (17592454480128, 4), (17592454545409, 4), (17660905586688, 4), (17660922298624, 4)]
  | 0, 1 => [(268439553, (-4)), (4294967552, 4), (4296015888, 4), (68719480832, (-4)), (1099528405248, 4), (1099529453584, 4), (17592454545409, (-4)), (17660905586688, (-4))]
  | 0, 2 => [(268435472, 4), (4295032833, (-4)), (4296019969, (-4)), (68736253968, 4), (1099511693312, (-4)), (1099512680448, (-4)), (17592454480128, 4), (17660922298624, 4)]
  | 1, 0 => [(4294967552, 4), (4295032833, 4), (68719480832, (-4)), (68736253968, (-4)), (1099512680448, (-4)), (1099529453584, (-4)), (17592454480128, 4), (17592454545409, 4)]
  | 1, 1 => [(16777217, 4), (268439553, 4), (4294967552, 4), (4295032833, 4), (4296015888, 4), (4296019969, 8), (68719480832, 4), (68736253968, 4), (73014448384, 8), (73014509584, 4), (1099512680448, 4), (1099528405248, 4), (1099529453584, 4), (1099780067584, 4), (17592187092992, 4), (17592203870209, 8), (17592454480128, 4), (17592454545409, 4), (17660905586688, 4), (17660922298624, 8)]
  | 1, 2 => [(16777217, 4), (268439553, 4), (4296015888, (-4)), (73014509584, (-4)), (1099528405248, 4), (1099780067584, 4), (17592187092992, (-4)), (17660905586688, (-4))]
  | 2, 0 => [(268435472, 4), (268439553, 4), (4296015888, 4), (4296019969, 4), (1099511693312, (-4)), (1099528405248, (-4)), (17660905586688, (-4)), (17660922298624, (-4))]
  | 2, 1 => [(16777217, 4), (4295032833, 4), (68736253968, 4), (73014509584, 4), (1099512680448, (-4)), (1099780067584, (-4)), (17592187092992, (-4)), (17592454480128, (-4))]
  | 2, 2 => [(16777217, 4), (268435472, 4), (268439553, 4), (4295032833, 4), (4296015888, 4), (4296019969, 4), (68736253968, 4), (73014509584, 4), (1099511693312, 4), (1099512680448, 4), (1099528405248, 4), (1099529453584, 8), (1099780067584, 4), (1099780128784, 8), (17592187092992, 4), (17592203870209, 8), (17592454480128, 4), (17592454545409, 8), (17660905586688, 4), (17660922298624, 4)]
  | _, _ => []

private lemma target4D31Entry_eq (a b : Fin 3) :
    target4D31Entry a.val b.val = target4D31EntrySpec a.val b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma polyEval_split9 (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (l : List (Nat × Int)) :
    polyEval z ξ l =
      ∑ a : Fin 3, ∑ b : Fin 3,
        monPolyEval z (l.filterMap fun (k, c) =>
          if (k % 9) / 3 == a.val && k % 3 == b.val then some (k / 9, c) else none) *
          star (ξ a) * ξ b := by
  induction l with
  | nil => simp [polyEval, monPolyEval]
  | cons t ts ih =>
    simp only [polyEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    let a0 : Fin 3 := ⟨(t.1 % 9) / 3, by omega⟩
    let b0 : Fin 3 := ⟨t.1 % 3, by omega⟩
    have hterm : (t.2 : ℂ) * keyEval z ξ t.1 =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (if (t.1 % 9) / 3 == a.val && t.1 % 3 == b.val then (t.2 : ℂ) * monEval z (t.1 / 9) else 0) *
            star (ξ a) * ξ b := by
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single b0]
        · simp [keyEval, a0, b0]; ring
        · intro b _ hb
          have hne : (t.1 % 3 == b.val) = false := beq_false_of_ne (fun e => hb (Fin.ext e.symm))
          simp [hne]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : ((t.1 % 9) / 3 == a.val) = false := beq_false_of_ne (fun e => ha (Fin.ext e.symm))
        simp [hne]
      · simp
    rw [hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [List.filterMap_cons]
    by_cases hc : ((t.1 % 9) / 3 == a.val && t.1 % 3 == b.val) = true
    · simp only [hc, ↓reduceIte, monPolyEval, List.map_cons, List.sum_cons]
      ring
    · have hcf : ((t.1 % 9) / 3 == a.val && t.1 % 3 == b.val) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]

set_option maxHeartbeats 1200000 in
private lemma target4D31Entry_eval_eq {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (a b : Fin 3) :
    monPolyEval (edges6 E) (target4D31Entry a.val b.val) =
      4 * (v31ᴴ * coordDeficit 4 E * v31) a b := by
  have hst : ∀ p q : Fin 4, star (E p q) = E q p := fun p q => by
    have h := congr_fun (congr_fun hH.eq q) p
    simpa [Matrix.conjTranspose_apply] using h
  have hper4 : permanent E = (conesS4List.map (permWeight E)).sum := by
    rw [← sum_permWeight_eq_permanent, cones_sum_perm4]
  have hcf4 : ∀ p q : Fin 4, coordFourier 4 E p q =
      (conesS4List.map fun g => if g q = p then permWeight E g else 0).sum :=
    fun p q => by rw [coordFourier_apply, cones_sum_perm4]
  have hM : (v31ᴴ * coordDeficit 4 E * v31) a b =
      ∑ i : Fin 4, ∑ j : Fin 4, star (v31 i a) * coordDeficit 4 E i j * v31 j b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hv00 : v31 0 0 = (1 / 2 : ℂ) := rfl
  have hv01 : v31 0 1 = (1 / 2 : ℂ) := rfl
  have hv02 : v31 0 2 = (1 / 2 : ℂ) := rfl
  have hv10 : v31 1 0 = (1 / 2 : ℂ) := rfl
  have hv11 : v31 1 1 = -(1 / 2 : ℂ) := rfl
  have hv12 : v31 1 2 = -(1 / 2 : ℂ) := rfl
  have hv20 : v31 2 0 = -(1 / 2 : ℂ) := rfl
  have hv21 : v31 2 1 = (1 / 2 : ℂ) := rfl
  have hv22 : v31 2 2 = -(1 / 2 : ℂ) := rfl
  have hv30 : v31 3 0 = -(1 / 2 : ℂ) := rfl
  have hv31_eq : v31 3 1 = -(1 / 2 : ℂ) := rfl
  have hv32 : v31 3 2 = (1 / 2 : ℂ) := rfl
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hstar_nhalf : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by norm_num
  rw [target4D31Entry_eq a b, hM]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  · conv_lhs =>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      dsimp only [target4D31EntrySpec]
      simp only [monPolyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monEval_expand]
      norm_num
      simp only [← Complex.star_def, edges6, hst]
    conv_rhs =>
      simp only [Fin.sum_univ_four, hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22,
        hv30, hv31_eq, hv32, hstar_half, hstar_nhalf, coordDeficit, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hper4, hcf4, conesS4List, permWeight,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
        Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.reduceEq,
        ↓reduceIte, hd]
    ring

/-- Exact evaluation of `target4D31Poly` as `4 * ξᴴ D_{(3,1)}(E) ξ`. -/
theorem target4D31Poly_eval_eq {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (ξ : Fin 3 → ℂ) :
    polyEval (edges6 E) ξ target4D31Poly =
      4 * (star ξ ⬝ᵥ ((permanent E • 1 - fourierBlock std31Rep E) *ᵥ ξ)) := by
  rw [std31_deficit_eq, polyEval_split9]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  change monPolyEval (edges6 E) (target4D31Entry a.val b.val) * star (ξ a) * ξ b = _
  rw [target4D31Entry_eval_eq hH hd a b]
  ring

/-- Helper: `1×1` matrix with real nonnegative entry `r ≥ 0` is PSD. -/
lemma posSemidef_fin1 {r : ℝ} (hr : 0 ≤ r) :
    (Matrix.of (fun _ _ : Fin 1 => (r : ℂ))).PosSemidef := by
  have hH : (Matrix.of (fun _ _ : Fin 1 => (r : ℂ))).IsHermitian := by
    ext i j; simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have hq : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin 1 => (r : ℂ)) *ᵥ x) =
      ((r * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply, Fin.sum_univ_one]
    have hx : star (x 0) * x 0 = ((‖x 0‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    push_cast
    linear_combination (r : ℂ) * hx
  rw [hq]
  exact_mod_cast mul_nonneg hr (sq_nonneg ‖x 0‖)

/-- PSD of all global `W_4` cones (`one, E, 3I-E, E(3I-E), L2E, L2_3E, t2, d2, d3`). -/
theorem global_cone_posSemidef {E : MatN 4} (hW : IsW4 E) :
    (coneMat E .one).PosSemidef ∧
    (coneMat E .E).PosSemidef ∧
    (coneMat E .threeSubE).PosSemidef ∧
    (coneMat E .E3E).PosSemidef ∧
    (coneMat E .L2E).PosSemidef ∧
    (coneMat E .L2_3E).PosSemidef ∧
    (coneMat E .t2).PosSemidef ∧
    (coneMat E .d2).PosSemidef ∧
    (coneMat E .d3).PosSemidef := by
  have hH := hW.psd.isHermitian
  let U : MatN 4 := (hH.eigenvectorUnitary : MatN 4)
  let ev : Fin 4 → ℝ := hH.eigenvalues
  have hU1 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hE_spec : E = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, ev, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hU_det : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
  have heig_conj : ∀ f : Fin 4 → ℂ, (∀ i, 0 ≤ f i) →
      (U * Matrix.diagonal f * Uᴴ).PosSemidef := fun f hf =>
    (Matrix.posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same U
  have hshift_spec : ∀ t : ℝ, (t : ℂ) • (1 : MatN 4) - E =
      U * Matrix.diagonal (fun i => ((t - ev i : ℝ) : ℂ)) * Uᴴ := by
    intro t
    have ht1 : (t : ℂ) • (1 : MatN 4) = U * Matrix.diagonal (fun _ => (t : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin 4 => (t : ℂ)) = (t : ℂ) • (1 : MatN 4) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hsub : Matrix.diagonal (fun _ : Fin 4 => (t : ℂ)) -
        Matrix.diagonal (fun i => (ev i : ℂ)) =
        Matrix.diagonal (fun i => ((t - ev i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [ht1, hE_spec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  have hdet_shift : ∀ t : ℝ, ((t : ℂ) • (1 : MatN 4) - E).det =
      ((∏ i : Fin 4, (t - ev i) : ℝ) : ℂ) := by
    intro t
    rw [hshift_spec t, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have : U.det * (∏ i : Fin 4, ((t - ev i : ℝ) : ℂ)) * Uᴴ.det =
        ∏ i : Fin 4, ((t - ev i : ℝ) : ℂ) := by
      linear_combination (∏ i : Fin 4, ((t - ev i : ℝ) : ℂ)) * hU_det
    rw [this, Complex.ofReal_prod]
  have h3sub : ((3 : ℂ) • (1 : MatN 4) - E).PosSemidef := by
    have hs := hshift_spec 3
    norm_num only [Complex.ofReal_ofNat] at hs
    rw [hs]
    exact heig_conj _ fun i => by exact_mod_cast sub_nonneg.mpr (hW.lam_lt_three i).le
  have hE3E : (E * ((3 : ℂ) • (1 : MatN 4) - E)).PosSemidef := by
    have hs := hshift_spec 3
    norm_num only [Complex.ofReal_ofNat] at hs
    have hmul : E * ((3 : ℂ) • (1 : MatN 4) - E) =
        U * Matrix.diagonal (fun i => ((ev i * (3 - ev i) : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hs, hE_spec]
      calc
        U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => ((3 - ev i : ℝ) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => ((3 - ev i : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i * (3 - ev i) : ℝ) : ℂ)) * Uᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp
    rw [hmul]
    exact heig_conj _ fun i => by
      exact_mod_cast mul_nonneg (hW.psd.eigenvalues_nonneg i) (sub_nonneg.mpr (hW.lam_lt_three i).le)
  -- Spectral parameters a > 2, b ≥ 0, c ≥ 0, d = 0 with a + b + c = 4
  have htr_ev : ∑ i : Fin 4, ev i = 4 := by
    have hc : ((∑ i : Fin 4, ev i : ℝ) : ℂ) = 4 := by
      have htr : E.trace = ∑ i : Fin 4, (ev i : ℂ) := by
        conv_lhs => rw [hE_spec]
        calc
          (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ).trace
              = (Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)))).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
                rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
          _ = ∑ i : Fin 4, (ev i : ℂ) := by simp [Matrix.trace, Matrix.diag]
      have h4 : E.trace = 4 := by
        simp [Matrix.trace, Matrix.diag, hW.diag_one]
      rw [Complex.ofReal_sum, ← htr, h4]
    exact_mod_cast hc
  have htr_sq : (E * E).trace = ((∑ i : Fin 4, ev i ^ 2 : ℝ) : ℂ) := by
    have hm : E * E = U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hE_spec]
      calc
        U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [sq]
    rw [hm]
    calc
      (U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ).trace
          = (Uᴴ * (U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ))).trace := by
            rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ = ((∑ i : Fin 4, ev i ^ 2 : ℝ) : ℂ) := by simp [Matrix.trace, Matrix.diag]
  have hdet_ev : ∏ i : Fin 4, ev i = 0 := by
    have hc : ((∏ i : Fin 4, ev i : ℝ) : ℂ) = 0 := by
      have hd0 := hdet_shift 0
      simp only [Complex.ofReal_zero, zero_smul, zero_sub, zero_sub] at hd0
      have hneg : (-E).det = E.det := by
        rw [Matrix.det_neg]; norm_num
      have hp : ∏ i : Fin 4, (-ev i) = ∏ i : Fin 4, ev i := by
        simp [Fin.prod_univ_four]
      rw [hneg, hW.det_zero, hp] at hd0
      exact hd0.symm
    exact_mod_cast hc
  obtain ⟨k, hk⟩ := hW.lam_gt_two
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 4, ev j0 = 0 := by
    simpa using Finset.prod_eq_zero_iff.mp hdet_ev
  have hkj : k ≠ j0 := by
    intro e; have : ev k = 0 := e ▸ hj0; linarith
  -- t2: ∑ ev_i² - 6 ≥ 0
  have ht2_nn : 0 ≤ (∑ i : Fin 4, ev i ^ 2) - 6 := by
    have hother : ∑ i ∈ (Finset.univ.erase k).erase j0, ev i = 4 - ev k := by
      have h1 := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ k)
      have hj0_mem : j0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase k) ev hj0_mem
      linarith
    have hcard : ((Finset.univ.erase k).erase j0).card = 2 := by
      have hj0_mem : j0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hj0_mem, Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp
    have hcs : (∑ i ∈ (Finset.univ.erase k).erase j0, ev i) ^ 2 ≤
        2 * ∑ i ∈ (Finset.univ.erase k).erase j0, ev i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ.erase k).erase j0) (fun _ => (1 : ℝ)) ev
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_ofNat] at h
      exact h
    have hsq_sum : ∑ i : Fin 4, ev i ^ 2 =
        ev k ^ 2 + ∑ i ∈ (Finset.univ.erase k).erase j0, ev i ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => ev i ^ 2) (Finset.mem_univ k)
      have hj0_mem : j0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase k) (fun i => ev i ^ 2) hj0_mem
      rw [hj0] at h2; norm_num at h2; linarith
    have hk_gt : 2 < ev k := hk
    nlinarith
  -- d2: -det(2I - E) ≥ 0
  have hd2_nn : 0 ≤ -(∏ i : Fin 4, (2 - ev i)) := by
    have hj_lt : ∀ i : Fin 4, i ≠ k → ev i < 2 := by
      intro i hik
      have hle : ∑ r ∈ ({k, i} : Finset (Fin 4)), ev r ≤ ∑ r : Fin 4, ev r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => hW.psd.eigenvalues_nonneg r)
      have hpair : ev k + ev i ≤ ∑ r : Fin 4, ev r := by
        simpa [Finset.sum_insert, Ne.symm hik] using hle
      have hk_gt : 2 < ev k := hk
      linarith
    rw [← Finset.mul_prod_erase Finset.univ (fun i => 2 - ev i) (Finset.mem_univ k)]
    have hneg : 2 - ev k < 0 := by have hk_gt : 2 < ev k := hk; linarith
    have hpos : 0 < ∏ i ∈ Finset.univ.erase k, (2 - ev i) :=
      Finset.prod_pos fun i hi => sub_pos.mpr (hj_lt i (Finset.mem_erase.mp hi).1)
    nlinarith
  -- d3: det(3I - E) ≥ 0
  have hd3_nn : 0 ≤ ∏ i : Fin 4, (3 - ev i) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hW.lam_lt_three i).le
  refine ⟨?_, hW.psd, h3sub, hE3E, exterior2_posSemidef hW.psd, exterior2_posSemidef h3sub,
    ?_, ?_, ?_⟩
  · change (Matrix.of (fun _ _ : Fin 1 => ((1 : ℝ) : ℂ))).PosSemidef
    exact posSemidef_fin1 (by norm_num)
  · change (Matrix.of (fun _ _ : Fin 1 => (E * E).trace - 6)).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 => (E * E).trace - 6) =
        Matrix.of (fun _ _ : Fin 1 => (((∑ i : Fin 4, ev i ^ 2) - 6 : ℝ) : ℂ)) := by
      ext i j; simp [htr_sq]
    rw [hEq]; exact posSemidef_fin1 ht2_nn
  · change (Matrix.of (fun _ _ : Fin 1 => -(((2 : ℂ) • (1 : MatN 4) - E).det))).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 => -(((2 : ℂ) • (1 : MatN 4) - E).det)) =
        Matrix.of (fun _ _ : Fin 1 => ((-(∏ i : Fin 4, (2 - ev i)) : ℝ) : ℂ)) := by
      ext i j
      have hd2 := hdet_shift 2
      norm_num only [Complex.ofReal_ofNat] at hd2
      simp [hd2]
    rw [hEq]; exact posSemidef_fin1 hd2_nn
  · change (Matrix.of (fun _ _ : Fin 1 => ((3 : ℂ) • (1 : MatN 4) - E).det)).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 => ((3 : ℂ) • (1 : MatN 4) - E).det) =
        Matrix.of (fun _ _ : Fin 1 => ((∏ i : Fin 4, (3 - ev i) : ℝ) : ℂ)) := by
      ext i j
      have hd3 := hdet_shift 3
      norm_num only [Complex.ofReal_ofNat] at hd3
      simp [hd3]
    rw [hEq]; exact posSemidef_fin1 hd3_nn

end
end LiebSolvable
