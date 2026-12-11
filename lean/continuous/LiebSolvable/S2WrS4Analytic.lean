module

public import LiebSolvable.LiebCore
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-!
Partial formalization only. The results below cover the subgroup, its cardinality,
the absolute row sum and its normalization, the entrywise AM–GM estimate, scalar
inequalities for the compression argument, and the averaging calculation in
six-edge polynomial coordinates.

I have not completed the Fock metric lift and its iteration to derive the
twelve ordered minorants from positive semidefiniteness. Thus the averaging
result below has an ordered-minorant hypothesis; this is not an unconditional
proof of Eq. (1) or of `hasPropertyP_s2WrS4`.
-/

abbrev WrSlot := Fin 4 × Fin 2
abbrev WrMatrix := Matrix WrSlot WrSlot ℂ
abbrev WrParams := Equiv.Perm (Fin 4) × (Fin 4 → Equiv.Perm (Fin 2))

def wrBlockPerm (π : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)) :
    Equiv.Perm WrSlot where
  toFun x := (π x.1, τ x.1 x.2)
  invFun x := (π.symm x.1, (τ (π.symm x.1)).symm x.2)
  left_inv := by
    rintro ⟨i, b⟩
    simp
  right_inv := by
    rintro ⟨i, b⟩
    simp

def s2WrS4 : Subgroup (Equiv.Perm WrSlot) where
  carrier := {g | ∃ (π : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)),
    g = wrBlockPerm π τ}
  one_mem' := by
    refine ⟨1, fun _ => 1, ?_⟩
    apply Equiv.ext
    rintro ⟨i, b⟩
    rfl
  mul_mem' := by
    rintro g h ⟨π, τ, rfl⟩ ⟨ρ, υ, rfl⟩
    refine ⟨π * ρ, fun i => τ (ρ i) * υ i, ?_⟩
    apply Equiv.ext
    intro x
    rfl
  inv_mem' := by
    rintro g ⟨π, τ, rfl⟩
    refine ⟨π.symm, fun i => (τ (π.symm i)).symm, ?_⟩
    apply Equiv.ext
    intro x
    rfl

def wrParamMap (x : WrParams) : s2WrS4 :=
  ⟨wrBlockPerm x.1 x.2, ⟨x.1, x.2, rfl⟩⟩

def wrParamEquiv : WrParams ≃ s2WrS4 :=
  Equiv.ofBijective wrParamMap (by
    constructor
    · intro x y h
      apply Prod.ext
      · apply Equiv.ext
        intro i
        exact congrArg (fun g : s2WrS4 => (g.val (i, 0)).1) h
      · funext i
        apply Equiv.ext
        intro b
        exact congrArg (fun g : s2WrS4 => (g.val (i, b)).2) h
    · rintro ⟨g, hg⟩
      change ∃ (π : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)),
        g = wrBlockPerm π τ at hg
      obtain ⟨π, τ, he⟩ := hg
      exact ⟨(π, τ), Subtype.ext he.symm⟩)

theorem card_s2WrS4 : Fintype.card s2WrS4 = 384 := by
  classical
  rw [← Fintype.card_congr wrParamEquiv]
  norm_num [WrParams, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    Nat.factorial]

def wrPairW (A : WrMatrix) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    ‖A (i, 0) (j, 0) * A (i, 1) (j, 1)‖ +
    ‖A (i, 0) (j, 1) * A (i, 1) (j, 0)‖

def wrPairP (A : WrMatrix) (i : Fin 4) : ℝ := wrPairW A i i

def wrPairNormalized (A : WrMatrix) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => wrPairW A i j / Real.sqrt (wrPairP A i * wrPairP A j)

theorem wrPairNormalized_diag (A : WrMatrix) (i : Fin 4) (hi : 0 < wrPairP A i) :
    wrPairNormalized A i i = 1 := by
  change wrPairP A i / Real.sqrt (wrPairP A i * wrPairP A i) = 1
  rw [Real.sqrt_mul_self hi.le, div_self hi.ne']

def wrPairC (A : WrMatrix) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    (‖A (i, 0) (j, 0)‖ ^ 2 + ‖A (i, 1) (j, 1)‖ ^ 2 +
     ‖A (i, 0) (j, 1)‖ ^ 2 + ‖A (i, 1) (j, 0)‖ ^ 2) / 2

theorem wrPairW_le_pairC (A : WrMatrix) (i j : Fin 4) :
    wrPairW A i j ≤ wrPairC A i j := by
  simp only [wrPairW, wrPairC, norm_mul]
  nlinarith only [
    sq_nonneg (‖A (i, 0) (j, 0)‖ - ‖A (i, 1) (j, 1)‖),
    sq_nonneg (‖A (i, 0) (j, 1)‖ - ‖A (i, 1) (j, 0)‖)]

theorem wrPairC_diag_of_balanced (A : WrMatrix) (i : Fin 4)
    (hd : ‖A (i, 0) (i, 0)‖ = ‖A (i, 1) (i, 1)‖)
    (hc : ‖A (i, 0) (i, 1)‖ = ‖A (i, 1) (i, 0)‖) :
    wrPairC A i i = wrPairP A i := by
  simp only [wrPairC, wrPairP, wrPairW, norm_mul, hd, hc]
  ring

private def wrSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem wr_one_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ wrSwap := by
  intro h
  have hh := congrArg (fun g : Equiv.Perm (Fin 2) => g 0) h
  simp [wrSwap] at hh

private theorem wr_perm_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, wrSwap} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, Nat.factorial, wr_one_ne_swap]

private def wrTerm (A : WrMatrix) (i j : Fin 4) (σ : Equiv.Perm (Fin 2)) : ℝ :=
  ‖A (i, 0) (j, σ 0) * A (i, 1) (j, σ 1)‖

private theorem wrTerm_sum (A : WrMatrix) (i j : Fin 4) :
    (∑ σ : Equiv.Perm (Fin 2), wrTerm A i j σ) = wrPairW A i j := by
  classical
  have hn : (1 : Equiv.Perm (Fin 2)) ∉ ({wrSwap} : Finset _) := by
    simpa using wr_one_ne_swap
  rw [wr_perm_two_univ, Finset.sum_insert hn, Finset.sum_singleton]
  simp [wrTerm, wrPairW, wrSwap]

private def wrForwardWeight (A : WrMatrix) (g : Equiv.Perm WrSlot) : ℂ :=
  ∏ z, A z (g z)

private theorem wrForwardWeight_block (A : WrMatrix)
    (π : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)) :
    ‖wrForwardWeight A (wrBlockPerm π τ)‖ =
      ∏ i : Fin 4, wrTerm A i (π i) (τ i) := by
  classical
  change ‖∏ z : Fin 4 × Fin 2, A z (π z.1, τ z.1 z.2)‖ = _
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, norm_prod, norm_mul, wrTerm]

private theorem wr_forward_sum (A : WrMatrix) :
    (∑ g : s2WrS4, ‖wrForwardWeight A g.val‖) =
      ∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, wrPairW A i (π i) := by
  classical
  calc
    _ = ∑ x : WrParams, ‖wrForwardWeight A (wrBlockPerm x.1 x.2)‖ :=
      (wrParamEquiv.sum_comp (fun g : s2WrS4 => ‖wrForwardWeight A g.val‖)).symm
    _ = ∑ π : Equiv.Perm (Fin 4), ∑ τ : Fin 4 → Equiv.Perm (Fin 2),
          ∏ i : Fin 4, wrTerm A i (π i) (τ i) := by
      simp only [WrParams, Fintype.sum_prod_type, wrForwardWeight_block]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro π _
      calc
        _ = ∏ i : Fin 4, ∑ σ : Equiv.Perm (Fin 2), wrTerm A i (π i) σ :=
          (Fintype.prod_sum _).symm
        _ = _ := by simp_rw [wrTerm_sum]

/-- The right hand side is the real permanent of the matrix of pair weights. -/
theorem sum_norm_permWeight_s2WrS4 (A : WrMatrix) :
    (∑ g : s2WrS4, ‖permWeight A g.val‖) =
      ∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, wrPairW A i (π i) :=
  wr_forward_sum A

theorem sum_norm_permWeight_s2WrS4_normalized (A : WrMatrix)
    (hP : ∀ i, 0 < wrPairP A i) :
    (∑ g : s2WrS4, ‖permWeight A g.val‖) =
      (∏ i, wrPairP A i) *
        (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, wrPairNormalized A i (π i)) := by
  classical
  have hpos : 0 < ∏ i, wrPairP A i := Finset.prod_pos fun i _ => hP i
  have he (π : Equiv.Perm (Fin 4)) :
      (∏ i : Fin 4, wrPairNormalized A i (π i)) =
        (∏ i : Fin 4, wrPairW A i (π i)) / (∏ i, wrPairP A i) := by
    have hs (i : Fin 4) :
        Real.sqrt (wrPairP A i * wrPairP A (π i)) =
          Real.sqrt (wrPairP A i) * Real.sqrt (wrPairP A (π i)) :=
      Real.sqrt_mul (hP i).le _
    have hsquare :
        (∏ i, Real.sqrt (wrPairP A i)) * (∏ i, Real.sqrt (wrPairP A i)) =
          ∏ i, wrPairP A i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      exact Real.mul_self_sqrt (hP i).le
    simp only [wrPairNormalized, hs, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [Fintype.prod_equiv π (fun i => Real.sqrt (wrPairP A (π i))) (fun i => Real.sqrt (wrPairP A i))
      (fun _ => rfl), hsquare]
  rw [sum_norm_permWeight_s2WrS4, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro π _
  rw [he]
  field_simp [hpos.ne']

theorem s2WrS4_abs_row_bound_of_minorant (A : WrMatrix)
    (hP : ∀ i, 0 < wrPairP A i)
    (hm : (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, wrPairNormalized A i (π i)) ≤
      (permanent A).re / (∏ i, wrPairP A i)) :
    (∑ g : s2WrS4, ‖permWeight A g.val‖) ≤ (permanent A).re := by
  classical
  have hpos : 0 < ∏ i, wrPairP A i := Finset.prod_pos fun i _ => hP i
  rw [sum_norm_permWeight_s2WrS4_normalized A hP, mul_comm]
  exact (le_div_iff₀ hpos).mp hm

/-- Homogeneous terminal scalar estimate, including the zero-scale case. -/
theorem wr_terminal_scalar {s x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    s ^ 2 + (5 / 3 : ℝ) * x ^ 2 ≤ (s + |x - y|) ^ 2 + 2 * y ^ 2 := by
  nlinarith only [
    mul_nonneg (sub_nonneg.mpr hxs) (abs_nonneg (x - y)),
    mul_nonneg hx (sub_nonneg.mpr (le_abs_self (x - y))),
    sq_abs (x - y), sq_nonneg (2 * x - 3 * y)]

theorem wr_schur_scalar {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ) :
    p * q / (p + q) * Complex.normSq a ≤
      p * Complex.normSq b + q * Complex.normSq (a + b) := by
  have h : p * q * Complex.normSq a ≤
      (p * Complex.normSq b + q * Complex.normSq (a + b)) * (p + q) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith only [sq_nonneg ((p + q) * b.re + q * a.re),
      sq_nonneg ((p + q) * b.im + q * a.im)]
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ (add_pos hp hq)).mpr h

/-- Here `6 / (11*r - 6)` is `α / (r - α)` for `α = 6/11`. -/
theorem wr_compression_gain {r b : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) (hb' : b ≤ 2) :
    1 + b ≤ r * (1 + 6 / (11 * r - 6) * b) := by
  have hd : 0 < 11 * r - 6 := by linarith
  have h0 : 0 ≤ (r - 1) * (11 * r - 6) := mul_nonneg (sub_nonneg.mpr hr) hd.le
  have h2 : 0 ≤ 11 * r ^ 2 - 27 * r + 18 := by
    nlinarith only [sq_nonneg (22 * r - 27)]
  have h : (1 + b) * (11 * r - 6) ≤ r * ((11 * r - 6) + 6 * b) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb') h0, mul_nonneg hb h2]
  calc
    1 + b ≤ r * ((11 * r - 6) + 6 * b) / (11 * r - 6) := (le_div_iff₀ hd).mpr h
    _ = r * (1 + 6 / (11 * r - 6) * b) := by
      have hne : 11 * r - 6 ≠ 0 := hd.ne'
      rw [mul_div_assoc, add_div, div_self hne, mul_div_right_comm]

/-! Six-edge coordinates, in order `01,02,03,12,13,23`. -/

def wrX (a b c d e f : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2

def wrT (a b c d e f : ℝ) : ℝ :=
  2 * (a*b*d + a*c*e + b*c*f + d*e*f)

def wrV (a b c d e f : ℝ) : ℝ :=
  (a*b)^2 + (a*c)^2 + (b*c)^2 +
  (a*d)^2 + (a*e)^2 + (d*e)^2 +
  (b*d)^2 + (b*f)^2 + (d*f)^2 +
  (c*e)^2 + (c*f)^2 + (e*f)^2

def wrDisjoint (a b c d e f : ℝ) : ℝ :=
  (a*f)^2 + (b*e)^2 + (c*d)^2

def wrCycles (a b c d e f : ℝ) : ℝ :=
  2 * (a*c*d*f + a*b*e*f + b*c*d*e)

def wrPerm4Poly (a b c d e f : ℝ) : ℝ :=
  1 + wrX a b c d e f + wrT a b c d e f + wrDisjoint a b c d e f + wrCycles a b c d e f

/-- Polynomial `per(T_i) + (2/3) (T_i)_{jj} (T_i)_{kl}²`, in the
coordinate order `ij,ik,il,jk,jl,kl`. -/
def wrOrdered (a b c d e f : ℝ) : ℝ :=
  let t : ℝ := 10 / 11
  let x := 1 + t * a^2
  let y := 1 + t * b^2
  let z := 1 + t * c^2
  let u := d + t*a*b
  let v := e + t*a*c
  let w := f + t*b*c
  x*y*z + x*w^2 + y*v^2 + z*u^2 + 2*u*v*w + (2/3 : ℝ)*x*w^2

private def wrTruncated (a b c d e f : ℝ) : ℝ :=
  let p := 1 + d^2 + e^2 + f^2 + 2*d*e*f
  p + (10/11 : ℝ) * (wrPerm4Poly a b c d e f - p) +
    (2/3 : ℝ) * (f + (10/11 : ℝ)*b*c)^2

set_option maxHeartbeats 2000000 in
private theorem wrTruncated_le {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    wrTruncated a b c d e f ≤ wrOrdered a b c d e f := by
  apply sub_nonneg.mp
  dsimp only [wrTruncated, wrOrdered, wrPerm4Poly, wrX, wrT, wrDisjoint, wrCycles]
  ring_nf
  positivity

private theorem wr_disjoint_two {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    2 * (x*y)^2 ≤ x^2 + y^2 := by
  have hxx : x^2 ≤ 1 := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx'), hx']
  have hyy : y^2 ≤ 1 := by nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy'), hy']
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hyy),
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hxx)]

private theorem wr_cycles_le (a b c d e f : ℝ) :
    wrCycles a b c d e f ≤ wrV a b c d e f / 2 := by
  dsimp only [wrCycles, wrV]
  nlinarith only [sq_nonneg (a*c - d*f), sq_nonneg (a*d - c*f),
    sq_nonneg (a*b - e*f), sq_nonneg (a*e - b*f),
    sq_nonneg (b*c - d*e), sq_nonneg (b*d - c*e)]

set_option maxHeartbeats 4000000 in
/-- Arithmetic part of the averaging step. The two losses are bounded by
`wrDisjoint ≤ wrX / 2` and `wrCycles ≤ wrV / 2`. -/
theorem wr_average_ordered (w : Matrix (Fin 4) (Fin 4) ℝ) (m : ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1)
    (hs : ∀ i j, w j i = w i j)
    (ho : ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
      wrOrdered (w i j) (w i k) (w i l) (w j k) (w j l) (w k l) ≤ m) :
    let a := w 0 1
    let b := w 0 2
    let c := w 0 3
    let d := w 1 2
    let e := w 1 3
    let f := w 2 3
    wrPerm4Poly a b c d e f + (2/99 : ℝ) * wrX a b c d e f +
      (1/12 : ℝ) * wrT a b c d e f + (1/2178 : ℝ) * wrV a b c d e f ≤ m := by
  have cut (i j k l : Fin 4) (hh : [i,j,k,l].Nodup) :
      wrTruncated (w i j) (w i k) (w i l) (w j k) (w j l) (w k l) ≤ m :=
    (wrTruncated_le (hw0 i j) (hw0 i k) (hw0 i l)
      (hw0 j k) (hw0 j l) (hw0 k l)).trans (ho i j k l hh)
  have h01 := cut 0 1 2 3 (by decide)
  have h02 := cut 0 2 1 3 (by decide)
  have h03 := cut 0 3 1 2 (by decide)
  have h10 := cut 1 0 2 3 (by decide)
  have h12 := cut 1 2 0 3 (by decide)
  have h13 := cut 1 3 0 2 (by decide)
  have h20 := cut 2 0 1 3 (by decide)
  have h21 := cut 2 1 0 3 (by decide)
  have h23 := cut 2 3 0 1 (by decide)
  have h30 := cut 3 0 1 2 (by decide)
  have h31 := cut 3 1 0 2 (by decide)
  have h32 := cut 3 2 0 1 (by decide)
  simp only [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] at h02 h03 h10 h12 h13 h20 h21 h23 h30 h31 h32
  have hD :
      wrDisjoint (w 0 1) (w 0 2) (w 0 3) (w 1 2) (w 1 3) (w 2 3) ≤
        wrX (w 0 1) (w 0 2) (w 0 3) (w 1 2) (w 1 3) (w 2 3) / 2 := by
    dsimp only [wrDisjoint, wrX]
    nlinarith only [
      wr_disjoint_two (hw0 0 1) (hw1 0 1) (hw0 2 3) (hw1 2 3),
      wr_disjoint_two (hw0 0 2) (hw1 0 2) (hw0 1 3) (hw1 1 3),
      wr_disjoint_two (hw0 0 3) (hw1 0 3) (hw0 1 2) (hw1 1 2)]
  have hC := wr_cycles_le (w 0 1) (w 0 2) (w 0 3) (w 1 2) (w 1 3) (w 2 3)
  have hsum := add_le_add
    (add_le_add (add_le_add h01 h02) h03)
    (add_le_add (add_le_add (add_le_add h10 h12) h13)
      (add_le_add (add_le_add (add_le_add h20 h21) h23)
        (add_le_add (add_le_add h30 h31) h32)))
  have htotal := add_le_add
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1/12))
    (mul_le_mul_of_nonneg_left (add_le_add hD hC) (by norm_num : (0 : ℝ) ≤ 1/11))
  apply sub_nonneg.mp
  convert (sub_nonneg.mpr htotal) using 1
  dsimp only [wrTruncated, wrPerm4Poly, wrX, wrT, wrV, wrDisjoint, wrCycles]
  ring

end LiebSolvable
