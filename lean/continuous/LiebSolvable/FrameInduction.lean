module

public import LiebSolvable.LiebCore

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-!
Partial module. The parts addressed here are the subgroup construction, the
rectangular Gram/frame bound equivalence (including a zero bound), and the
scalar corner and threshold arguments. I do not have the formalized Fock cut,
root-cell inequality, and frame splitting needed to conclude the induction
theorem or its corollaries.
-/

def wreathSubgroup {a : ℕ} (L : Subgroup (Equiv.Perm (Fin a))) (b : ℕ) :
    Subgroup (Equiv.Perm (Fin b × Fin a)) where
  carrier := {g | ∃ (π : Equiv.Perm (Fin b)) (τ : Fin b → L),
    ∀ i j, g (i, j) = (π i, (τ i : Equiv.Perm (Fin a)) j)}
  one_mem' := ⟨1, fun _ => 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨π, τ, hg⟩ ⟨σ, υ, hh⟩
    refine ⟨π * σ, fun i => τ (σ i) * υ i, ?_⟩
    intro i j
    change g (h (i, j)) =
      (π (σ i), (τ (σ i) : Equiv.Perm (Fin a)) ((υ i : Equiv.Perm (Fin a)) j))
    rw [hh, hg]
  inv_mem' := by
    rintro g ⟨π, τ, hg⟩
    refine ⟨π.symm, fun i => (τ (π.symm i))⁻¹, ?_⟩
    intro i j
    apply g.injective
    change g (g.symm (i, j)) =
      g (π.symm i, (τ (π.symm i) : Equiv.Perm (Fin a)).symm j)
    rw [g.apply_symm_apply, hg]
    simp

section Frame

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem frameConjugatePSD {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (V : Matrix κ ι ℂ) : (V * M * Vᴴ).PosSemidef :=
  hM.mul_mul_conjTranspose_same V

private theorem frameScalePSD {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • M).PosSemidef := by
  let d : ℂ := ↑(Real.sqrt r)
  let E : Matrix ι ι ℂ := d • 1
  have hd : d * d = (r : ℂ) := by
    dsimp only [d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have hE : Eᴴ = E := by simp [E, d, Matrix.conjTranspose_smul]
  have h := frameConjugatePSD hM E
  rw [hE] at h
  simpa only [E, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, hd] using h

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem frameZeroOfNegGramPSD (V : Matrix κ ι ℂ)
    (h : (-(Vᴴ * V)).PosSemidef) : V = 0 := by
  funext i j
  change V i j = 0
  have hneg : (0 : ℂ) ≤ (-(Vᴴ * V)) j j := Matrix.PosSemidef.diag_nonneg h
  have hn : (Vᴴ * V) j j ≤ 0 := neg_nonneg.mp hneg
  have hterm (k : κ) : 0 ≤ Vᴴ j k * V k j := by
    change 0 ≤ star (V k j) * V k j
    exact star_mul_self_nonneg _
  have hle : Vᴴ j i * V i j ≤ (Vᴴ * V) j j := by
    simpa only [Matrix.mul_apply] using
      (Finset.single_le_sum
        (fun k (_ : k ∈ (Finset.univ : Finset κ)) => hterm k)
        (Finset.mem_univ i))
  have hz := le_antisymm (hle.trans hn) (hterm i)
  change star (V i j) * V i j = 0 at hz
  simpa [mul_eq_zero] using hz

/-- The positive-bound case uses the square-completion identity
`c D = Dᴴ D + V (c I - Vᴴ V) Vᴴ`, with `D = c I - V Vᴴ`. -/
private theorem frameBoundForward (V : Matrix κ ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ((c : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).PosSemidef) :
    ((c : ℂ) • (1 : Matrix κ κ ℂ) - V * Vᴴ).PosSemidef := by
  rcases eq_or_lt_of_le hc with he | hp
  · subst c
    have hz := frameZeroOfNegGramPSD V (by simpa using h)
    rw [hz]
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix κ κ ℂ).PosSemidef)
  · let D : Matrix κ κ ℂ := (c : ℂ) • 1 - V * Vᴴ
    have hD : Dᴴ = D := by
      simp [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
    have h₁ : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
    have h₂ := frameConjugatePSD h V
    have heq :
        Dᴴ * D + V * ((c : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V) * Vᴴ = (c : ℂ) • D := by
      rw [hD]
      dsimp only [D]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub]
      abel
    have hscaled : ((c : ℂ) • D).PosSemidef := by
      rw [← heq]
      exact h₁.add h₂
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    change D.PosSemidef
    simpa only [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hc', one_smul] using
      (frameScalePSD hscaled (inv_nonneg.mpr hp.le))

theorem gram_bound_iff_frame_bound (V : Matrix κ ι ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).PosSemidef ↔
      ((c : ℂ) • (1 : Matrix κ κ ℂ) - V * Vᴴ).PosSemidef := by
  refine ⟨frameBoundForward V hc, fun h => ?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (frameBoundForward Vᴴ hc (by simpa only [Matrix.conjTranspose_conjTranspose] using h))

end Frame

section Corners

variable {ι : Type*} [DecidableEq ι]

def frameSlotProd (v : ℝ) (z : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, (1 - (1 - v) * z i)

def frameSlotSum (v : ℝ) (z : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ j ∈ s, z j * ∏ i ∈ s.erase j, (1 - (1 - v) * z i)

private theorem frameSlotSum_insert (v : ℝ) (z : ι → ℝ) {s : Finset ι} {i : ι}
    (hi : i ∉ s) :
    frameSlotSum v z (insert i s) =
      z i * frameSlotProd v z s + (1 - (1 - v) * z i) * frameSlotSum v z s := by
  unfold frameSlotSum frameSlotProd
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := by rintro rfl; exact hi hj
  have he : (insert i s).erase j = insert i (s.erase j) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [hij]
    · simp [hk]
  have hi' : i ∉ s.erase j := by simp [hi]
  rw [he, Finset.prod_insert hi']
  ring

private theorem frameBlend_le {x y t M : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hx : x ≤ M) (hy : y ≤ M) : (1 - t) * x + t * y ≤ M := by
  calc
    _ ≤ (1 - t) * M + t * M :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hy ht.1)
    _ = M := by ring

/-- Carrying a coefficient for the product as well as the sum lets the
induction work with arbitrary finite sets, without reindexing the slots. -/
private theorem frameCornerAux (v : ℝ) (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (s : Finset ι) (u w : ℝ) :
    ∃ k : ℕ, k ≤ s.card ∧
      u * frameSlotSum v z s + w * frameSlotProd v z s ≤
        u * (k : ℝ) * v ^ (k - 1) + w * v ^ k := by
  induction s using Finset.induction_on generalizing u w with
  | empty =>
    exact ⟨0, by simp, by simp [frameSlotSum, frameSlotProd]⟩
  | @insert i s hi ih =>
    let x := u * frameSlotSum v z s + w * frameSlotProd v z s
    let y := (u * v) * frameSlotSum v z s + (w * v + u) * frameSlotProd v z s
    have hp : frameSlotProd v z (insert i s) =
        (1 - (1 - v) * z i) * frameSlotProd v z s := by
      simp [frameSlotProd, hi]
    have hsplit :
        u * frameSlotSum v z (insert i s) + w * frameSlotProd v z (insert i s) =
          (1 - z i) * x + z i * y := by
      rw [frameSlotSum_insert v z hi, hp]
      dsimp only [x, y]
      ring
    have hcard : (insert i s).card = s.card + 1 := by simp [hi]
    rw [hsplit]
    by_cases hxy : x ≤ y
    · obtain ⟨k, hk, hval⟩ := ih (u * v) (w * v + u)
      refine ⟨k + 1, by omega, ?_⟩
      calc
        _ ≤ y := frameBlend_le (hz i) hxy le_rfl
        _ ≤ (u * v) * (k : ℝ) * v ^ (k - 1) + (w * v + u) * v ^ k := hval
        _ = _ := by
          cases k <;> simp [pow_succ] <;> ring
    · obtain ⟨k, hk, hval⟩ := ih u w
      exact ⟨k, by omega,
        (frameBlend_le (hz i) le_rfl (le_of_not_ge hxy)).trans hval⟩

/-- Witness form of the bound by the largest nonempty corner. -/
theorem frameSlotSum_le_corner (v : ℝ) (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ s.card ∧ frameSlotSum v z s ≤ (k : ℝ) * v ^ (k - 1) := by
  obtain ⟨k, hk, h⟩ := frameCornerAux v z hz s 1 0
  cases k with
  | zero =>
    have hx : frameSlotSum v z s ≤ 0 := by simpa using h
    refine ⟨1, le_rfl, Finset.card_pos.mpr hs, ?_⟩
    simpa using hx.trans (by norm_num : (0 : ℝ) ≤ 1)
  | succ k =>
    exact ⟨k + 1, by omega, hk, by simpa using h⟩

private theorem frameSuccCorner_le_one {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1 / 2)
    (k : ℕ) : ((k : ℝ) + 1) * v ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ (k : ℝ) + 2 by positivity)
    have hk : ((k : ℝ) + 2) * v ≤ (k : ℝ) + 1 := by
      linarith [show 0 ≤ (k : ℝ) by positivity]
    calc
      _ = (((k : ℝ) + 2) * v) * v ^ k := by rw [pow_succ, Nat.cast_succ]; ring
      _ ≤ ((k : ℝ) + 1) * v ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg hv₀ _)
      _ ≤ 1 := ih

theorem frameSlotSum_le_one {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1 / 2)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (s : Finset ι) :
    frameSlotSum v z s ≤ 1 := by
  obtain ⟨k, _, h⟩ := frameCornerAux v z hz s 1 0
  have h' : frameSlotSum v z s ≤ (k : ℝ) * v ^ (k - 1) := by simpa using h
  apply h'.trans
  cases k with
  | zero => simp
  | succ k => simpa using frameSuccCorner_le_one hv₀ hv₁ k

theorem frame_threshold_le_half {a m : ℕ} (hm : 0 < m) (h : 2 ^ m ≤ 1 + a * m) :
    (1 + (a : ℝ) * m) ^ (-(1 : ℝ) / m) ≤ 1 / 2 := by
  let d : ℝ := 1 + (a : ℝ) * m
  have hd : 0 < d := by dsimp [d]; positivity
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : (d ^ (-(1 : ℝ) / m)) ^ m = d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, div_mul_cancel₀ _ hm', Real.rpow_neg_one]
  have hreal : (2 : ℝ) ^ m ≤ d := by dsimp [d]; exact_mod_cast h
  change d ^ (-(1 : ℝ) / m) ≤ 1 / 2
  by_contra hn
  have ht : (1 / 2 : ℝ) < d ^ (-(1 : ℝ) / m) := lt_of_not_ge hn
  have ht' : (1 / 2 : ℝ) ^ m < (d ^ (-(1 : ℝ) / m)) ^ m :=
    pow_lt_pow_left₀ ht (by norm_num) hm.ne'
  rw [div_pow, one_pow, hpow, ← one_div d] at ht'
  have hh := (div_lt_div_iff₀ (show 0 < (2 : ℝ) ^ m by positivity) hd).mp ht'
  linarith

theorem frameSlotSum_of_threshold {a m : ℕ} (hm : 0 < m)
    (h : 2 ^ m ≤ 1 + a * m) (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (s : Finset ι) : frameSlotSum ((1 + (a : ℝ) * m) ^ (-(1 : ℝ) / m)) z s ≤ 1 :=
  frameSlotSum_le_one (Real.rpow_nonneg (by positivity) _)
    (frame_threshold_le_half hm h) z hz s

end Corners

end LiebSolvable
