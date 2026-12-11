module
public import Init.Data.Rat.Lemmas

@[expose] public section
namespace LiebSolvable

/-- Lean's reduced exact rational number (integer numerator, positive natural denominator). -/
abbrev Q := Rat
abbrev q (n : Int) (d : Nat) : Q := mkRat n d

namespace Q
abbrev add (a b : Q) := a + b
abbrev sub (a b : Q) := a - b
abbrev mul (a b : Q) := a * b
abbrev div (a b : Q) := a / b
abbrev pow (a : Q) (n : Nat) := a ^ n
abbrev le (a b : Q) := a ≤ b
abbrev lt (a b : Q) := a < b
abbrev eq (a b : Q) := a = b

theorem denominator_positive (a : Q) : 0 < a.den := a.den_pos
theorem le_cross (a b : Q) : le a b ↔ a.num * b.den ≤ b.num * a.den := Rat.le_iff a b
theorem lt_cross (a b : Q) : lt a b ↔ a.num * b.den < b.num * a.den := Rat.lt_iff a b
theorem eq_cross (a b : Q) : eq a b ↔ a.num * b.den = b.num * a.den := Rat.eq_iff_mul_eq_mul

theorem fraction_le (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    q a b ≤ q c d ↔ a * d ≤ c * b := by
  have bpos : (0 : Int) < b := by exact_mod_cast hb
  have dpos : (0 : Int) < d := by exact_mod_cast hd
  change Rat.divInt a (b : Int) ≤ Rat.divInt c (d : Int) ↔ _
  rw [Rat.le_iff_sub_nonneg, Rat.divInt_sub_divInt _ _ (Int.ne_of_gt dpos) (Int.ne_of_gt bpos),
      Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos dpos bpos), Int.sub_nonneg]

theorem add_associative (a b c : Q) : add (add a b) c = add a (add b c) := Rat.add_assoc ..
theorem mul_distributes (a b c : Q) : mul a (add b c) = add (mul a b) (mul a c) := Rat.mul_add ..
theorem div_cancels (a b : Q) (h : b ≠ 0) : div (mul a b) b = a := Rat.mul_div_cancel h
end Q

/-- Left-associated factorial to keep kernel reductions linear. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => falling n k * (n - k)

def choose (n k : Nat) : Nat := falling n k / factorial k

/-- Binary exponentiation on Nat to prevent linear-depth multiplication blowups. -/
def natPow (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let half := natPow base ((n + 1) / 2)
    if (n + 1) % 2 == 0 then half * half else half * half * base
termination_by n => n

/-- Exact integer check for `(a / b)^r ≤ (c / d)^s` on nonnegative rationals (`b > 0, d > 0`). -/
def ratPowLe (a b c d r s : Nat) : Bool :=
  (natPow a r) * (natPow d s) ≤ (natPow c s) * (natPow b r)

/-- Exact integer check for `(a / b)^r ≥ (c / d)^s` on nonnegative rationals (`b > 0, d > 0`). -/
def ratPowGe (a b c d r s : Nat) : Bool :=
  (natPow a r) * (natPow d s) ≥ (natPow c s) * (natPow b r)

/-- Exact rational upper enclosure check: `u^den ≥ x^num` (for `x ≥ 0, u ≥ 0`, reduced by gcd). -/
def isUpperRoot (x u : Q) (num den : Nat) : Bool :=
  if den == 0 then false
  else
    let g := Nat.gcd num den
    let r := num / g
    let s := den / g
    0 ≤ x && 0 ≤ u && ratPowGe u.num.toNat u.den x.num.toNat x.den s r

/-- Exact rational lower enclosure check: `l^den ≤ x^num` (for `x ≥ 0, l ≥ 0`, reduced by gcd). -/
def isLowerRoot (x l : Q) (num den : Nat) : Bool :=
  if den == 0 then false
  else
    let g := Nat.gcd num den
    let r := num / g
    let s := den / g
    0 ≤ x && 0 ≤ l && ratPowLe l.num.toNat l.den x.num.toNat x.den s r

theorem factorial_succ (n : Nat) : factorial (n + 1) = factorial n * (n + 1) := rfl
theorem choose_zero (n : Nat) : choose n 0 = 1 := by simp [choose, falling, factorial]

end LiebSolvable
