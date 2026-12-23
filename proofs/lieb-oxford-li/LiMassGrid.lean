module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer grid for the excess-mass bound

The grid comes from Yong Li, Hexagon 2612.02335v1, Appendix B.
The coordinates are `t = (960 + 7i) / q` and `a = (6048 + 137j) / p`. The outer cutoff is 17/5.
Each cell contributes an integer pair describing a lower affine function of the nonnegative
slope argument. The three prefix checks use kernel reduction of this integer arithmetic.
-/
namespace LiMass.Grid

/-- Denominator of the first grid coordinate. -/
def q : ℕ := 1632

/-- Denominator of the second grid coordinate. -/
def p : ℕ := 33600

/-- Numerator of the outer cutoff in units of `1 / p`. -/
def U : ℕ := 114240

/-- Common scale for the cubic deficit and slope penalty. -/
def D : ℕ := q^3 * 25 * 10^12

/-- Numerator and denominator of the cap fraction at a cell corner.
At the saturation threshold the fraction equals one. -/
def ratio (t b : ℕ) : ℕ × ℕ :=
  let w := q*p
  let s := t*U
  let d := t*(U-2*b)
  if 2*w ≤ d then (1,1)
  else ((s-2*w)^2 * (4*w^2 + 4*s*w - 3*d^2),32*(b*t)^3*w)

/-- Quotient rounded up for positive divisors. -/
def ceil (n d : ℕ) := (n+d-1)/d

/-- Upper integer approximation to the square root at scale `10^12`. -/
def root (a : ℕ) : ℕ := Nat.sqrt (10^24*U*p^2 / a^3) + 1

/-- Integer intercept and penalty for a cell, rounded down and up, respectively.
The trial is zero when the truncated difference vanishes. -/
def term (i j : ℕ) : ℕ × ℕ :=
  let t := 960+7*i
  let T := t+7
  let a := 6048+137*j
  let b := a+137
  let G := (q^3 - T^3) * 25 * 10^12
  let m := T^2 * root a * q
  let L := G - 6*m
  if L = 0 then (0,0) else
  let f := ratio t b
  let n := 10^15*(7*137*q^4*(p^4-b^4)*f.1)*4*a^3*L
  let d := 2*p^2*T^5*(U-a)^3*f.2*3*p^3*D^2
  (n*(2*G-L)/d, ceil (n*50*m) d)

/-- Sum the intercepts and penalties of the first `n` terms componentwise. -/
def total (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
 | 0 => (0,0)
 | n+1 => let a := total f n; let b := f n; (a.1+b.1, a.2+b.2)

/-- Sum the first `n` rows, each containing 96 cells. -/
def rows (n : ℕ) := total (fun i => total (term i) 96) n

/-- Exact subtotal for the first quarter of the grid. -/
theorem check24 : rows 24 = (12809178230,44447838725) := by decide +kernel

/-- Exact subtotal for the first half of the grid. -/
theorem check48 : rows 48 = (15260826731,53903994420) := by decide +kernel

/-- Exact sum over all 9,216 cells. -/
theorem check96 : rows 96 = (15260826731,53903994420) := by decide +kernel

open Finset

/-- Evaluating the affine function of a pair commutes with finite summation. -/
theorem total_eq (f : ℕ → ℕ × ℕ) (r : ℕ) (z : ℝ) :
    ((total f r).1 : ℝ) - ((total f r).2 : ℝ) * z =
      ∑ i ∈ range r, (((f i).1 : ℝ) - ((f i).2 : ℝ) * z) := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [sum_range_succ, ← ih, total]
    dsimp
    push_cast
    ring

/-- The certified affine lower bound follows from lower estimates for the
individual rectangles and nonnegativity of the full integral. -/
theorem affine_bound {z F : ℝ} (hz : 0 ≤ z) (hF : 0 ≤ F)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ i < 96, ∀ j < 96, ((term i j).1 : ℝ) - ((term i j).2 : ℝ) * z ≤ 10 ^ 15 * v i j)
    (h : (∑ i ∈ range 96, ∑ j ∈ range 96, v i j) ≤ F) :
    (1/10^6:ℝ) * max (15.25 - 54*z) 0 ≤ F := by
  have bound : ((rows 96).1 : ℝ) - ((rows 96).2 : ℝ)*z ≤ 10^15 * F := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10^15))
    rw [rows, total_eq, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [total_eq,mul_sum]
    exact sum_le_sum (fun j hj => hv i (mem_range.mp hi) j (mem_range.mp hj))
  rw [check96] at bound
  norm_num at bound
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/10^6)]
  exact max_le (by linarith) (by simpa using hF)

end LiMass.Grid
