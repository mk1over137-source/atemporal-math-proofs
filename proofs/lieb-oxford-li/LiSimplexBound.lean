module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quartic bound for the simplex integral

The contact points account for the squared factors in `factor`. Positivity of the
residual polynomial on the integration interval gives the bound without evaluating a solid angle.
-/

noncomputable section
namespace LiSimplex

/-- Hermite majorant for (1+x)^(-3/2), interpolating 0 and with double
contact at (11/10)^2-1 and (7/6)^2-1. -/
def P (x : ℝ) := 1 - (63282344628031/42337860569004)*x +
  (5170394997973061/2889558983834523)*x^2 -
  (3715374358281100/2247434765204629)*x^3 +
  (1850930526330000/2247434765204629)*x^4

/-- Residual factor after removing the three contact points. -/
private def remainder (x : ℝ) :=
  53867094114000000/29216651947660177 +
  (77180950383932703856592890000/103080878037762977185637612809)*x -
  (14780490328258402441570410000/65596922387667349118133026333)*x^2 +
  (2088663262287779378509576350000/5050963023850385882096243027641)*x^3 -
  (3430459820279907724327361510000/5050963023850385882096243027641)*x^4 +
  (437220962564594131535562000000/5050963023850385882096243027641)*x^5 +
  (3425943813300250823268900000000/5050963023850385882096243027641)*x^6

/-- Exact polynomial identity obtained by clearing the inverse power and squaring. -/
private theorem factor (x : ℝ) :
    P x ^ 2 * (1+x)^3 - 1 = x*(x-21/100)^2*(x-13/36)^2*remainder x := by
  unfold P remainder
  ring

/-- The Hermite polynomial dominates the radial integrand on the range of the simplex shift. -/
theorem pointwise {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1+x)^(-(3/2):ℝ) ≤ P x := by
  have h1 : x ≤ 1 := by linarith
  have hp : 0 ≤ P x := by
    unfold P
    linarith only [h, hx, sq_nonneg x, pow_nonneg h 4,
      show x^3 ≤ x^2 from pow_le_pow_of_le_one h h1 (by decide)]
  have hr : 0 ≤ remainder x := by
    unfold remainder
    linarith only [h, pow_nonneg h 3, pow_nonneg h 5, pow_nonneg h 6,
      show x^2 ≤ 1 from pow_le_one₀ h h1, show x^4 ≤ 1 from pow_le_one₀ h h1]
  have hsq : 1 ≤ P x ^ 2 * (1+x)^3 := by
    apply sub_nonneg.mp
    rw [factor]
    positivity
  have hx' : 0 < 1+x := by positivity
  have he : ((1+x)^(-(3/2):ℝ))^2 * (1+x)^3 = 1 := by
    rw [← Real.rpow_mul_natCast hx'.le,
      show (-(3/2):ℝ) * (2:ℕ) = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hx'.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (he.trans_le hsq) (by positivity)) hp

end LiSimplex
