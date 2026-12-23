module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Li’s scalar two-charge comparison

The inputs are the radius gradient norm `b`, a scaled gradient norm `h` at a larger charge,
and the density ratio `x`. Completing squares gives two bounds for the same product. Only
the second bound uses the upper bound on `h`.
-/

noncomputable section
namespace LiVariance

/-- Normalized contribution to the bound on `U`. -/
def d (b x : ℝ) := b^2 + (1-b^2)*(1-1/x)^2

/-- Normalized contribution to the bound on `E`. -/
def e (b x : ℝ) := b^2*x + (1-b^2)*(1-1/x)^2*(x+2)

/-- Expand the first scalar term in inverse powers of the positive density ratio. -/
theorem d_expand {x : ℝ} (hx : 0 < x) (b : ℝ) :
    d b x = 1 - 2*(1-b^2)/x + (1-b^2)/x^2 := by
  unfold d
  field_simp
  ring

/-- Expand the second scalar term in the same ratio. -/
theorem e_expand {x : ℝ} (hx : 0 < x) (b : ℝ) :
    e b x = x - 3*(1-b^2)/x + 2*(1-b^2)/x^2 := by
  unfold e
  field_simp
  ring

/-- Li’s inequality (5) for one pair of charges. The two square completions replace the
subdivision in Appendix A. -/
theorem scalar {b h x : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hh1 : h ≤ 1) (hx : 0 < x) :
    b*h ≤ (1-29/100)*d b x + (29/100)*h^2 + (4/25)*e b x := by
  let y := 1/x-1
  have hb2 : 0 ≤ 1-b^2 := by nlinarith
  have hnon : 0 ≤ (1-b^2)*(1.03+0.16*x)*y^2 := by positivity
  have hquad : b*h ≤ 25/29*b^2 + 0.29*h^2 := by
    linarith only [sq_nonneg (50*b-29*h)]
  rw [show (1-29/100)*d b x + (29/100)*h^2 + (4/25)*e b x =
    (0.71+0.16*x)*b^2 + (1-b^2)*(1.03+0.16*x)*y^2 + 0.29*h^2 by unfold d e y; ring]
  by_cases hhigh : 1 ≤ x
  · linarith only [hquad, hnon, sq_nonneg b,
      mul_nonneg (sub_nonneg.mpr hhigh) (sq_nonneg b)]
  have hy : 0 ≤ y := sub_nonneg.mpr ((le_div_iff₀ hx).mpr (by linarith))
  have hxy : 1-x ≤ y := by
    dsimp [y]
    rw [le_sub_iff_add_le, le_div_iff₀ hx]
    nlinarith [sq_nonneg (1-x)]
  have hbase := mul_le_mul_of_nonneg_right hxy (sq_nonneg b)
  have hlower := mul_nonneg (mul_nonneg hb2 hx.le) (sq_nonneg y)
  by_cases hlow : b ≤ 0.72
  · have h48 : 0.48 ≤ 1-b^2 := by nlinarith
    linarith only [hbase, hlower, hquad, mul_le_mul_of_nonneg_right h48 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hlow (mul_nonneg hb hy), sq_nonneg (8*y-b),
      sq_nonneg b, mul_nonneg hb hy]
  have hmid : b*h ≤ b-0.29 + 0.29*h^2 := by
    have hb58 : 0.58 ≤ b := by linarith only [hlow]
    linarith only [mul_nonneg (sub_nonneg.mpr hb58) (sub_nonneg.mpr hh1), sq_nonneg (1-h)]
  by_cases hmed : b ≤ 0.82
  · have h32 : 0.32 ≤ 1-b^2 := by nlinarith
    have hquad2 : b-0.29 ≤ 0.85*b^2 := by nlinarith [sq_nonneg (b-0.72)]
    linarith only [hbase, hlower, hmid, hquad2, mul_le_mul_of_nonneg_right h32 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hmed (mul_nonneg hb hy), sq_nonneg (32*y-7*b),
      sq_nonneg b, mul_nonneg hb hy]
  · by_cases hx2 : 0.5 ≤ x
    · have hquad3 : b-0.29 ≤ 0.79*b^2 := by nlinarith [sq_nonneg (b-0.82)]
      linarith only [hmid, hquad3, hnon, mul_le_mul_of_nonneg_right hx2 (sq_nonneg b)]
    · have hy1 : 1 ≤ y := by
        dsimp [y]
        rw [le_sub_iff_add_le, le_div_iff₀ hx]
        linarith
      have hyy : 1 ≤ y^2 := by nlinarith
      linarith only [hmid, hb1, hb2, mul_nonneg hx.le (sq_nonneg b),
        mul_le_mul_of_nonneg_left hyy hb2, hlower]

end LiVariance
