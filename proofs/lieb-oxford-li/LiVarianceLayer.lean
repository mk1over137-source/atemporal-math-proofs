module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import LiVarianceBernstein

@[expose] public section

/-!
# Integration of a single charge layer

Split the capped integrand at the endpoint `z`. Evaluating its two primitives and changing
variables in the weighted integral reduce the comparison to the two rational certificates.
-/

open Set MeasureTheory
noncomputable section
namespace LiVariance

/-- Weighted deficit kernel for a unit layer ending at `z ^ 3`, scaled by 27. -/
def capped (z a : ℝ) := (1-a^4)*(min a z)^6*(3-2*(min a z)^3/a^3)

/-- Primitive of one quarter of the deficit kernel below the endpoint. -/
def LoPrimitive (x : ℝ) := x^7/28 - x^11/44

/-- Primitive of one quarter of the deficit kernel above the endpoint. -/
def HiPrimitive (z x : ℝ) :=
    3*z^6/4*(x-x^5/5) + z^9/4*(x^2+1/x^2)

/-- On a positive compact interval the capped kernel has no pole. -/
theorem capped_integrable {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (z : ℝ) :
    IntervalIntegrable (capped z) volume u v := by
  apply ContinuousOn.intervalIntegrable_of_Icc huv
  intro x hx
  have hx' : 0 < x := lt_of_lt_of_le hu hx.1
  unfold capped
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

/-- Integral on the portion of the interval ending at the layer endpoint. -/
theorem below_integral {u z : ℝ} (hu : 0 < u) (huz : u ≤ z) :
    (∫ a in u..z, capped z a) = 4*(LoPrimitive z-LoPrimitive u) := by
  have h : ∀ x ∈ uIcc u z, HasDerivAt (fun a => 4*LoPrimitive a) (capped z x) x := by
    intro x hx
    rw [uIcc_of_le huz] at hx
    have hx' : 0 < x := lt_of_lt_of_le hu hx.1
    unfold LoPrimitive capped
    rw [min_eq_left hx.2]
    apply ((((hasDerivAt_pow 7 x).div_const 28).sub
      ((hasDerivAt_pow 11 x).div_const 44)).const_mul 4).congr_deriv
    norm_num
    field_simp
    ring
  rw [mul_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt h (capped_integrable hu huz z)

/-- Integral on an interval to the right of the layer endpoint. -/
theorem above_integral {u v z : ℝ} (hu : 0 < u) (huv : u ≤ v) (hz : z ≤ u) :
    (∫ a in u..v, capped z a) = 4*(HiPrimitive z v-HiPrimitive z u) := by
  have h : ∀ x ∈ uIcc u v, HasDerivAt (fun a => 4*HiPrimitive z a) (capped z x) x := by
    intro x hx
    rw [uIcc_of_le huv] at hx
    have hx' : 0 < x := lt_of_lt_of_le hu hx.1
    unfold HiPrimitive capped
    rw [min_eq_right (hz.trans hx.1)]
    have hd1 := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 5 x).div_const 5)).const_mul (3*z^6/4)
    have hd2 := ((hasDerivAt_pow 2 x).add
      ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 2 x) (by positivity))).const_mul (z^9/4)
    apply ((hd1.add hd2).const_mul 4).congr_deriv
    norm_num
    field_simp
    ring
  rw [mul_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt h (capped_integrable hu huv z)

/-- Integrate the transformed weight in the cube root of charge. -/
theorem cost_integral (z : ℝ) :
    (∫ x in (0:ℝ)..z, 3*x^4*weight x) = cost z := by
  have h : ∀ x ∈ uIcc (0:ℝ) z, HasDerivAt cost (3*x^4*weight x) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 6 x).const_mul (213/1600)).sub
      ((hasDerivAt_pow 8 x).const_mul (213/6400))
    have h2 := (h1.sub ((hasDerivAt_pow 9 x).const_mul (197/400))).add
      ((hasDerivAt_pow 10 x).const_mul (1701/4000))
    have h3 := (h2.add ((hasDerivAt_pow 11 x).const_mul (339/2200))).sub
      ((hasDerivAt_pow 12 x).const_mul (63/320))
    unfold cost weight A C F M
    apply (h3.add ((hasDerivAt_pow 14 x).const_mul (9/400))).congr_deriv
    norm_num
    ring
  have hc : Continuous (fun x => 3*x^4*weight x) := by
    unfold weight A C F M
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _),
    show cost 0 = 0 by norm_num [cost], sub_zero]

/-- Substitute `s = x ^ 3` in the cost of a layer, retaining the charge exponent `2 / 3`. -/
theorem weighted_cost {z : ℝ} (hz : 0 ≤ z) :
    (∫ s in (0:ℝ)..z^3, weight (s^(1/3:ℝ))*s^(2/3:ℝ)) = cost z := by
  let g : ℝ → ℝ := fun s => weight (s^(1/3:ℝ))*s^(2/3:ℝ)
  have hg : Continuous g := by
    unfold g weight A C F M
    fun_prop (disch := norm_num)
  have hchg := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=z)
    (f := fun x : ℝ => x^3) (f' := fun x => 3*x^2) (g:=g)
    (fun x _ => by simpa using hasDerivAt_pow 3 x)
    (by fun_prop) hg
  rw [zero_pow (by decide : 3 ≠ 0)] at hchg
  rw [← hchg, ← cost_integral]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hz] at hx
  have hroot : (x^3)^(1/3:ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx.1]; norm_num
  have hsquare : (x^3)^(2/3:ℝ) = x^2 := by
    rw [← Real.rpow_natCast_mul hx.1, show (3:ℕ) * (2/3:ℝ) = 2 by norm_num]
    norm_num
  dsimp only [Function.comp_apply,g]
  rw [hroot, hsquare]
  ring

/-- Li’s inequality (7) for a single layer, including both endpoints of the charge interval. -/
theorem layer {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1) :
    0 ≤ 1/4*(∫ a in tau..1, capped z a) -
      (∫ s in (0:ℝ)..z^3, weight (s^(1/3:ℝ))*s^(2/3:ℝ)) - 3/4*(4/25)*z^5*A z := by
  rw [weighted_cost hz]
  have tp : 0 < tau := by norm_num [tau]
  rcases le_total z tau with h|h
  · rw [above_integral tp (by norm_num [tau]) h]
    have he : 1/4*(4*(HiPrimitive z 1-HiPrimitive z tau)) = creditLo z := by
      unfold HiPrimitive creditLo tau
      ring
    rw [he]
    exact creditLo_bound hz h
  · have zp := lt_of_lt_of_le tp h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (capped_integrable tp h z) (capped_integrable zp ht z),
      below_integral tp h, above_integral zp ht le_rfl]
    have he : 1/4*(4*(LoPrimitive z-LoPrimitive tau) +
        4*(HiPrimitive z 1-HiPrimitive z z)) = creditHi z := by
      unfold LoPrimitive HiPrimitive creditHi
      field_simp
      ring
    rw [he]
    exact creditHi_bound h ht

end LiVariance
