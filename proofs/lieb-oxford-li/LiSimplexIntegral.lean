module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LiSimplexBound

@[expose] public section

/-!
# Integrating the quartic majorant

Evaluate two polynomial antiderivatives on `0 ≤ u ≤ t ≤ 1`. Their exact value bounds the
normalized integral of `radial` via the pointwise estimate in `LiSimplexBound`.
-/

open Set MeasureTheory
noncomputable section
namespace LiSimplex

/-- Quadratic shift in the radial majorant on the triangular domain. -/
def shift (t u : ℝ) := t^2 / 3 + u^2 / 6

/-- Inverse three-halves power evaluated at the shifted squared radius. -/
def radial (t u : ℝ) := (1 + shift t u)^(-(3/2):ℝ)

/-- Twice the integral on the unit triangle, with its area 1/2. -/
def average (g : ℝ → ℝ → ℝ) := 2 * ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, g t u

private def quartic (b c d e x : ℝ) := 1+b*x+c*x^2+d*x^3+e*x^4

private def primitive (b c d e t u : ℝ) :=
  quartic b c d e (t^2/3)*u +
  ((b+2*c*(t^2/3)+3*d*(t^2/3)^2+4*e*(t^2/3)^3)/18)*u^3 +
  ((c+3*d*(t^2/3)+6*e*(t^2/3)^2)/180)*u^5 +
  ((d+4*e*(t^2/3))/1512)*u^7 + (e/11664)*u^9

private def stripe (b c d e t : ℝ) :=
  t + (b*7/18)*t^3 + (c*83/540)*t^5 + (d*467/7560)*t^7 + (e*10307/408240)*t^9

private theorem primitive_deriv (b c d e t u : ℝ) :
    HasDerivAt (primitive b c d e t) (quartic b c d e (shift t u)) u := by
  let a := t^2/3
  have h1 := (hasDerivAt_id' u).const_mul (quartic b c d e a)
  have h3 := (hasDerivAt_pow 3 u).const_mul ((b+2*c*a+3*d*a^2+4*e*a^3)/18)
  have h5 := (hasDerivAt_pow 5 u).const_mul ((c+3*d*a+6*e*a^2)/180)
  have h7 := (hasDerivAt_pow 7 u).const_mul ((d+4*e*a)/1512)
  have h9 := (hasDerivAt_pow 9 u).const_mul (e/11664)
  unfold primitive
  apply ((((h1.add h3).add h5).add h7).add h9).congr_deriv
  unfold a quartic shift
  norm_num
  ring

private theorem inner_integral (b c d e t : ℝ) :
    (∫ u in (0:ℝ)..t, quartic b c d e (shift t u)) = stripe b c d e t := by
  have hc : Continuous (fun u => quartic b c d e (shift t u)) := by
    unfold quartic shift
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => primitive_deriv b c d e t u) (hc.intervalIntegrable _ _)]
  unfold primitive stripe quartic
  ring

private def outerPrimitive (b c d e t : ℝ) :=
  t^2/2 + (b*7/72)*t^4 + (c*83/3240)*t^6 + (d*467/60480)*t^8 + (e*10307/4082400)*t^10

private theorem outer_deriv (b c d e t : ℝ) :
    HasDerivAt (outerPrimitive b c d e) (stripe b c d e t) t := by
  have h2 := (hasDerivAt_pow 2 t).div_const 2
  have h4 := (hasDerivAt_pow 4 t).const_mul (b*7/72)
  have h6 := (hasDerivAt_pow 6 t).const_mul (c*83/3240)
  have h8 := (hasDerivAt_pow 8 t).const_mul (d*467/60480)
  have h10 := (hasDerivAt_pow 10 t).const_mul (e*10307/4082400)
  unfold outerPrimitive
  apply ((((h2.add h4).add h6).add h8).add h10).congr_deriv
  unfold stripe
  norm_num
  ring

private theorem quartic_integral (b c d e : ℝ) :
    average (fun t u => quartic b c d e (shift t u)) =
      2*(outerPrimitive b c d e 1-outerPrimitive b c d e 0) := by
  have hc : Continuous (stripe b c d e) := by unfold stripe; fun_prop
  unfold average
  simp_rw [inner_integral]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => outer_deriv b c d e t) (hc.intervalIntegrable _ _)]

/-- Exact normalized integral of the quartic majorant over the triangle. -/
theorem majorant_integral :
    average (fun t u => P (shift t u)) = 715340388831268199953/917492768547137742960 := by
  have he : P = quartic (-(63282344628031/42337860569004)) (5170394997973061/2889558983834523)
      (-(3715374358281100/2247434765204629)) (1850930526330000/2247434765204629) := by
    funext x
    unfold P quartic
    ring
  rw [he, quartic_integral]
  norm_num [outerPrimitive]

/-- Pointwise comparison on the triangle suffices to order the two averages. -/
theorem average_mono {f g : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) (h : ∀ t ∈ Icc 0 1, ∀ u ∈ Icc 0 t, f t u ≤ g t u) :
    average f ≤ average g := by
  have hF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume) hf continuous_id'
  have hG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume) hg continuous_id'
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on zero_le_one
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  intro t ht
  exact intervalIntegral.integral_mono_on ht.1 ((hf.uncurry_left t).intervalIntegrable _ _)
    ((hg.uncurry_left t).intervalIntegrable _ _) (h t ht)

/-- The shifted argument is positive, so the radial majorant is continuous. -/
theorem radial_continuous : Continuous radial.uncurry := by
  unfold radial Function.uncurry shift
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    exact Or.inl (by positivity)

/-- The normalized radial integral is strictly below the packing threshold. -/
theorem fraction : average radial < 0.78 := by
  have hc : Continuous (fun t u => P (shift t u)).uncurry := by
    unfold P Function.uncurry shift
    fun_prop
  refine (average_mono radial_continuous hc ?_).trans_lt ?_
  · intro t ht u hu
    have h1 : t^2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h2 : u^2 ≤ 1 := pow_le_one₀ hu.1 (hu.2.trans ht.2)
    apply pointwise
    · unfold shift
      positivity
    · unfold shift
      linarith
  · rw [majorant_integral]
    norm_num

end LiSimplex
