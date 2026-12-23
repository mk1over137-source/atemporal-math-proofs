module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import LiMassGrid

@[expose] public section

/-!
Scalar and expectation steps in Yong Li, Hexagon 2612.02335v1, §3.
The scalar cap input is isolated from the analytical estimate for the integral.
-/
namespace LiMass
open MeasureTheory

/-- Pointwise shortfall estimate after the local change of scale.
Here T = θ³, z is the density ratio and c is the radial cutoff. -/
theorem shortfall {T c z : ℝ} (hT : 0 ≤ T) (hc : 1 ≤ T*c) :
    1-T - max (1-T*z) 0 ≤ T * max (min z c - 1) 0 := by
  have hb := le_max_left (1-T*z) 0
  have ha := le_max_right (1-T*z) 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hT)
  rcases le_total z c with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- A portion p of a nonnegative excess w gives a lower bound on its
quadratic tail loss for every trial parameter l in the unit interval. -/
theorem tail_quadratic {γ w p H l : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hpw : p ≤ w)
    (hH : p ≤ H) (hl' : l ≤ 1) :
    p * max (2*l*γ - l^2*H) 0 ≤ γ^2 - (max (γ-w) 0)^2 := by
  have hlow := le_max_right (γ-w) 0
  have hhigh : max (γ-w) 0 ≤ γ := max_le (by linarith) hγ
  rw [mul_max_of_nonneg _ _ hp]
  refine max_le ?_ (by rw [mul_zero]; exact sub_nonneg.mpr (pow_le_pow_left₀ hlow hhigh _))
  have hcomp : max (γ-w) 0 ≤ max (γ-l*p) 0 :=
    max_le_max (by nlinarith) le_rfl
  have hs : (max (γ-w) 0)^2 ≤ (γ-l*p)^2 := by
    refine (pow_le_pow_left₀ hlow hcomp 2).trans ?_
    rcases le_total (γ-l*p) 0 with h|h
    · rw [max_eq_right h]; simpa using sq_nonneg (γ-l*p)
    · rw [max_eq_left h]
  linarith only [hs, mul_nonneg (mul_nonneg hp (sq_nonneg l)) (sub_nonneg.mpr hH)]

/-- Strict slack at the intersection of the constant and affine branches in `absorb`. -/
theorem breakpoint (z : ℝ) :
    0.0088 < 0.008 + 4.4*z^2 +
      (0.976-3.456*z)*(1/3-0.366*z)/(4/9) - 1/3 := by
  linarith only [sq_nonneg (z - 424467/1811504)]

/-- The quadratic and tail costs control the smaller of the two scalar upper bounds. -/
theorem absorb {z e F : ℝ} (he : 0 ≤ e)
    (hF : (1/10^6:ℝ)*max (15.25-54*z) 0 ≤ F) :
    min (1/3) (0.366*z + 4*e/9) ≤ 0.008 + 4.4*z^2 + 64000*e*F := by
  have hf : 0 ≤ F := le_trans (by positivity) hF
  have hline : 0.976-3.456*z ≤ 64000*F := by
    linarith only [hF, le_max_left (15.25-54*z) 0]
  have hbase : 0.366*z ≤ 0.008 + 4.4*z^2 := by
    linarith only [sq_nonneg (z - 0.366/(2*4.4))]
  by_cases h : 4/9 ≤ 64000*F
  · exact (min_le_right _ _).trans (by linarith only [hbase, mul_le_mul_of_nonneg_left h he])
  by_cases hx : 1/3 ≤ 0.366*z
  · exact (min_le_left _ _).trans (by linarith only [hx,hbase,mul_nonneg he hf])
  let b := (1/3-0.366*z)/(4/9)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
  have hk : 1/3 ≤ 0.008 + 4.4*z^2 + 64000*b*F := by
    have hh := mul_le_mul_of_nonneg_right hline hb
    unfold b at hh ⊢
    linarith only [hh,breakpoint z]
  rcases le_total b e with h'|h'
  · exact (min_le_left _ _).trans (by linarith only [hk, mul_le_mul_of_nonneg_right h' hf])
  · have hs := mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (le_of_not_ge h))
    unfold b at hk hs
    exact (min_le_right _ _).trans (by linarith only [hk, hs])

/-- Expectation version for any probability space. The two integral inputs
are the oscillation estimate of Lemma 3 and the preceding spatial Fubini bound
of Lemma 4, specialized to the chosen trial profile. -/
theorem tail_average {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {z e F : α → ℝ} {V jv jt : ℝ} (he : ∀ x, 0 ≤ e x)
    (hF : ∀ x, (1/10^6:ℝ)*max (15.25-54*z x) 0 ≤ F x)
    (hz : Integrable (fun x => z x ^ 2) μ)
    (ht : Integrable (fun x => e x * F x) μ)
    (hv : (∫ x, z x ^ 2 ∂μ) ≤ V*jv)
    (hj : (∫ x, e x * F x ∂μ) ≤ jt)
    (hi : Integrable (fun x => min (1/3) (0.366*z x + 4*e x/9)) μ) :
    (∫ x, min (1/3) (0.366*z x + 4*e x/9) ∂μ) ≤ 0.008 + 4.4*V*jv + 64000*jt := by
  have h1 : Integrable (fun _ : α => (0.008:ℝ)) μ := integrable_const _
  have h2 := hz.const_mul 4.4
  have h3 := ht.const_mul 64000
  refine (integral_mono hi ((h1.add h2).add h3) (fun x => ?_)).trans ?_
  · change _ ≤ 0.008 + 4.4*z x^2 + 64000*(e x*F x)
    rw [← mul_assoc 64000]
    exact absorb (he x) (hF x)
  · change (∫ x, (0.008 + 4.4*z x^2) + 64000*(e x*F x) ∂μ) ≤ _
    have hadd : Integrable (fun x => 0.008 + 4.4*z x^2) μ := h1.add h2
    rw [integral_add hadd h3, integral_add h1 h2, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith only [hv,hj]

end LiMass
