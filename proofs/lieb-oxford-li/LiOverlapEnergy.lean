module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LiOverlapProfile

@[expose] public section

/-! A direct one-dimensional proof of the radial energy estimate of Yong Li,
Hexagon 2612.02335v1 §5. Here Q(u) denotes the paper's Q(u³), so p(u)
is its volume derivative at u³. The derivative and shell integral are
explicit hypotheses for the subsequent geometric bridge. -/
open MeasureTheory Set
noncomputable section
namespace Neumann.YongLi.Overlap

/-- In radial coordinates, this integrand is the square of the radial
derivative of the residual potential multiplied by the radial Jacobian u². -/
def energy (Q : ℝ → ℝ) (u : ℝ) :=
  u^2 * (deriv (fun t => profile (Q t) / t) u)^2

/-- Squared deficit of the shell mean below one, weighted by the radial volume element. -/
def shortfall (p : ℝ → ℝ) (u : ℝ) := 3*u^2*max (1-p u) 0 ^ 2

/-- Auxiliary function whose endpoint difference gives the radial energy bound after accounting
for the shell shortfall. -/
def barrier (Q : ℝ → ℝ) (r t : ℝ) :=
  -(profile (Q t)^2/t) - (9/4*r^2)*gap (Q t)^3

/-- Derivative of the barrier when the charge has radial derivative `3*t^2*p t`. -/
def slope (Q p : ℝ → ℝ) (r t : ℝ) :=
  -((2*profile (Q t)*(-strength (Q t)*(3*t^2*p t))*t-profile (Q t)^2)/t^2) +
    9/4*r^2*gap (Q t)^2*(3*t^2*p t)

/-- Differentiate the barrier at a positive radius with positive charge. -/
lemma barrier_deriv {Q p : ℝ → ℝ} {r u : ℝ} (hu : 0 < u) (hq : 0 < Q u)
    (hd : HasDerivAt Q (3 * u ^ 2 * p u) u) :
    HasDerivAt (barrier Q r) (slope Q p r u) u := by
  have hg := profile_deriv hd hq
  have ha := ((hasDerivAt_const u (1:ℝ)).sub hd).div_const 3
  have h := (((hg.pow 2).div (hasDerivAt_id' u) hu.ne').neg).sub
    ((ha.pow 3).const_mul (9/4*r^2))
  convert! h using 1
  unfold slope gap
  simp only [Pi.sub_apply, Nat.cast_ofNat]
  norm_num
  ring

/-- Express the radial energy using the profile, its strength and the shell mean. -/
lemma energy_eq {Q p : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hq : 0 < Q u)
    (hd : HasDerivAt Q (3 * u ^ 2 * p u) u) : energy Q u =
    u^2*((-strength (Q u)*(3*u^2*p u)*u-profile (Q u))/u^2)^2 := by
  have h := (profile_deriv hd hq).div (hasDerivAt_id' u) hu.ne'
  unfold energy
  rw [show deriv (fun t => profile (Q t) / t) u = _ from h.deriv]
  simp

/-- On an interval of positive radii and charges, the explicit formula for the
derivative avoids any continuity assumption on a derivative operator. -/
private lemma energy_continuousOn {Q p : ℝ → ℝ} {r R : ℝ} (hr : 0 < r)
    (hc : ContinuousOn p (Icc r R))
    (hd : ∀ t ∈ Icc r R, HasDerivAt Q (3 * t ^ 2 * p t) t)
    (hq : ∀ t ∈ Icc r R, 0 < Q t) :
    ContinuousOn (energy Q) (Icc r R) := by
  have ht (t) (h : t ∈ Icc r R) : 0 < t := hr.trans_le h.1
  have hqc : ContinuousOn Q (Icc r R) :=
    fun t h => (hd t h).continuousAt.continuousWithinAt
  refine ContinuousOn.congr (f := fun t =>
    t^2*((-strength (Q t)*(3*t^2*p t)*t-profile (Q t))/t^2)^2) ?_
    (fun t h => energy_eq (ht t h) (hq t h) (hd t h))
  have hq1 := hqc.rpow_const (p := (1/3:ℝ)) (fun _ _ => Or.inr (by norm_num))
  have hq2 (t) (h : t ∈ Icc r R) : Q t ≠ 0 := (hq t h).ne'
  have hq3 (t) (h : t ∈ Icc r R) : t^2 ≠ 0 := pow_ne_zero _ (ht t h).ne'
  unfold strength profile
  fun_prop (disch := assumption)

/-- Nonnegative shell means make the charge nondecreasing. Use the initial gap
throughout the interval to obtain a constant coefficient for the shortfall. -/
private lemma barrier_integral {Q p : ℝ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R)
    (hc : ContinuousOn p (Icc r R)) (hp : ∀ t ∈ Icc r R, 0 ≤ p t)
    (hd : ∀ t ∈ Icc r R, HasDerivAt Q (3 * t ^ 2 * p t) t)
    (hq : ∀ t ∈ Icc r R, 0 < Q t ∧ Q t ≤ 1) :
    barrier Q r R - barrier Q r r ≤ (∫ t in r..R, energy Q t) +
      (27/16*r^2*gap (Q r)^2) * ∫ t in r..R, shortfall p t := by
  have ht (t) (h : t ∈ Icc r R) : 0 < t := hr.trans_le h.1
  have hqc : ContinuousOn Q (Icc r R) :=
    fun t h => (hd t h).continuousAt.continuousWithinAt
  have hm : MonotoneOn Q (Icc r R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hqc ?_ ?_
    · exact fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      rw [(hd t (interior_subset h)).deriv]
      have := hp t (interior_subset h)
      positivity
  have hi := energy_continuousOn hr hc hd (fun t h => (hq t h).1)
  have hsf : ContinuousOn (shortfall p) (Icc r R) := by
    unfold shortfall
    fun_prop
  let c := 27/16*r^2*gap (Q r)^2
  have hφ := hi.add (hsf.const_mul c)
  have hb (t) (h : t ∈ Icc r R) : HasDerivAt (barrier Q r) (slope Q p r t) t :=
    barrier_deriv (ht t h) (hq t h).1 (hd t h)
  have hz : barrier Q r R - barrier Q r r ≤
      ∫ t in r..R, energy Q t + c * shortfall p t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hR
      (fun t h => (hb t h).continuousAt.continuousWithinAt)
      (fun t h => (hb t (Ioo_subset_Icc_self h)).hasDerivWithinAt)
      hφ.integrableOn_Icc ?_
    intro t ht'
    have h := Ioo_subset_Icc_self ht'
    rw [energy_eq (ht t h) (hq t h).1 (hd t h)]
    have hqt := hm (left_mem_Icc.mpr hR) h h.1
    exact energy_density hr h.1 (hq t h).1 (hq t h).2
      (show gap (Q t) ≤ gap (Q r) by unfold gap; linarith) (hp t h)
  rw [intervalIntegral.integral_add
        (hi.intervalIntegrable_of_Icc hR)
        ((hsf.const_mul c).intervalIntegrable_of_Icc hR),
        intervalIntegral.integral_const_mul] at hz
  exact hz

/-- Integrate the barrier inequality up to unit charge, bounding the accumulated shortfall by
`2*z^2`. -/
theorem radial_integral {Q p : ℝ → ℝ} {r R z : ℝ}
    (hr : 0 < r) (hR : r ≤ R)
    (hc : ContinuousOn p (Icc r R)) (hp : ∀ t ∈ Icc r R, 0 ≤ p t)
    (hd : ∀ t ∈ Icc r R, HasDerivAt Q (3 * t ^ 2 * p t) t)
    (hq : ∀ t ∈ Icc r R, 0 < Q t ∧ Q t ≤ 1)
    (he : Q R = 1)
    (hs : (∫ t in r..R, shortfall p t) ≤ 2 * z ^ 2) :
    9/4*(r^2*gap (Q r)^2*(gap (Q r)-3/2*z^2) +
         gap (Q r)^4/r) ≤ ∫ t in r..R, energy Q t := by
  have hz := barrier_integral hr hR hc hp hd hq
  have hc0 : 0 ≤ 27/16*r^2*gap (Q r)^2 := by positivity
  have hrr := hq r (left_mem_Icc.mpr hR)
  have hgb := (profile_bounds hrr.1 hrr.2).1
  have hg : (3/2*gap (Q r)^2)^2/r ≤ profile (Q r)^2/r :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hgb 2) hr.le
  have hz' := hz.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs hc0) _)
  unfold barrier at hz'
  rw [he, profile_one, show gap 1 = 0 by norm_num [gap]] at hz'
  norm_num at hz'
  simp only [div_eq_mul_inv] at hg hz' ⊢
  linarith only [hg,hz']

end Neumann.YongLi.Overlap
