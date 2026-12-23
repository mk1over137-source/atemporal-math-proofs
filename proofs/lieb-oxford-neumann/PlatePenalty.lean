module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BallSmooth

@[expose] public section

/-!
# The smooth penalty for the two plates

The second derivative vanishes on the entire interval of allowed
gradient magnitudes. Integration twice with zero initial conditions
at one gives the penalty in the plate energy.
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Neumann

/-- Slope of the smooth penalty above the unit threshold. -/
def plateSlope (q : ℝ) : ℝ :=
  ∫ u in (1:ℝ)..q, expNegInvGlue (u-1)

/-- Integral of the penalty slope starting at one. -/
def plateH (q : ℝ) : ℝ :=
  ∫ t in (1:ℝ)..q, plateSlope t

private theorem plate_kernel_smooth : ContDiff ℝ ∞ (fun u : ℝ => expNegInvGlue (u-1)) :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

theorem plateSlope_hasDerivAt (q : ℝ) :
    HasDerivAt plateSlope (expNegInvGlue (q-1)) q := by
  have hc := plate_kernel_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 q)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem plateSlope_smooth : ContDiff ℝ ∞ plateSlope := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun q => (plateSlope_hasDerivAt q).differentiableAt, ?_⟩
  rw [show deriv plateSlope = fun q => expNegInvGlue (q-1) from
    funext fun q => (plateSlope_hasDerivAt q).deriv]
  exact plate_kernel_smooth

theorem plateH_hasDerivAt (q : ℝ) : HasDerivAt plateH (plateSlope q) q := by
  have hc := plateSlope_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 q)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem plateH_deriv : deriv plateH = plateSlope :=
  funext fun q => (plateH_hasDerivAt q).deriv

theorem plateH_smooth : ContDiff ℝ ∞ plateH := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun q => (plateH_hasDerivAt q).differentiableAt, ?_⟩
  rw [plateH_deriv]
  exact plateSlope_smooth

theorem plateH_second (q : ℝ) : deriv (deriv plateH) q = expNegInvGlue (q-1) := by
  rw [plateH_deriv, (plateSlope_hasDerivAt q).deriv]

theorem plateH_second_bounds (q : ℝ) : 0 ≤ deriv (deriv plateH) q ∧ deriv (deriv plateH) q ≤ 1 := by
  rw [plateH_second]
  refine ⟨expNegInvGlue.nonneg _,?_⟩
  rcases le_or_gt (q-1) 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact zero_le_one
  · rw [expNegInvGlue, ite_eq_right h.not_ge, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr h.le)

theorem plateH_convex : ConvexOn ℝ univ plateH := by
  apply convexOn_of_deriv2_nonneg convex_univ plateH_smooth.continuous.continuousOn
  · exact (show Differentiable ℝ plateH from
      fun q => (plateH_hasDerivAt q).differentiableAt).differentiableOn
  · rw [plateH_deriv]
    exact (show Differentiable ℝ plateSlope from
      fun q => (plateSlope_hasDerivAt q).differentiableAt).differentiableOn
  · exact fun q _ => (plateH_second_bounds q).1

theorem plateSlope_zero {q : ℝ} (hq : q ≤ 1) : plateSlope q = 0 := by
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 1) (b := q) (μ := volume))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_ge hq]
  exact fun _ ht => expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht.2)

theorem plateH_zero {q : ℝ} (hq : q ≤ 1) : plateH q = 0 := by
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 1) (b := q) (μ := volume))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_ge hq]
  exact fun _ ht => plateSlope_zero ht.2

theorem plateSlope_mono : Monotone plateSlope :=
  monotone_of_hasDerivAt_nonneg (f' := fun q => expNegInvGlue (q-1))
    plateSlope_hasDerivAt (fun _ => expNegInvGlue.nonneg _)

theorem plateSlope_pos {q : ℝ} (hq : 1 < q) : 0 < plateSlope q :=
  intervalIntegral.integral_pos hq plate_kernel_smooth.continuous.continuousOn
    (fun _ _ => expNegInvGlue.nonneg _)
    ⟨q, right_mem_Icc.mpr hq.le, expNegInvGlue.pos_of_pos (sub_pos.mpr hq)⟩

theorem plateSlope_nonneg (q : ℝ) : 0 ≤ plateSlope q := by
  rcases le_or_gt q 1 with h|h
  · exact (plateSlope_zero h).ge
  · exact (plateSlope_pos h).le

theorem plateH_mono : Monotone plateH :=
  monotone_of_hasDerivAt_nonneg plateH_hasDerivAt plateSlope_nonneg

theorem plateH_pos {q : ℝ} (hq : 1 < q) : 0 < plateH q :=
  intervalIntegral.integral_pos hq plateSlope_smooth.continuous.continuousOn
    (fun t _ => plateSlope_nonneg t) ⟨q,right_mem_Icc.mpr hq.le,plateSlope_pos hq⟩

theorem plateH_nonneg (q : ℝ) : 0 ≤ plateH q := by
  rcases le_or_gt q 1 with h|h
  · exact (plateH_zero h).ge
  · exact (plateH_pos h).le

/-- Integrating the increasing slope to the right of a fixed level gives
a linear lower bound. To the left it follows from nonnegativity. -/
theorem plateH_lower (a q : ℝ) : (q-a) * plateSlope a ≤ plateH q := by
  rcases le_total a q with h|h
  · have hc := plateSlope_smooth.continuous
    have hi := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := plateSlope a) (μ := volume))
      (hc.intervalIntegrable a q) (fun t ht => plateSlope_mono ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have he : plateH q - plateH a = ∫ t in a..q, plateSlope t :=
      intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable 1 q) (hc.intervalIntegrable 1 a)
    linarith only [hi, he, plateH_nonneg a]
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (plateSlope_nonneg a)).trans (plateH_nonneg q)

/-- The factor includes both the normalization of the ball energy and
the factor two in the penalized energy. -/
def platePenalty : FlatPenalty where
  p q := 3/(2*Real.pi) * plateH q
  cont := continuous_const.mul plateH_smooth.continuous
  nonneg q := mul_nonneg (by positivity) (plateH_nonneg q)
  flat q hq := by rw [plateH_zero hq, mul_zero]
  control ε hε := by
    have hs : 0 < plateSlope (1+ε) := plateSlope_pos (by linarith)
    have hc : 0 < 3/(2*Real.pi) := by positivity
    refine ⟨((3/(2*Real.pi)) * plateSlope (1+ε))⁻¹, by positivity, fun q => ?_⟩
    rw [← sub_le_iff_le_add', le_inv_mul_iff₀ (mul_pos hc hs)]
    rw [mul_assoc, mul_comm (plateSlope (1+ε))]
    exact mul_le_mul_of_nonneg_left (plateH_lower (1+ε) q) hc.le

theorem platePenalty_apply (q : ℝ) : platePenalty.p q = 3/(2*Real.pi) * plateH q := rfl

end Neumann
