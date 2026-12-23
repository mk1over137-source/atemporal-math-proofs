module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §5. Proofs assisted by OpenAI Codex.
public import LiPolarMoments

@[expose] public section

/-!
# Site residuals along rescaled rays

Relate the mass of a tangent ball in local coordinates to the original density.
Differentiating the profile along a ray then gives a comparison with the spatial gradient.
-/

open MeasureTheory Set Metric Filter
open scoped Topology Gradient ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
open LiebOxford.BlueprintVerify.ObstacleLift
open Neumann.YongLi.Overlap
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space
local notation "S₂" => Metric.sphere (0:R3) 1
local notation "Q" => Neumann.YongLi.Overlap.tangent
variable {N : ℕ} {h : R3 → ℝ} {cap decay s t : ℝ} {ω : R3}

/-- The local length scale is positive and its cube times the site density is one. -/
theorem polar_scale (hh : PositiveDensity h cap decay) (x : R3) :
    0 < scale h x ∧ scale h x ^3 * h x = 1 := by
  have hp := weight_pos hh x
  have h3 : weight h x ^3 = h x := by
    rw [weight, ← Real.rpow_mul_natCast (hh.pos x).le]; norm_num
  simp only [scale,inv_pow,h3,inv_mul_cancel₀ (hh.pos x).ne',and_true]
  exact inv_pos.mpr hp

/-- Rescaling of the tangent ball at x using the actual charge density. -/
theorem polar_mass (hh : PositiveDensity h cap decay) (x : R3) (t : ℝ) (ω : R3) :
    Q ω (ratio h x) t = raw.M h (x + (scale h x*t) • ω) (scale h x*t) := by
  let s := scale h x
  let y := x + (s*t) • ω
  have hs : 0 < s := (polar_scale hh x).1
  let D := ball y (s*t)
  let F := D.indicator h
  have he (u : R3) : x+s • u ∈ D ↔ u ∈ ball (t • ω) t := by
    change dist (x+s • u) (x+(s*t) • ω) < s*t ↔ dist u (t • ω) < t
    rw [mul_smul,dist_add_left,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
        Real.norm_of_nonneg hs.le,mul_lt_mul_iff_right₀ hs]
  have hf : (ball (t • ω) t).indicator (ratio h x) = fun u => F (x+s • u)/h x := by
    funext u
    unfold F
    by_cases hu : u ∈ ball (t • ω) t
    · rw [indicator_of_mem hu,indicator_of_mem ((he u).mpr hu)]
      rfl
    rw [indicator_of_notMem hu, indicator_of_notMem ((he u).not.mpr hu), zero_div]
  have hh' : raw.M h y (s*t) = c^3 * ∫ u, F u := by
    change (∫ u in D, c^3*h u) = _
    rw [integral_const_mul]
    exact congrArg (c^3 * ·) (integral_indicator measurableSet_ball).symm
  rw [tangent_eq, ← integral_indicator measurableSet_ball, hf, Z.raw_integral,smul_eq_mul,
    integral_div,Measure.integral_comp_smul_of_nonneg volume (fun v => F (x+v)) s
      (hR:=hs.le),finrank_euclideanSpace_fin, integral_add_left_eq_self,smul_eq_mul, hh']
  have hc : s^3*h x = 1 := (polar_scale hh x).2
  congr 1
  field_simp [(hh.pos x).ne']
  linear_combination -(∫ u, F u)*hc

/-- A positive step of scaled length `s*t` in a unit direction has distance `s*t` from the site. -/
theorem polar_dist (hω : ‖ω‖ = 1) {x : R3} (hs : 0 < s) (ht : 0 < t) :
    ‖x - (x+(s*t) • ω)‖ = s*t ∧ x+(s*t) • ω ≠ x := by
  have he : ‖x - (x+(s*t) • ω)‖ = s*t := by
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),hω,mul_one]
  exact ⟨he, (sub_ne_zero.mp (norm_pos_iff.mp (he.symm ▸ mul_pos hs ht))).symm⟩

/-- Up to unit tangent mass, the radial profile divided by the radius agrees with the rescaled
site residual. -/
theorem polar_residual (hh : PositiveDensity h cap decay) (x : R3) (hω : ‖ω‖ = 1)
    (ht : 0 < t) (hu : Q ω (ratio h x) t ≤ 1) :
    profile (Q ω (ratio h x) t) / t =
      scale h x * siteResidual h x (x+(scale h x*t) • ω) := by
  have hs := (polar_scale hh x).1
  have he := polar_dist (x:=x) hω hs ht
  have hq := tangent_pos (ω:=ω) ht (ratio_smooth hh x).continuous
    (fun u => (rescaledSite hh x).pos u)
  rw [residual_eq he.2, he.1, ← polar_mass hh,
    Z.l13Law.2.2.2.2.2.1 _ ⟨hq.le,hu⟩,profile]
  field_simp
  ring

/-- Before the tangent mass reaches one, the squared spatial gradient controls the radial energy
after rescaling. -/
theorem polar_energy (hh : TrialDensity h cap decay) (x : R3) (hω : ‖ω‖ = 1)
    {R : ℝ} (ht : 0 < t) (hR : t < R) (he : Q ω (ratio h x) R = 1) :
    energy (Q ω (ratio h x)) t ≤ t^2 * (scale h x)^4 *
      ‖siteResidualGradient h x (x+(scale h x*t) • ω)‖^2 := by
  let s := scale h x
  let y := x+(s*t) • ω
  let v := siteResidualGradient h x y
  have hs : 0 < s := (polar_scale hh.positive x).1
  have hd := residual_hasGradientAt hh (polar_dist (x:=x) hω hs ht).2
  have hp : HasDerivAt (fun u : ℝ => x+(s*u) • ω) (s • ω) t := by
    simpa using ((((hasDerivAt_id' t).const_mul s).smul_const ω).const_add x)
  have hf : HasDerivAt (fun u => profile (Q ω (ratio h x) u)/u) (s^2 * inner ℝ v ω) t := by
    refine (((hd.hasFDerivAt.comp_hasDerivAt t hp).const_mul s).congr_deriv ?_).congr_of_eventuallyEq ?_
    · change s * inner ℝ v (s • ω) = _
      rw [real_inner_smul_right]
      ring
    · filter_upwards [Ioo_mem_nhds ht hR] with u hu
      refine polar_residual hh.positive x hω hu.1 ?_
      rw [← he,tangent_eq,tangent_eq]
      exact setIntegral_mono_set (continuous_ball (ratio_smooth hh.positive x).continuous _ _)
        (ae_of_all _ (fun w => ((rescaledSite hh.positive x).pos w).le))
        (Eventually.of_forall fun _ hw => tangent_nested hω hu.2.le hw)
  rw [energy,hf.deriv,mul_pow]
  have hi := abs_real_inner_le_norm v ω
  rw [hω,mul_one] at hi
  have hi' : inner ℝ v ω ^2 ≤ ‖v‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  change _ ≤ t^2*s^4*‖v‖^2
  nlinarith only [mul_le_mul_of_nonneg_left hi' (show 0 ≤ t^2*s^4 by positivity)]

end YongLi
