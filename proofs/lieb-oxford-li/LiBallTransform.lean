module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiCosine
public import LiMultiplier

@[expose] public section

/-!
# Cosine transform of the three-dimensional unit ball

Radial integration of the spherical cosine average produces the multiplier `W`. The
normalization gives the ball total mass one.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open Real

/-- Normalized volume on the open unit ball in three dimensions. -/
def disk : Measure R3 := (ν).restrict (ball 0 1)

/-- Integrate a continuous function by taking its spherical mean at each radius. -/
theorem disk_radial {f : R3 → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂disk) = 3 * ∫ r in (0:ℝ)..1, r^2 *
      ∫ ω : Sphere3, f (r • ω.val) ∂unitSphereMeasure := by
  have hi : IntegrableOn f (ball (0:R3) 1) volume := (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:R3) 1)).mono_set
    ball_subset_closedBall
  rw [disk,Y.raw_space_eq,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal Y.c_cubed_pos.le,smul_eq_mul,
    integral_ball_polar_R3 zero_le_one hi,← mul_assoc,Y.c_cubed_mul_four_pi]

/-- The radial density `3 * r ^ 2` integrates to one on the unit interval. -/
instance disk_probability : IsProbabilityMeasure disk := by
  have hi := disk_radial (f:=fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, probReal_univ, mul_one, integral_pow] at hi
  rw [Measure.real] at hi
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp (by norm_num at hi; exact hi)

/-- Radially averaging the spherical multiplier gives the ball multiplier, including at zero. -/
theorem radial_sinc (z : ℝ) : 3 * (∫ r in (0:ℝ)..1, r^2 * sinc (r*z)) = W z := by
  by_cases hz : z = 0
  · simp [hz, integral_pow,W_zero]
    norm_num
  let P (r : ℝ) := (sin (r*z) - r*z*cos (r*z))/z^3
  have hd (r : ℝ) : HasDerivAt P (r^2*sinc (r*z)) r := by
    have hu := (hasDerivAt_id' r).mul_const z
    have he := (hu.sin.sub (hu.mul hu.cos)).div_const (z^3)
    unfold P
    apply he.congr_deriv
    by_cases hr : r = 0
    · simp [hr]
    rw [sinc_of_ne_zero (mul_ne_zero hr hz)]
    field_simp
    ring
  have hc : Continuous (fun r : ℝ => r^2*sinc (r*z)) :=
    (by fun_prop : Continuous (fun r : ℝ => r^2)).mul (continuous_sinc.comp (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hc.intervalIntegrable _ _),W,ite_eq_right hz]
  simp [P]
  ring

/-- The cosine integral over the ball factors into a radial multiplier and a phase term. -/
theorem disk_cos (ξ : R3) (r b : ℝ) :
    (∫ u, cos (r * ⟪ξ,u⟫ + b) ∂disk) = W (r*‖ξ‖) * cos b := by
  rw [disk_radial (by fun_prop : Continuous (fun u : R3 => cos (r * ⟪ξ,u⟫ + b)))]
  simp_rw [real_inner_smul_right,← mul_assoc,sphere_cos,
    show ∀ s : ℝ, r*s*‖ξ‖ = s*(r*‖ξ‖) by intro s; ring]
  simp_rw [← mul_assoc _ _ (cos b)]
  rw [intervalIntegral.integral_mul_const,← mul_assoc,radial_sinc]

end YongLi
