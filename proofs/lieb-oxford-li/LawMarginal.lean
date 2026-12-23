module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Application
public import LO_T2_A_L0a
public import LO_C0_Y_Helpers

@[expose] public section

/-!
# The summed spatial marginal

Integrating a bounded nonnegative test function against this measure gives the expected
sum of its values over the sites of a configuration.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2

noncomputable section
namespace Neumann.Endpoint
local notation "ν₀" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Marginal with total mass N in the normalized spatial measure. -/
def spatialLaw (h : R3 → ℝ) : Measure R3 :=
  raw.space.withDensity (fun x => ENNReal.ofReal (h x))

theorem spatialLaw_finite (hs : RawState μ h) : IsFiniteMeasure (spatialLaw h) := by
  exact isFiniteMeasure_withDensity_ofReal (T2.A.l0a.1 hs).1.hasFiniteIntegral

theorem spatialLaw_test (hh : PositiveDensity h cap decay) (hs : RawState μ h)
    {f : R3 → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂spatialLaw h) = ∫ X, ∑ i : Fin N, f (X i) ∂μ := by
  have hm := T2.A.l0a.1 hs
  have hm' := hh.smooth.continuous.measurable
  have hi : Integrable (fun x => h x * f x) ν₀ := by
    refine hm.1.mono' (hm'.mul hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (mul_nonneg (hh.pos x).le (hf0 x))]
    exact mul_le_of_le_one_right (hh.pos x).le (hf1 x)
  rw [(hm.2.2.2.2.2.2.2.1 f hi).2]
  unfold spatialLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm'.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hh.pos x).le, smul_eq_mul])

/-- The conversion from the raw bound in the archive to physical coordinates. -/
theorem scale_conversion : conversion = C0.c⁻¹ := by
  rw [conversion, C0.c, show (4 * Real.pi / 3) = (3 / (4 * Real.pi))⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity)]
  simp

end Neumann.Endpoint
