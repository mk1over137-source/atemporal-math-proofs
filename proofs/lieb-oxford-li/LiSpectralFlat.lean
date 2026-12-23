module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSpectralBound
public import LiMultiplierFull

@[expose] public section

/-!
# Translation energies of the truncated density

Truncation supplies the integrability required by the Fourier comparison. Integrating the
fixed-scale comparison gives the full spherical energy bound.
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

variable {h : R3 → ℝ} {cap decay t : ℝ}

/-- The truncated density belongs to both the first and second Lebesgue spaces. -/
theorem flat_lp (hh : PositiveDensity h cap decay) (ht : 0 < t) :
    Integrable (flat h t) ∧ MemLp (flat h t) 2 := by
  have hi := (Y.integrable_raw_iff.mp (Y.positiveDensity_integrable hh)).const_mul (t^3)
  have hm : Continuous (flat h t) := ((continuous_const.mul hh.smooth.continuous).min continuous_const)
  have hn (x : R3) : 0 ≤ flat h t x :=
    le_min (mul_nonneg (pow_nonneg ht.le _) (hh.pos _).le) zero_le_one
  have hl := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hn x)]
    exact min_le_left _ _)
  refine ⟨hl,(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_⟩
  refine hl.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_of_le_one_right (hn x) (min_le_right _ _)

/-- Convert a weighted nonnegative integral of squared differences to a real jump integral. -/
theorem jump_lintegral {g : R3 → ℝ} (h2 : MemLp g 2) (v : R3) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (c * (g (x+v)-g x)^2) ∂ν) = ENNReal.ofReal (c * jump g v) := by
  have hi := Y.integrable_raw_iff.mpr
    ((h2.comp_measurePreserving (measurePreserving_add_right volume v)).sub h2).integrable_sq
  rw [jump, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
    (ae_of_all _ fun _ => mul_nonneg hc (sq_nonneg _))).symm

/-- Exchange the spatial and directional integrals of the squared truncated-density
difference. -/
theorem sphere_physical (hh : PositiveDensity h cap decay) (ht : 0 < t) (B : ℝ) :
    (∫⁻ x, ∫⁻ ω : Sphere3, ENNReal.ofReal
      ((flat h t (x + (B*t) • ω.val) - flat h t x)^2/t^5) ∂unitSphereMeasure ∂ν) =
    ENNReal.ofReal ((∫ ω : Sphere3, jump (flat h t) ((B*t) • ω.val) ∂unitSphereMeasure)/t^5) := by
  obtain ⟨h1,h2⟩ := flat_lp hh ht
  have hm : Continuous (flat h t) := ((continuous_const.mul hh.smooth.continuous).min continuous_const)
  have hi := (sphere_jump h1 h2 (B*t)).1
  have hn : 0 ≤ (t^5)⁻¹ := by positivity
  simp_rw [div_eq_inv_mul]
  rw [lintegral_lintegral_swap, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun _ => mul_nonneg hn (jump_nn _ _))]
  · exact lintegral_congr_ae (ae_of_all _ fun _ => jump_lintegral h2 _ hn)
  · unfold Function.uncurry
    fun_prop

/-- Ball energy of the truncated density integrated over positive scales with weight `t⁻⁵`. -/
def spread (h : R3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (band (flat h t) t/t^5)

/-- The total spherical energy is bounded by the integrated ball energy times the multiplier
constant. -/
theorem full_le_spread (hh : PositiveDensity h cap decay) {B : ℝ} (hB : 5/4 ≤ B) :
    fullEnergy B h ≤ ENNReal.ofReal (35/(2*eta)*B^2)*spread h := by
  unfold spread fullEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  obtain ⟨h1,h2⟩ := flat_lp hh hp
  rw [sphere_physical hh hp, ← ENNReal.ofReal_mul (by unfold eta; positivity),← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (spectral_bound h1 h2 hB hp.le)
    (pow_nonneg hp.le _))

end YongLi
