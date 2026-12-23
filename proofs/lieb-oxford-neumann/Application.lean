module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Paper
public import EndpointPacking

@[expose] public section

/-!
The local estimate supplies the packing term, with r and its actual gradient.
The other screening and transport estimates from PR 294890 remain explicit
premises in this conditional application. They are unnecessary in Paper.lean.
-/
open MeasureTheory Filter
noncomputable section
namespace Neumann.Endpoint
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- Integral of the inverse fourth power of the radius against normalized volume. -/
def mass4 (r : V₃ → ℝ) := ∫ y, ((r y)⁻¹)^4 ∂packVolume
/-- Dirichlet energy of the reciprocal radius with respect to normalized volume. -/
def radiusEnergy (r : V₃ → ℝ) :=
  ∫ y, ‖gradient (fun u => (r u)⁻¹) y‖^2 ∂packVolume
/-- Inverse fourth moment weighted by the local relative oscillation of the radius. -/
def weightedMass (r : V₃ → ℝ) :=
  ∫ y, packWeight 0.08 (relativeOsc r 2.415 y) * ((r y)⁻¹)^4 ∂packVolume

variable {r : V₃ → ℝ}

theorem actual_mass_bound (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    w0*mass4 r - revisedFactor*radiusEnergy r ≤ weightedMass r := by
  have hq : Integrable (fun z => ((r z)⁻¹)^4) packVolume := by
    have hc := hr.continuous
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((r z)⁻¹)^4)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb : (0:ℝ) < 2.415 := by norm_num
  have ht : (0:ℝ) < 0.013 := by norm_num
  have he : (0.013:ℝ) < 0.08 := by norm_num
  have he' : (0.08:ℝ) < 1 := by norm_num
  have hq' := hq
  unfold packVolume at hq'
  have hn : ENNReal.ofReal (3 / (4 * Real.pi)) ≠ 0 := by positivity
  rw [integrable_smul_measure hn ENNReal.ofReal_ne_top] at hq'
  have hi' : Integrable (fun y => (w0 - packWeight 0.08 (relativeOsc r 2.415 y)) *
      ((r y)⁻¹)^4) packVolume := by
    unfold packVolume
    rw [integrable_smul_measure hn ENNReal.ofReal_ne_top]
    simp_rw [← packOsc_physical hr.continuous hr0 hb]
    exact packLoss_integrable hr.continuous hr0 hb ht he.le he' hq'
  have hm : Integrable (fun y => packWeight 0.08 (relativeOsc r 2.415 y) * ((r y)⁻¹)^4)
      packVolume := by
    apply ((hq.const_mul w0).sub hi').congr
    filter_upwards with y
    simp only [Pi.sub_apply]
    ring
  have ha := packing hb (by linarith only [Example.new_interval.1] : 0 ≤ offset 2.51 2.415)
    ht he he' (by norm_num) hr hr0 hi
  unfold w0 mass4 revisedFactor radiusEnergy weightedMass
  simp_rw [sub_mul] at ha
  rw [integral_sub (hq.const_mul _) hm, integral_const_mul] at ha
  linarith only [ha]

theorem radius_endpoint {I J L Z D : ℝ} (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume)
    (hI : 0 < I) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hscreen : D ≤ 9/10 * I - J/200 - L)
    (hcharge : Q*I - P*J ≤ mass4 r) (hgrad : radiusEnergy r ≤ G*J)
    (hlo : weightedMass r - T*Real.sqrt (mass4 r*radiusEnergy r) ≤ Z)
    (hhi : Z ≤ mass4 r/(k0*u) + pair*L) :
    (D/I)*conversion ≤ endpoint revisedFactor ∧
    (D/I)*conversion < 1.450792758613765506 := by
  have ha : 0 ≤ mass4 r := integral_nonneg fun _ => by positivity
  have he : 0 ≤ radiusEnergy r := integral_nonneg fun _ => sq_nonneg _
  have h := conditional_endpoint hI hJ hL ha he revisedFactor_nonneg hscreen hcharge hgrad
    ((sub_le_sub (actual_mass_bound hr hr0 hi) le_rfl).trans hlo) hhi
  exact ⟨h,h.trans_lt packing_endpoint_upper⟩
end Neumann.Endpoint
