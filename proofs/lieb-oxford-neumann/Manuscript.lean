module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Application
public import CoulombCore
public import MeanEnergy
public import Polar

@[expose] public section

/-! Consolidated entry point. The paper uses an equivalent closed form for Q.
Only the number displayed in the cited PR is used for the last comparison. -/
noncomputable section
namespace Neumann

theorem offset_formula {B b : ℝ} (hb : 0 < b) (hbB : b < B) :
    let t := b^2 / B^2
    offset B b = (2/B)*(2*t/(1-t^2)+Real.log ((1+t)/(1-t)))-1/b := by
  let t := b^2 / B^2
  have hB := hb.trans hbB
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by unfold t; rw [div_lt_one (by positivity)]; nlinarith
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1+t := by positivity
  have he : 2*t/(1-t^2) = t/(1-t) + t/(1+t) := by
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    field_simp
    ring
  change correctionCost B t - 1/b = 2/B * (2*t/(1-t^2)+Real.log ((1+t)/(1-t))) - 1/b
  rw [he, Real.log_div h2.ne' h1.ne',correctionCost]
  ring

/-- This difference includes changes to the arithmetic majorants in the earlier code.
Use Endpoint.improvement_interval to isolate the change in the Neumann estimate. -/
theorem displayed_difference :
    5385 / 10^17 < 1.4507927586138193564760189 - Endpoint.endpoint Endpoint.revisedFactor ∧
    1.4507927586138193564760189 - Endpoint.endpoint Endpoint.revisedFactor < 5771 / 10^17 := by
  constructor <;> linarith only [Endpoint.endpoint_interval.1, Endpoint.endpoint_interval.2]

end Neumann
