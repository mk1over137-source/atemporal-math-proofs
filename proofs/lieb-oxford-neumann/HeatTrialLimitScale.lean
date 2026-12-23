module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatCostBase

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h t : ℝ} {x y z : V} {f : V → ℝ}

private theorem scaled_density (ht : 0 < t) (z : V) :
    heatDensity (t^2) ‖t • z‖ * t^Module.finrank ℝ V = heatDensity 1 ‖z‖ := by
  unfold heatDensity
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_pow]
  have he : -(1/(4*t^2))*(t^2*‖z‖^2) = -(1/(4*1))*‖z‖^2 := by field_simp
  have hp : Real.pi / (1/(4*t^2)) = Real.pi/(1/(4*1)) * t^2 := by field_simp
  rw [he,hp,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul ht.le]
  rw [show ((2:ℕ):ℝ) * ((Module.finrank ℝ V : ℝ)/2) = Module.finrank ℝ V by push_cast;ring,
    Real.rpow_natCast]
  field_simp

/-- Difference quotient for a displacement of `t • z` with drift `-t^2 • d`. -/
def trialQuot (t : ℝ) (f : V → ℝ) (x d z : V) : ℝ :=
  (f (x - t^2 • d + t • z) - f x) / t

theorem heat_rescale (ht : 0 < t) (f : V → ℝ) (B m : ℝ) (x : V) :
    (∫ y : V, heatDensity (t^2) ‖heatDrift B (m*t^2) x-y‖ * (f x-f y)^2)/(2*t^2) =
    (∫ z : V, heatDensity 1 ‖z‖ * trialQuot t f x (heatForce B m x) z ^ 2)/2 := by
  let p := heatDrift B (m*t^2) x
  let H := fun y => heatDensity (t^2) ‖p-y‖ * (f x-f y)^2
  have he (z : V) : heatDensity 1 ‖z‖ * trialQuot t f x (heatForce B m x) z ^ 2 =
      t^Module.finrank ℝ V / t^2 * H (p+t • z) := by
    rw [← scaled_density ht]
    unfold trialQuot H
    rw [show x - t^2 • heatForce B m x = p from (heatDrift_force B m (t^2) x).symm,
      show p-(p+t • z) = -(t • z) by abel,norm_neg,← neg_sub (f x),div_pow,neg_sq]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun z => H (p+z)) t (hR := ht.le),integral_add_left_eq_self,smul_eq_mul]
  change (∫ y, H y)/(2*t^2) = _
  field_simp

theorem trialQuot_limit (hf : DifferentiableAt ℝ f x) (d z : V) :
    Tendsto (fun t => trialQuot t f x d z) (𝓝[>] 0) (𝓝 (fderiv ℝ f x z)) := by
  have h1 : HasDerivAt (fun t : ℝ => x - t^2 • d + t • z) z 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).pow 2).smul_const d).const_sub x).add
      ((hasDerivAt_id' (0:ℝ)).smul_const z)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x - (0:ℝ)^2 • d + (0:ℝ) • z) := by
    simpa using hf.hasFDerivAt
  have h := (h2.comp_hasDerivAt (0:ℝ) h1).tendsto_slope_zero_right
  simpa [trialQuot, Function.comp_def,div_eq_inv_mul] using h

theorem trialQuot_bound (hf : LipschitzWith 1 f) (ht : 0 < t) (ht' : t ≤ 1) (x d z : V) :
    trialQuot t f x d z ^ 2 ≤ 2 * ‖z‖^2 + 2 * ‖d‖^2 := by
  have hh := hf.dist_le_mul (x - t^2 • d + t • z) x
  rw [Real.dist_eq, NNReal.coe_one,one_mul,dist_eq_norm,
    show x - t^2 • d + t • z - x = t • z - t^2 • d by abel] at hh
  have hl := hh.trans (norm_sub_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (sq_nonneg _)] at hl
  have hp : |trialQuot t f x d z| ≤ ‖z‖+‖d‖ := by
    rw [trialQuot,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [hl,mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) (norm_nonneg d)]
  have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hq
  linarith only [hq,sq_nonneg (‖z‖-‖d‖)]

end Neumann
