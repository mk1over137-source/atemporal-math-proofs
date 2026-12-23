module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatOrder

@[expose] public section

/-! # Quadratic control of the error in detailed balance

For the squared-distance confinement, comparison with the nearest
point at the previous location gives the upper Taylor estimate.
Monotonicity of the residual then controls the trapezoidal error. -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

/-- Quadratic penalty on the distance from the closed ball of radius `B`. -/
def heatPotential (B m : ℝ) (x : V) : ℝ := m/2 * (max 0 (‖x‖-B))^2

/-- Radial weight given by the exponential of the negative exterior penalty. -/
def heatWeight (B m d : ℝ) : ℝ := Real.exp (-(m/2) * (max 0 (d-B))^2)

/-- Gradient of the exterior penalty for a ball of positive radius. -/
def heatForce (B m : ℝ) (x : V) : V := m • (x - heatProj B x)

theorem heatDrift_force (B m h : ℝ) (x : V) :
    heatDrift B (m*h) x = x - h • heatForce B m x := by
  rw [heatDrift,heatForce,sub_smul,one_smul,smul_smul,mul_comm h,smul_sub]
  abel

theorem heatProj_error (hB : 0 < B) (x : V) :
    ‖x - heatProj B x‖ = max 0 (‖x‖-B) := by
  rcases le_or_gt ‖x‖ B with hx|hx
  · rw [heatProj,ite_eq_left hx,sub_self,norm_zero,max_eq_left (sub_nonpos.mpr hx)]
  have h0 := hB.trans hx
  rw [heatProj,ite_eq_right hx.not_ge,max_eq_right (sub_nonneg.mpr hx.le),
    show x - (B / ‖x‖) • x = (1-B/‖x‖) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hx.le)),
    sub_mul,one_mul,div_mul_cancel₀ _ h0.ne']

theorem heatForce_bound (hB : 0 < B) (hm : 0 ≤ m) (x : V) :
    ‖heatForce B m x‖ ≤ m*‖x‖ := by
  rw [heatForce,norm_smul,Real.norm_of_nonneg hm,heatProj_error hB]
  exact mul_le_mul_of_nonneg_left (max_le (norm_nonneg _) (sub_le_self _ hB.le)) hm

theorem heatPotential_trapezoid (hB : 0 < B) (hm : 0 ≤ m) (x y : V) :
    heatPotential B m y - heatPotential B m x -
      ⟪y-x,heatForce B m x + heatForce B m y⟫_ℝ / 2 ≤ m/2 * ‖y-x‖^2 := by
  have hp : max 0 (‖y‖-B) ≤ ‖y-heatProj B x‖ := by
    refine max_le (norm_nonneg _) ?_
    exact (sub_le_sub_left (heatProj_bound hB x) _).trans (norm_sub_norm_le _ _)
  have hu := pow_le_pow_left₀ (le_max_left _ _) hp 2
  rw [show y-heatProj B x = (y-x)+(x-heatProj B x) by abel,norm_add_sq_real] at hu
  have hl := (heatProj_lipschitz hB).dist_le_mul y x
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at hl
  have hi : ⟪y-x,heatProj B y - heatProj B x⟫_ℝ ≤ ‖y-x‖^2 := by
    rw [sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  have hc : ⟪y-x,x-heatProj B x⟫_ℝ ≤ ⟪y-x,y-heatProj B y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,inner_sub_right] at hi
    rw [inner_sub_right,inner_sub_right]
    linarith only [hi]
  rw [heatPotential,heatPotential,← heatProj_error hB x,heatForce,heatForce,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hu hm,mul_le_mul_of_nonneg_left hc hm]

end Neumann
