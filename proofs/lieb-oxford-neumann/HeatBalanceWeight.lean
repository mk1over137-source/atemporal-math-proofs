module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceMoments

@[expose] public section

/-! # The confinement weight has finite mass and third moment -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

theorem heatWeight_nonneg (B m d : ℝ) : 0 ≤ heatWeight B m d := (Real.exp_pos _).le

theorem heatWeight_continuous (B m : ℝ) : Continuous (fun x : V => heatWeight B m ‖x‖) := by
  unfold heatWeight
  fun_prop

theorem heatWeight_moments (_hB : 0 < B) (hm : 0 < m) :
    Integrable (fun x : V => heatWeight B m ‖x‖) ∧
    Integrable (fun x : V => heatWeight B m ‖x‖ * ‖x‖^3) := by
  let h := 1/m
  have hh : 0 < h := by unfold h; positivity
  let C := Real.exp (m/2 * B^2) *
    (Real.pi / (1/(4*h))) ^ ((Module.finrank ℝ V : ℝ)/2)
  have hC : 0 < C := by unfold C; positivity
  have he (d : ℝ) (hd : 0 ≤ d) : heatWeight B m d ≤ C * heatDensity h d := by
    have hu : d^2 ≤ 2*(max 0 (d-B))^2 + 2*B^2 := by
      let u := max 0 (d-B)
      have hv : 0 ≤ u := le_max_left _ _
      have hk : d ≤ u+B := by linarith only [show d-B ≤ u from le_max_right _ _]
      change d^2 ≤ 2*u^2 + 2*B^2
      nlinarith only [pow_le_pow_left₀ hd hk 2,sq_nonneg (u-B)]
    unfold heatWeight heatDensity C
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show 1 / (4*h) = m/4 by unfold h; field_simp]
    linarith only [mul_le_mul_of_nonneg_left hu hm.le]
  constructor
  · apply ((heatDensity_integrable hh).const_mul C).mono'
      (heatWeight_continuous B m).aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (heatWeight_nonneg _ _ _)]; exact he ‖x‖ (norm_nonneg _)
  · have hc : Continuous (fun x : V => heatWeight B m ‖x‖ * ‖x‖^3) :=
      (heatWeight_continuous B m).mul (continuous_norm.pow 3)
    apply ((heatDensity_integrable (show 0 < 2*h by positivity)).const_mul
      (C * (heatInflate * (h * Real.sqrt h)))).mono' hc.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (heatWeight_nonneg _ _ _) (by positivity))]
    refine (mul_le_mul_of_nonneg_right (he ‖x‖ (norm_nonneg _)) (by positivity)).trans ?_
    rw [mul_assoc, mul_assoc C (heatInflate * _)]
    exact mul_le_mul_of_nonneg_left (heatDensity_third hh _ (norm_nonneg x)) hC.le

end Neumann
