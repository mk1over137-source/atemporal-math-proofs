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

/-- Integral of the squared derivative norm against the radial weight. -/
def heatWeightedEnergy (B m : ℝ) (f : V → ℝ) :=
  ∫ x : V, heatWeight B m ‖x‖ * ‖fderiv ℝ f x‖^2

theorem heatWeighted_integrable (hB : 0 < B) (hm : 0 < m) (hf : LipschitzWith 1 f) :
    Integrable (fun x : V => heatWeight B m ‖x‖ * ‖fderiv ℝ f x‖^2) := by
  have hi := (heatWeight_moments hB hm).1
  refine hi.mono' (hi.1.mul ((measurable_fderiv ℝ f).norm.pow_const (2:ℕ)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hw := heatWeight_nonneg B m ‖x‖
  rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  apply mul_le_of_le_one_right hw
  simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf) 2

theorem heatWeighted_limit (hB : 0 < B) (hf : LipschitzWith 1 f) :
    Tendsto (fun m => heatWeightedEnergy B m f) atTop (𝓝 (4*Real.pi/3*dirichlet B f)) := by
  let F := fun x : V => ‖fderiv ℝ f x‖^2
  have he : 4*Real.pi/3*dirichlet B f =
      ∫ x, (ball (0:V) B).indicator F x := by
    rw [integral_indicator measurableSet_ball,dirichlet]
    change 4 * Real.pi / 3 * (3/(4*Real.pi)*(∫ x in ball (0:V) B, F x)) = _
    field_simp
  rw [he]
  unfold heatWeightedEnergy
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => heatWeight B 1 ‖x‖ * F x) ?_ ?_ (heatWeighted_integrable hB one_pos hf) ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (heatWeighted_integrable hB hm hf).1
  · filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (heatWeight_nonneg _ _ _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have h : ∀ᵐ x : V ∂volume, x ∉ sphere (0:V) B := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using volume.addHaar_sphere (0:V) B
    filter_upwards [h] with x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rcases lt_or_gt_of_ne hx with hl|hl
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hl)]
      simp only [heatWeight, max_eq_left (sub_nonpos.mpr hl.le),zero_pow (by decide : 2 ≠ 0),
        mul_zero, Real.exp_zero,one_mul]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (mt mem_ball_zero_iff.mp hl.not_gt)]
      have hp : 0 < (max 0 (‖x‖-B))^2/2 := by
        rw [max_eq_right (sub_nonneg.mpr hl.le)]
        exact div_pos (pow_pos (sub_pos.mpr hl) _) two_pos
      have ht : Tendsto (fun m : ℝ => -(m/2) * (max 0 (‖x‖-B))^2) atTop atBot := by
        refine (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp)).congr'
          (Eventually.of_forall fun m => ?_)
        simp only [Function.comp_apply,id_eq]
        ring
      simpa only [Function.comp_def,zero_mul] using!
        (Real.tendsto_exp_atBot.comp ht).mul_const (F x)

end Neumann
