module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatTrialLimitMoment
public import HeatTrialLimitScale

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h t : ℝ} {x y z : V} {f : V → ℝ}

/-- Gaussian mean square of the difference quotient for a fixed trial function. -/
def trialMean (t : ℝ) (f : V → ℝ) (x d : V) :=
  ∫ z : V, heatDensity 1 ‖z‖ * trialQuot t f x d z ^ 2

/-- Gaussian mean square of the derivative applied to the displacement vector. -/
def trialLin (f : V → ℝ) (x : V) :=
  ∫ z : V, heatDensity 1 ‖z‖ * (fderiv ℝ f x z)^2

/-- Second moment of the displacement norm for the Gaussian kernel at time one. -/
def trialMass : ℝ := ∫ z : V, heatDensity 1 ‖z‖ * ‖z‖^2

private def trialBound (d z : V) :=
  heatDensity 1 ‖z‖ * ‖z‖^2 * 2 + heatDensity 1 ‖z‖ * (2 * ‖d‖^2)

private theorem trialBound_int (d : V) : Integrable (trialBound d) :=
  (heatDensity_second_int.mul_const 2).add
    ((heatDensity_integrable (by norm_num : (0:ℝ)<1)).mul_const _)

private theorem trial_bound (hf : LipschitzWith 1 f) (ht : 0 < t) (ht' : t ≤ 1)
    (x d z : V) :
    ‖heatDensity 1 ‖z‖ * trialQuot t f x d z ^ 2‖ ≤ trialBound d z := by
  have hp := heatDensity_nonneg (by norm_num : (0:ℝ)<1) ‖z‖
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _)),trialBound]
  linarith only [mul_le_mul_of_nonneg_left (trialQuot_bound hf ht ht' x d z) hp]

theorem trialMean_bound (hf : LipschitzWith 1 f) (ht : 0 < t) (ht' : t ≤ 1)
    (x d : V) : ‖trialMean t f x d‖ ≤ trialMass * 2 + 2 * ‖d‖^2 := by
  apply (norm_integral_le_of_norm_le (trialBound_int d)
    (Eventually.of_forall (trial_bound hf ht ht' x d))).trans_eq
  unfold trialBound trialMass
  rw [integral_add (heatDensity_second_int.mul_const 2)
    ((heatDensity_integrable (by norm_num : (0:ℝ)<1)).mul_const _),
    integral_mul_const,integral_mul_const,heatDensity_mass (by norm_num),one_mul]

theorem trialMean_limit (hf : LipschitzWith 1 f) (hx : DifferentiableAt ℝ f x)
    (d : V) : Tendsto (fun t => trialMean t f x d) (𝓝[>] 0) (𝓝 (trialLin f x)) := by
  unfold trialMean trialLin
  refine tendsto_integral_filter_of_dominated_convergence (trialBound d) ?_ ?_
    (trialBound_int d) ?_
  · filter_upwards with t
    apply Continuous.aestronglyMeasurable
    have hu := hf.continuous
    unfold heatDensity trialQuot
    fun_prop
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
    exact Eventually.of_forall (trial_bound hf ht ht'.le x d)
  · exact Eventually.of_forall fun z => ((trialQuot_limit hx d z).pow 2).const_mul _

theorem trialMean_measurable (hB : 0 < B) (hf : LipschitzWith 1 f) (t m : ℝ) :
    StronglyMeasurable (fun x => trialMean t f x (heatForce B m x)) := by
  have hc : Continuous (fun p : V × V =>
      heatDensity 1 ‖p.2‖ * trialQuot t f p.1 (heatForce B m p.1) p.2 ^ 2) := by
    have hu := hf.continuous
    have hp := (heatProj_lipschitz hB).continuous
    unfold heatDensity trialQuot heatForce
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'

end Neumann
