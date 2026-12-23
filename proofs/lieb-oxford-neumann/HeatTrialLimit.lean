module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatTrialLimitWeight
public import HeatTrialLimitMean

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h t : ℝ} {x y z : V} {f : V → ℝ}

/-! # Recovery sequence for a fixed competitor

The normalized translation is parametrized by the square root of the
time step. The Gaussian exponential moment estimate suffices for the
sharp upper bound required for recovery.
-/

private def trialMajor (B m : ℝ) (x : V) :=
  heatWeight B m ‖x‖ * (trialMass + m^2) + heatWeight B m ‖x‖ * ‖x‖^3 * m^2

private theorem trialMajor_int (hB : 0 < B) (hm : 0 < m) :
    Integrable (trialMajor B m) := by
  obtain ⟨h1,h2⟩ := heatWeight_moments hB hm
  exact (h1.mul_const _).add (h2.mul_const _)

private theorem trialMajor_bound (hB : 0 < B) (hm : 0 < m)
    (hf : LipschitzWith 1 f) (ht : 0 < t) (ht' : t ≤ 1) (x : V) :
    ‖heatWeight B m ‖x‖ * (trialMean t f x (heatForce B m x) / 2)‖ ≤ trialMajor B m x := by
  have hw := heatWeight_nonneg B m ‖x‖
  rw [norm_mul,norm_div,Real.norm_of_nonneg hw,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hq : ‖x‖^2 ≤ 1+‖x‖^3 := by
    nlinarith only [mul_nonneg (norm_nonneg x) (sq_nonneg (‖x‖-1)), sq_nonneg (‖x‖-1)]
  have hd := pow_le_pow_left₀ (norm_nonneg _) (heatForce_bound hB hm.le x) 2
  have h : ‖trialMean t f x (heatForce B m x)‖ / 2 ≤ trialMass + m^2 * (1+‖x‖^3) := by
    linarith only [trialMean_bound hf ht ht' x (heatForce B m x),hd,
      mul_le_mul_of_nonneg_left hq (sq_nonneg m)]
  apply (mul_le_mul_of_nonneg_left h hw).trans_eq
  unfold trialMajor
  ring

/-- Weighted integral of half the Gaussian mean square directional derivative. -/
def trialLimEnergy (B m : ℝ) (f : V → ℝ) :=
  ∫ x : V, heatWeight B m ‖x‖ * (trialLin f x / 2)

theorem heatDir_limit (hB : 0 < B) (hm : 0 < m) (hf : LipschitzWith 1 f) :
    Tendsto (fun h => heatDir B m h f) (𝓝[>] 0) (𝓝 (trialLimEnergy B m f)) := by
  have hlim : Tendsto (fun t => ∫ x : V, heatWeight B m ‖x‖ *
      (trialMean t f x (heatForce B m x) / 2)) (𝓝[>] 0) (𝓝 (trialLimEnergy B m f)) := by
    unfold trialLimEnergy
    refine tendsto_integral_filter_of_dominated_convergence (trialMajor B m) ?_ ?_
      (trialMajor_int hB hm) ?_
    · filter_upwards with t
      exact ((heatWeight_continuous B m).measurable.mul
        ((trialMean_measurable hB hf t m).measurable.div_const 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
      exact Eventually.of_forall (trialMajor_bound hB hm hf ht ht'.le)
    · filter_upwards [hf.ae_differentiableAt] with x hx
      exact ((trialMean_limit hf hx (heatForce B m x)).div_const 2).const_mul _
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.sqrt_pos.mpr hh
  refine (hlim.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  unfold heatDir
  apply integral_congr_ae
  filter_upwards with x
  have he := heat_rescale (Real.sqrt_pos.mpr hh) f B m x
  rw [Real.sq_sqrt hh.le] at he
  exact congrArg (fun z => heatWeight B m ‖x‖ * z) he.symm

theorem trialLimEnergy_le (hB : 0 < B) (hm : 0 < m) (hf : LipschitzWith 1 f) :
    trialLimEnergy B m f ≤ heatWeightedEnergy B m f := by
  refine integral_mono_of_nonneg ?_ (heatWeighted_integrable hB hm hf) ?_
  · refine Eventually.of_forall fun x => mul_nonneg (heatWeight_nonneg _ _ _)
      (div_nonneg (integral_nonneg fun z => mul_nonneg
        (heatDensity_nonneg (by norm_num : (0:ℝ)<1) _) (sq_nonneg _)) (by norm_num))
  · refine Eventually.of_forall fun x => mul_le_mul_of_nonneg_left ?_ (heatWeight_nonneg _ _ _)
    unfold trialLin
    linarith only [heatDensity_linear_bound (fderiv ℝ f x)]

theorem heatDir_trial {ε : ℝ} (hB : 0 < B) (hf : LipschitzWith 1 f) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      heatDir B m h f ≤ 4*Real.pi/3*dirichlet B f + ε := by
  filter_upwards [eventually_gt_atTop 0,
    (heatWeighted_limit hB hf).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with m hm he
  have ht := (trialLimEnergy_le hB hm hf).trans_lt he
  filter_upwards [(heatDir_limit hB hm hf).eventually (gt_mem_nhds ht)] with h hh using hh.le

end Neumann
