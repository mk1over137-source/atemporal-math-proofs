-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothMoment
public import WeightedSmoothScale

@[expose] public section

/-! # Recovery bound for a fixed Lipschitz competitor

Adapted from Mohan Kolli's Neumann companion `HeatTrialLimitMean` and `HeatTrialLimit`.
The drift only needs a linear bound. The Lipschitz constant is independent of the
obstacles. Dominated convergence is applied first to the increment and then to the
point of departure.
-/

noncomputable section

namespace Weighted

open Set Filter MeasureTheory
open scoped Topology NNReal

variable {n : ℕ} {K : ℝ≥0} {t A : ℝ} {x : Space n} {f w : Space n → ℝ}
  {D : Space n → Space n}

/-- Gaussian average of the squared difference quotient. -/
def trialMean (t : ℝ) (f : Space n → ℝ) (x d : Space n) :=
  ∫ z : Space n, heatDensity n 1 ‖z‖ * trialQuot t f x d z ^ 2

/-- Gaussian average of the square of the derivative applied to the increment. -/
def trialLin (f : Space n → ℝ) (x : Space n) :=
  ∫ z : Space n, heatDensity n 1 ‖z‖ * (fderiv ℝ f x z)^2

private def trialMass (n : ℕ) : ℝ := ∫ z : Space n, heatDensity n 1 ‖z‖ * ‖z‖^2

private def trialBound (K : ℝ≥0) (d z : Space n) :=
  (heatDensity n 1 ‖z‖ * ‖z‖^2 * 2 + heatDensity n 1 ‖z‖ * (2 * ‖d‖^2)) * (K : ℝ)^2

private theorem trialBound_int (K : ℝ≥0) (d : Space n) : Integrable (trialBound K d) :=
  (((heatDensity_second_int n).mul_const 2).add
    ((heatDensity_integrable n one_pos).mul_const (2 * ‖d‖^2))).mul_const _

private theorem trial_bound (hf : LipschitzWith K f) (ht : 0 < t) (ht' : t ≤ 1)
    (x d z : Space n) :
    ‖heatDensity n 1 ‖z‖ * trialQuot t f x d z ^ 2‖ ≤ trialBound K d z := by
  have hp := heatDensity_nonneg n one_pos ‖z‖
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _)), trialBound]
  linarith only [mul_le_mul_of_nonneg_left (trialQuot_bound hf ht ht' x d z) hp]

private theorem trialMean_bound (hf : LipschitzWith K f) (ht : 0 < t) (ht' : t ≤ 1)
    (x d : Space n) :
    ‖trialMean t f x d‖ ≤ (trialMass n * 2 + 2 * ‖d‖^2) * (K : ℝ)^2 := by
  apply (norm_integral_le_of_norm_le (trialBound_int K d)
    (Eventually.of_forall (trial_bound hf ht ht' x d))).trans_eq
  unfold trialBound trialMass
  rw [integral_mul_const, integral_add ((heatDensity_second_int n).mul_const 2)
    ((heatDensity_integrable n one_pos).mul_const _), integral_mul_const, integral_mul_const,
    heatDensity_mass n one_pos, one_mul]

theorem trialMean_limit (hf : LipschitzWith K f) (hx : DifferentiableAt ℝ f x)
    (d : Space n) : Tendsto (fun t => trialMean t f x d) (𝓝[>] 0) (𝓝 (trialLin f x)) := by
  unfold trialMean trialLin
  refine tendsto_integral_filter_of_dominated_convergence (trialBound K d) ?_ ?_
    (trialBound_int K d) ?_
  · filter_upwards with t
    apply Continuous.aestronglyMeasurable
    have hu := hf.continuous
    unfold heatDensity trialQuot
    fun_prop
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
    exact Eventually.of_forall (trial_bound hf ht ht'.le x d)
  · exact Eventually.of_forall fun z => ((trialQuot_limit hx d z).pow 2).const_mul _

private theorem trialMean_measurable (hD : Measurable D) (hf : Measurable f) (t : ℝ) :
    StronglyMeasurable (fun x => trialMean t f x (D x)) := by
  have hc : Measurable (fun p : Space n × Space n =>
      heatDensity n 1 ‖p.2‖ * trialQuot t f p.1 (D p.1) p.2 ^ 2) := by
    unfold heatDensity trialQuot
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'

private def trialMajor (K : ℝ≥0) (A : ℝ) (w : Space n → ℝ) (x : Space n) :=
  (w x * (trialMass n + A^2) + w x * ‖x‖^3 * A^2) * (K : ℝ)^2

private theorem trialMajor_bound (hw : ∀ x, 0 ≤ w x) (hd : ∀ x, ‖D x‖ ≤ A * ‖x‖)
    (hf : LipschitzWith K f) (ht : 0 < t) (ht' : t ≤ 1) (x : Space n) :
    ‖w x * (trialMean t f x (D x) / 2)‖ ≤ trialMajor K A w x := by
  rw [norm_mul, norm_div, Real.norm_of_nonneg (hw x),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hq : ‖x‖^2 ≤ 1 + ‖x‖^3 := by
    nlinarith only [mul_nonneg (norm_nonneg x) (sq_nonneg (‖x‖-1)), sq_nonneg (‖x‖-1)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hd x) 2
  rw [mul_pow] at hp
  have hb := hp.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg A))
  have h : ‖trialMean t f x (D x)‖ / 2 ≤ (trialMass n + A^2 * (1+‖x‖^3)) * (K : ℝ)^2 := by
    linarith only [trialMean_bound hf ht ht' x (D x), mul_le_mul_of_nonneg_right hb
      (sq_nonneg (K : ℝ))]
  apply (mul_le_mul_of_nonneg_left h (hw x)).trans_eq
  unfold trialMajor
  ring

/-- The Gaussian second moment of the derivative gives the limit of the jump costs. -/
theorem jump_limit (hw : ∀ x, 0 ≤ w x) (hi : Integrable w)
    (hi3 : Integrable (fun x => w x * ‖x‖ ^ 3)) (hD : Measurable D)
    (hd : ∀ x, ‖D x‖ ≤ A * ‖x‖) (hf : LipschitzWith K f) :
    Tendsto (fun h => jump w (fun x => x - h • D x) h f) (𝓝[>] 0)
      (𝓝 (∫ x, w x * (trialLin f x / 2))) := by
  have hiM : Integrable (trialMajor K A w) :=
    ((hi.mul_const (trialMass n + A^2)).add (hi3.mul_const (A^2))).mul_const _
  have hlim : Tendsto (fun t => ∫ x, w x * (trialMean t f x (D x) / 2)) (𝓝[>] 0)
      (𝓝 (∫ x, w x * (trialLin f x / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (trialMajor K A w) ?_ ?_ hiM ?_
    · filter_upwards with t
      exact hi.1.mul
        ((trialMean_measurable hD hf.continuous.measurable t).measurable.div_const
          2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
      exact Eventually.of_forall (trialMajor_bound hw hd hf ht ht'.le)
    · filter_upwards [hf.ae_differentiableAt] with x hx
      exact ((trialMean_limit hf hx (D x)).div_const 2).const_mul _
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.sqrt_pos.mpr hh
  refine (hlim.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  unfold jump
  apply integral_congr_ae
  filter_upwards with x
  have he := heat_rescale (Real.sqrt_pos.mpr hh) f x (D x)
  rw [Real.sq_sqrt hh.le] at he
  exact congrArg (fun z => w x * z) he.symm

/-- Recovery for a fixed competitor, with arbitrary Lipschitz constant. -/
theorem jump_trial {ε : ℝ} (hw : ∀ x, 0 ≤ w x) (hi : Integrable w)
    (hi3 : Integrable (fun x => w x * ‖x‖ ^ 3)) (hD : Continuous D)
    (hd : ∀ x, ‖D x‖ ≤ A * ‖x‖) (hf : LipschitzWith K f) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, jump w (fun x => x - h • D x) h f ≤ energy w f + ε := by
  have hb : (∫ x, w x * (trialLin f x / 2)) ≤ energy w f := by
    refine integral_mono_of_nonneg ?_ (energy_int hi hf) ?_
    · exact .of_forall fun x => mul_nonneg (hw x)
        (div_nonneg (integral_nonneg fun z =>
          mul_nonneg (heatDensity_nonneg n one_pos _) (sq_nonneg _)) (by norm_num))
    · refine .of_forall fun x => mul_le_mul_of_nonneg_left ?_ (hw x)
      unfold trialLin
      linarith only [heatDensity_linear_bound (fderiv ℝ f x)]
  have ht := jump_limit hw hi hi3 hD.measurable hd hf
  filter_upwards [ht.eventually (gt_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hε)))]
    with h hh using hh.le

end Weighted
