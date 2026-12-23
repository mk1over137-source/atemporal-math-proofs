module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerCutoff
public import LiLayerFubini

@[expose] public section

/-!
# First-moment cost under the cutoff measure

The upper tail of the layer measure recovers the weighted moment `U` on the cutoff interval.
Adding the contribution from `E` controls the total rate.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Undo the normalization by the two-thirds power of the charge. -/
theorem ratio_to_U {x : ℝ} (hx : 0 < x) :
    ratio h x * x^(2/3:ℝ) = U h x := by
  rw [ratio, mul_right_comm, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Compare the weighted integral of `U` to the layer costs under the cutoff measure. -/
theorem cutoff_cost (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) (ht' : t ≤ 1) :
    (∫ x in Ioc s t, weight (x^(1/3:ℝ)) * U h x) ≤
      ∫ x, cost (x^(1/3:ℝ)) ∂cutoffMeasure h s t := by
  let μ := cutoffMeasure h s t
  have : IsFiniteMeasure μ := cutoff_finite hh hs hst ht
  let f : ℝ → ℝ := fun x => weight (x^(1/3:ℝ))*x^(2/3:ℝ)
  have hc : Continuous f := by unfold f weight A C F M; fun_prop (disch := norm_num)
  have hi : IntegrableOn f (Ioc 0 1) := hc.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  obtain ⟨_,hfi,he⟩ := layer_fubini (μ:=μ) hi
  have heq : (∫ x, cost (x^(1/3:ℝ)) ∂μ) = ∫ r in Ioc (0:ℝ) 1, μ.real (Ici r)*f r := by
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [cutoff_ae (h:=h) hst] with x hx
    have hx0 := hs.trans_le hx.1
    rw [← weighted_cost (Real.rpow_nonneg hx0.le _), root_cube hx0.le,
      min_eq_right (hx.2.trans ht'), intervalIntegral.integral_of_le hx0.le]
  rw [heq]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun r => μ.real (Ici r)*f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hw := (layer_pos (Real.rpow_nonneg hx0.le (1/3:ℝ))
      (Real.rpow_le_one hx0.le hx.2 (by norm_num))).2.2
    exact mul_nonneg measureReal_nonneg (mul_nonneg hw (Real.rpow_nonneg hx0.le _))
  refine le_trans ?_ (setIntegral_mono_set hfi hnn
    (ae_of_all _ (show Ioc s t ⊆ Ioc 0 1 from Ioc_subset_Ioc hs.le ht')))
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 := hs.trans hx.1
  have hx' : x ∈ Ioo 0 (raw.mass h) := ⟨hx0,hx.2.trans_lt ht⟩
  dsimp only [f,μ,Measure.real]
  rw [cutoff_tail hh hs hst ht (Ioc_subset_Icc_self hx),
    ENNReal.toReal_ofReal (positive_ratio hh hx'), mul_left_comm,ratio_to_U hx0]

/-- Sum the two cost bounds to control the rate over the truncated charge interval. -/
theorem cutoff_rate (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) (ht' : t ≤ 1) :
    (∫ x in Ioc s t, rate h x) ≤
      ∫ x, cost (x^(1/3:ℝ)) + charge (x^(1/3:ℝ)) ∂cutoffMeasure h s t := by
  have hsub : Icc s t ⊆ Ioo 0 (raw.mass h) :=
    fun _ hx => ⟨hs.trans_le hx.1,hx.2.trans_lt ht⟩
  have hi : IntegrableOn (fun x => weight (x^(1/3:ℝ)) * U h x) (Ioc s t) := by
    have hc : ContinuousOn (fun x => weight (x^(1/3:ℝ))*U h x) (Icc s t) := by
      intro x hx
      have hu := (U_deriv hh (hsub hx)).continuousAt
      apply ContinuousAt.continuousWithinAt
      unfold weight A C F M
      fun_prop (disch := norm_num)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun x => 4/25*A (x^(1/3:ℝ)) * E h x) (Ioc s t) := by
    have hc : ContinuousOn (fun x => 4/25*A (x^(1/3:ℝ)) * E h x) (Icc s t) := by
      intro x hx
      have he := E_cont hh (hsub hx)
      apply ContinuousAt.continuousWithinAt
      unfold A F M
      fun_prop (disch := norm_num)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ic : Integrable (fun x => cost (x^(1/3:ℝ))) (cutoffMeasure h s t) :=
    cutoff_int hh hs hst ht (by unfold cost; fun_prop (disch := norm_num))
  have id : Integrable (fun x => charge (x^(1/3:ℝ))) (cutoffMeasure h s t) :=
    cutoff_int hh hs hst ht (by unfold charge A F M; fun_prop (disch := norm_num))
  unfold rate
  rw [integral_add hi hj,integral_add ic id]
  exact add_le_add (cutoff_cost hh hs hst ht ht') (cutoff_charge hh hs hst ht ht')

end LiVariance
