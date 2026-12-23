module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiMultiplierTrial

@[expose] public section

/-!
Show that the optimized integrand is measurable and uniformly bounded on the retained parameter
rectangle. These bounds justify both interval integrals.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open LiMass.Grid
variable {h : R3 → ℝ} {C D : ℝ}
local notation "α₀" => (Ioo (0:ℝ) (4/7))
local notation "θs" => (Ioo (2/B) (1:ℝ))
local notation "as₀" => (Ioo (9/50:ℝ) (4/7))

/-- At nonnegative amplitude the optimized integrand lies between zero and 32 on the
rectangle. -/
theorem H_limits {z θ a : ℝ} (hz : 0 ≤ z) (ht : θ ∈ Icc (2/B) 1)
    (ha : a ∈ Icc (9/50:ℝ) (4/7)) : H z θ a ∈ Icc (0:ℝ) 32 := by
  have ht' : 1/2 ≤ θ := le_trans (by norm_num [B]) ht.1
  have hp : 0 < θ := by linarith
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hu : 1 ≤ B-a := by unfold B; linarith [ha.2]
  have hA : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha'.le (ha.2.trans (by norm_num)))
  have hB : 0 < B-a := by linarith
  have hden : 1/16 ≤ 2*θ^5*(B-a)^3 := calc
    _ = 2*(1/2:ℝ)^5*1^3 := by norm_num
    _ ≤ _ := by gcongr
  obtain ⟨hl,hr⟩ := optL_range z θ a
  obtain ⟨hc,hc'⟩ := cap_bounds ht.1 ha' ha.2
  have hn : 0 ≤ factor θ a := by unfold factor; positivity
  have hf : factor θ a ≤ 16 := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hc' hA).trans ?_
    nlinarith [sq_nonneg (a^2)]
  have hé : trial θ a (optL z θ a) z ≤ 2 := by
    unfold trial
    refine (sub_le_self _ (by positivity)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by linarith)
    linarith [pow_nonneg hp.le 3,show 0 ≤ θ^2*Real.sqrt (B/a^3)*z by positivity]
  have ht0 := optL_nonneg z θ ha'
  exact ⟨mul_nonneg hn ht0, (mul_le_mul hf hé ht0 (by norm_num)).trans (by norm_num)⟩

/-- Composition with measurable amplitude and scale parameters gives a measurable optimized
integrand. -/
theorem H_meas {α : Type*} [MeasurableSpace α] {z θ a : α → ℝ}
    (hz : Measurable z) (ht : Measurable θ) (ha : Measurable a) :
    Measurable (fun p => H (z p) (θ p) (a p)) := by
  have hm : Measurable (fun p => cap (θ p) (a p)) := by
    unfold cap
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const (by fun_prop)
  unfold H factor trial optL
  fun_prop

/-- For fixed admissible outer parameter the inner trial integral exists. -/
theorem H_inner {z θ : ℝ} (hz : 0 ≤ z) (ht : θ ∈ Icc (2/B) 1) :
    IntervalIntegrable (H z θ) volume (9/50) (4/7) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  apply (integrable_const (32:ℝ)).mono'
  · exact (H_meas measurable_const measurable_const measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  have hb := H_limits hz ht (Ioo_subset_Icc_self ha)
  simpa [Real.norm_of_nonneg hb.1] using hb.2

/-- Integrability of the inner integral as a function of the outer parameter. -/
theorem H_outer {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun θ => ∫ a in (9/50:ℝ)..4/7, H z θ a) volume (2/B) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num [B])]
  apply (integrable_const (32:ℝ)).mono'
  · simp_rw [intervalIntegral.integral_of_le (by norm_num : (9/50:ℝ) ≤ 4/7)]
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right
    exact (H_meas measurable_const measurable_fst measurable_snd).stronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ ht
  have hn := fun a ha => (H_limits hz (Ioo_subset_Icc_self ht) (a:=a) ha).1
  have hi := fun a ha => (H_limits hz (Ioo_subset_Icc_self ht) (a:=a) ha).2
  have hl : (9/50:ℝ) ≤ 4/7 := by norm_num
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hl hn)]
  exact (intervalIntegral.integral_mono_on hl (H_inner hz (Ioo_subset_Icc_self ht))
    intervalIntegrable_const hi).trans (by norm_num)

end YongLi
