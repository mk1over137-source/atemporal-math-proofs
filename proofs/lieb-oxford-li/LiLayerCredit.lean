module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerCost

@[expose] public section

/-!
# From a single layer to the weighted deficit

After the cube-root substitution the capped kernel is an integral over charges. The cutoff
tail estimate controls that integral by the full deficit.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Express a layer ending at charge `x` as a truncated integral up to the smaller of `a ^ 3`
and `x`. -/
theorem layer_kernel {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    capped (x^(1/3:ℝ)) a = 6*(1-a^4)*
      ∫ r in Ioc 0 (min (a^3) x), r^(1/3:ℝ)*(1-r/a^3)*r^(2/3:ℝ) := by
  have hc := D_layer ha (Real.rpow_nonneg hx (1/3:ℝ))
  have hmin : (min a (x^(1/3:ℝ)))^3 = min (a^3) x := by
    have he := root_cube hx
    rcases le_total a (x^(1/3:ℝ)) with h|h
    · rw [min_eq_left h, min_eq_left ((pow_le_pow_left₀ ha.le h 3).trans he.le)]
    · rw [min_eq_right h,he, min_eq_right (he.ge.trans
        (pow_le_pow_left₀ (Real.rpow_nonneg hx _) h 3))]
  rw [intervalIntegral.integral_of_le (by positivity)] at hc
  rw [← hmin,capped]
  linear_combination -27*(1-a^4)*hc

/-- The total capped contribution at a fixed radius is at most 27 times the weighted deficit. -/
theorem cutoff_credit (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hau : a^3 < raw.mass h) :
    (∫ x, capped (x^(1/3:ℝ)) a ∂cutoffMeasure h s t) ≤ 27*((1-a^4)*D h (a^3)) := by
  let μ := cutoffMeasure h s t
  have : IsFiniteMeasure μ := cutoff_finite hh hs hst ht
  let f : ℝ → ℝ := fun r => r^(1/3:ℝ)*(1-r/a^3)*r^(2/3:ℝ)
  have hu : a^3 ∈ Ioo 0 (raw.mass h) := ⟨by positivity,hau⟩
  have hc : Continuous f := by unfold f; fun_prop (disch := norm_num)
  have hi : IntegrableOn f (Ioc 0 (a^3)) := hc.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  obtain ⟨_,hfi,he⟩ := layer_fubini (μ:=μ) hi
  have h1 : (∫ x, capped (x^(1/3:ℝ)) a ∂μ) =
      6*(1-a^4)*(∫ r in Ioc 0 (a^3), μ.real (Ici r)*f r) := by
    rw [← he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [cutoff_ae (h:=h) hst] with x hx
    exact layer_kernel ha (hs.trans_le hx.1).le
  obtain ⟨hiK,hK⟩ := D_lower hh hu
  have hiK' := (integrableOn_Ioc_iff_integrableOn_Ioo (f:=kernel h (a^3))).mpr hiK
  have h2 : (∫ r in Ioc 0 (a^3), μ.real (Ici r)*f r) ≤
      ∫ r in Ioc 0 (a^3), kernel h (a^3) r := by
    apply integral_mono_ae hfi hiK'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hr' : r ∈ Ioo 0 (raw.mass h) := ⟨hr0,hr.2.trans_lt hau⟩
    have htr : μ.real (Ici r) ≤ ratio h r := by
      have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cutoff_le hh hs hst ht hr')
      rwa [ENNReal.toReal_ofReal (positive_ratio hh hr')] at hl
    have hrn : 0 ≤ f r := mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (sub_nonneg.mpr ((div_le_one hu.1).mpr hr.2))) (Real.rpow_nonneg hr0.le _)
    exact (mul_le_mul_of_nonneg_right htr hrn).trans_eq (by
      unfold f kernel
      rw [mul_left_comm,ratio_to_U hr0])
  rw [h1]
  rw [← integral_Ioc_eq_integral_Ioo] at hK
  have hn := sub_nonneg.mpr (pow_le_one₀ ha.le ha' (n:=4))
  apply le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hn))
  linarith only [mul_le_mul_of_nonneg_left hK hn]

end LiVariance
