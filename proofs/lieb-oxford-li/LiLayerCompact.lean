module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerCredit

@[expose] public section

/-!
# Integrating the single-layer inequality

The finite cutoff measure allows the order of integration to be exchanged. The resulting upper
bound is independent of both cutoff endpoints.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- The weighted deficit is integrable over the entire open unit interval. -/
theorem deficit_int (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h) :
    IntegrableOn (fun a => (1-a^4)*D h (a^3)) (Ioo (0:ℝ) 1) := by
  have hc : ContinuousOn (fun a => (1-a^4)*D h (a^3)) (Ioo (0:ℝ) 1) := by
    intro x hx
    have hx0 := hx.1
    have hy : x^3 ∈ Ioo 0 (raw.mass h) :=
      ⟨by positivity, (pow_lt_one₀ hx0.le hx.2 (by decide : 3 ≠ 0)).trans_le hm⟩
    have hd := (D_deriv hh hy).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact (by fun_prop : ContinuousAt (fun x : ℝ => 1-x^4) x).mul
      (hd.comp (f:=fun x : ℝ => x^3) (by fun_prop))
  refine Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) (raw.power h) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hp : 0 < x^3 := by positivity
  have hb : 0 ≤ raw.B h (x^3) := ((l9 hh).2.2 (x^3) hp).2.2.2.1.1.le
  have hd := D_nonneg hh hp
  have hj := sub_nonneg.mpr (pow_le_one₀ hx0.le hx.2.le (n:=4))
  rw [Real.norm_of_nonneg (mul_nonneg hj hd)]
  refine (mul_le_of_le_one_left hd (sub_le_self 1 (by positivity))).trans ?_
  exact sub_le_self _ (mul_nonneg (Real.rpow_nonneg hp.le _) hb)

/-- The capped kernel is integrable against the product of the cutoff and radius measures. -/
theorem capped_rectangle (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) :
    Integrable (Function.uncurry (fun x a : ℝ => capped (x^(1/3:ℝ)) a))
      ((cutoffMeasure h s t).prod (volume.restrict (Ioo tau 1))) := by
  have := cutoff_finite hh hs hst ht
  let S := (Icc s t) ×ˢ (Icc tau 1)
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (Function.uncurry (fun x a : ℝ => capped (x^(1/3:ℝ)) a)) S := by
    intro p hp
    have hp' : 0 < p.2 := (show (0:ℝ) < tau by norm_num [tau]).trans_le hp.2.1
    apply ContinuousAt.continuousWithinAt
    simp only [Function.uncurry_def, capped]
    fun_prop (disch := first | positivity | norm_num)
  have hi := (hc.integrableOn_compact (μ:=(cutoffMeasure h s t).prod volume) hK).mono_set
    (show (Icc s t) ×ˢ Ioo tau 1 ⊆ S from fun _ hp => ⟨hp.1,Ioo_subset_Icc_self hp.2⟩)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem
    (cutoff_ae hst)] at hi

/-- Bound the two costs of a unit layer by its integrated capped kernel. -/
theorem layer_repack {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    cost (x^(1/3:ℝ)) + charge (x^(1/3:ℝ)) ≤
      1/4 * ∫ a in Ioo tau 1, capped (x^(1/3:ℝ)) a := by
  have hz := Real.rpow_nonneg hx.1 (1/3:ℝ)
  have hb := layer hz (Real.rpow_le_one hx.1 hx.2 (by norm_num))
  rw [weighted_cost hz,intervalIntegral.integral_of_le (by norm_num [tau]),
    integral_Ioc_eq_integral_Ioo] at hb
  unfold charge
  linarith only [hb]

/-- Bound the integrated covariance rate on a compact charge interval by the deficit above
the cutoff. -/
theorem compact_rate (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (∫ x in Ioc s t, rate h x) ≤ 27/4 * ∫ a in Ioo tau 1, (1-a^4)*D h (a^3) := by
  let μ := cutoffMeasure h s t
  have ht' := ht.trans_le hm
  have : IsFiniteMeasure μ := cutoff_finite hh hs hst ht'
  have hi := capped_rectangle hh hs hst ht'
  have hc : Integrable (fun x => cost (x^(1/3:ℝ)) + charge (x^(1/3:ℝ))) μ :=
    cutoff_int hh hs hst ht' (by unfold cost charge A F M; fun_prop (disch := norm_num))
  have hd := (deficit_int hh hm).mono_set (show Ioo tau 1 ⊆ Ioo 0 1 from
    Ioo_subset_Ioo (by norm_num [tau]) le_rfl)
  have h1 : (∫ x, cost (x^(1/3:ℝ)) + charge (x^(1/3:ℝ)) ∂μ) ≤
      1/4 * ∫ x, ∫ a in Ioo tau 1, capped (x^(1/3:ℝ)) a ∂volume ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hc (hi.integral_prod_left.const_mul _) ?_
    filter_upwards [cutoff_ae (h:=h) hst] with x hx
    exact layer_repack ⟨hs.le.trans hx.1,hx.2.trans ht.le⟩
  have h2 : (∫ a in Ioo tau 1, ∫ x, capped (x^(1/3:ℝ)) a ∂μ) ≤
      27 * ∫ a in Ioo tau 1, (1-a^4)*D h (a^3) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hi.integral_prod_right (hd.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have ha0 : 0 < a := (show (0:ℝ) < tau by norm_num [tau]).trans ha.1
    exact cutoff_credit hh hs hst ht' ha0 ha.2.le
      ((pow_lt_one₀ ha0.le ha.2 (by decide : 3 ≠ 0)).trans_le hm)
  rw [integral_integral_swap hi] at h1
  refine (cutoff_rate hh hs hst ht' ht.le).trans (h1.trans ?_)
  linarith only [h2]

end LiVariance
