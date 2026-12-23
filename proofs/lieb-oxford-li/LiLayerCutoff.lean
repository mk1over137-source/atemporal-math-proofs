module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerRegular

@[expose] public section

/-!
# Support, mass and endpoint contribution of the cutoff measure

The measure combines a continuous density with a nonnegative atom at the upper endpoint. The
atom can only increase the integrated charge cost.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- The cutoff measure is concentrated on the closed charge interval. -/
theorem cutoff_ae (hst : s ≤ t) :
    ∀ᵐ x ∂cutoffMeasure h s t, x ∈ Icc s t := by
  rw [ae_iff]
  change cutoffMeasure h s t (Icc s t)ᶜ = 0
  have hs : (Icc s t)ᶜ ∩ Ioc s t = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => hx.1 (Ioc_subset_Icc_self hx.2)
  rw [cutoffMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem
      (show t ∉ (Icc s t)ᶜ from not_not.mpr ⟨hst,le_rfl⟩), mul_zero, add_zero,
    withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
    hs, setLIntegral_empty]

/-- The cutoff measure has finite mass at interior endpoints. -/
theorem cutoff_finite (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) :
    IsFiniteMeasure (cutoffMeasure h s t) := by
  constructor
  have hc : univ ≤ᵐ[cutoffMeasure h s t] (Ici s) := by
    filter_upwards [cutoff_ae hst] with x hx
    exact fun _ => hx.1
  apply lt_of_le_of_lt (measure_mono_ae hc)
  rw [cutoff_tail hh hs hst ht (show s ∈ Icc s t from ⟨le_rfl,hst⟩)]
  exact ENNReal.ofReal_lt_top

/-- Continuity on the closed cutoff interval suffices for integrability against the measure. -/
theorem cutoff_int {f : ℝ → ℝ} (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) (hf : ContinuousOn f (Icc s t)) :
    Integrable f (cutoffMeasure h s t) := by
  have := cutoff_finite hh hs hst ht
  have hi : IntegrableOn f (Icc s t) (cutoffMeasure h s t) := hf.integrableOn_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (cutoff_ae hst)] at hi

/-- The normalized first moment is nonnegative at every interior charge. -/
theorem positive_ratio (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    0 ≤ ratio h s :=
  mul_nonneg (Real.rpow_nonneg hs.1.le _) (moment_nonneg hh hs).1

/-- Multiplying the layer charge by its density recovers the `E` term of the rate. -/
theorem layer_charge (hs : 0 < s) :
    density h s * charge (s^(1/3:ℝ)) = 4/25 * A (s^(1/3:ℝ)) * E h s := by
  have hmul : s^(-(5/3):ℝ) * (s^(1/3:ℝ))^5 = 1 := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
    norm_num
  unfold density charge
  linear_combination (4/25 * A (s^(1/3:ℝ)) * E h s)*hmul

/-- Control the integral of the `E` term by including the atom at the upper endpoint. -/
theorem cutoff_charge (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) (ht' : t ≤ 1) :
    (∫ x in Ioc s t, 4/25 * A (x^(1/3:ℝ)) * E h x) ≤
      ∫ x, charge (x^(1/3:ℝ)) ∂cutoffMeasure h s t := by
  have hi : Integrable (fun x => charge (x^(1/3:ℝ))) (cutoffMeasure h s t) :=
    cutoff_int hh hs hst ht (by unfold charge A F M; fun_prop (disch := norm_num))
  have hn : 0 ≤ᵐ[cutoffMeasure h s t] (fun x => charge (x^(1/3:ℝ))) := by
    filter_upwards [cutoff_ae hst] with x hx
    have hx0 := hs.trans_le hx.1
    have hz0 := Real.rpow_nonneg hx0.le (1/3:ℝ)
    have hA := (layer_pos hz0 (Real.rpow_le_one hx0.le (hx.2.trans ht') (by norm_num))).1
    change 0 ≤ charge _
    unfold charge
    positivity
  let m := volume.restrict (Ioc s t)
  have hm : AEMeasurable (fun x => ENNReal.ofReal (density h x)) m :=
    (integral_density hh hs hst ht).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hle : m.withDensity (fun x => ENNReal.ofReal (density h x)) ≤ cutoffMeasure h s t :=
    Measure.le_add_right le_rfl
  refine le_trans ?_ (integral_mono_measure hle hn hi)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 := hs.trans hx.1
  have hx' : x ∈ Ioo 0 (raw.mass h) := ⟨hx0,hx.2.trans_lt ht⟩
  have hdn : 0 ≤ density h x :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (moment_nonneg hh hx').2.1
  dsimp only
  rw [ENNReal.toReal_ofReal hdn,smul_eq_mul,layer_charge hx0]

end LiVariance
