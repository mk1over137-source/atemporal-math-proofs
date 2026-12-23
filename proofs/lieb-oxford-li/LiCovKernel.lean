module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiCovCharge
public import LiCovIncrement

@[expose] public section

/-!
# Ordered pairs of charges and the covariance cost

The indicator of an intermediate charge separates into factors in the two endpoints. Averaging
one ordering gives half the rate. The swapped ordering gives the other half.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

local notation "J" => Ioo (0:ℝ) 1
local notation "ρ" => chargeMeasure
local notation "π₂" => chargeMeasure.prod chargeMeasure
local notation "σ" => volume.restrict (Ioo (0:ℝ) 1)
local instance : IsProbabilityMeasure ρ := Z.l13Law.2.1

/-- The upper cost of each ordered pair of charges, per intermediate level s. -/
def pairIntegrand (h : R3 → ℝ) (p : ℝ × ℝ) (s : ℝ) :=
  (Ico p.1 p.2).indicator (fun x => (p.2-x)*early h x + (x-p.1)*late h x) s

/-- Integrate the ordered cost over all intermediate charge levels. -/
def pairTotal (h : R3 → ℝ) (p : ℝ × ℝ) := ∫ x in J, pairIntegrand h p x

/-- Both endpoint distances are nonnegative on the support of the indicator. -/
theorem pair_nonneg (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (p : ℝ × ℝ) (hs : s ∈ J) : 0 ≤ pairIntegrand h p s := by
  obtain ⟨he,hl⟩ := charges_nonneg hh hm hs
  by_cases h' : s ∈ Ico p.1 p.2
  · rw [pairIntegrand,indicator_of_mem h']
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h'.2.le) he)
      (mul_nonneg (sub_nonneg.mpr h'.1) hl)
  · rw [pairIntegrand,indicator_of_notMem h']

/-- Bound the squared field increment for an increasing pair of interior charges. -/
theorem pair_ordered (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    {a b : ℝ} (ha : a ∈ J) (hab : a ≤ b) (hb : b ∈ J) :
    9/8 * ‖raw.Z h b - raw.Z h a‖^2 ≤ pairTotal h (a,b) := by
  have hsub : Ico a b ⊆ J := fun _ ht => ⟨ha.1.trans_le ht.1,ht.2.trans hb.2⟩
  unfold pairTotal pairIntegrand
  rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr hsub,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact cov_increment hh hm ha.1 hab hb.2

/-- Include both orderings to bound the squared increment of any pair of interior charges. -/
theorem pair_bound (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (p : ℝ × ℝ) (ha : p.1 ∈ J) (hb : p.2 ∈ J) :
    9/8 * ‖raw.Z h p.2 - raw.Z h p.1‖^2 ≤ pairTotal h p + pairTotal h p.swap := by
  have hn (q : ℝ × ℝ) : 0 ≤ pairTotal h q :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
      pair_nonneg hh hm q ht)
  rcases le_total p.1 p.2 with hle|hle
  · exact le_add_of_le_of_nonneg (pair_ordered hh hm ha hle hb) (hn _)
  · rw [norm_sub_rev]
    exact le_add_of_nonneg_of_le (hn _) (pair_ordered hh hm hb hle ha)

/-- Indicator that the first endpoint is at most the intermediate level. -/
def belowOne (s : ℝ) := (Iic s).indicator (fun _ => (1 : ℝ))

/-- Indicator that the second endpoint exceeds the intermediate level. -/
def aboveOne (s : ℝ) := (Ioi s).indicator (fun _ => (1 : ℝ))

/-- Distance below the intermediate level, extended by zero above it. -/
def beforeGap (s : ℝ) := (Iic s).indicator (fun u => s-u)

/-- Distance above the intermediate level, extended by zero below it. -/
def afterGap (s : ℝ) := (Ioi s).indicator (fun v => v-s)

/-- Factor the ordered integrand into products of functions of individual charges. -/
theorem pair_split (h : R3 → ℝ) (s : ℝ) :
    (fun p : ℝ × ℝ => pairIntegrand h p s) =
      fun p => (belowOne s p.1 * afterGap s p.2) * early h s +
        (beforeGap s p.1 * aboveOne s p.2) * late h s := by
  funext p
  by_cases hu : p.1 ≤ s <;> by_cases hv : s < p.2 <;>
    simp [pairIntegrand,belowOne,aboveOne,afterGap,beforeGap,indicator,hu,hv]

/-- Integrating a section over two independent charges yields half the covariance rate. -/
theorem pair_section (h : R3 → ℝ) (hs : s ∈ J) :
    Integrable (fun p => pairIntegrand h p s) π₂ ∧
    (∫ p, pairIntegrand h p s ∂π₂) = rate h s / 2 := by
  have h1 : Integrable (belowOne s) ρ := (integrable_const _).indicator measurableSet_Iic
  have h2 : Integrable (afterGap s) ρ :=
    (charges_id.sub (integrable_const s)).indicator measurableSet_Ioi
  have h3 : Integrable (beforeGap s) ρ :=
    ((integrable_const s).sub charges_id).indicator measurableSet_Iic
  have h4 : Integrable (aboveOne s) ρ := (integrable_const _).indicator measurableSet_Ioi
  have ha := (h1.mul_prod h2).mul_const (early h s)
  have hb := (h3.mul_prod h4).mul_const (late h s)
  rw [pair_split]
  refine ⟨ha.add hb, ?_⟩
  rw [integral_add ha hb,integral_mul_const,integral_mul_const,integral_prod_mul,integral_prod_mul,
    belowOne,afterGap,beforeGap,aboveOne,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,charge_left (Ioo_subset_Icc_self hs),charge_right hs,
    charge_before hs,charge_after hs]
  unfold rate weight A C early late
  rw [show (s^(1/3:ℝ))^3=s by rw [← Real.rpow_mul_natCast hs.1.le]; norm_num]
  ring

/-- Joint almost-everywhere strong measurability in the two charges and the intermediate
level. -/
theorem pair_meas (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h) :
    AEStronglyMeasurable (Function.uncurry (pairIntegrand h)) (Measure.prod π₂ σ) := by
  obtain ⟨he,hl⟩ := charges_cont hh hm
  let S := {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2 ∧ q.2 < q.1.2}
  have hS : MeasurableSet S := (measurableSet_le
    (show Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.snd)
  have hf : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2-q.2) := by fun_prop
  have hg : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2-q.1.1) := by fun_prop
  exact ((hf.aestronglyMeasurable.mul (he.aestronglyMeasurable measurableSet_Ioo).comp_snd).add
      (hg.aestronglyMeasurable.mul (hl.aestronglyMeasurable measurableSet_Ioo).comp_snd)).indicator hS

/-- An integrable rate gives an integrable ordered cost with half its integral. -/
theorem pair_cost (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (hi : IntegrableOn (rate h) J) :
    Integrable (pairTotal h) π₂ ∧ (∫ p, pairTotal h p ∂π₂) = (∫ s in J, rate h s)/2 := by
  have hK : Integrable (Function.uncurry (pairIntegrand h)) (Measure.prod π₂ σ) := by
    apply (integrable_prod_iff' (pair_meas hh hm)).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono (fun _ hs => (pair_section h hs).1),
      (hi.div_const (2:ℝ)).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (pair_section h hs).2.symm.trans (integral_congr_ae (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (pair_nonneg hh hm p hs)).symm))
  refine ⟨hK.integral_prod_left, ?_⟩
  unfold pairTotal
  rw [integral_integral_swap hK, ← integral_div]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    (fun _ hs => (pair_section h hs).2))

end LiVariance
