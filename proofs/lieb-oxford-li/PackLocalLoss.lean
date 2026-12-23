module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PackLocalEnergy

@[expose] public section

/-!
## Pointwise loss estimate and the actual maximum in Corollary 5

The threshold at e is included in the first branch of the weight. Above
that threshold we charge the whole reference weight, using t = e.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Polynomial energy coefficient for oscillation size `t` and correction `k`. -/
def packCoeff (k t : ℝ) : ℝ := 8*(1+t)^3 + (3/4) * k * t * (1+t)^2

/-- Ratio of the cubic weight loss above `t₀` to the local energy bound. -/
def packPart (k t₀ t : ℝ) : ℝ := ((1-t₀)^3 - (1-t)^3) * packCoeff k t / t^3

/-- Uniform loss coefficient combining the oscillations below and above the cutoff. -/
def packP (k t₀ e : ℝ) : ℝ :=
  max ((1-t₀)^3 * packCoeff k e / e^3) (sSup (packPart k t₀ '' Icc t₀ e))

/-- Integrated packing-loss coefficient, including the volume and logarithmic factors. -/
def packF (b B t₀ e : ℝ) : ℝ :=
  packP (offset B b) t₀ e * B^3 * (1 + 3*Real.log ((1+e)/(1-e)))

/-- Cubic retention weight up to oscillation `e`, zero above that threshold. -/
def packWeight (e d : ℝ) : ℝ := if d ≤ e then (1-d)^3 else 0

/-- Local change from the reference weight, multiplied by the inverse fourth power of radius. -/
def packLoss (r : V → ℝ) (b t₀ e : ℝ) (y : V) : ℝ :=
  ((1-t₀)^3 - packWeight e (packOsc r b y)) * ((r y)⁻¹)^4

variable {r : V → ℝ} {a t t₀ b B e k d : ℝ} {x y : V}

theorem packCoeff_nn (hk : 0 ≤ k) (ht : 0 ≤ t) : 0 ≤ packCoeff k t := by
  unfold packCoeff
  positivity

theorem packP_nn (hk : 0 ≤ k) (ht₀ : 0 < t₀) (hte : t₀ ≤ e) (he : e < 1) :
    0 ≤ packP k t₀ e := by
  have h₁ := ht₀.le.trans hte
  have h₂ := sub_nonneg.mpr (hte.trans he.le)
  exact le_trans (div_nonneg (mul_nonneg (pow_nonneg h₂ 3)
    (packCoeff_nn hk h₁)) (pow_nonneg h₁ 3)) (le_max_left _ _)

theorem packP_attained (ht₀ : 0 < t₀) (hte : t₀ ≤ e) (k : ℝ) :
    ∃ t ∈ Icc t₀ e, packP k t₀ e =
      max ((1-t₀)^3 * packCoeff k e / e^3) (packPart k t₀ t) ∧
      ∀ u ∈ Icc t₀ e, packPart k t₀ u ≤ packPart k t₀ t := by
  have hc : ContinuousOn (packPart k t₀) (Icc t₀ e) := by
    unfold packPart packCoeff
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu
    exact pow_ne_zero _ (ht₀.trans_le hu.1).ne'
  obtain ⟨t, ht, hs, hm⟩ :=
    isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr hte) hc
  exact ⟨t, ht, by rw [packP, hs], hm⟩

theorem packWeight_le (he : e < 1) (hd : 0 ≤ d) :
    0 ≤ packWeight e d ∧ packWeight e d ≤ 1 := by
  unfold packWeight
  split_ifs with h
  · have hp := sub_nonneg.mpr (h.trans he.le)
    exact ⟨pow_nonneg hp _, pow_le_one₀ hp (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem packLoss_integrable (hr : Continuous r) (hr0 : ∀ z, 0 < r z) (hb : 0 < b)
    (ht₀ : 0 < t₀) (hte : t₀ ≤ e) (he : e < 1)
    (hi : Integrable (fun z => ((r z)⁻¹)^4)) :
    Integrable (packLoss r b t₀ e) := by
  have hm : Measurable (fun z => packWeight e (packOsc r b z)) := by
    unfold packWeight
    have hc := packOsc_continuous hr hr0 b
    exact Measurable.ite (measurableSet_le hc.measurable measurable_const)
      (by fun_prop) measurable_const
  have hq : Measurable (fun z => ((r z)⁻¹)^4) := by fun_prop
  refine hi.mono' ((measurable_const.sub hm).mul hq).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  have hw := packWeight_le he (packOsc_nonneg hr hr0 hb z)
  have ha := sub_nonneg.mpr (hte.trans he.le)
  have hw0 : (1-t₀)^3 ≤ 1 := pow_le_one₀ ha (by linarith)
  have hw1 := pow_nonneg ha 3
  have hd : |(1-t₀)^3 - packWeight e (packOsc r b z)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rw [packLoss, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((r z)⁻¹)^4)]
  exact mul_le_of_le_one_left (by positivity) hd

theorem packP_dominates (ht₀ : 0 < t₀) (hte : t₀ ≤ e) (hd : t₀ < d) (k : ℝ) :
    ((1-t₀)^3 - packWeight e d) * packCoeff k (min d e) / (min d e)^3 ≤ packP k t₀ e := by
  by_cases h : d ≤ e
  · obtain ⟨u, _, hu, hm⟩ := packP_attained ht₀ hte k
    rw [packWeight, ite_eq_left h, min_eq_left h, hu]
    exact (hm d ⟨hd.le, h⟩).trans (le_max_right _ _)
  · rw [packWeight, ite_eq_right h, sub_zero, min_eq_right (le_of_not_ge h), packP]
    exact le_max_left _ _

theorem packTest_gap (ha : 0 < a) (ht : 0 < t)
    {v w : V} (hv : packRadius r y v = a) (hw : packRadius r y w = a+t) :
    packTest r y a t v - packTest r y a t w = t/(a*(a+t)) := by
  rw [packTest, packTest, hv, hw, packClip_fix le_rfl (by linarith),
    packClip_fix (by linarith) le_rfl]
  have : 0 < a+t := by linarith
  field_simp
  ring

theorem packCubic (bound : PackBound b B) (hb : 0 < b) (hk : 0 ≤ offset B b)
    (hB : e/4 < B-b) (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (packDensity r)) (ht : 0 < t) (htd : t ≤ packOsc r b y) (hte : t ≤ e) :
    t^3 ≤ packCoeff (offset B b) t * r y * (3/(4*Real.pi)) *
      ∫ z in packBand r y B e, packDensity r z := by
  obtain ⟨a, v, w, ha, ha1, h1, hv, hw, hv', hw'⟩ :=
    packEndpoints hr.continuous hr0 hb ht htd
  have hg := packTest_gap ha ht hv' hw'
  have hp : 0 < a+t := by linarith
  have hsmall : t/(a*(a+t)) < 4*(1/a^2)*(B-b) := by
    calc
      _ ≤ t/(a*a) := by
        apply div_le_div_of_nonneg_left ht.le (by positivity)
        gcongr
        linarith
      _ = 4*(1/a^2)*(t/4) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hd := bound _ _ _ _ (packTest_lip hr (hr0 y) ha ht) (by positivity) hv hw
    (by rw [hg]; positivity) (by rwa [hg])
  rw [hg] at hd
  have hy := hr0 y
  have hc : 8*a*(a+t)^3 + (3/4)*t*a^2*(a+t)^2*offset B b ≤ packCoeff (offset B b) t := by
    unfold packCoeff
    calc
      _ ≤ 8*1*(1+t)^3 + (3/4)*t*1^2*(1+t)^2*offset B b := by gcongr
      _ = _ := by ring
  have he := packTest_energy hr.continuous hy hi ha ht ha1 h1 hte B
  refine le_trans (reciprocal_radius ha ht hd) ?_
  rw [mul_assoc (packCoeff _ _) (r y), mul_assoc (packCoeff _ _),
    mul_comm (r y) (3/(4*Real.pi)), mul_assoc (3/(4*Real.pi))]
  exact mul_le_mul hc (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (packCoeff_nn hk ht.le)

/-- Endpoint cases in the loss comparison are kept separate. -/
theorem pack_pointwise (bound : PackBound b B) (hb : 0 < b) (hk : 0 ≤ offset B b)
    (hB : e/4 < B-b) (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (packDensity r)) (ht₀ : 0 < t₀) (hte : t₀ ≤ e) (he : e < 1) (y : V) :
    packLoss r b t₀ e y ≤ packP (offset B b) t₀ e * (r y ^ 3)⁻¹ * (3 / (4 * Real.pi)) *
      ∫ z in packBand r y B e, packDensity r z := by
  have hy := hr0 y
  let d := packOsc r b y
  let G := ∫ z in packBand r y B e, packDensity r z
  have hG : 0 ≤ G := integral_nonneg (packDensity_nn r)
  have hP := packP_nn hk ht₀ hte he
  change ((1-t₀)^3 - packWeight e d) * ((r y)⁻¹)^4 ≤ _ * G
  rcases le_or_gt d t₀ with h|h
  · have hw : (1-t₀)^3 ≤ packWeight e d := by
      rw [packWeight, ite_eq_left (h.trans hte)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by positivity))
      (by positivity)
  let t := min d e
  have ht : 0 < t := lt_min (ht₀.trans h) (ht₀.trans_le hte)
  have htd : t ≤ packOsc r b y := min_le_left _ _
  have hte' : t ≤ e := min_le_right _ _
  have hc := packCubic bound hb hk hB hr hr0 hi ht htd hte'
  have hw : 0 ≤ (1-t₀)^3 - packWeight e d := by
    apply sub_nonneg.mpr
    rw [packWeight]
    split_ifs with h'
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    · exact pow_nonneg (by linarith) _
  let W := (1-t₀)^3 - packWeight e d
  have hp : W * packCoeff (offset B b) t / t^3 ≤ packP (offset B b) t₀ e :=
    packP_dominates ht₀ hte h _
  calc
    W * ((r y)⁻¹)^4 = W * ((r y)⁻¹)^4 / t^3 * t^3 := by field_simp
    _ ≤ W * ((r y)⁻¹)^4 / t^3 * (packCoeff (offset B b) t * r y * (3/(4*Real.pi)) * G) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg (mul_nonneg hw (by positivity)) (by positivity))
    _ = W * packCoeff (offset B b) t / t^3 * (r y ^ 3)⁻¹ * (3/(4*Real.pi)) * G := by
      field_simp
    _ ≤ _ := by gcongr

end Neumann
