module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import LiVarianceDeficit
public import LiVarianceLayer

@[expose] public section

/-!
# A compactly supported measure of charge layers

The negative derivative of the normalized moment supplies the density. An atom at the final
charge restores the tail lost through truncation.
-/

open scoped ENNReal

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- The density of the continuous part of the layer measure. -/
def density (h : R3 → ℝ) (x : ℝ) := 4/3*x^(-(5/3):ℝ)*E h x

/-- Restrict the density to the cutoff interval and add the missing tail mass at `t`. -/
def cutoffMeasure (h : R3 → ℝ) (s t : ℝ) :=
  ((volume.restrict (Ioc s t)).withDensity (fun x => ENNReal.ofReal (density h x))) +
    ENNReal.ofReal (ratio h t) • Measure.dirac t

/-- The layer density is continuous strictly between zero and total mass. -/
theorem density_continuous (hh : PositiveDensity h cap decay) :
    ContinuousOn (density h) (Ioo 0 (raw.mass h)) := by
  have hcd := (smoothThird hh).1
  have hd1 : ContDiffOn ℝ 2 (deriv (raw.B h)) (Ioo 0 (raw.mass h)) :=
    hcd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (d2 (raw.B h)) (Ioo 0 (raw.mass h)) :=
    hd1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd3 : ContinuousOn (d3 (raw.B h)) (Ioo 0 (raw.mass h)) :=
    hd2.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  intro x hx
  have hp : 0 < x := hx.1
  have hopen := isOpen_Ioo.mem_nhds hx
  have h0 := hcd.continuousOn.continuousAt hopen
  have h1 := hd1.continuousOn.continuousAt hopen
  have h3 := hd3.continuousAt hopen
  apply ContinuousAt.continuousWithinAt
  unfold density E
  fun_prop (disch := first | positivity | exact Or.inl hp.ne')

/-- The integral of the density equals the decrease in the normalized moment. -/
theorem integral_density (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h) :
    IntegrableOn (density h) (Ioc s t) ∧
    (∫ u in Ioc s t, density h u) = ratio h s - ratio h t := by
  have hsub : Icc s t ⊆ Ioo 0 (raw.mass h) := fun _ hu => ⟨hs.trans_le hu.1,hu.2.trans_lt ht⟩
  have hc := (density_continuous hh).mono hsub
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := t) (f := fun x => -ratio h x) (f' := density h) (fun x hx => by
      rw [uIcc_of_le hst] at hx
      exact (ratio_deriv hh (hsub hx)).neg.congr_deriv (by unfold density; ring))
    (hc.intervalIntegrable_of_Icc hst)
  rw [intervalIntegral.integral_of_le hst] at hi
  exact ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,hi.trans (by ring)⟩

/-- A genuinely positive charge-layer measure on every compact interval.
The endpoint atom is included, even for the one-point interval. -/
theorem cutoff_tail (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h)
    {r : ℝ} (hr : r ∈ Icc s t) :
    cutoffMeasure h s t (Ici r) = ENNReal.ofReal (ratio h r) := by
  have hr0 := hs.trans_le hr.1
  have ht0 := hs.trans_le hst
  have ht' := (moment_nonneg hh (show t ∈ Ioo 0 (raw.mass h) from ⟨ht0,ht⟩)).1
  have hry : 0 ≤ ratio h t := mul_nonneg (Real.rpow_nonneg ht0.le _) ht'
  have hi := integral_density hh hr0 hr.2 ht
  rw [cutoffMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_Ici.mpr hr.2), mul_one,
    withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hnul : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r := by
    rw [ae_iff]
    simp
  have he : (Ici r ∩ Ioc s t : Set ℝ) =ᵐ[volume] Ioc r t := by
    filter_upwards [hnul] with x hx
    simp only [mem_inter_iff, mem_Ici, mem_Ioc]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx),h.2.2⟩,
      fun h => ⟨h.1.le,hr.1.trans_lt h.1,h.2⟩⟩
  rw [Measure.restrict_congr_set he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc r t)] density h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hr0.trans hx.1).le _))
      (moment_nonneg hh ⟨hr0.trans hx.1,hx.2.trans_lt ht⟩).2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn, ← ENNReal.ofReal_add
     (integral_nonneg_of_ae hn) hry, hi.2, sub_add_cancel]

/-- Truncating the measure can only decrease the deficit kernel. This allows
compact cutoffs approaching 1 even when the total mass equals 1. -/
theorem cutoff_le (hh : PositiveDensity h cap decay)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < raw.mass h)
    {r : ℝ} (hr : r ∈ Ioo 0 (raw.mass h)) :
    cutoffMeasure h s t (Ici r) ≤ ENNReal.ofReal (ratio h r) := by
  by_cases hle : s ≤ r
  · by_cases hup : r ≤ t
    · exact (cutoff_tail hh hs hst ht ⟨hle,hup⟩).le
    · have hdis : Ici r ∩ Ioc s t = ∅ :=
        eq_empty_of_forall_notMem (fun _ hx => hup (hx.1.trans hx.2.2))
      rw [cutoffMeasure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ici, indicator_of_notMem
          (show t ∉ Ici r from hup), mul_zero, add_zero,
        withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        hdis, setLIntegral_empty]
      exact bot_le
  · have hs' : s ∈ Ioo 0 (raw.mass h) := ⟨hs,hst.trans_lt ht⟩
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (ratio_antitone hh hr hs' (le_of_not_ge hle)))
    rw [← cutoff_tail hh hs hst ht (show s ∈ Icc s t from ⟨le_rfl,hst⟩)]
    have hset : ∀ x ≤ s, Ici x ∩ Ioc s t = Ioc s t :=
      fun _ hx => inter_eq_self_of_subset_right (fun _ hy => hx.trans hy.1.le)
    have hrs := le_of_not_ge hle
    rw [cutoffMeasure, add_apply, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_Ici.mpr hst),
      Measure.dirac_apply_of_mem (mem_Ici.mpr (hrs.trans hst)),
      withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hset r hrs, hset s le_rfl]

/-- Exact response of the deficit kernel to a single layer. -/
theorem D_layer {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    2/9*(∫ t in (0:ℝ)..(min a z)^3,
      t^(1/3:ℝ)*(1-t/a^3)*t^(2/3:ℝ)) =
      (min a z)^6*(3-2*(min a z)^3/a^3)/27 := by
  let m := min a z
  have hm : 0 ≤ m := le_min ha.le hz
  let f := fun t : ℝ => t^2/2 - t^3/(3*a^3)
  let g := fun t : ℝ => t^(1/3:ℝ)*(1-t/a^3)*t^(2/3:ℝ)
  have hd : ∀ x ∈ uIcc (0:ℝ) (m^3), HasDerivAt f (g x) x := by
    intro x hx
    rw [uIcc_of_le (by positivity)] at hx
    apply (((hasDerivAt_pow 2 x).div_const 2).sub
      ((hasDerivAt_pow 3 x).div_const (3*a^3))).congr_deriv
    have hmul : x^(1/3:ℝ) * x^(2/3:ℝ) = x := by
      rw [← Real.rpow_add_of_nonneg hx.1 (by norm_num) (by norm_num),show (1/3:ℝ)+2/3=1 by norm_num,
        Real.rpow_one]
    unfold g
    rw [mul_right_comm _ (1-x/a^3), hmul]
    norm_num
    ring
  have hc : Continuous g := by
    unfold g
    fun_prop (disch := norm_num)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  change 2/9*(∫ t in (0:ℝ)..m^3, g t) = _
  rw [hi]
  unfold f m
  ring

end LiVariance
