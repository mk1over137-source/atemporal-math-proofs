module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiTailLocal
public import LiJensenBound

@[expose] public section

/-!
Use the pointwise cost bound to integrate the tail field. Add the oscillation cost and compare
both terms with the Jensen reserve.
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

/-- The integrated weighted tail contribution is at most the full weighted tail cost. -/
theorem deposit_total (hh : PositiveDensity h C D) (hp : PointCost h) :
    (∫⁻ x, ENNReal.ofReal (tailDeposit h x) ∂ν) ≤ weightedCost Ktail h := by
  rw [← wide_cost hh]
  refine lintegral_mono (fun x => (deposit_bound hh x).trans ?_)
  refine le_trans ?_ (lintegral_mono_set
    (show as₀ ⊆ α₀ from Ioo_subset_Ioo (by norm_num) le_rfl))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  have hs : 0 < scale h x := inv_pos.mpr (weight_pos hh _)
  rw [positive_stretch hs]
  refine le_trans ?_ (lintegral_mono_set
    (show θs ⊆ Ioi (0:ℝ) from fun _ hθ => lt_trans (by norm_num [B]) hθ.1))
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono
    (fun _ hθ => pay_le_wide hh hp x hθ ha))

/-- A finite weighted tail cost supplies the integrability and budget for the optimized trial
field. -/
theorem tail_field (hh : PositiveDensity h C D) (hp : PointCost h)
    (hf : weightedCost Ktail h ≠ ⊤) :
    TailField h (weightedCost Ktail h).toReal (fun x => H (positiveAmp h x)) := by
  have hb := deposit_total hh hp
  have hn := ae_of_all ν (deposit_nn hh)
  have hi : Integrable (tailDeposit h) ν := ⟨(deposit_meas hh).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt (lt_top_iff_ne_top.mpr hf))⟩
  refine ⟨fun x _ ht _ ha => H_dominates (positiveAmp h x) ht ha,
    fun x _ ht => H_inner (Real.sqrt_nonneg _) ht,fun x => H_outer (Real.sqrt_nonneg _), hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp hb

/-- The weighted clipped variance and tail costs together fit within the reserve. -/
theorem cost_split (ht : TrialDensity h C D) :
    weightedCost Kv h + weightedCost Ktail h ≤ ENNReal.ofReal (reserve h) := by
  have hh := ht.positive
  have hm {α : Type} [MeasurableSpace α] {a t : α → ℝ} {x : α → R3}
      (ha : Measurable a) (ht' : Measurable t) (hx : Measurable x) :
      Measurable (fun p => ENNReal.ofReal (Kv h (a p) (t p) (x p)/(t p)^5*(1-(a p)^4)/2)) :=
    (((Kv_measurable hh ha ht' hx).div (ht'.pow_const 5)).mul
      (measurable_const.sub (ha.pow_const 4)) |>.div_const _).ennreal_ofReal
  unfold weightedCost
  refine le_trans ?_ (jensen_bound ht)
  rw [← lintegral_add_left]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [← lintegral_add_left]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      rw [← lintegral_add_left (hm (a:=fun _ : R3 => a) (t:=fun _ => t) (x:=fun x => x) measurable_const measurable_const measurable_id)]
      apply lintegral_mono
      intro x
      have ha0 : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha.1.le (ha.2.le.trans (by norm_num)))
      have ht0 : 0 < t := ht'
      have h1 := Kv_nonneg h a t x
      have h2 := Ktail_nonneg hh a t x
      dsimp only
      rw [add_div,add_mul,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact Measurable.lintegral_prod_right (hm (a:=fun _ : ℝ × R3 => a) measurable_const measurable_fst measurable_snd)
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact hm (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd

/-- Combine the pointwise cost estimate with the spectral oscillation bound to supply the
continuum inputs. -/
theorem analytic_of_point (ht : TrialDensity h C D) (hp : PointCost h) : AnalyticInput h := by
  have hb := cost_split ht
  have hf := hb.trans_lt ENNReal.ofReal_lt_top
  have hv : weightedCost Kv h ≠ ⊤ := ne_of_lt (le_self_add.trans_lt hf)
  have hk : weightedCost Ktail h ≠ ⊤ := ne_of_lt (le_add_self.trans_lt hf)
  have hr := retained ht
  have hr0 : 0 ≤ reserve h := by
    refine le_trans (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo ?_)) hr
    intro a ha
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha.1.le (ha.2.le.trans (by norm_num))))
      (LiVariance.D_nonneg ht.positive (pow_pos ha.1 _))
  refine ⟨_,_,_,?_,oscillation_cost ht.positive hv,tail_field ht.positive hp hk⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rwa [ENNReal.toReal_add hv hk,ENNReal.toReal_ofReal hr0] at he

end YongLi
