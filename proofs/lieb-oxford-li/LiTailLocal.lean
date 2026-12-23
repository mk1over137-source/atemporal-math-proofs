module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiTailSwap
public import LiTailTrial

@[expose] public section

/-!
At a fixed site compare the optimized trial integral with the tail kernel averaged over a
physical ball after changing scale.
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

/-- Density-weighted excess multiplied by the optimized trial integrand at a pair of
parameters. -/
def tailPay (h : R3 → ℝ) (x : R3) (θ a : ℝ) :=
  h x * (weight h x * (excess h x * H (positiveAmp h x) θ a))

/-- Density-weighted excess times the optimized integral at a site. -/
def tailDeposit (h : R3 → ℝ) :=
  moment h (fun x => excess h x * tailIntegral (fun y => H (positiveAmp h y)) x)

/-- The integrated local tail contribution depends measurably on the site. -/
theorem deposit_meas (hh : PositiveDensity h C D) : Measurable (tailDeposit h) := by
  have hm := hh.smooth.continuous.measurable
  have he := mass_excess_measurable hh
  have hp : Measurable (positiveAmp h) := (mass_pdir_measurable hh _ _).sqrt
  unfold tailDeposit moment weight tailIntegral
  simp_rw [intervalIntegral.integral_of_le (show 2/B ≤ (1:ℝ) by norm_num [B]),
    intervalIntegral.integral_of_le (show (9/50:ℝ) ≤ 4/7 by norm_num)]
  refine hm.mul ((by fun_prop : Measurable (fun x => h x ^ (1/3:ℝ))).mul (he.mul ?_))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply StronglyMeasurable.integral_prod_right
  exact (H_meas (hp.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_snd).stronglyMeasurable

/-- Bring the site weight inside the two parameter integrals. -/
theorem deposit_eq (h : R3 → ℝ) (x : R3) :
    tailDeposit h x = ∫ θ in θs, ∫ a in as₀, tailPay h x θ a := by
  unfold tailDeposit moment tailIntegral tailPay
  simp_rw [intervalIntegral.integral_of_le (show 2/B ≤ (1:ℝ) by norm_num [B]),
    intervalIntegral.integral_of_le (show (9/50:ℝ) ≤ 4/7 by norm_num),
    integral_Ioc_eq_integral_Ioo,integral_const_mul]

/-- The local contribution is nonnegative on the integration domain. -/
theorem pay_nn (hh : PositiveDensity h C D) (x : R3) {θ a : ℝ}
    (ht : θ ∈ θs) (ha : a ∈ as₀) : 0 ≤ tailPay h x θ a :=
  mul_nonneg (hh.pos x).le (mul_nonneg (weight_pos hh x).le
    (mul_nonneg (mass_excess_nn h x) (H_limits (Real.sqrt_nonneg _)
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ha)).1))

/-- The integrated contribution is nonnegative at each site. -/
theorem deposit_nn (hh : PositiveDensity h C D) (x : R3) : 0 ≤ tailDeposit h x := by
  rw [deposit_eq]
  exact setIntegral_nonneg measurableSet_Ioo fun _ ht =>
    setIntegral_nonneg measurableSet_Ioo fun _ ha => pay_nn hh x ht ha

/-- For an almost everywhere nonnegative function, the extended integral bounds the image of
the real integral even when integrability is unknown. -/
theorem ofReal_le_lin {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  simp [integral_undef hi]

/-- Bound the local contribution by iterated nonnegative integrals in the order used for the
spatial comparison. -/
theorem deposit_bound (hh : PositiveDensity h C D) (x : R3) :
    ENNReal.ofReal (tailDeposit h x) ≤ ∫⁻ a in as₀, ∫⁻ θ in θs,
      ENNReal.ofReal (tailPay h x θ a) := by
  rw [deposit_eq,lintegral_lintegral_swap]
  · refine (ofReal_le_lin ?_).trans (lintegral_mono_ae ?_)
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ ht =>
        setIntegral_nonneg measurableSet_Ioo fun _ ha => pay_nn hh x ht ha)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ ht
    exact ofReal_le_lin ((ae_restrict_mem measurableSet_Ioo).mono (fun _ ha => pay_nn hh x ht ha))
  exact (measurable_const.mul (measurable_const.mul (measurable_const.mul
    (H_meas measurable_const measurable_snd measurable_fst)))).ennreal_ofReal.aemeasurable

/-- A sitewise bound for excess times the optimized trial by a weighted tail integral on the
physical ball. -/
def PointCost (h : R3 → ℝ) : Prop :=
  ∀ x θ a, θ ∈ Icc (2/B) 1 → a ∈ Icc (9/50:ℝ) (4/7) →
    excess h x * H (positiveAmp h x) θ a ≤
      (1-a^4)/(2*θ^8*(B-a)^3)*h x*(∫ y in ball x ((B-a)*(θ*scale h x)),
        Ktail h a (θ*scale h x) y ∂ν)

/-- The pointwise cost estimate controls the local contribution by the spatial average at the
rescaled radius. -/
theorem pay_le_wide (hh : PositiveDensity h C D) (hp : PointCost h) (x : R3)
    {θ a : ℝ} (ht : θ ∈ θs) (ha : a ∈ as₀) :
    ENNReal.ofReal (tailPay h x θ a) ≤
      ENNReal.ofReal (scale h x) * wide h a (scale h x*θ) x := by
  have ht0 : 0 < θ := lt_trans (by norm_num [B]) ht.1
  have ha0 : 0 < a := lt_trans (by norm_num) ha.1
  have hw := weight_pos hh x
  have hs : 0 < scale h x := inv_pos.mpr hw
  have hb : 0 < B-a := by unfold B; linarith [ha.2]
  have hd : 0 ≤ 1-a^4 := sub_nonneg.mpr (pow_le_one₀ ha0.le (ha.2.le.trans (by norm_num)))
  have hh' := hp x θ a (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ha)
  rw [mul_comm (scale h x) θ,wide]
  refine le_trans ?_ (mul_le_mul_right (ofReal_le_lin (ae_of_all _
    (fun y => mul_nonneg (by positivity) (Ktail_nonneg hh a (θ*scale h x) y)))) _)
  rw [← ENNReal.ofReal_mul hs.le, integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh' hw.le) (hh.pos x).le).trans_eq ?_
  unfold scale
  rw [← weight_cube hh x]
  field_simp

end YongLi
