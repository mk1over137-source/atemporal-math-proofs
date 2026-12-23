module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportLL
public import TransportDiv

@[expose] public section

/-!
# Transport at one site

Compare the quadratic site profile to a constant ball weight by integrating the
divergence identity and estimating the term from differentiating the radius weight.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Constant multiplying the gradient error in the transport estimate. -/
def cost : ℝ := 4/(5*ell)

/-- Gradient magnitude of the reciprocal radius weighted by its square. -/
def error (r : V → ℝ) (y : V) :=
  ((r y)⁻¹)^2 * ‖gradient (fun z => (r z)⁻¹) y‖

/-- Indicator of membership in the open support ball of site `x`. -/
def active (S : V → ℝ) (y x : V) : ℝ := if ‖y-x‖ < D*S x then 1 else 0

/-- Constant comparison weight on the radius-`R` ball about `x`, extended by zero. -/
def ballWeight (S : V → ℝ) (x : V) (R : ℝ) (y : V) : ℝ :=
  if ‖y-x‖ < R then mass (D*S x/R) else 0

lemma cost_pos : 0 < cost := by norm_num [cost,ell]
variable {r S : V → ℝ} {x : V} {R : ℝ}

lemma Ω_bounds (S : V → ℝ) (y x : V) : 0 ≤ Ω S y x ∧ Ω S y x ≤ 1 := by
  unfold Ω
  split_ifs
  · exact ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma Ω_meas (hS : Measurable S) : Measurable (fun p : V × V => Ω S p.1 p.2) := by
  unfold Ω
  exact Measurable.ite (measurableSet_lt measurable_const (hS.comp measurable_snd))
    (by fun_prop) measurable_const

lemma active_meas (hS : Measurable S) : Measurable (fun p : V × V => active S p.1 p.2) := by
  unfold active
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const

lemma active_abs (S : V → ℝ) (y x : V) : ‖active S y x‖ ≤ 1 := by
  unfold active; split_ifs <;> simp

lemma ballWeight_int (S : V → ℝ) (x : V) (R : ℝ)
    (hi : Integrable (fun z => ((r z)⁻¹) ^ 4) packVolume) :
    Integrable (fun y => ((r y)⁻¹)^4 * ballWeight S x R y) packVolume := by
  exact hi.mul_bdd (c := ‖mass (D*S x/R)‖)
    ((Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun y => by unfold ballWeight; split_ifs <;> simp)

lemma radius_scale (hR : 0 < R) (hs : ell * R ≤ S x) (hs' : S x ≤ R) :
    1.29 ≤ D*S x/R ∧ D*S x/R ≤ 1.411 := by
  rw [le_div_iff₀ hR,div_le_iff₀ hR]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hs D_pos.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold ell; linarith [D_low]) hR.le
  · exact (mul_le_mul_of_nonneg_left hs' D_pos.le).trans
      (mul_le_mul_of_nonneg_right D_high.le hR.le)

lemma point_cost (hr0 : ∀ y, 0 < r y) (hR : 0 < R)
    (hs : ell * R ≤ S x) (hs' : S x ≤ R)
    (hcomp : ∀ y, ‖y - x‖ < D * S x → S x ≤ r y)
    (y : V) :
    let q := fun z => (r z)⁻¹
    |4*q y^3 * ⟪gradient q y, field x R (D*S x/R) y⟫_ℝ| ≤
      cost * (error r y * active S y x) := by
  intro q
  have hq : 0 < q y := inv_pos.mpr (hr0 _)
  obtain ⟨hl,hu⟩ := radius_scale hR hs hs'
  by_cases hy : ‖y-x‖ < D*S x
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 4*q y^3)]
    have h := field_bound (x := x) hR hl hu y
    have hR' : R ≤ r y/ell := by
      rw [le_div_iff₀ (by norm_num [ell]),mul_comm]
      exact hs.trans (hcomp y hy)
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right hR' (by norm_num)))
        (norm_nonneg _))) (by positivity : 0 ≤ 4*q y^3)).trans ?_
    simp only [error,active,ite_eq_left hy, cost,q]
    have hr := hr0 y
    have he : 0 < ell := by norm_num [ell]
    apply le_of_eq
    field_simp
  · have hy' : D*S x/R * R ≤ ‖y-x‖ := by rw [div_mul_cancel₀ _ hR.ne']; exact le_of_not_gt hy
    rw [field_zero hR (by linarith : 1 < D*S x/R) hy']
    simp [active,hy]

/-- Integrating the weighted field gives the signed error in the ball comparison. -/
private lemma site_balance (hr : LipschitzWith 1 r) (hr0 : ∀ y, 0 < r y)
    (hR : 0 < R) (hS : 0 < S x) (hd : 1 < D * S x / R) :
    let q := fun z => (r z)⁻¹
    let d := D*S x/R
    let F := field x R d
    let rem := fun y => 4*q y^3 * ⟪gradient q y, F y⟫_ℝ
    (∫ y, q y^4 * Ω S y x - q y^4 * ballWeight S x R y + rem y ∂packVolume) = 0 := by
  intro q d F rem
  have hq := ll_inv hr.locallyLipschitz hr0
  have hdq : ∀ᵐ y, DifferentiableAt ℝ q y := by
    filter_upwards [hr.ae_differentiableAt] with y hy using hy.inv (hr0 y).ne'
  have hfd := field_div (x := x) hR hd
  have hz := flux_transport_zero hR hd hq hdq (hfd.mono fun _ h => h.1)
  have hzz : (∫ y, fluxDiv (fun z => q z^4 • F z) y ∂packVolume) = 0 := by
    rw [packVolume,integral_smul_measure]
    change _ • (∫ y, fluxDiv (fun z => ((r z)⁻¹)^4 • field x R d z) y) = 0
    rw [hz,smul_zero]
  refine Eq.trans (integral_congr_ae ?_) hzz
  apply (Measure.AbsolutelyContinuous.rfl.smul_left (ENNReal.ofReal (3/(4*Real.pi))) :
    packVolume ≪ volume).ae_le
  filter_upwards [hfd,hdq] with y hf hqy
  unfold F
  rw [fluxDiv_smul (hqy.hasFDerivAt.pow 4).differentiableAt hf.1, hf.2,
    (hqy.hasFDerivAt.pow 4).fderiv,
    smul_apply,←inner_gradient_left]
  have hdR : d*R = D*S x := div_mul_cancel₀ _ hR.ne'
  rw [hdR]
  simp only [Ω,ite_eq_left hS,rem,F,ballWeight,d,smul_eq_mul,nsmul_eq_mul]
  ring

/-- Bound the weighted ball contribution by the quadratic profile and its gradient cost. -/
lemma site_transport (hr : LipschitzWith 1 r) (hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun z => ((r z)⁻¹) ^ 4) packVolume)
    (he : Integrable (error r) packVolume)
    (hR : 0 < R) (hs : ell * R ≤ S x) (hs' : S x ≤ R)
    (hcomp : ∀ y, ‖y - x‖ < D * S x → S x ≤ r y) :
    (∫ y, ((r y)⁻¹)^4 * ballWeight S x R y ∂packVolume) ≤
      (∫ y, ((r y)⁻¹)^4 * Ω S y x ∂packVolume) +
      cost * ∫ y, error r y * active S y x ∂packVolume := by
  let q := fun z => (r z)⁻¹
  let d := D*S x/R
  have hd : 1 < d := lt_of_lt_of_le (by norm_num) (radius_scale hR hs hs').1
  have hS : 0 < S x := lt_of_lt_of_le (mul_pos (by norm_num [ell]) hR) hs
  let F := field x R d
  let rem := fun y => 4*q y^3 * ⟪gradient q y, F y⟫_ℝ
  have ha : Integrable (fun y => error r y * active S y x) packVolume := by
    exact he.mul_bdd (c := 1) ((Measurable.ite
      (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun y => active_abs S y x)
  have hpc (y : V) : ‖rem y‖ ≤ cost * (error r y * active S y x) := by
    rw [Real.norm_eq_abs]; exact point_cost hr0 hR hs hs' hcomp y
  have hq := ll_inv hr.locallyLipschitz hr0
  have hrem : Integrable rem packVolume := by
    refine (ha.const_mul cost).mono' ?_ (Eventually.of_forall hpc)
    have hm := (field_ll x R d).continuous.measurable
    have hm' := hq.continuous.measurable
    have hg := measurable_fderiv ℝ q
    unfold rem F
    simp_rw [inner_gradient_left]
    exact ((measurable_const.mul (hm'.pow_const 3)).mul
      ((show Continuous (fun a : (V →L[ℝ] ℝ) × V => a.1 a.2) by fun_prop).measurable.comp
        (hg.prodMk hm))).aestronglyMeasurable
  have ho : Integrable (fun y => q y^4 * Ω S y x) packVolume := by
    refine hi.mul_bdd (c := 1) ?_ (Eventually.of_forall fun y => ?_)
    · simp only [Ω,ite_eq_left hS]; fun_prop
    · rw [Real.norm_of_nonneg (Ω_bounds _ _ _).1]
      exact (Ω_bounds _ _ _).2
  have hid : (∫ y, q y^4 * Ω S y x - q y^4 * ballWeight S x R y + rem y ∂packVolume) = 0 :=
    site_balance hr hr0 hR hS hd
  have hw : Integrable (fun y => q y^4 * ballWeight S x R y) packVolume := ballWeight_int S x R hi
  have hsw : Integrable (fun y => q y ^ 4 * Ω S y x - q y ^ 4 * ballWeight S x R y) packVolume :=
    ho.sub hw
  rw [integral_add hsw hrem,integral_sub ho hw] at hid
  have hb := integral_mono hrem (ha.const_mul cost) (fun y =>
    (le_abs_self (rem y)).trans ((Real.norm_eq_abs _).symm.le.trans (hpc y)))
  rw [integral_const_mul] at hb
  change (∫ y, q y^4 * ballWeight S x R y ∂packVolume) ≤
      (∫ y, q y^4 * Ω S y x ∂packVolume) + _
  linarith only [hid,hb]

end Neumann.Endpoint.Transport
