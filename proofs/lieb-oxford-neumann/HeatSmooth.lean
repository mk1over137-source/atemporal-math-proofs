module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatIteration

@[expose] public section

/-! # Sharp cost of Gaussian smoothing

Comparing the shifted and unshifted densities gives a finite increment
estimate. Its infinitesimal limit gives the correct constant in the
Dirichlet lower bound without differentiating an integral. -/

open Set Metric Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B h r t s : ℝ} {x y e z : V} {u : V → ℝ}

/-- Gaussian mean of the squared change in `u` from its value at `x`. -/
def heatIncrement (h : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  ∫ y : V, heatDensity h ‖x-y‖ * (u y-u x)^2

theorem heatIncrement_nonneg (hh : 0 < h) (u : V → ℝ) (x : V) :
    0 ≤ heatIncrement h u x :=
  integral_nonneg fun _ => mul_nonneg (heatDensity_nonneg hh _) (sq_nonneg _)

theorem heatDensity_shift_mass (hh : 0 < h) (x : V) :
    (∫ y : V, heatDensity h ‖x-y‖) = 1 := by
  rw [integral_sub_left_eq_self (fun z : V => heatDensity h ‖z‖) volume x,
    heatDensity_mass hh]

theorem heatDensity_shift_int (hh : 0 < h) (x : V) :
    Integrable (fun y : V => heatDensity h ‖x-y‖) :=
  (integrable_comp_sub_left _ x).mpr (heatDensity_integrable hh)

private theorem smooth_int (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    Integrable (fun y : V => heatDensity h ‖x-y‖ * u y) := by
  have hi := heatDensity_shift_int hh x
  refine (hi.mul_const s).mono' (hi.1.mul hu.lip.continuous.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg hh _) (hu.bounds y).1)]
  exact mul_le_mul_of_nonneg_left (hu.bounds y).2 (heatDensity_nonneg hh _)

private theorem heatTrial_sq (hu : HeatTrial r t s e u) (x y : V) :
    (u y-u x)^2 ≤ s^2 := by
  rw [sq_le_sq, abs_of_nonneg ((hu.bounds x).1.trans (hu.bounds x).2), abs_le]
  have hx := hu.bounds x
  have hy := hu.bounds y
  constructor <;> linarith only [hx.1,hy.1,hx.2,hy.2]

theorem heatIncrement_int (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    Integrable (fun y : V => heatDensity h ‖x-y‖ * (u y-u x)^2) := by
  have hi := heatDensity_shift_int hh x
  refine (hi.mul_const (s^2)).mono' (hi.1.mul
    ((hu.lip.continuous.sub continuous_const).pow 2).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg hh _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (heatTrial_sq hu x y) (heatDensity_nonneg hh _)

theorem heatIncrement_le (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    heatIncrement h u x ≤ s^2 := by
  have he := (heatDensity_shift_int hh x).mul_const (s^2)
  have hl := integral_mono (heatIncrement_int hh hu x) he
    (fun y => mul_le_mul_of_nonneg_left (heatTrial_sq hu x y) (heatDensity_nonneg hh _))
  rw [integral_mul_const,heatDensity_shift_mass hh,one_mul] at hl
  exact hl

/-- Completing the square amounts to doubling the displacement. -/
theorem heatDensity_shift_sq (h : ℝ) (x y z : V) :
    heatDensity h ‖x+z-y‖ ^ 2 =
      heatDensity h ‖x-y‖ * (Real.exp (‖z‖^2/(2*h)) * heatDensity h ‖x+z+z-y‖) := by
  have hq : ‖x+z+z-y‖^2 + ‖x-y‖^2 = 2*‖x+z-y‖^2 + 2*‖z‖^2 := by
    have hv := norm_add_sq_real (x+z-y) z
    have hw := norm_sub_sq_real (x+z-y) z
    rw [show x+z-y+z = x+z+z-y by abel] at hv
    rw [show x+z-y-z = x-y by abel] at hw
    linarith only [hv,hw]
  unfold heatDensity
  rw [div_pow, sq (Real.exp _), ← Real.exp_add, ← mul_div_assoc, div_mul_div_comm,
    ← Real.exp_add, ← Real.exp_add, sq]
  congr 2
  · rw [show ‖x+z+z-y‖^2 = 2*‖x+z-y‖^2 + 2*‖z‖^2 - ‖x-y‖^2 by linarith only [hq]]
    ring
  · ring

private theorem quadratic_density {p q r : ℝ} (hp : 0 < p) (he : q ^ 2 = p * r)
    (a b : ℝ) : 0 ≤ (r-2*q+p)*(a*a) + (-2*((q-p)*b))*a + p*b^2 := by
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [sq_nonneg ((q-p)*a-p*b), congrArg (fun x : ℝ => x*a*a) he]


private theorem shifted_int_difference (hh : 0 < h) (hu : HeatTrial r t s e u) (x z : V) :
    Integrable (fun y : V => (heatDensity h ‖x+z-y‖ - heatDensity h ‖x-y‖)*(u y-u x)) ∧
    (∫ y : V, (heatDensity h ‖x+z-y‖ - heatDensity h ‖x-y‖)*(u y-u x)) =
      heatAverage h u (x+z) - heatAverage h u x := by
  have ha := heatDensity_shift_int hh (x+z)
  have hb := heatDensity_shift_int hh x
  have hp := smooth_int hh hu (x+z)
  have hq := smooth_int hh hu x
  simp only [mul_sub,sub_mul]
  refine ⟨(hp.sub hq).sub ((ha.mul_const _).sub (hb.mul_const _)),?_⟩
  rw [integral_sub (hp.sub' hq) ((ha.mul_const (u x)).sub' (hb.mul_const (u x))),
    integral_sub hp hq, integral_sub (ha.mul_const (u x)) (hb.mul_const (u x)),
    integral_mul_const,integral_mul_const,heatDensity_shift_mass hh,
    heatDensity_shift_mass hh,sub_self,sub_zero]
  rfl

/-- The discrete difference estimate already has the optimal leading
constant as the displacement tends to zero. -/
theorem heatAverage_increment (hh : 0 < h) (hu : HeatTrial r t s e u) (x z : V) :
    (heatAverage h u (x+z)-heatAverage h u x)^2 ≤
      (Real.exp (‖z‖^2/(2*h))-1) * heatIncrement h u x := by
  let E := Real.exp (‖z‖^2/(2*h))
  let f := fun y : V => E * heatDensity h ‖x+z+z-y‖ - 2*heatDensity h ‖x+z-y‖ +
    heatDensity h ‖x-y‖
  have hp := heatDensity_shift_int hh (x+z+z)
  have hq := heatDensity_shift_int hh (x+z)
  have hr := heatDensity_shift_int hh x
  have hF : Integrable f := ((hp.const_mul E).sub' (hq.const_mul 2)).add hr
  have hf : (∫ y, f y) = E-1 := by
    unfold f
    rw [integral_add ((hp.const_mul E).sub' (hq.const_mul 2)) hr,
      integral_sub (hp.const_mul E) (hq.const_mul 2),integral_const_mul,
      integral_const_mul,heatDensity_shift_mass hh,heatDensity_shift_mass hh,
      heatDensity_shift_mass hh]
    ring
  let g := fun y : V => (heatDensity h ‖x+z-y‖ - heatDensity h ‖x-y‖)*(u y-u x)
  have hg : Integrable g := (shifted_int_difference hh hu x z).1
  have he : (∫ y, g y) = heatAverage h u (x+z)-heatAverage h u x :=
    (shifted_int_difference hh hu x z).2
  have h0 (a : ℝ) : 0 ≤ (E-1)*(a*a) +
      (-2*(heatAverage h u (x+z)-heatAverage h u x))*a + heatIncrement h u x := by
    have h1 := hF.mul_const (a*a)
    have h2 := (hg.const_mul (-2)).mul_const a
    have h3 := heatIncrement_int hh hu x
    have H : 0 ≤ ∫ y, (f y*(a*a) + (-2*g y)*a + heatDensity h ‖x-y‖*(u y-u x)^2) :=
      integral_nonneg fun y => quadratic_density
        (show 0 < heatDensity h ‖x-y‖ by unfold heatDensity; positivity)
        (heatDensity_shift_sq h x y z) a (u y-u x)
    have h12 : Integrable (fun y : V => f y*(a*a) + (-2*g y)*a) := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2,integral_mul_const,
      integral_mul_const,integral_const_mul,hf,he] at H
    exact H
  have hd := discrim_le_zero h0
  unfold discrim at hd
  change _ ≤ (E-1)*_
  linarith only [hd]


private theorem exp_increment_limit (c : ℝ) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ * (Real.exp (t^2 * c)-1)) (𝓝[>] 0) (𝓝 c) := by
  have h : HasDerivAt (fun a : ℝ => Real.exp (a*c)) c 0 := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const c).exp
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[>] (0:ℝ) ≤ 𝓝 0)).pow 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact pow_pos (show 0 < t from ht') _
  simpa only [Function.comp_def, smul_eq_mul, zero_add, zero_mul, Real.exp_zero] using
    h.tendsto_slope_zero_right.comp ht

private theorem heat_direction (hh : 0 < h) (hu : HeatTrial r t s e u) (x z : V)
    (hd : DifferentiableAt ℝ (heatAverage h u) x) :
    (fderiv ℝ (heatAverage h u) x z)^2 ≤
      ‖z‖^2/(2*h) * heatIncrement h u x := by
  have h₁ := ((hd.hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right).pow 2
  have h₂ := (exp_increment_limit (‖z‖^2/(2*h))).mul_const (heatIncrement h u x)
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro v
  simp only [smul_eq_mul, mul_pow, inv_pow]
  have hh' := heatAverage_increment hh hu x (v • z)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_div_assoc] at hh'
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr (sq_nonneg v))

theorem heatAverage_fderiv_le (hh : 0 < h) (hu : HeatTrial r t s e u) (x : V) :
    ‖fderiv ℝ (heatAverage h u) x‖^2 ≤ heatIncrement h u x / (2*h) := by
  have hn := div_nonneg (heatIncrement_nonneg hh u x) (show 0 ≤ 2*h by positivity)
  by_cases hd : DifferentiableAt ℝ (heatAverage h u) x
  · apply (Real.le_sqrt (norm_nonneg _) hn).mp
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hn,Real.norm_eq_abs,sq_abs]
    refine (heat_direction hh hu x z hd).trans ?_
    exact le_of_eq (by ring)
  · rw [fderiv_zero_of_not_differentiableAt hd,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact hn


theorem heatIncrement_integrableOn (hh : 0 < h) (hu : HeatTrial r t s e u) (B : ℝ) :
    IntegrableOn (heatIncrement h u) (ball (0:V) B) := by
  have hc := hu.lip.continuous
  have hk : Continuous (fun z : V × V => heatDensity h ‖z.1-z.2‖ * (u z.2-u z.1)^2) := by
    unfold heatDensity
    fun_prop
  have hm : StronglyMeasurable (heatIncrement h u) :=
    hk.stronglyMeasurable.integral_prod_right'
  refine (integrableOn_const (C := s^2) measure_ball_lt_top.ne).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (heatIncrement_nonneg hh u x)]
  exact heatIncrement_le hh hu x

/-- Sharp comparison with the unweighted Gaussian jump cost on the
interior of the ball, where the radial drift is the identity. -/
theorem heatAverage_energy (hh : 0 < h) (hu : HeatTrial r t s e u) (B : ℝ) :
    dirichlet B (heatAverage h u) ≤ 3/(4*Real.pi) *
      ∫ x in ball (0:V) B, (∫ y : V, heatDensity h ‖x-y‖ * (u y-u x)^2) / (2*h) := by
  have hi : IntegrableOn (fun x => ‖fderiv ℝ (heatAverage h u) x‖^2) (ball (0:V) B) := by
    refine (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
      ((measurable_fderiv ℝ (heatAverage h u)).norm.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [NNReal.coe_one, one_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hu.average hh).lip) 2
  unfold dirichlet
  exact mul_le_mul_of_nonneg_left
    (integral_mono hi ((heatIncrement_integrableOn hh hu B).div_const (2*h))
      (heatAverage_fderiv_le hh hu)) (by positivity)

end Neumann
