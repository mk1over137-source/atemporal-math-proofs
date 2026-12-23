-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedJump

@[expose] public section

/-! # Sharp smoothing bound for a nonexpansive drift

Adapted from Mohan Kolli's Neumann companion `HeatSmooth`. The Gaussian center
and the point of evaluation are independent. This lets us estimate the derivative
of the composition without differentiating the drift.
-/

noncomputable section

namespace Weighted

open Set Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace

variable {n : ℕ} {h s : ℝ} {u w : Space n → ℝ} {T : Space n → Space n}

/-- The mean square change from `u x` with the Gaussian centered at `p`. -/
def heatIncrement (h : ℝ) (u : Space n → ℝ) (x p : Space n) : ℝ :=
  ∫ y : Space n, heatDensity n h ‖p-y‖ * (u x-u y)^2

theorem heatIncrement_nonneg (hh : 0 < h) (u : Space n → ℝ) (x p : Space n) :
    0 ≤ heatIncrement h u x p :=
  integral_nonneg fun _ => mul_nonneg (heatDensity_nonneg n hh _) (sq_nonneg _)

private theorem smooth_int (hh : 0 < h) (hu : Measurable u)
    (bu : ∀ y, u y ∈ Icc 0 s) (x : Space n) :
    Integrable (fun y => heatDensity n h ‖x-y‖ * u y) := by
  apply (heatDensity_shift_int hh x).mul_bdd hu.aestronglyMeasurable (c := s)
  filter_upwards with y
  rw [Real.norm_of_nonneg (bu y).1]
  exact (bu y).2

private theorem change_sq (bu : ∀ y, u y ∈ Icc 0 s) (x y : Space n) :
    (u x-u y)^2 ≤ s^2 := by
  rw [sq_le_sq, abs_of_nonneg ((bu x).1.trans (bu x).2), abs_le]
  have hx := bu x
  have hy := bu y
  constructor <;> linarith only [hx.1, hy.1, hx.2, hy.2]

theorem heatIncrement_int (hh : 0 < h) (hu : Measurable u)
    (bu : ∀ y, u y ∈ Icc 0 s) (x p : Space n) :
    Integrable (fun y => heatDensity n h ‖p-y‖ * (u x-u y)^2) := by
  apply (heatDensity_shift_int hh p).mul_bdd
    (((measurable_const.sub hu).pow_const 2).aestronglyMeasurable) (c := s^2)
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact change_sq bu x y

theorem heatIncrement_le (hh : 0 < h) (hu : Measurable u)
    (bu : ∀ y, u y ∈ Icc 0 s) (x p : Space n) :
    heatIncrement h u x p ≤ s^2 := by
  have he := (heatDensity_shift_int hh p).mul_const (s^2)
  have hl := integral_mono (heatIncrement_int hh hu bu x p) he
    (fun y => mul_le_mul_of_nonneg_left (change_sq bu x y) (heatDensity_nonneg n hh _))
  rw [integral_mul_const, heatDensity_shift_mass hh, one_mul] at hl
  exact hl

/-- Completing the square amounts to doubling the displacement. -/
theorem heatDensity_shift_sq (h : ℝ) (x y z : Space n) :
    heatDensity n h ‖x+z-y‖ ^ 2 =
      heatDensity n h ‖x-y‖ * (Real.exp (‖z‖^2/(2*h)) * heatDensity n h ‖x+z+z-y‖) := by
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

private theorem shifted_int_difference (hh : 0 < h) (hu : Measurable u)
    (bu : ∀ y, u y ∈ Icc 0 s) (b x z : Space n) :
    Integrable (fun y : Space n => (heatDensity n h ‖x+z-y‖ - heatDensity n h ‖x-y‖)*(u y-u b)) ∧
    (∫ y : Space n, (heatDensity n h ‖x+z-y‖ - heatDensity n h ‖x-y‖)*(u y-u b)) =
      heatAverage h u (x+z) - heatAverage h u x := by
  have ha := heatDensity_shift_int hh (x+z)
  have hb := heatDensity_shift_int hh x
  have hp := smooth_int hh hu bu (x+z)
  have hq := smooth_int hh hu bu x
  simp only [mul_sub,sub_mul]
  refine ⟨(hp.sub hq).sub ((ha.mul_const _).sub (hb.mul_const _)),?_⟩
  rw [integral_sub (hp.sub' hq) ((ha.mul_const (u b)).sub' (hb.mul_const (u b))),
    integral_sub hp hq, integral_sub (ha.mul_const (u b)) (hb.mul_const (u b)),
    integral_mul_const,integral_mul_const,heatDensity_shift_mass hh,
    heatDensity_shift_mass hh,sub_self,sub_zero]
  rfl

/-- The discrete difference estimate already has the optimal leading
constant as the displacement tends to zero. -/
theorem heatAverage_increment (hh : 0 < h) (hu : Measurable u)
    (bu : ∀ y, u y ∈ Icc 0 s) (b x z : Space n) :
    (heatAverage h u (x+z)-heatAverage h u x)^2 ≤
      (Real.exp (‖z‖^2/(2*h))-1) * heatIncrement h u b x := by
  let E := Real.exp (‖z‖^2/(2*h))
  let f := fun y : Space n => E * heatDensity n h ‖x+z+z-y‖ - 2*heatDensity n h ‖x+z-y‖ +
    heatDensity n h ‖x-y‖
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
  let g := fun y : Space n => (heatDensity n h ‖x+z-y‖ - heatDensity n h ‖x-y‖)*(u y-u b)
  have hg : Integrable g := (shifted_int_difference hh hu bu b x z).1
  have he : (∫ y, g y) = heatAverage h u (x+z)-heatAverage h u x :=
    (shifted_int_difference hh hu bu b x z).2
  have h0 (a : ℝ) : 0 ≤ (E-1)*(a*a) +
      (-2*(heatAverage h u (x+z)-heatAverage h u x))*a + heatIncrement h u b x := by
    have h1 := hF.mul_const (a*a)
    have h2 := (hg.const_mul (-2)).mul_const a
    have h3 := heatIncrement_int hh hu bu b x
    have H : 0 ≤ ∫ y, (f y*(a*a) + (-2*g y)*a + heatDensity n h ‖x-y‖*(u b-u y)^2) :=
      integral_nonneg fun y => by
        rw [sub_sq_comm (u b)]
        exact quadratic_density
          (show 0 < heatDensity n h ‖x-y‖ by unfold heatDensity; positivity)
          (heatDensity_shift_sq h x y z) a (u y-u b)
    have h12 : Integrable (fun y : Space n => f y*(a*a) + (-2*g y)*a) := h1.add h2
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

private theorem transition_increment (hh : 0 < h) (hT : LipschitzWith 1 T)
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc 0 s) (x z : Space n) :
    ((heatAverage h u ∘ T) (x+z) - (heatAverage h u ∘ T) x)^2 ≤
      (Real.exp (‖z‖^2/(2*h))-1) * heatIncrement h u x (T x) := by
  have hv := hT.dist_le_mul (x+z) x
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hv
  have hi := heatAverage_increment hh hu bu x (T x) (T (x+z) - T x)
  rw [add_sub_cancel] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (heatIncrement_nonneg hh u x (T x)))
  exact sub_le_sub (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))) le_rfl

private theorem heat_direction (hh : 0 < h) (hT : LipschitzWith 1 T)
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc 0 s) (x z : Space n)
    (hd : DifferentiableAt ℝ (heatAverage h u ∘ T) x) :
    (fderiv ℝ (heatAverage h u ∘ T) x z)^2 ≤
      ‖z‖^2/(2*h) * heatIncrement h u x (T x) := by
  have h₁ := ((hd.hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right).pow 2
  have h₂ := (exp_increment_limit (‖z‖^2/(2*h))).mul_const (heatIncrement h u x (T x))
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro v
  simp only [smul_eq_mul, mul_pow, inv_pow]
  have hi := transition_increment hh hT hu bu x (v • z)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc] at hi
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (sq_nonneg v))

theorem transition_fderiv_le (hh : 0 < h) (hT : LipschitzWith 1 T)
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc 0 s) (x : Space n) :
    ‖fderiv ℝ (heatAverage h u ∘ T) x‖^2 ≤ heatIncrement h u x (T x) / (2*h) := by
  have hn := div_nonneg (heatIncrement_nonneg hh u x (T x)) (show 0 ≤ 2*h by positivity)
  by_cases hd : DifferentiableAt ℝ (heatAverage h u ∘ T) x
  · apply (Real.le_sqrt (norm_nonneg _) hn).mp
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hn, Real.norm_eq_abs, sq_abs]
    refine (heat_direction hh hT hu bu x z hd).trans ?_
    exact le_of_eq (by ring)
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact hn

theorem jump_integrable (hh : 0 < h) (hT : Measurable T)
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc 0 s) (hi : Integrable w) :
    Integrable (fun x => w x * (heatIncrement h u x (T x) / (2*h))) := by
  have hk : Measurable (fun z : Space n × Space n =>
      heatDensity n h ‖T z.1-z.2‖ * (u z.1-u z.2)^2) := by
    unfold heatDensity
    fun_prop
  have hm : StronglyMeasurable (fun x => heatIncrement h u x (T x)) :=
    hk.stronglyMeasurable.integral_prod_right'
  apply hi.mul_bdd (hm.measurable.div_const _).aestronglyMeasurable (c := s^2 / (2*h))
  filter_upwards with x
  rw [Real.norm_of_nonneg (div_nonneg (heatIncrement_nonneg hh u x (T x)) (by positivity))]
  exact div_le_div_of_nonneg_right (heatIncrement_le hh hu bu x (T x)) (by positivity)

/-- The exact jump cost dominates the full weighted energy of the smoothed transition. -/
theorem energy_le_jump (hh : 0 < h) (hT : LipschitzWith 1 T)
    (hu : Measurable u) (bu : ∀ y, u y ∈ Icc 0 s)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w) :
    energy w (heatAverage h u ∘ T) ≤ jump w T h u := by
  refine integral_mono_of_nonneg ?_ (jump_integrable hh hT.continuous.measurable hu bu hi) ?_
  · exact .of_forall fun x => mul_nonneg (hw x) (sq_nonneg _)
  · exact .of_forall fun x =>
      mul_le_mul_of_nonneg_left (transition_fderiv_le hh hT hu bu x) (hw x)

end Weighted
