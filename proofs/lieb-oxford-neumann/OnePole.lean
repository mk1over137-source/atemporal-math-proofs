module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import FluxTest
public import BoundarySlope
public import Mean

@[expose] public section

/-!
# Localizing the dual bound at one pole

Translate the scalar residual to the center of the test ball. On the
charge ball, its variation is the cone error minus the variation of the
smooth background scaled by h². The positive charge absorbs the signed
test density in the cone error term. The remaining error uses only a
uniform first-order approximation of the smooth background.
-/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B h L M η : ℝ} {v w a x : V} {f g : V → ℝ} {n : ℕ}

private def coneError (f : V → ℝ) (v x : V) := f (x+v) - f v + ‖x‖

private theorem pole_trial (B : ℝ) (hh : 0 < h) (hd : 2*h ≤ dist v w) (hx : ‖x‖ ≤ h) :
    pairTrial B h v w (x+v) = 2*h - ‖x‖ + h^2 * smoothPart B v w (x+v) := by
  have ho : h ≤ ‖x+v-w‖ := by
    have ht := dist_triangle_left v w (x+v)
    rw [dist_eq_norm (x+v) v, add_sub_cancel_right, dist_eq_norm (x+v) w] at ht
    linarith
  rw [pairTrial, dipole, smearedPotential, smearedPotential, add_sub_cancel_right,
    shellNewton_inside hh (norm_nonneg _) hx, shellNewton_outside hh ho, smoothPart,
    mul_sub, mul_add, mul_div_cancel₀ _ (by positivity : h^2 ≠ 0)]
  ring

private theorem pole_variation (B : ℝ) (hh : 0 < h) (hd : 2*h ≤ dist v w) (hx : ‖x‖ ≤ h) :
    (f - pairTrial B h v w) (x+v) - (f - pairTrial B h v w) (0+v) =
      coneError f v x - h^2*(smoothPart B v w (x+v) - smoothPart B v w v) := by
  rw [Pi.sub_apply, Pi.sub_apply, pole_trial B hh hd hx,
    pole_trial B hh hd (show ‖(0:V)‖ ≤ h by simpa using hh.le), zero_add, norm_zero, coneError]
  ring

private theorem pole_energy_translate (v : V) (L : ℝ) (g : V → ℝ) :
    (∫ x in ball (0:V) L, ‖fderiv ℝ (fun y => g (y+v)) x‖^2) =
      ∫ x in ball v L, ‖fderiv ℝ g x‖^2 := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball v L).indicator (fun x => ‖fderiv ℝ g x‖^2)) v]
  apply integral_congr_ae
  filter_upwards with x
  simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero,
    fderiv_comp_add_right]

private theorem pole_charge_translate (h : ℝ) (v : V) (f : V → ℝ) :
    (∫ x in ball (0:V) h, rho h 0 x * coneError f v x) = 4*Real.pi*upperSlack h v f := by
  rw [upperSlack, avg_translate, avg, ← mul_assoc, mul_one_div,
    div_self (by positivity : 4*Real.pi ≠ 0), one_mul, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball (0:V) h
  · rw [indicator_of_mem hx, coneError, dist_eq_norm, add_sub_cancel_right]
  · simp only [indicator_of_notMem hx, rho, zero_mul]

private theorem pole_translate_lip {K : ℝ≥0} (hB : ‖v‖ + L < B)
    (hg : LipschitzOnWith K g (closedBall 0 B)) :
    LipschitzOnWith K (fun x => g (x+v)) (closedBall 0 L) := by
  have hm (x : V) (hx : x ∈ closedBall (0:V) L) : x+v ∈ closedBall (0:V) B := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    linarith [norm_add_le x v]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_add_right] using hg.dist_le_mul (x+v) (hm x hx) (y+v) (hm y hy)

private theorem coneError_nonneg (hB : ‖v‖ + h < B)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (hx : ‖x‖ < h) :
    0 ≤ coneError f v x := by
  have hp := (pole_translate_lip hB hf).dist_le_mul x (mem_closedBall_zero_iff.mpr hx.le) 0
    (mem_closedBall_self ((norm_nonneg _).trans hx.le))
  rw [zero_add, Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right] at hp
  unfold coneError
  linarith only [(abs_le.mp hp).1]

private theorem pole_density_bound (hh : 0 < h) (ha : ‖a‖ ≤ M) (hx : ‖x‖ < h) :
    |testDensity n h a x| ≤ 3*((n:ℝ)+5)*M/h := by
  have hm := (norm_nonneg _).trans ha
  have hp : 0 ≤ ‖x‖/h := by positivity
  have hs : (‖x‖/h)^n ≤ 1 := pow_le_one₀ hp ((div_le_one hh).mpr hx.le)
  have hi : |⟪a,x⟫| ≤ M*h :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul ha hx.le (norm_nonneg _) hm)
  rw [testDensity, ite_eq_left hx, fluxS, max_eq_left hx.le, min_eq_right hx.le,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+5)*(3*h^3/h^5*(‖x‖/h)^n))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 3*h^3/h^5)) (by positivity : 0 ≤ (n:ℝ)+5)) hi
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

private theorem pole_density_charge (hh : 0 < h) (ha : ‖a‖ ≤ M)
    (hsmall : 3*((n:ℝ)+5)*M*h^2 ≤ 2) (hx : ‖x‖ < h) :
    |testDensity n h a x| ≤ rho h 0 x := by
  by_cases hx0 : x = 0
  · subst x
    simpa [testDensity] using rho_nonneg h 0 (0:V)
  have hp := norm_pos_iff.mpr hx0
  have hm := (norm_nonneg _).trans ha
  rw [rho, indicator_of_mem (mem_ball_zero_iff.mpr hx), sub_zero]
  apply (pole_density_bound hh ha hx).trans
  rw [div_le_div_iff₀ hh (by positivity)]
  have hs := mul_le_mul_of_nonneg_right hsmall hh.le
  have hl := mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ 3*((n:ℝ)+5)*M*h^2)
  linarith only [hs,hl]

private theorem pole_pointwise (hh : 0 < h) (hB : ‖v‖ + h < B) (hd : 2*h ≤ dist v w)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (ha : ‖a‖ ≤ M) (_hη : 0 ≤ η)
    (hsmall : 3*((n:ℝ)+5)*M*h^2 ≤ 2) (hx : ‖x‖ < h)
    (ht : |smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫| ≤ η*h) :
    h^2 * (testDensity n h a x * ⟪a,x⟫) ≤
      testDensity n h a x * ((f - pairTrial B h v w) (x+v) - (f - pairTrial B h v w) (0+v)) +
      rho h 0 x * coneError f v x + h^2 * (3*((n:ℝ)+5)*M*η) := by
  have hm := (norm_nonneg _).trans ha
  have hq := (abs_le.mp (pole_density_charge hh ha hsmall hx)).1
  have hs := mul_le_mul_of_nonneg_right hq (coneError_nonneg hB hf hx)
  have he : testDensity n h a x * (smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫) ≤
      3*((n:ℝ)+5)*M*η := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (pole_density_bound hh ha hx) ht (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  rw [pole_variation B hh hd hx.le]
  linarith only [hs, mul_le_mul_of_nonneg_left he (sq_nonneg h)]

private theorem pole_integral {K : ℝ≥0} (hh : 0 < h) (hB : ‖v‖ + h < B)
    (hd : 2*h ≤ dist v w) (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (ha : ‖a‖ ≤ M) (hη : 0 ≤ η) (hsmall : 3*((n:ℝ)+5)*M*h^2 ≤ 2)
    (ht : ∀ x : V, ‖x‖ < h → |smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫| ≤ η*h)
    (hg : LipschitzOnWith K (fun y => (f - pairTrial B h v w) (y+v)) (closedBall 0 h)) :
    h^2 * (∫ x in ball (0:V) h, testDensity n h a x * ⟪a,x⟫) ≤
      (∫ x in ball (0:V) h, testDensity n h a x *
        ((f - pairTrial B h v w) (x+v) - (f - pairTrial B h v w) (0+v))) +
      4*Real.pi*upperSlack h v f + 4*Real.pi*((n:ℝ)+5)*M*η*h^5 := by
  let E := h^2 * (3*((n:ℝ)+5)*M*η)
  have hi : IntegrableOn (fun x => testDensity n h a x * ⟪a,x⟫) (ball (0:V) h) :=
    (density_integrable n a hh (by fun_prop)).integrableOn
  have hj : IntegrableOn (fun x => testDensity n h a x *
      ((f - pairTrial B h v w) (x+v) - (f - pairTrial B h v w) (0+v))) (ball (0:V) h) :=
    (density_integrable n a hh (hg.continuousOn.fun_sub continuousOn_const)).integrableOn
  have hs : ContinuousOn (coneError f v) (closedBall 0 h) :=
    ((pole_translate_lip hB hf).continuousOn.fun_sub continuousOn_const).fun_add
      continuous_norm.continuousOn
  have hk : IntegrableOn (fun x => rho h 0 x * coneError f v x) (ball (0:V) h) :=
    (rho_mul_integrable hs).integrableOn
  have he : IntegrableOn (fun _ : V => E) (ball (0:V) h) := integrableOn_const measure_ball_lt_top.ne
  have hp := integral_mono_ae (hi.const_mul (h^2)) ((hj.add hk).add he)
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' := mem_ball_zero_iff.mp hx
      exact pole_pointwise hh hB hd hf ha hη hsmall hx' (ht x hx'))
  have hv : volume.real (ball (0:V) h) = h^3 * (Real.pi*4/3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  simp only [Pi.add_apply] at hp
  erw [integral_const_mul, integral_add (hj.add hk) he, integral_add hj hk,
    pole_charge_translate, setIntegral_const, smul_eq_mul, hv] at hp
  exact hp.trans_eq (by unfold E; ring)

/-- The cone error and the energy on the larger ball together pay for the
linear part of the background at the pole. The three losses are explicit
in the outer radius, the test exponent and the linearization error. -/
theorem one_pole (hh : 0 < h) (hl : h < L) (hB : ‖v‖ + L < B) (hw : ‖w‖ + h < B)
    (hd : 2*h ≤ dist v w) (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (ha : ‖a‖ ≤ M) (hη : 0 ≤ η) (hsmall : 3*((n:ℝ)+5)*M*h^2 ≤ 2)
    (ht : ∀ x : V, ‖x‖ < h → |smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫| ≤ η*h) :
    (3*(1-2*h^3/L^3-3/((n:ℝ)+2))*‖a‖^2 - 6*((n:ℝ)+5)*M*η)*h^7 ≤
      6*h^2*upperSlack h v f + 3/(4*Real.pi) *
        ∫ x in ball v L, ‖fderiv ℝ (f - pairTrial B h v w) x‖^2 := by
  have hv : ‖v‖+h < B := by linarith
  obtain ⟨K,hT⟩ := pairTrial_lipschitz hh hv hw
  have hr : LipschitzOnWith (1 + K) (f - pairTrial B h v w) (closedBall 0 B) := hf.sub hT
  have hg := pole_translate_lip hB hr
  have hp := pole_integral hh hv hd hf ha hη hsmall ht
    (hg.mono (closedBall_subset_closedBall hl.le))
  rw [density_moment n a hh] at hp
  have hu := localized_flux n a hh hl hg
  rw [pole_energy_translate] at hu
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*Real.pi/3)).mp
  rw [mul_add (4*Real.pi/3), ← mul_assoc (4*Real.pi/3) (3/(4*Real.pi)),
    show 4*Real.pi/3 * (3/(4*Real.pi)) = 1 by field_simp, one_mul]
  linear_combination (2*h^2) * hp + hu

end Neumann
