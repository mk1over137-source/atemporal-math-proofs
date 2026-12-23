module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import NewtonBase
public import GreenClip
public import Charge
public import Harmonic

@[expose] public section

/-! Local integrable slope controls and almost-everywhere divergence. -/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {h B : ℝ} {c x : V₃}

theorem newtField_ae_regular (c : V₃) (h : ℝ) :
    ∀ᵐ x, x ≠ c ∧ ‖x-c‖ ≠ h := by
  have hs : ∀ᵐ x : V₃, ‖x-c‖ ≠ h := by
    rw [ae_iff]
    simpa only [not_not, sphere, dist_eq_norm] using volume.addHaar_sphere c h
  exact (volume.ae_ne c).and hs

theorem newtField_flux (c : V₃) (hh : 0 < h) :
    ∀ᵐ x, fluxDiv (newtField h c) x = -rho h c x := by
  filter_upwards [newtField_ae_regular c h] with x hx
  rw [(newtField_diff_div hh hx.1 hx.2).2, rho]
  simp only [Set.indicator, mem_ball, dist_eq_norm]
  split <;> simp

theorem controlled_on_ball_of_C1 {W : V₃ → V₃}
    (hm : Measurable W) (hc : ∀ x, ‖x‖ ≤ B → ContDiffAt ℝ 1 W x) :
    ∃ M g, Controlled B W M g := by
  have hd : ContDiffOn ℝ 1 W (closedBall 0 B) :=
    fun x hx => (hc x (mem_closedBall_zero_iff.mp hx)).contDiffWithinAt
  obtain ⟨M, hb⟩ := (isCompact_closedBall (0:V₃) B).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨K, hl⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨max M 0, fun _ => K, le_max_right ..,
    fun x hx => (hb x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..), hm, ?_, ?_, ?_⟩
  · exact integrableOn_const
  · apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards with x hx
    refine ⟨K.coe_nonneg, fun y hy => ?_⟩
    simpa only [dist_eq_norm] using hl.dist_le_mul y (mem_closedBall_zero_iff.mpr hy)
      x (ball_subset_closedBall hx)
  · apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards with x hx
    exact (hc x (mem_ball_zero_iff.mp hx).le).differentiableAt one_ne_zero

theorem measurable_gradient_three (f : V₃ → ℝ) : Measurable (gradient f) := by
  exact (InnerProductSpace.toDual ℝ V₃).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem regKernel_controlled (hc : ‖c‖ < B) :
    ∃ M g, Controlled B (gradient (fun x => regKernel B x c)) M g :=
  controlled_on_ball_of_C1 (measurable_gradient_three _) fun _ hx => regKernel_gradient_C1 hc hx

theorem newtField_norm (hh : 0 < h) (c x : V₃) :
    ‖newtField h c x‖ ≤ 1/h^2 := by
  by_cases hz : x = c
  · subst x
    simp only [newtField, sub_self, smul_zero, norm_zero]
    positivity
  have hx : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hm : 0 < max h ‖x-c‖ := hh.trans_le (le_max_left ..)
  rw [newtField, norm_smul, Real.norm_eq_abs, newtCoef, abs_div, abs_neg, abs_one,
    abs_of_pos (by positivity : 0 < max h ‖x-c‖ ^2 * ‖x-c‖)]
  calc
    _ = 1 / (max h ‖x-c‖)^2 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hh.le (le_max_left ..) 2)

private theorem newt_scale (hh : 0 < h) (c x : V₃) : ‖x-c‖ • newtField h c x =
    (-1 / (max h ‖x-c‖)^2) • (x-c) := by
  by_cases hx : x = c
  · simp [hx]
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h₂ : 0 < max h ‖x-c‖ := hh.trans_le (le_max_left ..)
  rw [newtField, smul_smul, newtCoef]
  congr 1
  field_simp

private lemma square_gap {a b r : ℝ} (hh : 0 < h) (ha : h ≤ a) (hb : h ≤ b)
    (_hr : 0 ≤ r) (hrb : r ≤ b) :
    |(-1 / a^2) - (-1 / b^2)| * r ≤ 2 / h^2 * |a-b| := by
  have ha0 := hh.trans_le ha
  have hb0 := hh.trans_le hb
  have h₁ : 1/a^2 ≤ 1/h^2 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hh.le ha 2)
  have h₂ : 1/(a*b) ≤ 1/h^2 := one_div_le_one_div_of_le (by positivity)
    (by rw [sq]; exact mul_le_mul ha hb hh.le ha0.le)
  refine (mul_le_mul_of_nonneg_left hrb (abs_nonneg _)).trans ?_
  calc
    _ = (1/(a*b) + 1/a^2) * |a-b| := by
      rw [show -1/a^2 - -1/b^2 = ((1/(a*b) + 1/a^2) / b) * (a-b) by field_simp; ring,
        abs_mul, abs_of_pos (by positivity : 0 < (1/(a*b) + 1/a^2) / b)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add h₂ h₁).trans_eq (by ring)) (abs_nonneg _)

theorem newtField_slope (hh : 0 < h) (hx : x ≠ c) (y : V₃) :
    ‖newtField h c y - newtField h c x‖ ≤ (4/h^2 * ‖x-c‖⁻¹) * ‖y-x‖ := by
  have h₀ : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let A := fun z : V₃ => -1 / (max h ‖z-c‖)^2
  have hA : |A y| ≤ 1/h^2 := by
    unfold A
    rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hh.le (le_max_left ..) 2)
  have hd : |‖x-c‖ - ‖y-c‖| ≤ ‖y-x‖ := by
    simpa only [sub_sub_sub_cancel_right, norm_sub_rev x y] using
      abs_norm_sub_norm_le (x-c) (y-c)
  have he : |max h ‖y-c‖ - max h ‖x-c‖| ≤ ‖y-x‖ := by
    rw [max_comm h, max_comm h, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans hd
  have eq : ‖x-c‖ • (newtField h c y - newtField h c x) =
       (‖x-c‖ - ‖y-c‖) • newtField h c y + A y • (y-x) + (A y - A x) • (x-c) := by
    rw [smul_sub, sub_smul, newt_scale hh c y, newt_scale hh c x]
    change _ - A x • (x-c) = _ - A y • (y-c) + _ + _
    module
  have h₁ : ‖(‖x-c‖ - ‖y-c‖) • newtField h c y‖ ≤ 1/h^2 * ‖y-x‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (newtField_norm hh c y) hd (abs_nonneg _) (by positivity)
  have h₂ : ‖A y • (y-x)‖ ≤ 1/h^2 * ‖y-x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have h₃ : ‖(A y - A x) • (x-c)‖ ≤ 2/h^2 * ‖y-x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (square_gap hh (le_max_left ..) (le_max_left ..)
      (norm_nonneg _) (le_max_right ..)).trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_of_mul_le_mul_left _ h₀
  rw [← Real.norm_of_nonneg h₀.le, ← norm_smul, eq, Real.norm_of_nonneg h₀.le,
    show ‖x-c‖ * (4/h^2 * ‖x-c‖⁻¹ * ‖y-x‖) = 4/h^2 * ‖y-x‖ by field_simp]
  refine (norm_add_le _ _).trans ?_
  apply (add_le_add (norm_add_le _ _) h₃).trans
  exact (add_le_add (add_le_add h₁ h₂) le_rfl).trans_eq (by ring)

theorem newtField_controlled (c : V₃) (hh : 0 < h) (_hB : 0 < B) :
    ∃ M g, Controlled B (newtField h c) M g := by
  have hi := norm_sub_inv_integrableOn B c
  refine ⟨1/h^2, fun x => 4/h^2 * ‖x-c‖⁻¹, by positivity,
    fun x _ => newtField_norm hh c x, ?_, ?_, ?_, ?_⟩
  · unfold newtField newtCoef
    fun_prop
  · exact Integrable.const_mul hi _
  · apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne c] with x hx
    exact ⟨by positivity, fun y _ => newtField_slope hh hx y⟩
  · apply ae_restrict_of_ae
    filter_upwards [newtField_ae_regular c h] with x hx
    exact (newtField_diff_div hh hx.1 hx.2).1

end Neumann
