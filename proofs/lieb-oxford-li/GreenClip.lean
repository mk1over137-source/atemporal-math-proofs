module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import GreenBase

@[expose] public section

/-!
# Cutting off vector fields near the boundary of a ball

A piecewise linear cutoff in squared radius gives a compactly supported field.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B M t : ℝ} {W : V₃ → V₃} {g : V₃ → ℝ}

/-- Measurable field, bounded on the ball, with an integrable slope bound and
a derivative almost everywhere inside. -/
structure Controlled (B : ℝ) (W : V₃ → V₃) (M : ℝ) (g : V₃ → ℝ) : Prop where
  pos : 0 ≤ M
  bdd : ∀ x, ‖x‖ ≤ B → ‖W x‖ ≤ M
  meas : Measurable W
  ig : IntegrableOn g (ball 0 B)
  lip : ∀ᵐ x ∂volume.restrict (ball 0 B), 0 ≤ g x ∧
    ∀ y, ‖y‖ ≤ B → ‖W y - W x‖ ≤ g x * ‖y-x‖
  diff : ∀ᵐ x ∂volume.restrict (ball 0 B), DifferentiableAt ℝ W x

/-- Unit cutoff in the ball with a linear transition of width `t` in squared radius. -/
def capB (B t : ℝ) (x : V₃) := max 0 (min 1 ((B^2-‖x‖^2)*t⁻¹))

/-- Vector field multiplied by the squared-radius cutoff. -/
def capField (B t : ℝ) (W : V₃ → V₃) (x : V₃) := capB B t x • W x

lemma cap_zero (hB : 0 < B) (ht : 0 < t) {x : V₃} (hx : B ≤ ‖x‖) :
    capB B t x = 0 := by
  unfold capB
  exact max_eq_left (min_le_of_right_le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ hB.le hx 2)) (by positivity)))

lemma cap_le (hB : 0 < B) (ht : 0 < t) (x y : V₃) :
    |capB B t y - capB B t x| ≤ 2*B*t⁻¹ * ‖y-x‖ := by
  have hp : 0 ≤ 2*B*t⁻¹ * ‖y-x‖ := by positivity
  have aux (u v : V₃) : capB B t u - capB B t v ≤ 2*B*t⁻¹*‖u-v‖ := by
    by_cases hu : B ≤ ‖u‖
    · rw [cap_zero hB ht hu]
      exact (sub_nonpos.mpr (le_max_left ..)).trans (by positivity)
    have hdiff := norm_sub_norm_le v u
    rw [norm_sub_rev] at hdiff
    have hu' := lt_of_not_ge hu
    have hp' : 0 ≤ 2*B*t⁻¹ * ‖u-v‖ := by positivity
    have hsq : 0 ≤ (B^2 - ‖u‖^2)*t⁻¹ :=
      mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg u])) (by positivity)
    unfold capB
    rw [max_eq_right (le_min zero_le_one hsq)]
    by_cases hv : B ≤ ‖v‖
    · refine (sub_le_self _ (le_max_left ..)).trans ((min_le_right ..).trans ?_)
      have h1 : B^2 - ‖u‖^2 ≤ 2*B*‖u-v‖ := by
        nlinarith [mul_le_mul_of_nonneg_left (show B-‖u‖ ≤ ‖u-v‖ by linarith) hB.le,
          sq_nonneg (B - ‖u‖)]
      linarith only [mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ht.le)]
    by_cases h : 1 ≤ (B^2-‖v‖^2)*t⁻¹
    · exact (sub_nonpos.mpr ((min_le_left ..).trans (le_max_of_le_right (le_min le_rfl h)))).trans hp'
    rw [min_eq_right (le_of_not_ge h)]
    have hx' : ‖v‖^2 - ‖u‖^2 ≤ 2*B*‖u-v‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg v) (norm_nonneg u)),
        mul_le_mul_of_nonneg_right (show ‖v‖+‖u‖ ≤ 2*B by linarith) (norm_nonneg (u-v))]
    apply (sub_le_sub (min_le_right ..) (le_max_right ..)).trans
    linarith only [mul_le_mul_of_nonneg_right hx' (inv_nonneg.mpr ht.le)]
  exact abs_sub_le_iff.mpr ⟨aux y x, by rw [norm_sub_rev]; exact aux x y⟩

lemma capField_lip (hB : 0 < B) (ht : 0 < t) (hw : Controlled B W M g) :
    ∀ᵐ x, ∀ y, ‖y-x‖ ≤ 1 → ‖capField B t W y - capField B t W x‖ ≤
      (ball (0 : V₃) (B+1)).indicator (fun z =>
       (ball (0 : V₃) B).indicator g z + 2*B*t⁻¹*M + M) x * ‖y-x‖ := by
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hw.lip] with x hx
  intro y hy₁
  have hm := hw.pos
  by_cases hbig : x ∈ ball (0 : V₃) (B+1)
  · rw [indicator_of_mem hbig]
    by_cases hinside : x ∈ ball (0 : V₃) B
    · specialize hx hinside
      rw [indicator_of_mem hinside]
      have hxB : ‖x‖ ≤ B := (mem_ball_zero_iff.mp hinside).le
      have ha := mul_le_mul_of_nonneg_right (cap_le hB ht x y) (hw.pos)
      have he : capField B t W y - capField B t W x =
          capB B t y • (W y - W x) + (capB B t y - capB B t x) • W x := by
        simp only [capField, smul_sub, sub_smul]; abel
      rw [he]
      refine (norm_add_le _ _).trans ?_
      have h₁ : ‖capB B t y • (W y - W x)‖ ≤ g x * ‖y-x‖ := by
        by_cases hy : B ≤ ‖y‖
        · rw [cap_zero hB ht hy, zero_smul, norm_zero]
          exact mul_nonneg hx.1 (norm_nonneg _)
        rw [norm_smul, capB, Real.norm_of_nonneg (le_max_left .. : 0 ≤ capB B t y)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left ..))).trans
          (hx.2 y (le_of_not_ge hy))
      have h₂ := mul_le_mul_of_nonneg_left (hw.bdd x hxB) (abs_nonneg (capB B t y - capB B t x))
      rw [norm_smul (capB B t y - capB B t x), Real.norm_eq_abs]
      linarith only [h₁,h₂,ha,mul_nonneg hm (norm_nonneg (y-x))]
    · rw [indicator_of_notMem hinside]
      have hxB : B ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hinside)
      have ha := cap_le hB ht x y
      rw [cap_zero hB ht hxB, sub_zero] at ha
      rw [capField,capField,cap_zero hB ht hxB,zero_smul, sub_zero]
      by_cases hy : B ≤ ‖y‖
      · rw [cap_zero hB ht hy, zero_smul, norm_zero]; positivity
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul ha (hw.bdd y (le_of_not_ge hy)) (norm_nonneg _) (by positivity)).trans
        (by linarith only [mul_nonneg hm (norm_nonneg (y-x))])
  · rw [indicator_of_notMem hbig, zero_mul]
    have hxB : B+1 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hbig)
    unfold capField; rw [cap_zero hB ht (show B ≤ ‖x‖ by linarith),zero_smul,sub_zero]
    by_cases hy : B ≤ ‖y‖
    · simp [cap_zero hB ht hy]
    have hxy := norm_sub_norm_le x y
    rw [norm_sub_rev] at hxy
    linarith
end Neumann
