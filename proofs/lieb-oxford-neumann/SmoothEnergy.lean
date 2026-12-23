module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BallSmooth

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {f : V → ℝ} {L : ℝ≥0} {ρ B : ℝ}

private theorem smooth_sq_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hf : LipschitzWith L f)
    {u : α → V} (hu : Measurable u) :
    Integrable (fun a => ‖fderiv ℝ f (u a)‖^2) μ := by
  refine (integrable_const ((L:ℝ)^2)).mono'
    (((measurable_fderiv ℝ f).comp hu).norm.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2

private theorem smooth_sq_average (hf : LipschitzWith L f) (hρ : 0 < ρ) (x : V) :
    ‖⨍ z in ball (0:V) ρ, fderiv ℝ f (x+z)‖^2 ≤
      ⨍ z in ball (0:V) ρ, ‖fderiv ℝ f (x+z)‖^2 := by
  have : IsFiniteMeasure (volume.restrict (ball (0:V) ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hc : ConvexOn ℝ univ (fun p : V →L[ℝ] ℝ => ‖p‖^2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have hi : IntegrableOn (fun z => fderiv ℝ f (x+z)) (ball (0:V) ρ) := by
    refine (integrable_const (L:ℝ)).mono'
      ((measurable_fderiv ℝ f).comp (measurable_id.const_add x)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf
  exact hc.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (measure_ball_pos volume (0:V) hρ).ne' measure_ball_lt_top.ne
    (Eventually.of_forall fun _ => mem_univ _) hi
    (smooth_sq_integrable hf (measurable_id.const_add x))

private theorem smooth_sq_shift (hf : LipschitzWith L f) {z : V} (hz : z ∈ ball (0:V) ρ) :
    (∫ x in ball (0:V) (B-ρ), ‖fderiv ℝ f (x+z)‖^2) ≤
      ∫ x in ball (0:V) B, ‖fderiv ℝ f x‖^2 := by
  have : IsFiniteMeasure (volume.restrict (ball (0:V) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let F := (ball (0:V) B).indicator (fun x => ‖fderiv ℝ f x‖^2)
  have hi : Integrable F :=
    (show IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) (ball (0:V) B) from
      smooth_sq_integrable hf measurable_id).integrable_indicator measurableSet_ball
  have he : (∫ x in ball (0:V) (B-ρ), ‖fderiv ℝ f (x+z)‖^2) =
      ∫ x in ball (0:V) (B-ρ), F (x+z) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hxz : x+z ∈ ball (0:V) B := mem_ball_zero_iff.mpr
      ((norm_add_le ..).trans_lt ((add_lt_add_of_le_of_lt (mem_ball_zero_iff.mp hx).le
        (mem_ball_zero_iff.mp hz)).trans_eq (sub_add_cancel B ρ)))
    exact (indicator_of_mem hxz (fun y => ‖fderiv ℝ f y‖^2)).symm
  rw [he]
  have hn : 0 ≤ᵐ[volume] (fun x => F (x+z)) :=
    Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  apply (setIntegral_le_integral (hi.comp_add_right z) hn).trans_eq
  rw [integral_add_right_eq_self]
  exact integral_indicator measurableSet_ball

/-- Averaging the derivative cannot increase the Dirichlet energy on the
smaller ball. Every translation in the average stays in the original ball. -/
theorem ballSmooth_energy (hf : LipschitzWith L f) (hρ : 0 < ρ) (B : ℝ)
    (hgrad : ∀ x, HasFDerivAt (ballSmooth ρ f)
      (⨍ z in ball (0:V) ρ, fderiv ℝ f (x+z)) x) :
    dirichlet (B-ρ) (ballSmooth ρ f) ≤ dirichlet B f := by
  have (r : ℝ) : IsFiniteMeasure (volume.restrict (ball (0:V) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let F (x z : V) := ‖fderiv ℝ f (x+z)‖^2
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (ball (0:V) (B-ρ))).prod (volume.restrict (ball (0:V) ρ))) :=
    smooth_sq_integrable hf (measurable_fst.add measurable_snd)
  have hj (x : V) : ‖fderiv ℝ (ballSmooth ρ f) x‖^2 ≤ ⨍ z in ball (0:V) ρ, F x z := by
    rw [(hgrad x).fderiv]
    exact smooth_sq_average hf hρ x
  have hav : IntegrableOn (fun x => ⨍ z in ball (0:V) ρ, F x z) (ball (0:V) (B-ρ)) := by
    simp_rw [setAverage_eq, smul_eq_mul]
    exact hi.integral_prod_left.const_mul _
  unfold dirichlet
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hav
    (Eventually.of_forall hj)).trans ?_
  obtain ⟨z,hz,hle⟩ := exists_setAverage_le (measure_ball_pos volume (0:V) hρ).ne'
    measure_ball_lt_top.ne hi.integral_prod_right
  simp_rw [setAverage_eq, smul_eq_mul] at hle ⊢
  rw [integral_const_mul, integral_integral_swap (f := F) hi]
  exact hle.trans (smooth_sq_shift hf hz)

end Neumann
