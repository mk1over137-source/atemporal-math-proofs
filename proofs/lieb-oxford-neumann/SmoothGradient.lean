module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BallSmooth

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {f : V → ℝ}

/-- At each base point, almost every translate is a differentiability
point for the original function. Its Lipschitz constant dominates all
difference quotients on the averaging ball. -/
theorem ballSmooth_gradient {L : ℝ≥0} {ρ : ℝ} (hf : LipschitzWith L f)
    (hρ : 0 < ρ) (x : V) :
    HasFDerivAt (ballSmooth ρ f) (⨍ z in ball (0:V) ρ, fderiv ℝ f (x+z)) x := by
  let F (y z : V) := f (y+z)
  let G (z : V) := fderiv ℝ f (x+z)
  let μ := volume.restrict (ball (0:V) ρ)
  have hc (y : V) : Continuous (F y) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  have hi : Integrable (F x) μ :=
    ((hc x).continuousOn.integrableOn_compact (isCompact_closedBall (0:V) ρ)).mono_set
      ball_subset_closedBall
  have hm : AEStronglyMeasurable G μ :=
    ((measurable_fderiv ℝ f).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hl : ∀ᵐ z ∂μ, LipschitzOnWith (Real.nnabs (L:ℝ)) (fun y => F y z) (ball x ρ) := by
    filter_upwards with z
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ b _
    simpa [F, dist_add_right] using hf.dist_le_mul (a+z) (b+z)
  have hd : ∀ᵐ z ∂μ, HasFDerivAt (fun y => F y z) (G z) x := by
    apply ae_restrict_of_ae
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae
      (hf.ae_differentiableAt (μ := volume))] with z hz
    exact hz.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const z)
  have H := (hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := F) (F' := G) (bound := fun _ => (L:ℝ)) (ball_mem_nhds x hρ)
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable) hi hm hl
    (integrableOn_const measure_ball_lt_top.ne) hd).2
  unfold ballSmooth
  simp only [setAverage_eq]
  exact H.const_smul (volume.real (ball (0:V) ρ))⁻¹


private theorem penalty_integrable (P : FlatPenalty) {L : ℝ≥0}
    (hf : LipschitzWith L f) (B : ℝ) :
    IntegrableOn (fun y => P.p ‖fderiv ℝ f y‖) (ball (0:V) B) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (L:ℝ))).exists_bound_of_continuousOn
    P.cont.continuousOn
  refine (integrableOn_const (C := M) measure_ball_lt_top.ne).mono'
    (P.cont.measurable.comp (measurable_fderiv ℝ f).norm).aestronglyMeasurable ?_
  filter_upwards with y
  exact hM _ ⟨norm_nonneg _,norm_fderiv_le_of_lipschitz ℝ hf⟩

private theorem penalty_translate (P : FlatPenalty) {L : ℝ≥0} (hf : LipschitzWith L f)
    {B ρ : ℝ} {x : V} (hx : x ∈ closedBall (0:V) (B-ρ)) :
    IntegrableOn (fun z => P.p ‖fderiv ℝ f (x+z)‖) (ball (0:V) ρ) ∧
    (∫ z in ball (0:V) ρ, P.p ‖fderiv ℝ f (x+z)‖) ≤ P.cost B f := by
  let F := (ball (0:V) B).indicator (fun y => P.p ‖fderiv ℝ f y‖)
  have hi : Integrable F := (penalty_integrable P hf B).integrable_indicator measurableSet_ball
  have ht := hi.comp_add_left x
  have he : EqOn (fun z => F (x+z)) (fun z => P.p ‖fderiv ℝ f (x+z)‖) (ball (0:V) ρ) := by
    intro z hz
    have hs : x+z ∈ ball (0:V) B := by
      apply mem_ball_zero_iff.mpr
      exact (norm_add_le ..).trans_lt
        ((add_lt_add_of_le_of_lt (mem_closedBall_zero_iff.mp hx)
          (mem_ball_zero_iff.mp hz)).trans_eq (sub_add_cancel B ρ))
    exact indicator_of_mem hs _
  refine ⟨ht.integrableOn.congr_fun he measurableSet_ball,?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball he]
  have hn : 0 ≤ᵐ[volume] (fun z => F (x+z)) :=
    Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => P.nonneg _) _
  apply (setIntegral_le_integral ht hn).trans_eq
  rw [integral_add_left_eq_self]
  exact integral_indicator measurableSet_ball

/-- A small total penalty controls the Lipschitz constant of the ball
average on every center whose averaging ball fits inside the domain.
The threshold is independent of the initial Lipschitz constant. -/
theorem ballSmooth_lip {ρ ε : ℝ} (P : FlatPenalty) (hρ : 0 < ρ) (hε : 0 < ε) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (L : ℝ≥0) (f : V → ℝ), LipschitzWith L f → P.cost B f ≤ η →
      LipschitzOnWith (1 + ε.toNNReal) (ballSmooth ρ f) (closedBall (0:V) (B-ρ)) := by
  obtain ⟨C,hC,hp⟩ := P.control (ε/2) (by positivity)
  let M := volume.real (ball (0:V) ρ)
  have hM : 0 < M :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:V) hρ).ne' measure_ball_lt_top.ne
  refine ⟨M * (ε/2) / C, by positivity, ?_⟩
  intro L f hf hcost
  refine (convex_closedBall (0:V) (B-ρ)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (ballSmooth_gradient hf hρ x).hasFDerivWithinAt) ?_
  intro x hx
  obtain ⟨hi,ht⟩ := penalty_translate P hf hx
  have hk : IntegrableOn (fun _ : V => 1+ε/2) (ball 0 ρ) :=
    integrableOn_const measure_ball_lt_top.ne
  have hc : Integrable (fun z => C * P.p ‖fderiv ℝ f (x+z)‖)
      (volume.restrict (ball (0:V) ρ)) := Integrable.const_mul hi C
  have he : ‖∫ z in ball (0:V) ρ, fderiv ℝ f (x+z)‖ ≤
      ∫ z in ball (0:V) ρ, 1 + ε/2 + C * P.p ‖fderiv ℝ f (x+z)‖ :=
    norm_integral_le_of_norm_le (Integrable.add hk hc) (Eventually.of_forall fun _ => hp _)
  rw [integral_add hk hc, setIntegral_const, smul_eq_mul, integral_const_mul] at he
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hε.le,
    setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM]
  have hpen := (le_div_iff₀ hC).mp (ht.trans hcost)
  unfold M at hpen
  linarith only [he,hpen]

end Neumann
