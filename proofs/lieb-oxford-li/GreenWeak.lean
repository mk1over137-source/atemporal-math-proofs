module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Calculus.Rademacher
public import GreenBall
public import ExactGreen

@[expose] public section

/-! Weak Green formula for the two centers.
No restriction on the values of the test outside the closed ball. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B M h : ℝ} {K : ℝ≥0} {W : V₃ → V₃} {g f U : V₃ → ℝ} {v w : V₃}

theorem controlled_test (hw : Controlled B W M g)
    (hf : LipschitzWith K f) :
    ∃ m a, Controlled B (fun x => f x • W x) m a := by
  obtain ⟨r,hr⟩ := (isCompact_closedBall (0 : V₃) B).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb (z : V₃) (hz : ‖z‖ ≤ B) : ‖f z‖ ≤ |r| :=
    (hr z (mem_closedBall_zero_iff.mpr hz)).trans (le_abs_self _)
  have hM := hw.pos
  refine ⟨|r| * M, (fun x => |r| * g x + K * M), ?_⟩
  refine ⟨by positivity, ?_, hf.continuous.measurable.smul hw.meas, ?_, ?_, ?_⟩
  · intro x hx
    rw [norm_smul]
    exact mul_le_mul (hb x hx) (hw.bdd x hx) (norm_nonneg _) (abs_nonneg _)
  · exact (hw.ig.const_mul |r|).add (integrableOn_const measure_ball_lt_top.ne)
  · filter_upwards [hw.lip, ae_restrict_mem measurableSet_ball] with x hx hxin
    have hg := hx.1
    refine ⟨by positivity, ?_⟩
    intro y hy
    have hd := hx.2 y hy
    have hc : f y • W y - f x • W x = f y • (W y - W x) + (f y - f x) • W x := by
      simp only [smul_sub,sub_smul]; abel
    rw [hc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    have h1 := mul_le_mul (hb y hy) hd (norm_nonneg _) (abs_nonneg _)
    have h2 := mul_le_mul (hf.norm_sub_le y x) (hw.bdd x (mem_ball_zero_iff.mp hxin).le)
      (norm_nonneg _) (by positivity)
    linarith only [h1,h2]
  · filter_upwards [hw.diff, ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume))]
      with x hx hd
    exact hd.smul hx

lemma supported_charge (c : V₃) (hc : ‖c‖ + h < B) :
    ball c h ⊆ ball (0:V₃) B := by
  intro x hx
  have hdist := dist_triangle x c 0
  rw [dist_zero_right,dist_zero_right] at hdist
  exact mem_ball_zero_iff.mpr (by linarith [mem_ball.mp hx])

lemma integral_charge_on (c : V₃) (hc : ‖c‖ + h < B) (f : V₃ → ℝ) :
    (∫ x in ball (0 : V₃) B, rho h c x * f x) = ∫ x, rho h c x * f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [rho,indicator_of_notMem (mt (@supported_charge B h c hc x) hx)]

theorem weak_pairing_global (hB : 0 < B) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hW : Controlled B W M g)
    (hn : ∀ x, ‖x‖ = B → ⟪x,W x⟫_ℝ = 0)
    (hgrad : ∀ᵐ x ∂volume.restrict (ball (0 : V₃) B), gradient U x = W x)
    (hsrc : ∀ᵐ x ∂volume.restrict (ball (0 : V₃) B), fluxDiv W x = rho h w x - rho h v x)
    (hf : LipschitzWith K f) :
    pairing B U f = 3 * (avg h v f - avg h w f) := by
  obtain ⟨m,a,ht⟩ := controlled_test hW hf
  have hv' := rho_mul_integrable (h := h) (c := v) hf.continuous.continuousOn
  have hw' := rho_mul_integrable (h := h) (c := w) hf.continuous.continuousOn
  have hI : IntegrableOn (fun x => ⟪gradient U x, gradient f x⟫_ℝ) (ball (0 : V₃) B) := by
    have hm (u : V₃ → ℝ) : Measurable (gradient u) :=
      (InnerProductSpace.toDual ℝ V₃).symm.continuous.measurable.comp (measurable_fderiv ℝ u)
    refine (integrableOn_const (C := M*(K : ℝ)) measure_ball_lt_top.ne).mono'
      ((hm U).inner (hm f)).aestronglyMeasurable ?_
    filter_upwards [hgrad, ae_restrict_mem measurableSet_ball] with x hx hxin
    rw [hx,Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (hW.bdd x (mem_ball_zero_iff.mp hxin).le) ?_ (norm_nonneg _) hW.pos)
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hf
  have hformula : fluxDiv (fun x => f x • W x) =ᵐ[volume.restrict (ball (0 : V₃) B)]
      fun x => (rho h w x * f x - rho h v x * f x) + ⟪gradient U x,gradient f x⟫_ℝ := by
    filter_upwards [hgrad, hsrc, hW.diff, ae_restrict_of_ae
      (hf.ae_differentiableAt (μ := volume))] with x hx hs hd hf'
    rw [fluxDiv_smul hf' hd,hs,hx,real_inner_comm,inner_gradient_left]
    ring
  have hz := ball_flux_zero hB ht (((hw'.integrableOn.sub hv'.integrableOn).add hI).congr
    hformula.symm) (fun x hx => by rw [real_inner_smul_right, hn x hx, mul_zero])
  rw [integral_congr_ae hformula, integral_add (f := fun x => rho h w x * f x - rho h v x * f x) (hw'.integrableOn.sub hv'.integrableOn) hI,
    integral_sub hw'.integrableOn hv'.integrableOn, integral_charge_on w hw,
    integral_charge_on v hv] at hz
  unfold pairing avg
  rw [show (∫ x in ball (0:V₃) B, ⟪gradient U x,gradient f x⟫_ℝ) =
    (∫ x, rho h v x * f x) - (∫ x, rho h w x * f x) by linarith only [hz]]
  ring

theorem weak_pairing (hB : 0 < B) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hW : Controlled B W M g)
    (hn : ∀ x, ‖x‖ = B → ⟪x,W x⟫_ℝ = 0)
    (hgrad : ∀ᵐ x ∂volume.restrict (ball (0 : V₃) B), gradient U x = W x)
    (hsrc : ∀ᵐ x ∂volume.restrict (ball (0 : V₃) B), fluxDiv W x = rho h w x - rho h v x)
    (hf : LipschitzOnWith K f (closedBall 0 B)) :
    pairing B U f = 3 * (avg h v f - avg h w f) := by
  obtain ⟨p,hp,he⟩ := hf.extend_real
  have he' := he.mono ball_subset_closedBall
  rw [avg_congr (he'.mono (supported_charge v hv)), avg_congr (he'.mono (supported_charge w hw)),
    ← weak_pairing_global hB hv hw hW hn hgrad hsrc hp]
  unfold pairing
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have heq : f =ᶠ[𝓝 x] p := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨_, isOpen_ball.mem_nhds hx, he'⟩
  simp only [gradient,heq.fderiv_eq]

end Neumann
