module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianTransport

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => ℝ × ℝ
variable {B b s δ r t c σ τ : ℝ} {e v x : V} {f : V → ℝ} {n : ℕ} {K : ℝ≥0}

/-- Quadratic density plus the penalty weighted by n + 1. -/
def plateLaw (n : ℕ) (q : ℝ) := q^2/2 + (n+1:ℝ)*plateH q

/-- Penalized density evaluated at the norm of the derivative of f. -/
def plateDensity (n : ℕ) (f : V → ℝ) (x : V) := plateLaw n ‖fderiv ℝ f x‖

private theorem int_law {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hf : LipschitzWith K f) (B : ℝ) :
    IntegrableOn (fun x => ψ ‖fderiv ℝ f x‖) (ball (0:V) B) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (K:ℝ))).exists_bound_of_continuousOn
    hψ.continuousOn
  refine (integrableOn_const (C := M) measure_ball_lt_top.ne).mono'
    (hψ.measurable.comp (measurable_fderiv ℝ f).norm).aestronglyMeasurable ?_
  filter_upwards with y
  exact hM _ ⟨norm_nonneg _,norm_fderiv_le_of_lipschitz ℝ hf⟩

theorem plateDensity_int (hf : LipschitzWith K f) (B : ℝ) (n : ℕ) :
    IntegrableOn (plateDensity n f) (ball (0:V) B) := by
  apply int_law (ψ := plateLaw n) _ hf B
  exact ((continuous_id'.pow 2).div_const 2).add
    (continuous_const.mul plateH_smooth.continuous)

theorem plateScore_int (hf : LipschitzWith K f) (B : ℝ) (n : ℕ) :
    plateScore n B f = 3/(2*Real.pi) * ∫ x in ball (0:V) B, plateDensity n f x := by
  have hi := int_law (ψ := fun q : ℝ => q^2/2) (by fun_prop) hf B
  have hj := int_law (ψ := fun q : ℝ => (n+1:ℝ)*plateH q)
    (continuous_const.mul plateH_smooth.continuous) hf B
  unfold plateScore dirichlet FlatPenalty.cost plateDensity plateLaw
  simp_rw [platePenalty_apply]
  rw [integral_add hi hj,integral_div,integral_const_mul,integral_const_mul]
  ring


namespace MeridianData
variable (D : MeridianData B r t δ)

theorem moved_differential (he : ‖e‖ = 1) (hs : |σ| = 1) (ht : |τ| ≤ D.width/2)
    (hf : DifferentiableAt ℝ f x)
    (hT : DifferentiableAt ℝ (D.transport e c σ τ) x) {M : V →L[ℝ] V}
    (hM : Function.LeftInverse M (fderiv ℝ (D.transport e c σ τ) x)) :
    fderiv ℝ (D.moved e c σ τ f) (D.transport e c σ τ x) = (fderiv ℝ f x).comp M := by
  let T := D.transport e c σ τ
  let S := Function.invFun T
  have hb : Function.Bijective T := D.transport_bijective he hs ht c
  have h1 : S (T x) = x := Function.leftInverse_invFun hb.1 x
  have h2 : T ∘ S =ᶠ[𝓝 (T x)] id := Eventually.of_forall (Function.rightInverse_invFun hb.2)
  have h3 : HasFDerivAt T (fderiv ℝ T x) (S (T x)) := by rw [h1]; exact hT.hasFDerivAt
  have h4 : ContinuousAt S (T x) := (D.transport_inv_lip he hs ht c).continuous.continuousAt
  have h5 : HasFDerivAt S M (T x) :=
    HasFDerivAt.of_comp_of_leftInverse h4 h3 (hasFDerivAt_id (T x)) h2 hM
  have h6 : HasFDerivAt f (fderiv ℝ f x) (S (T x)) := by rw [h1]; exact hf.hasFDerivAt
  exact (h6.comp _ h5).fderiv

theorem transport_flat (e : V) (c σ τ : ℝ) (x : V)
    (h : ‖x-c • e‖ < δ+D.width ∨ δ+2*D.width < ‖x-c • e‖) :
    HasFDerivAt (D.transport e c σ τ) (ContinuousLinearMap.id ℝ V) x := by
  have hc : Continuous (fun y : V => ‖y-c • e‖) := by fun_prop
  rcases h with h|h
  · refine ((hasFDerivAt_id (𝕜 := ℝ) x).add_const ((τ*σ) • e)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [transport,slide,dist_eq_norm,D.cutoff_inner hy.le]
  · refine (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [transport,slide,dist_eq_norm,D.cutoff_outer hy.le]

end MeridianData
end Neumann
