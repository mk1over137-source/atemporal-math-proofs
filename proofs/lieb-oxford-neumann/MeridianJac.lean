module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianTransport

@[expose] public section

/-!
# The Jacobian on the transition annulus

The differential differs from the identity by a rank-one map. In an
orthonormal basis the matrix determinant lemma reads off its determinant
by evaluating the scalar differential on the axis vector.
-/

open Metric Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ : ℝ}
namespace MeridianData
variable (D : MeridianData B r t δ)

private theorem det_slide (e : V) (l : V →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ V + l.smulRight e).det = 1 + l e := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ V + l.smulRight e).toLinearMap =
      1 + Matrix.replicateCol Unit (fun i => b.repr e i) *
        Matrix.replicateRow Unit (fun j => l (b j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Matrix.mul_apply, Finsupp.single_apply, mul_comm]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg l (b.sum_repr e)

private theorem transport_diff (e : V) (c σ τ : ℝ) (x : V)
    (hx : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width)) :
    ∃ l : V →L[ℝ] ℝ, (∀ y, l y = τ * (-σ / D.width) * (⟪x-c • e,y⟫_ℝ / ‖x-c • e‖)) ∧
      HasFDerivAt (D.transport e c σ τ) (ContinuousLinearMap.id ℝ V + l.smulRight e) x := by
  have h₀ : 0 < ‖x-c • e‖ := by linarith [hx.1,D.width_pos,D.hδ]
  have hu := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (c • e)).norm_sq).sqrt
    (by simp only [id_eq]; positivity)
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at hu
  have hl := (hu.const_sub (δ+2*D.width)).const_mul (τ*σ / D.width)
  refine ⟨_,?_,((hasFDerivAt_id x).add (hl.smul_const e)).congr_of_eventuallyEq ?_⟩
  · intro y
    simp [innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    ring
  · have hc : ContinuousAt (fun z : V => ‖z-c • e‖) x := by fun_prop
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hx)] with z hz
    have hi : 0 ≤ (δ+2*D.width-‖z-c • e‖) / D.width :=
      div_nonneg (sub_nonneg.mpr hz.2.le) D.width_pos.le
    have hj : (δ+2*D.width-‖z-c • e‖) / D.width ≤ 1 :=
      (div_le_iff₀ D.width_pos).mpr (by linarith [hz.1])
    simp only [transport,slide,cutoff,dist_eq_norm,max_eq_right hi,min_eq_right hj]
    congr 2
    ring

theorem transport_fderiv (e : V) (c σ τ : ℝ) (x : V)
    (hx : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width)) (y : V) :
    fderiv ℝ (D.transport e c σ τ) x y =
      y + (τ * (-σ / D.width) * (⟪x-c • e,y⟫_ℝ / ‖x-c • e‖)) • e := by
  obtain ⟨l,hl,hd⟩ := D.transport_diff e c σ τ x hx
  rw [hd.fderiv, ← hl]
  rfl

theorem transport_jac (e : V) (c σ τ : ℝ) (x : V)
    (hx : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width)) :
    DifferentiableAt ℝ (D.transport e c σ τ) x ∧
      (fderiv ℝ (D.transport e c σ τ) x).det =
      axialJac (-σ/D.width) τ (⟪x-c • e,e⟫_ℝ / ‖x-c • e‖) := by
  obtain ⟨l,hl,hd⟩ := D.transport_diff e c σ τ x hx
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv,det_slide,hl,mul_assoc τ]
  rfl

end MeridianData
end Neumann
