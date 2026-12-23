module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianJac

@[expose] public section

/-!
# Action of an inverse slide on a covector

Subtracting a multiple of the radial functional in the axial direction
inverts the differential on the shell. Riesz representation reduces
the squared norm of the pulled-back covector to the two meridian
components whenever the axial and radial evaluations are known.
-/

open Metric Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ : ℝ}
namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Radial covector at v, with value zero when v vanishes. -/
def normalForm (v : V) : V →L[ℝ] ℝ := ‖v‖⁻¹ • innerSL ℝ v

/-- Linear map subtracting β times the radial component in the direction e. -/
def invSlide (v e : V) (β : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - β • (normalForm v).smulRight e

theorem normalForm_apply (v y : V) :
    normalForm v y = ⟪v,y⟫_ℝ / ‖v‖ := by
  rw [normalForm, smul_apply,innerSL_apply_apply,smul_eq_mul,
    div_eq_inv_mul]

theorem invSlide_apply (v e : V) (β : ℝ) (y : V) :
    invSlide v e β y = y - (β * normalForm v y) • e := by
  rw [invSlide,sub_apply,ContinuousLinearMap.id_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,smul_smul]

theorem invSlide_left {c σ τ : ℝ} {e x : V}
    (hx : ‖x-c • e‖ ∈ Ioo (δ+D.width) (δ+2*D.width))
    (hj : axialJac (-σ/D.width) τ (⟪x-c • e,e⟫_ℝ / ‖x-c • e‖) ≠ 0) :
    Function.LeftInverse
      (invSlide (x-c • e) e (τ*(-σ/D.width)/axialJac (-σ/D.width) τ (⟪x-c • e,e⟫_ℝ / ‖x-c • e‖)))
      (fderiv ℝ (D.transport e c σ τ) x) := by
  intro y
  let k := -σ/D.width
  let l := normalForm (x-c • e)
  have h0 : 1 + τ*(k*l e) ≠ 0 := by
    unfold k l
    rw [normalForm_apply]
    exact hj
  have h : τ*k / (1 + τ*(k*l e)) * (l y + τ*k*l y * l e) = τ*k*l y := by
    rw [div_mul_eq_mul_div,div_eq_iff h0]
    ring
  rw [D.transport_fderiv e c σ τ x hx y, invSlide_apply, map_add, map_smul,
    smul_eq_mul, ← normalForm_apply, ← normalForm_apply, axialJac,h,add_sub_cancel_right]

theorem invSlide_norm {v e : V} {A : V →L[ℝ] ℝ} {U W d w : ℝ}
    (hv : v ≠ 0) (h1 : ‖A‖^2 = U^2+W^2) (h2 : A e = W)
    (h3 : A v / ‖v‖ = d*U+w*W) (h4 : d^2+w^2=1) (β : ℝ) :
    ‖A.comp (invSlide v e β)‖^2 = (U-β*(d*W))^2+(W-β*(w*W))^2 := by
  let p := (InnerProductSpace.toDual ℝ V).symm A
  let n := ‖v‖⁻¹ • v
  have hp : ‖p‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ _
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hi : ⟪p,n⟫_ℝ = d*U+w*W := by
    rw [show ⟪p,n⟫_ℝ = A n from InnerProductSpace.toDual_symm_apply]
    simpa only [n, map_smul, smul_eq_mul, div_eq_inv_mul] using h3
  have hc : A.comp (invSlide v e β) = (InnerProductSpace.toDual ℝ V) (p - (β*W) • n) := by
    ext y
    rw [ContinuousLinearMap.comp_apply,invSlide_apply,map_sub,map_smul,h2,smul_eq_mul,
      normalForm_apply,InnerProductSpace.toDual_apply_apply,inner_sub_left,
      real_inner_smul_left,show ⟪p,y⟫_ℝ = A y from InnerProductSpace.toDual_symm_apply]
    unfold n
    rw [real_inner_smul_left]
    ring
  rw [hc,LinearIsometryEquiv.norm_map,norm_sub_sq_real,hp,h1,real_inner_smul_right,
    hi,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  linear_combination -β^2*W^2*h4

end MeridianData
end Neumann
