module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiReduction

@[expose] public section

/-! Distribution of a linear functional of a uniform direction in dimension three.
Derived from the existing spherical slice integration theorem. -/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

open Real

/-- The projection of a uniform direction onto a fixed unit vector is uniform on `[-1, 1]`, as
tested against continuous functions. -/
theorem cosine_law {d : R3} (hd : ‖d‖ = 1) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ ω : Sphere3, g ⟪d,ω.val⟫ ∂unitSphereMeasure) = 1/2 * ∫ u in (-1:ℝ)..1, g u := by
  let p := fun u : ℝ => 1-u^2/2
  have he : ∀ ω : Sphere3, g ⟪d,ω.val⟫ = (g ∘ p) ‖d - (1:ℝ) • ω.val‖ := by
    intro ω
    have hw : ‖ω.val‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    simp only [Function.comp_apply,p,one_smul,norm_sub_sq_real,hd,hw]
    congr 1
    ring
  simp_rw [he]
  rw [spherical_slice_integral (hg.comp (by unfold p; fun_prop))
    (norm_pos_iff.mp (by rw [hd]; norm_num)) one_pos, hd]
  have hp (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 2) : HasDerivAt p (-u) u := by
    unfold p
    convert (((hasDerivAt_id' u).pow 2).div_const 2).const_sub 1 using 1; norm_num
  have hu := intervalIntegral.integral_comp_mul_deriv hp (by fun_prop) hg
  simp only [mul_neg, intervalIntegral.integral_neg] at hu
  rw [show p 0 = 1 by norm_num [p],show p 2 = -1 by norm_num [p],
    intervalIntegral.integral_symm (a:=-1) (b:=1)] at hu
  norm_num at hu ⊢
  simp_rw [mul_comm (g (p _))] at hu
  exact hu

/-- The mean of a shifted cosine on the symmetric unit interval is a sinc factor times the
cosine of the shift. -/
theorem cos_mean (s b : ℝ) :
    (1/2:ℝ)*(∫ u in (-1:ℝ)..1, cos (s*u+b)) = sinc s * cos b := by
  by_cases hs : s = 0
  · simp [hs]; ring
  have hd (u : ℝ) : HasDerivAt (fun v => sin (s*v+b)/s) (cos (s*u+b)) u := by
    convert (((hasDerivAt_id' u).const_mul s).add_const b).sin.div_const s using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun v : ℝ => cos (s*v+b))).intervalIntegrable _ _),
    Real.sinc_of_ne_zero hs,mul_one,mul_neg_one,sin_add,sin_add,sin_neg,cos_neg]
  ring

/-- Evaluate the spherical mean of a cosine with frequency vector `ξ`, scale `r` and phase `b`. -/
theorem sphere_cos (ξ : R3) (r b : ℝ) :
    (∫ ω : Sphere3, cos (r * ⟪ξ,ω.val⟫ + b) ∂unitSphereMeasure) =
        sinc (r*‖ξ‖) * cos b := by
  by_cases hx : ξ = 0
  · simp [hx]
  let d := ‖ξ‖⁻¹ • ξ
  have hd : ‖d‖ = 1 := norm_smul_inv_norm hx
  have he : ∀ ω : Sphere3, r * ⟪ξ,ω.val⟫ = (r*‖ξ‖)*⟪d,ω.val⟫ := by
    intro ω
    rw [show d = ‖ξ‖⁻¹ • ξ by rfl,real_inner_smul_left]
    field_simp [norm_ne_zero_iff.mpr hx]
  simp_rw [he]
  exact (cosine_law hd (g:=fun u => cos ((r*‖ξ‖)*u+b)) (by fun_prop)).trans (cos_mean _ _)

end YongLi
