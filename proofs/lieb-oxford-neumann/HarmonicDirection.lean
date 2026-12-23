module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import HarmonicFormula
public import HarmonicGradient

@[expose] public section

/-!
# Harmonicity of the regular kernel in dimension three

Write u = c/B², D = sqrt(1-2⟪x,u⟫+‖x‖²‖u‖²), and Z = 1-⟪x,u⟫+D.
The regular part is a linear combination of a constant, 1/D and log Z.
We compute its directional second derivatives and sum in an orthonormal basis.
-/

open Real Set Topology Filter InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace Neumann
noncomputable section

namespace ClosedKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic radicand of the regular kernel at a normalized pole `u`. -/
def rad (u x : E) : ℝ := 1 - 2 * ⟪x,u⟫_ℝ + ‖u‖^2 * ‖x‖^2

/-- Square-root denominator of the regular kernel. -/
def D (u x : E) : ℝ := Real.sqrt (rad u x)

/-- Logarithm argument of the regular kernel. -/
def Z (u x : E) : ℝ := 1 - ⟪x,u⟫_ℝ + D u x

/-- Half the spatial gradient of the quadratic radicand. -/
def G (u x : E) : E := ‖u‖^2 • x - u

/-- Spatial gradient of the logarithm argument in the regular region. -/
def W (u x : E) : E := (D u x)⁻¹ • G u x - u

/-- Regular part of the Neumann kernel in normalized coordinates. -/
def value (u x : E) : ℝ :=
  1 / D u x - 1 + Real.log 2 - Real.log (Z u x)

variable {u x : E}

/-- The quadratic radicand is positive in the regular region. -/
theorem rad_pos (hx : ‖x‖ * ‖u‖ < 1) : 0 < rad u x := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm x u)
  unfold rad
  nlinarith [sq_pos_of_pos (sub_pos.mpr hx)]

/-- The square-root denominator is positive in the regular region. -/
theorem D_pos (hx : ‖x‖ * ‖u‖ < 1) : 0 < D u x :=
  Real.sqrt_pos.mpr (rad_pos hx)

/-- The logarithm argument is positive in the regular region. -/
theorem Z_pos (hx : ‖x‖ * ‖u‖ < 1) : 0 < Z u x :=
  add_pos (sub_pos.mpr (((le_abs_self _).trans (abs_real_inner_le_norm x u)).trans_lt hx))
    (D_pos hx)

/-- Recover the quadratic radicand by squaring the denominator. -/
theorem D_sq (hx : ‖x‖ * ‖u‖ < 1) : D u x ^ 2 = rad u x :=
  Real.sq_sqrt (rad_pos hx).le

/-- Squared length of the gradient numerator in terms of `D`. -/
theorem G_sq (hx : ‖x‖ * ‖u‖ < 1) :
    ⟪G u x, G u x⟫_ℝ = ‖u‖^2 * D u x ^ 2 := by
  rw [D_sq hx]
  simp only [G, rad, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u x]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Squared length of the gradient of `Z`, used to trace the second derivative. -/
theorem W_sq (hx : ‖x‖ * ‖u‖ < 1) :
    ⟪W u x, W u x⟫_ℝ = 2 * ‖u‖^2 * Z u x / D u x := by
  have hv : ⟪G u x,u⟫_ℝ = ‖u‖^2 * (⟪x,u⟫_ℝ - 1) := by
    rw [G, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  simp only [W, Z, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, G_sq hx, real_inner_comm (G u x) u, hv]
  rw [real_inner_self_eq_norm_sq]
  have hd := D_pos hx
  field_simp
  ring

/-- The regular part of the kernel is twice continuously differentiable. -/
theorem smooth (hx : ‖x‖ * ‖u‖ < 1) : ContDiffAt ℝ 2 (value u) x := by
  have hj : ContDiffAt ℝ 2 (fun y => ⟪y,u⟫_ℝ) x := ContDiffAt.inner ℝ contDiffAt_id contDiffAt_const
  have hs : ContDiffAt ℝ 2 (D u) x := by
    apply ContDiffAt.sqrt (f := rad u) _ (rad_pos hx).ne'
    have hsq : ContDiffAt ℝ 2 (fun y : E => ‖y‖^2) x := ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_id
    unfold rad
    fun_prop
  have hz : ContDiffAt ℝ 2 (Z u) x := by unfold Z; fun_prop
  exact (((contDiffAt_const.div hs (D_pos hx).ne').sub contDiffAt_const).add
    contDiffAt_const).sub (hz.log (Z_pos hx).ne')

/-- Identify the derivative along a line with the Fréchet derivative on its direction. -/
theorem along_orth {f : E → ℝ} {v : E} {a : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (ha : HasDerivAt (fun t : ℝ => f (x + t • v)) a 0) :
    fderiv ℝ f x v = a := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hk : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hf.hasFDerivAt
  exact (hk.comp_hasDerivAt 0 h).unique ha

/-- Evaluate the Hessian on equal directions by differentiating along the line. -/
theorem along_sq {f : E → ℝ} {v : E} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (ha : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) a 0) :
    fderiv ℝ (fderiv ℝ f) x v v = a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun _ : E => v) x := differentiableAt_const v
  have hv := along_orth (v := v) (hd.clm_apply hc) ha
  rw [fderiv_clm_apply hd hc] at hv
  simpa using hv

/-- Directional derivative of the square-root denominator. -/
theorem hasD (hx : ‖x‖ * ‖u‖ < 1) (v : E) :
    HasDerivAt (fun t : ℝ => D u (x+t • v)) (⟪G u x,v⟫_ℝ / D u x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hr : HasDerivAt (fun t : ℝ => rad u (x+t • v)) (2 * ⟪G u x,v⟫_ℝ) 0 := by
    unfold rad
    have h₁ := HasDerivAt.inner ℝ h (hasDerivAt_const (0:ℝ) u)
    convert ((h₁.const_mul 2).const_sub 1).add (h.norm_sq.const_mul (‖u‖^2)) using 1
    simp only [G, inner_sub_left, real_inner_smul_left, real_inner_comm v u,
      inner_zero_right, zero_smul, add_zero, zero_add]
    ring
  have hd : rad u (x+(0:ℝ) • v) ≠ 0 := by simpa using (rad_pos hx).ne'
  convert hr.sqrt hd using 1 <;> try rfl
  simp only [zero_smul, add_zero, D]
  have hp := D_pos hx
  unfold D at hp
  field_simp

/-- Directional derivative of the logarithm argument. -/
theorem hasZ (hx : ‖x‖ * ‖u‖ < 1) (v : E) :
    HasDerivAt (fun t : ℝ => Z u (x+t • v)) ⟪W u x,v⟫_ℝ 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := HasDerivAt.inner ℝ h (hasDerivAt_const (0:ℝ) u)
  convert (h₁.const_sub 1).add (hasD hx v) using 1 <;> try rfl
  simp only [W, inner_sub_left, real_inner_smul_left, real_inner_comm v u,
    inner_zero_right, zero_add, div_eq_mul_inv]
  ring

end ClosedKernel
end
end Neumann
