module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import HarmonicDirection

@[expose] public section

/-!
# Spatial Hessian of the regular Neumann kernel

The inverse-distance term and the logarithm contribute separately to the diagonal
of the Hessian. Summing this diagonal gives the trace.
-/

open Real Set Topology Filter InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace Neumann
noncomputable section

namespace ClosedKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u x : E}

/-- The projection of `G` onto a line direction has constant derivative along that line. -/
theorem hasG (u x v : E) :
    HasDerivAt (fun t : ℝ => ⟪G u (x+t • v),v⟫_ℝ) (‖u‖^2 * ‖v‖^2) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := ((h.const_smul (‖u‖^2)).sub_const u)
  convert HasDerivAt.inner ℝ h₁ (hasDerivAt_const (0:ℝ) v) using 1 <;> try rfl
  rw [inner_zero_right, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Compute the derivative of the projection of `W` by the quotient rule. -/
theorem hasW (hx : ‖x‖ * ‖u‖ < 1) (v : E) :
    HasDerivAt (fun t : ℝ => ⟪W u (x+t • v),v⟫_ℝ)
      (‖u‖^2 * ‖v‖^2 / D u x - ⟪G u x,v⟫_ℝ^2 / (D u x)^3) 0 := by
  have hd := D_pos hx
  have ht : D u (x + (0:ℝ) • v) ≠ 0 := by simpa using hd.ne'
  simp only [W, inner_sub_left, real_inner_smul_left, ← div_eq_inv_mul]
  convert (((hasG u x v).div (hasD hx v) ht).sub_const ⟪u,v⟫_ℝ) using 1
  simp only [zero_smul, add_zero]
  field_simp

/-- First spatial derivative of the regular part evaluated on a vector `v`. -/
theorem value_deriv (hx : ‖x‖ * ‖u‖ < 1) (v : E) :
    fderiv ℝ (value u) x v = -⟪G u x,v⟫_ℝ / (D u x)^3 - ⟪W u x,v⟫_ℝ / Z u x := by
  apply along_orth ((smooth hx).differentiableAt (by norm_num))
  have hd := D_pos hx
  have hz := Z_pos hx
  have ht : D u (x + (0:ℝ) • v) ≠ 0 := by simpa using hd.ne'
  have ht' : Z u (x + (0:ℝ) • v) ≠ 0 := by simpa using hz.ne'
  have h₁ := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (hasD hx v) ht
  convert ((h₁.sub_const 1).add_const (Real.log 2)).sub ((hasZ hx v).log ht') using 1 <;> try rfl
  simp only [zero_smul, add_zero]
  field_simp
  ring

/-- Diagonal evaluation of the Hessian of the regular part. -/
theorem value_sq (hx : ‖x‖ * ‖u‖ < 1) (v : E) :
    fderiv ℝ (fderiv ℝ (value u)) x v v =
      -(‖u‖^2 * ‖v‖^2) / (D u x)^3 + 3 * ⟪G u x,v⟫_ℝ^2 / (D u x)^5 -
       ‖u‖^2 * ‖v‖^2 / (D u x * Z u x) + ⟪G u x,v⟫_ℝ^2 / ((D u x)^3 * Z u x) +
       ⟪W u x,v⟫_ℝ^2 / (Z u x)^2 := by
  apply along_sq (smooth hx)
  have hd := D_pos hx
  have hz := Z_pos hx
  have ht : (D u (x + (0:ℝ) • v))^3 ≠ 0 := by simp [hd.ne']
  have ht' : Z u (x + (0:ℝ) • v) ≠ 0 := by simpa using hz.ne'
  have h₁ := (hasG u x v).neg.div ((hasD hx v).pow 3) ht
  have h₂ := (hasW hx v).div (hasZ hx v) ht'
  have he : (fun t : ℝ => fderiv ℝ (value u) (x+t • v) v) =ᶠ[𝓝 (0:ℝ)]
      fun t => -⟪G u (x+t • v),v⟫_ℝ / (D u (x+t • v))^3 -
        ⟪W u (x+t • v),v⟫_ℝ / Z u (x+t • v) := by
    have hc : Continuous (fun t : ℝ => ‖x+t • v‖ * ‖u‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hx))] with t ht
    exact value_deriv ht v
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h₁.sub h₂ using 1
  simp only [zero_smul, add_zero, Pi.pow_apply, Pi.neg_apply]
  norm_num
  field_simp
  ring

end ClosedKernel
end
end Neumann
