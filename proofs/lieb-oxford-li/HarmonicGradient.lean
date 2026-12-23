module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic

@[expose] public section

/-! Passing from Mathlib's Hessian trace to the divergence of the gradient. -/
open Real Set Topology Filter InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace Neumann
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x : E}

theorem harmonic_gradient_C1 (hf : HarmonicAt f x) :
    ContDiffAt ℝ 1 (gradient f) x := by
  have h := hf.1.fderiv_right (m := 1) (by norm_num)
  let A : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (toDual ℝ E).symm
  exact A.contDiff.contDiffAt.comp x h

theorem harmonic_gradient_div {ι : Type*} [Fintype ι] (hf : HarmonicAt f x)
    (e : OrthonormalBasis ι ℝ E) :
    ∑ i, ⟪fderiv ℝ (gradient f) x (e i), e i⟫_ℝ = 0 := by
  have h := (harmonic_gradient_C1 hf).differentiableAt (by norm_num)
  let A : E ≃ₗᵢ[ℝ] StrongDual ℝ E := toDual ℝ E
  have he : fderiv ℝ f = A ∘ gradient f := toDual_comp_gradient.symm
  have hd := hf.2.eq_of_nhds
  change Δ f x = 0 at hd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e] at hd
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he,
    (A.hasFDerivAt.comp x h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply] at hd
  exact hd

end
end Neumann
