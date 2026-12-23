/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportDefs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Projective singularity of the pencil spanned by two complex slices. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- If the first slice is injective, an eigenvector of its inverse composed
with the second slice gives a common direction of proportional outputs.
Otherwise the first slice already has a nontrivial kernel. -/
theorem pencil_kernel (A B : M3) :
    ∃ (a b : ℂ) (x : Fin 3 → ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ x ≠ 0 ∧
      ∀ i, (∑ j, x j * (a * A i j + b * B i j)) = 0 := by
  by_cases h : Function.Injective A.mulVecLin
  · let e := LinearEquiv.ofBijective A.mulVecLin ⟨h, LinearMap.surjective_of_injective h⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp B.mulVecLin)
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨hx', hx0⟩ := Module.End.hasEigenvector_iff.mp hx
    have he : B.mulVecLin x = μ • A.mulVecLin x := by
      have hvec : e.symm (B.mulVecLin x) = μ • x := Module.End.mem_eigenspace_iff.mp hx'
      rw [← e.apply_symm_apply (B.mulVecLin x), hvec, map_smul]
      rfl
    refine ⟨-μ, 1, x, Or.inr one_ne_zero, hx0, fun i => ?_⟩
    have hi := congrFun he i
    change ∑ j, B i j * x j = μ * ∑ j, A i j * x j at hi
    simp only [one_mul, mul_comm (x _), add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, hi]
    ring
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨x, y, he, hne⟩ := h
    have hk : A.mulVecLin (x - y) = 0 := by rw [map_sub, he, sub_self]
    refine ⟨1, 0, x - y, Or.inl one_ne_zero, sub_ne_zero.mpr hne, fun i => ?_⟩
    simp only [one_mul, zero_mul, add_zero, mul_comm ((x - y) _)]
    exact congrFun hk i

end ThreeLabel.Ternary
