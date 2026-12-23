/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportDefs
public import Mathlib.Analysis.Matrix.PosDef

/-! Positive diagonal factors with product one for the contracting local maps. -/

@[expose] public section

open Matrix
namespace ThreeLabel.Ternary

/-- Normalize orthogonal columns by dividing by signed, nonzero lengths. -/
private theorem normalize_columns (M : M3) (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0)
    (gram : star M * M = diagonal fun i => (d i : ℂ) ^ 2) :
    let U := (diagonal fun i => (d i : ℂ)⁻¹) * star M
    U ∈ unitaryGroup (Fin 3) ℂ ∧ U * M = diagonal fun i => (d i : ℂ) := by
  let D := diagonal fun i => (d i : ℂ)
  let E := diagonal fun i => (d i : ℂ)⁻¹
  have hE : star E = E := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hDE : D * E = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hd]
  have hM : E * star M * M = D := by
    rw [Matrix.mul_assoc, gram, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [sq, ← mul_assoc, inv_mul_cancel₀ (by simp [hd]), one_mul]
  refine ⟨mem_unitaryGroup_iff.mpr ?_, hM⟩
  rw [star_mul, star_star, hE, ← Matrix.mul_assoc, hM, hDE]

/-- Diagonalize the column Gram matrix. The absolute determinant condition gives
unit product and rules out zero singular values. -/
theorem diagonal_factors (A : M3) (hA : ‖A.det‖ = 1) :
    ∃ (U V : U3) (d : Fin 3 → ℝ), (∀ i, 0 < d i) ∧ (∏ i, d i) = 1 ∧
      U.val * A = (diagonal fun i => (d i : ℂ)) * V.val := by
  let H := isHermitian_conjTranspose_mul_self A
  let Q := H.eigenvectorUnitary
  have prod : ∏ i, H.eigenvalues i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.ofReal_one]
    refine H.det_eq_prod_eigenvalues.symm.trans ?_
    rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hA, one_pow, Complex.ofReal_one]
  have hpos (i) : 0 < H.eigenvalues i :=
    lt_of_le_of_ne (eigenvalues_conjTranspose_mul_self_nonneg A i)
      (Finset.prod_ne_zero_iff.mp (prod ▸ one_ne_zero) i (Finset.mem_univ i)).symm
  let d := fun i => Real.sqrt (H.eigenvalues i)
  have hd (i) : 0 < d i := Real.sqrt_pos.mpr (hpos i)
  have gram : star (A * Q.val) * (A * Q.val) = diagonal fun i => (d i : ℂ) ^ 2 := by
    have h := H.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star A), ← Matrix.mul_assoc,
      star_eq_conjTranspose A, h]
    congr 1
    funext i
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos i).le]
    rfl
  obtain ⟨hu, eq⟩ := normalize_columns _ d (fun i => (hd i).ne') gram
  refine ⟨⟨_, hu⟩, star Q, d, hd, ?_, ?_⟩
  · rw [← Real.sqrt_prod _ (fun i _ => (hpos i).le), prod, Real.sqrt_one]
  · simp only [← eq, Matrix.mul_assoc, Unitary.coe_mul_star_self, Matrix.mul_one]

end ThreeLabel.Ternary
