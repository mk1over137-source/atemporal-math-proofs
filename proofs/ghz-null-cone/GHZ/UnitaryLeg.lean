/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.ConcreteLoss
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! Complex unitary matrices and the binary coordinates of the metric estimate. -/

@[expose] public section

open scoped ComplexConjugate

namespace ThreeLabel
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Column orthogonality in coordinates. -/
theorem column_inner (U : Matrix.unitaryGroup ι ℂ) (j k : ι) :
    ∑ i, conj (U i j) * U i k = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) k
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Matrix.one_apply] using h

/-- Each column has unit mass. -/
theorem column_energy (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.ofReal_one, mul_comm _ (conj _), column_inner, ite_true]

/-- Apply the column identity to the transpose. -/
theorem row_energy (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖U i j‖ ^ 2 = 1 :=
  column_energy (Matrix.UnitaryGroup.transpose U) i

namespace Binary

/-- A unitary basis change on a binary leg. -/
abbrev U2 := Matrix.unitaryGroup Bool ℂ

/-- Opposite corners of a two-by-two unitary have equal norm. -/
theorem opposite_moduli (U : U2) (i : Bool) : ‖U i true‖ = ‖U (!i) false‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hc := column_energy U false
  have hr := row_energy U i
  simp only [Fintype.sum_bool] at hc hr
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- The rows and columns supply the two equalities of moduli with no phase choice. -/
def ofUnitary (U : U2) : Leg where
  x := U false false
  y := U false true
  z := U true false
  w := U true true
  total := by simpa only [Fintype.sum_bool, add_comm] using column_energy U false
  swap₁ := opposite_moduli U false
  swap₂ := opposite_moduli U true
  orth := by
    have h := column_inner U true false
    simp only [Fintype.sum_bool, Bool.true_eq_false, ite_false] at h
    rw [mul_comm, mul_comm (U false false)]
    exact eq_neg_of_add_eq_zero_left h

/-- The matrix with the two columns of the binary leg. -/
def toMatrix (L : Leg) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if j then L.right i else L.left i

/-- The leg identities imply unitarity of the assembled matrix. -/
theorem toMatrix_unitary (L : Leg) : toMatrix L ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have h : conj L.z * L.w = -(conj L.x * L.y) := by
    simpa using congrArg (starRingEnd ℂ) L.orth
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_bool, Complex.star_def, toMatrix, Matrix.of_apply,
      Leg.left, Leg.right, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · rw [mul_comm, mul_comm (conj L.x), Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      add_comm, L.total, Complex.ofReal_one]
  · rw [h, neg_add_cancel]
  · rw [mul_comm, mul_comm (conj L.y), L.orth, neg_add_cancel]
  · rw [mul_comm, mul_comm (conj L.y), Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      L.swap₁, L.swap₂, L.total, Complex.ofReal_one]

/-- Interpret the two columns as a unitary basis change. -/
def asUnitary (L : Leg) : U2 := ⟨toMatrix L, toMatrix_unitary L⟩

/-- Recover the leg data from their matrix. -/
theorem of_asUnitary (L : Leg) : ofUnitary (asUnitary L) = L := by
  cases L
  rfl

/-- Recover the original matrix from its leg data. -/
theorem as_ofUnitary (U : U2) : asUnitary (ofUnitary U) = U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  cases i <;> cases j <;> rfl

/-- The ordinary three-factor action on a binary array, in row-by-column order. -/
def rotated (U V W : U2) (Y : Cube) (i j k : Bool) : ℂ :=
  ∑ a, ∑ b, ∑ c, U i a * V j b * W k c * Y (a, b, c)

/-- The matrix action agrees with the successive binary coordinate changes. -/
theorem rotated_eq (U V W : U2) (Y : Cube) (i j k : Bool) :
    rotated U V W Y i j k = coords (ofUnitary U) (ofUnitary V) (ofUnitary W) Y i j k := by
  have col₁ (A : U2) (r : Bool) : (ofUnitary A).left r = A r false := by cases r <;> rfl
  have col₂ (A : U2) (r : Bool) : (ofUnitary A).right r = A r true := by cases r <;> rfl
  simp only [rotated, Fintype.sum_bool, coords, second, first, Leg.mix, col₁, col₂]
  ring

/-- Strictly positive support expressed using unitary matrices. -/
def unitaryPositive : Set Cube := {Y | ∃ (U V W : U2) (a b c : ℝ),
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ i j k,
    signed a i + signed b j + signed c k ≤ 0 → rotated U V W Y i j k = 0}

/-- The two descriptions of the binary support set agree. -/
theorem unitaryPositive_eq : unitaryPositive = positive := by
  ext Y
  constructor
  · rintro ⟨U, V, W, a, b, c, ha, hb, hc, h⟩
    refine ⟨ofUnitary U, ofUnitary V, ofUnitary W, a, b, c, ha, hb, hc, ?_⟩
    simpa only [rotated_eq] using h
  · rintro ⟨U, V, W, a, b, c, ha, hb, hc, h⟩
    refine ⟨asUnitary U, asUnitary V, asUnitary W, a, b, c, ha, hb, hc, ?_⟩
    simpa only [rotated_eq, of_asUnitary] using h

/-- Transfer the binary distance bound to unitary coordinates. -/
theorem unitary_estimate : BinaryEstimate unitaryPositive low high := by
  rw [unitaryPositive_eq]
  exact positive_estimate

end Binary
end
end ThreeLabel
