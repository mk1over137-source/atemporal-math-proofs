/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The exact distance from the three-level GHZ state to the null cone

These statements formalize Lemma 2 and the three-level distance, nearest example and
overlap in Theorem 1 of Mohan Kolli, *Exact Distance from Tripartite GHZ States to the
Null Cone in Local Dimensions Three and Four*, https://hexagonmath.org/2612.05987v1.

The three factors have complex dimension three. In computational coordinates we use the
product topology for orbit closure. The homeomorphism `vectorize` gives the Euclidean
model for the norm, distance and overlap. The distance uses the entire null cone, while
the overlap uses its intersection with the unit sphere.

Only the statements are given here. See `Solution.lean` for the proofs. The classification
of all nearest tensors, tensor powers and dimension four are outside this formalization.
-/

@[expose] public section

noncomputable section
namespace ThreeLabel.Ternary

/-- Unitary basis changes on three levels. -/
abbrev U3 := Matrix.unitaryGroup (Fin 3) ℂ

/-- Local linear transformation of a three-level system. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Three-level tensor in computational coordinates, with the product topology. -/
abbrev Tensor := Fin 3 → Fin 3 → Fin 3 → ℂ

/-- Apply three local transformations by contracting each input index. -/
def move (A B C : M3) (X : Tensor) (i j k : Fin 3) : ℂ :=
  ∑ a, ∑ b, ∑ c, A i a * B j b * C k c * X a b c

/-- Euclidean orbit closure for triples of determinant-one complex matrices. -/
def nullCone : Set Tensor :=
  {X | (0 : Tensor) ∈ closure {Y | ∃ A B C : M3,
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧ move A B C X = Y}}

/-- The forbidden coordinates, in precisely the order used by the loss estimate. -/
def Fits (X : Tensor) : Prop :=
  ∀ i j k : Fin 3, i.val + j.val + (if k = 0 then 0 else k.val + 1) < 4 → X i j k = 0

/-- A unitary basis change sends the tensor into the specified coordinate subspace. -/
def Reducible (X : Tensor) : Prop := ∃ U V W : U3, Fits (move U.val V.val W.val X)

/-- Interchange the two in-slice indices. -/
def exchange (X : Tensor) : Tensor := fun i j k => X j i k

/-- Take the first index as the next slice index. -/
def cycleLegs (X : Tensor) : Tensor := fun i j k => X k i j

/-- Either order of the two in-slice indices is permitted. -/
def Oriented (X : Tensor) : Prop := Reducible X ∨ Reducible (exchange X)

/-- Membership in the allowed subspace up to local unitaries and factor permutations. -/
def Pattern (X : Tensor) : Prop :=
  Oriented X ∨ Oriented (cycleLegs X) ∨ Oriented (cycleLegs (cycleLegs X))

/-- The unnormalized three-level diagonal tensor. -/
def diagonalTensor : Tensor := fun i j k => if i = j ∧ j = k then 1 else 0

/-- Squared Frobenius norm in computational coordinates. -/
def energy (X : Tensor) : ℝ := ∑ i, ∑ j, ∑ k, ‖X i j k‖ ^ 2

/-- The 27 amplitudes with the Frobenius norm. -/
abbrev Frobenius := EuclideanSpace ℂ (Fin 3 × Fin 3 × Fin 3)

/-- Coordinatewise convergence in the orbit argument is Euclidean convergence. -/
def vectorize : Tensor ≃ₜ Frobenius where
  toFun X := WithLp.toLp 2 (fun p => X p.1 p.2.1 p.2.2)
  invFun Y i j k := Y (i, j, k)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    exact PiLp.continuous_apply 2 _ (i, j, k)

/-- The null cone in the same Euclidean space as the diagonal tensor. -/
def frobeniusCone : Set Frobenius := vectorize '' nullCone

/-- The normalized three-level GHZ vector. -/
def ghz : Frobenius := (Real.sqrt 3 : ℂ)⁻¹ • vectorize diagonalTensor

/-- Delete the constant component on the binary cube, retaining the singleton. -/
def nearest : Tensor := fun i j k =>
  diagonalTensor i j k -
    if i ≠ Fin.last 2 ∧ j ≠ Fin.last 2 ∧ k ≠ Fin.last 2 then 1 / 4 else 0

end ThreeLabel.Ternary
end

namespace GHZ
open ThreeLabel.Ternary
open scoped InnerProductSpace

/-- Lemma 2. The null cone consists of the six possible orientations of one support
pattern under local unitary transformations. -/
theorem support_reduction (X : Tensor) : X ∈ nullCone ↔ Pattern X := by
  sorry

/-- Theorem 1. The displayed candidate R₃ is in the null cone. -/
theorem nearest_mem : nearest ∈ nullCone := by
  sorry

/-- Theorem 1. The squared Frobenius error of R₃ is one half. -/
theorem nearest_error : energy (diagonalTensor - nearest) = 1 / 2 := by
  sorry

/-- Theorem 1. The squared distance from the unnormalized diagonal D₃ is one half. -/
theorem distance_exact :
    Metric.infDist (vectorize diagonalTensor) frobeniusCone ^ 2 = 1 / 2 := by
  sorry

/-- Theorem 1. The squared distance from the unit GHZ vector is one sixth. -/
theorem normalized_distance_exact : Metric.infDist ghz frobeniusCone ^ 2 = 1 / 6 := by
  sorry

/-- The GHZ vector has unit norm. -/
theorem norm_ghz : ‖ghz‖ = 1 := by
  sorry

/-- Theorem 1. Every unit null tensor has squared overlap at most five sixths. -/
theorem fidelity_upper {Y : Frobenius} (hy : Y ∈ frobeniusCone) (hu : ‖Y‖ = 1) :
    ‖⟪ghz, Y⟫_ℂ‖ ^ 2 ≤ 5 / 6 := by
  sorry

/-- Theorem 1. Some unit null tensor attains squared overlap five sixths. -/
theorem fidelity_attained :
    ∃ Y ∈ frobeniusCone, ‖Y‖ = 1 ∧ ‖⟪ghz, Y⟫_ℂ‖ ^ 2 = 5 / 6 := by
  sorry

end GHZ
