/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.Ratios
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! The determinant-one orbit and support conditions for the three-level problem. -/

@[expose] public section

namespace ThreeLabel.Ternary
noncomputable section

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

/-- The support lies in the open half-space defined by these three lists. -/
def Supported (X : Tensor) (a b c : Fin 3 → ℝ) : Prop :=
  ∀ i j k, X i j k ≠ 0 → 0 < a i + b j + c k

/-- A list of weights in increasing order with sum zero. -/
def Ordered (a : Fin 3 → ℝ) : Prop := Monotone a ∧ ∑ i, a i = 0

/-- A two-row unitary fixes the other row and preserves simultaneous zeros. -/
def Plane (U : U3) (i j : Fin 3) : Prop :=
  (∀ (x : Fin 3 → ℂ) (k : Fin 3), k ≠ i → k ≠ j → (∑ l, U k l * x l) = x k) ∧
  (∀ x : Fin 3 → ℂ, x i = 0 → x j = 0 →
    (∑ l, U i l * x l) = 0 ∧ (∑ l, U j l * x l) = 0)

end
end ThreeLabel.Ternary
