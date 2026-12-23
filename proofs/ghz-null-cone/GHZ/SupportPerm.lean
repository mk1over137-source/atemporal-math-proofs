/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportAction

/-! Six permutations of the tensor factors, separated into three choices of slice axis. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- Interchange the two in-slice indices. -/
def exchange (X : Tensor) : Tensor := fun i j k => X j i k

/-- Take the first index as the next slice index. -/
def cycleLegs (X : Tensor) : Tensor := fun i j k => X k i j

/-- Either order of the two in-slice indices is permitted. -/
def Oriented (X : Tensor) : Prop := Reducible X ∨ Reducible (exchange X)

/-- Membership in the allowed subspace up to local unitaries and factor permutations. -/
def Pattern (X : Tensor) : Prop :=
  Oriented X ∨ Oriented (cycleLegs X) ∨ Oriented (cycleLegs (cycleLegs X))

/-- Swapping tensor factors interchanges the two local transformations. -/
theorem exchange_move (A B C : M3) (X : Tensor) :
    exchange (move A B C X) = move B A C (exchange X) := by
  funext i j k
  simp only [exchange, move]
  rw [Finset.sum_comm]
  simp only [mul_comm (A j _) (B i _)]

/-- Cycling the factors also cycles their local transformations. -/
theorem cycle_move (A B C : M3) (X : Tensor) :
    cycleLegs (move A B C X) = move B C A (cycleLegs X) := by
  funext i j k
  simp only [cycleLegs, move]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm (A k _)]

/-- Remove a preliminary change of basis in either ordering of a slice. -/
theorem oriented_move (U V W : U3) {X : Tensor}
    (h : Oriented (move U.val V.val W.val X)) : Oriented X := by
  rcases h with h | h
  · exact Or.inl (reducible_move U V W h)
  · rw [exchange_move] at h
    exact Or.inr (reducible_move V U W h)

/-- Preliminary local unitaries are absorbed by the final basis changes. -/
theorem pattern_move (U V W : U3) {X : Tensor}
    (h : Pattern (move U.val V.val W.val X)) : Pattern X := by
  rcases h with h | h | h
  · exact Or.inl (oriented_move U V W h)
  · rw [cycle_move] at h
    exact Or.inr (Or.inl (oriented_move V W U h))
  · rw [cycle_move, cycle_move] at h
    exact Or.inr (Or.inr (oriented_move W U V h))

end ThreeLabel.Ternary
