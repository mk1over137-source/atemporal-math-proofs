/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportPerm

/-! From the fixed-pattern loss estimate to the full Frobenius error. -/

@[expose] public section

namespace ThreeLabel.Ternary
noncomputable section

/-- The unnormalized three-level diagonal tensor. -/
def diagonalTensor : Tensor := fun i j k => if i = j ∧ j = k then 1 else 0

/-- Squared Frobenius norm in computational coordinates. -/
def energy (X : Tensor) : ℝ := ∑ i, ∑ j, ∑ k, ‖X i j k‖ ^ 2

/-- Cyclically permuting the indices reorders the three finite sums. -/
private theorem energy_cycle (X : Tensor) : energy (cycleLegs X) = energy X := by
  unfold energy cycleLegs
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Three successive single-leg isometries preserve the full energy. -/
theorem energy_move (U V W : U3) (X : Tensor) :
    energy (move U.val V.val W.val X) = energy X := by
  have step (A : U3) (Y : Tensor) :
      energy (move 1 1 A.val (cycleLegs Y)) = energy Y := by
    rw [← energy_cycle Y]
    simp only [energy, move_third]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => unitary_energy A (cycleLegs Y i j)
  have h : move U.val V.val W.val X =
      move 1 1 W.val (cycleLegs (move 1 1 V.val (cycleLegs (move 1 1 U.val (cycleLegs X))))) := by
    simp only [cycle_move, move_mul, one_mul, mul_one]
    rfl
  rw [h, step, step, step]

/-- On forbidden cells the entire rotated diagonal contributes to the error. -/
private theorem reducible_energy {X : Tensor} (h : Reducible X) :
    1 / 2 ≤ energy (diagonalTensor - X) := by
  obtain ⟨U, V, W, h⟩ := h
  have sub (i j k : Fin 3) :
      move U.val V.val W.val (diagonalTensor - X) i j k =
        diagEntry U V W i j k - move U.val V.val W.val X i j k := by
    simp [move, diagonalTensor, diagEntry, mul_sub, Finset.sum_sub_distrib, ite_and,
      Finset.sum_ite_irrel]
  refine (pattern_loss U V W).trans ?_
  rw [← energy_move U V W, ← energy_cycle, ← energy_cycle]
  unfold loss energy cycleLegs
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_
  by_cases hf : i.val + j.val + (if k = 0 then 0 else k.val + 1) < 4
  · rw [ite_eq_left hf, sub, h i j k hf, sub_zero]
  · rw [ite_eq_right hf]
    exact sq_nonneg _

/-- Exchanging the in-slice indices fixes the diagonal and preserves energy. -/
private theorem oriented_energy {X : Tensor} (h : Oriented X) :
    1 / 2 ≤ energy (diagonalTensor - X) := by
  rcases h with h | h
  · exact reducible_energy h
  have he : diagonalTensor - exchange X = exchange (diagonalTensor - X) := by
    funext i j k
    simp only [diagonalTensor, exchange, Pi.sub_apply]
    split_ifs <;> grind
  have h' := reducible_energy h
  rw [he] at h'
  exact h'.trans_eq (Finset.sum_comm (f := fun i j => ∑ k, ‖(diagonalTensor - X) j i k‖ ^ 2))

/-- The loss bound survives all six permutations of the three tensor factors. -/
theorem pattern_energy {X : Tensor} (h : Pattern X) :
    1 / 2 ≤ energy (diagonalTensor - X) := by
  have step (Y : Tensor) : energy (diagonalTensor - cycleLegs Y) =
      energy (diagonalTensor - Y) := by
    rw [← energy_cycle (diagonalTensor - Y)]
    congr 1
    funext i j k
    simp only [diagonalTensor, cycleLegs, Pi.sub_apply]
    split_ifs <;> grind
  rcases h with h | h | h
  · exact oriented_energy h
  · exact (oriented_energy h).trans_eq (step X)
  · exact (oriented_energy h).trans_eq ((step (cycleLegs X)).trans (step X))

end
end ThreeLabel.Ternary
