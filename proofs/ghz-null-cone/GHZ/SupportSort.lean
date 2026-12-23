/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportPerm
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Sort the three lists of weights together with their respective bases. -/

@[expose] public section

namespace ThreeLabel.Ternary
open Matrix
noncomputable section

/-- The unitary matrix whose row i reads coordinate σ(i). -/
def reorder (σ : Equiv.Perm (Fin 3)) : U3 :=
  ⟨σ.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_permMatrix,
      ← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩

/-- Reindex the three input legs independently. -/
theorem reorder_move (σ τ ρ : Equiv.Perm (Fin 3)) (X : Tensor) (i j k : Fin 3) :
    move (reorder σ).val (reorder τ).val (reorder ρ).val X i j k = X (σ i) (τ j) (ρ k) := by
  have read (p : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) (l : Fin 3) :
      (∑ a, (reorder p) l a * x a) = x (p l) :=
    congrFun (permMatrix_mulVec p (v := x)) l
  have expand :
      move (reorder σ).val (reorder τ).val (reorder ρ).val X i j k =
        ∑ a, (reorder σ) i a * (∑ b, (reorder τ) j b * (∑ c, (reorder ρ) k c * X a b c)) := by
    simp only [move, Finset.mul_sum, mul_assoc]
  rw [expand, read σ, read τ, read ρ]

/-- Each support weight survives sorting. -/
theorem order_support {X : Tensor} {a b c : Fin 3 → ℝ}
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hc : ∑ i, c i = 0)
    (h : Supported X a b c) :
    ∃ (U V W : U3) (d e f : Fin 3 → ℝ), Ordered d ∧ Ordered e ∧ Ordered f ∧
      Supported (move U.val V.val W.val X) d e f := by
  have ordered (x : Fin 3 → ℝ) (hx : ∑ i, x i = 0) : Ordered (x ∘ Tuple.sort x) :=
    ⟨Tuple.monotone_sort x, (Equiv.sum_comp (Tuple.sort x) x).trans hx⟩
  refine ⟨reorder (Tuple.sort a), reorder (Tuple.sort b), reorder (Tuple.sort c),
    _, _, _, ordered a ha, ordered b hb, ordered c hc, ?_⟩
  intro i j k hne
  rw [reorder_move] at hne
  exact h _ _ _ hne

end
end ThreeLabel.Ternary
