/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportAction

/-! The first slice and four other cells describe the forbidden side of the pattern. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- Check the forbidden coordinates slice by slice. -/
theorem fits_cells {X : Tensor} (hz : ∀ i j, i ≠ 2 ∨ j ≠ 2 → X i j 0 = 0)
    (h001 : X 0 0 1 = 0) (h011 : X 0 1 1 = 0)
    (h101 : X 1 0 1 = 0) (h002 : X 0 0 2 = 0) : Fits X := by
  intro i j k h
  by_cases hk : k = 0
  · subst k
    exact hz i j (by simp at h; omega)
  have cells : (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 0 ∧ k = 2) := by
    rw [ite_eq_right hk] at h
    omega
  rcases cells with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> assumption

end ThreeLabel.Ternary
