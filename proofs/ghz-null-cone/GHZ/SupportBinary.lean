/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportCells
public import GHZ.SupportPlane

/-! Reduction of the binary block by clearing at most one additional coordinate. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- Clear two target cells when they already vanish or one entire pair vanishes. -/
private theorem clear_two (x y : Fin 3 → ℂ)
    (h : (x 0 = 0 ∧ x 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 0) ∨ (x 0 = 0 ∧ y 0 = 0)) :
    ∃ U : U3, Plane U 0 1 ∧ (∑ l, U 0 l * x l) = 0 ∧ (∑ l, U 0 l * y l) = 0 := by
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · obtain ⟨U, p, hu⟩ := clear_plane (show (0 : Fin 3) ≠ 1 by decide) (y 0) (y 1)
    exact ⟨U, p, (p.2 x h₀ h₁).1, hu y rfl rfl⟩
  · obtain ⟨U, p, hu⟩ := clear_plane (show (0 : Fin 3) ≠ 1 by decide) (x 0) (x 1)
    exact ⟨U, p, hu x rfl rfl, (p.2 y h₀ h₁).1⟩
  · obtain ⟨U, _, p, _, hu⟩ :=
      mix_plane (show (0 : Fin 3) ≠ 1 by decide) 1 0 (Or.inl one_ne_zero)
    exact ⟨U, p, by simp [hu, h₀], by simp [hu, h₁]⟩

/-- When the first binary column of slice 1 vanishes, rotate its two rows. -/
private theorem rotate_rows {X : Tensor} (hz : ∀ i j, i ≠ 2 ∨ j ≠ 2 → X i j 0 = 0)
    (h₀ : X 0 0 1 = 0) (h₁ : X 1 0 1 = 0)
    (h : (X 0 1 1 = 0 ∧ X 1 1 1 = 0) ∨ (X 0 0 2 = 0 ∧ X 1 0 2 = 0) ∨
      (X 0 1 1 = 0 ∧ X 0 0 2 = 0)) :
    ∃ U : U3, Plane U 0 1 ∧ Fits (move U.val 1 1 X) := by
  obtain ⟨U, p, hx, hy⟩ := clear_two (fun l => X l 1 1) (fun l => X l 0 2) h
  have pair := p.2 (fun l => X l 0 1) h₀ h₁
  refine ⟨U, p, ?_⟩
  apply fits_cells
  · intro i j hij
    rw [move_first]
    have hp := p.2 (fun l => X l j 0) (hz 0 j (Or.inl (by decide)))
      (hz 1 j (Or.inl (by decide)))
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact (p.1 (fun l => X l j 0) 2 (by decide) (by decide)).trans (hz 2 j hij)
  all_goals rw [move_first]
  · exact pair.1
  · exact hx
  · exact pair.2
  · exact hy

/-- Rotate the first two columns if the opposite binary row vanishes. -/
private theorem rotate_columns {X : Tensor} (hz : ∀ i j, i ≠ 2 ∨ j ≠ 2 → X i j 0 = 0)
    (h₀ : X 0 0 1 = 0) (h₁ : X 0 1 1 = 0)
    (h₂ : X 0 0 2 = 0) (h₃ : X 0 1 2 = 0) :
    ∃ V : U3, Plane V 0 1 ∧ Fits (move 1 V.val 1 X) := by
  obtain ⟨V, p, hv⟩ := clear_plane (show (0 : Fin 3) ≠ 1 by decide) (X 1 0 1) (X 1 1 1)
  have pair := p.2 (fun l => X 0 l 1) h₀ h₁
  refine ⟨V, p, ?_⟩
  apply fits_cells
  · intro i j hij
    rw [move_second]
    have hp := p.2 (fun l => X i l 0) (hz i 0 (Or.inr (by decide)))
      (hz i 1 (Or.inr (by decide)))
    fin_cases j
    · exact hp.1
    · exact hp.2
    · exact (p.1 (fun l => X i l 0) 2 (by decide) (by decide)).trans (hz i 2 hij)
  all_goals rw [move_second]
  · exact pair.1
  · exact pair.2
  · exact hv (fun l => X 1 l 1) rfl rfl
  · exact (p.2 (fun l => X 0 l 2) h₂ h₃).1

/-- Opposite corners have nonpositive combined weight. If a neighbor of the low
corner has positive weight, the whole opposite face must vanish. -/
theorem binary_reduce {X : Tensor} {a b c : Fin 3 → ℝ}
    (ha : a 0 ≤ a 1) (hb : b 0 ≤ b 1) (hc : c 1 ≤ c 2)
    (hn : a 0 + a 1 + b 0 + b 1 + c 1 + c 2 ≤ 0)
    (hs : ∀ i j k, i ≠ 2 → j ≠ 2 → k ≠ 0 → X i j k ≠ 0 → 0 < a i + b j + c k)
    (hz : ∀ i j, i ≠ 2 ∨ j ≠ 2 → X i j 0 = 0) :
    (∃ U : U3, Plane U 0 1 ∧ Fits (move U.val 1 1 X)) ∨
      (∃ V : U3, Plane V 0 1 ∧ Fits (move 1 V.val 1 X)) := by
  have vanish (i j k : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) (hk : k ≠ 0)
      (h : a i + b j + c k ≤ 0) : X i j k = 0 :=
    Classical.byContradiction fun hne => (hs i j k hi hj hk hne).not_ge h
  by_cases h : 0 < a 1 + b 0 + c 1
  · right
    apply rotate_columns hz
    all_goals apply vanish <;> first | decide | linarith
  left
  apply rotate_rows hz
  · apply vanish <;> first | decide | linarith
  · apply vanish <;> first | decide | linarith
  by_cases hl : 0 < a 0 + b 0 + c 2
  · left
    constructor <;> apply vanish <;> first | decide | linarith
  right
  by_cases hm : 0 < a 0 + b 1 + c 1
  · left
    constructor <;> apply vanish <;> first | decide | linarith
  · right
    constructor <;> apply vanish <;> first | decide | linarith

end ThreeLabel.Ternary
