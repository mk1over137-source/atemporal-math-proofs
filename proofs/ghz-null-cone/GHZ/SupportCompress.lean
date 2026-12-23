/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportZero
public import GHZ.SupportBinary
public import GHZ.SupportSort

/-! Concentrate the nonzero exceptional slice, keeping track of the remaining weights. -/

@[expose] public section

namespace ThreeLabel.Ternary

variable {X : Tensor} {a b c : Fin 3 → ℝ}

/-- Rotating rows i and l preserves strict support if both receive the larger weight. -/
private theorem raise_row {i l : Fin 3} {U : U3} (hp : Plane U i l)
    (ha : a i ≤ a l) (hs : Supported X a b c) :
    Supported (move U.val 1 1 X) (Function.update a i (a l)) b c := by
  intro p j k h
  rw [move_first] at h
  have high (he : p = i ∨ p = l) : 0 < a l + b j + c k := by
    by_contra! hn
    have h₁ : X i j k = 0 := by
      by_contra ne
      linarith only [hs i j k ne, ha, hn]
    have h₂ : X l j k = 0 := by
      by_contra ne
      exact hn.not_gt (hs l j k ne)
    have vanish := hp.2 (fun t => X t j k) h₁ h₂
    exact h (he.elim (fun e => e.symm ▸ vanish.1) (fun e => e.symm ▸ vanish.2))
  by_cases hi : p = i
  · rw [hi, Function.update_self]
    exact high (.inl hi)
  rw [Function.update_of_ne hi]
  by_cases hl : p = l
  · rw [hl]
    exact high (.inr hl)
  rw [hp.1 _ p hi hl] at h
  exact hs p j k h

/-- Clear the exceptional entry of row i while preserving strict support. -/
private theorem clear_row {i l : Fin 3} (hil : i ≠ l) (ha : a i ≤ a l)
    (hs : Supported X a b c) :
    ∃ U : U3, Plane U i l ∧ move U.val 1 1 X i 2 0 = 0 ∧
      Supported (move U.val 1 1 X) (Function.update a i (a l)) b c := by
  obtain ⟨U, hp, hu⟩ := clear_plane hil (X i 2 0) (X l 2 0)
  refine ⟨U, hp, ?_, raise_row hp ha hs⟩
  rw [move_first]
  exact hu _ rfl rfl

/-- Rotating the first leg preserves an empty column. -/
private theorem empty_column (U : M3) (hz : ∀ i j, j ≠ 2 → X i j 0 = 0) :
    ∀ i j, j ≠ 2 → move U 1 1 X i j 0 = 0 := by
  intro i j hj
  rw [move_first]
  exact Finset.sum_eq_zero fun l _ => by rw [hz l j hj, mul_zero]

/-- After clearing the first two rows, only the last cell of the first slice can survive. -/
private theorem corner_only (hz : ∀ i j, j ≠ 2 → X i j 0 = 0)
    (h₀ : X 0 2 0 = 0) (h₁ : X 1 2 0 = 0) :
    ∀ i j, i ≠ 2 ∨ j ≠ 2 → X i j 0 = 0 := by
  intro i j h
  rcases eq_or_ne j 2 with rfl | hj
  · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> assumption
  exact hz i j hj

/-- Rotate rows one and two after the exceptional entry of row zero has been cleared. -/
private theorem clear_tail (ha : a 1 ≤ a 2) (hs : Supported X a b c)
    (hz : ∀ i j, j ≠ 2 → X i j 0 = 0) (h₀ : X 0 2 0 = 0) :
    ∃ U : U3, Supported (move U.val 1 1 X) (Function.update a 1 (a 2)) b c ∧
      ∀ i j, i ≠ 2 ∨ j ≠ 2 → move U.val 1 1 X i j 0 = 0 := by
  obtain ⟨U, hp, hu, hY⟩ := clear_row (by decide : (1 : Fin 3) ≠ 2) ha hs
  refine ⟨U, hY, corner_only (empty_column U.val hz) ?_ hu⟩
  rw [move_first, hp.1 _ 0 (by decide) (by decide)]
  exact h₀

/-- Delete position p, shifting later weights forward while leaving row two at full weight. -/
private def delete_weight (a : Fin 3 → ℝ) (p : Fin 3) : Fin 3 → ℝ :=
  if p = 2 then a else if p = 1 then Function.update a 1 (a 2)
  else Function.update (Function.update a 0 (a 1)) 1 (a 2)

/-- Start clearing at the least occupied row p. The two remaining weights are
exactly the original list with p deleted, without any additional permutation. -/
private theorem compress_column (ha : a 0 ≤ a 1) (ha' : a 1 ≤ a 2) (hs : Supported X a b c)
    (hz : ∀ i j, j ≠ 2 → X i j 0 = 0) (hx : ∃ i, X i 2 0 ≠ 0) :
    ∃ (U : U3) (p : Fin 3), X p 2 0 ≠ 0 ∧ delete_weight a p 0 ≤ delete_weight a p 1 ∧
      Supported (move U.val 1 1 X) (delete_weight a p) b c ∧
      ∀ i j, i ≠ 2 ∨ j ≠ 2 → move U.val 1 1 X i j 0 = 0 := by
  by_cases h₀ : X 0 2 0 = 0
  · by_cases h₁ : X 1 2 0 = 0
    · have h₂ : X 2 2 0 ≠ 0 := by
        obtain ⟨i, hi⟩ := hx
        fin_cases i
        · exact (hi h₀).elim
        · exact (hi h₁).elim
        · exact hi
      refine ⟨1, 2, h₂, ha, ?_⟩
      rw [show move (1 : U3).val 1 1 X = X from move_one X]
      exact ⟨hs, corner_only hz h₀ h₁⟩
    obtain ⟨U, hu, hclear⟩ := clear_tail ha' hs hz h₀
    exact ⟨U, 1, h₁, ha.trans ha', hu, hclear⟩
  obtain ⟨U, _, hu, hY⟩ := clear_row (by decide : (0 : Fin 3) ≠ 1) ha hs
  obtain ⟨V, hv, hclear⟩ :=
    clear_tail (a := Function.update a 0 (a 1)) ha' hY (empty_column U.val hz) hu
  simp only [move_mul, one_mul] at hv hclear
  exact ⟨V * U, 0, h₀, ha', hv, hclear⟩

/-- Sort the weights without moving the exceptional column or the exceptional slice. -/
private theorem order_slice (a b c : Fin 3 → ℝ) :
    ∃ σ τ ρ : Equiv.Perm (Fin 3), τ 2 = 2 ∧ ρ 0 = 0 ∧
      a (σ 0) ≤ a (σ 1) ∧ a (σ 1) ≤ a (σ 2) ∧
      b (τ 0) ≤ b (τ 1) ∧ c (ρ 1) ≤ c (ρ 2) := by
  obtain ⟨τ, hτ, hb⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 2 = 2 ∧ b (τ 0) ≤ b (τ 1) := by
    rcases le_total (b 0) (b 1) with h | h
    · exact ⟨Equiv.refl _, rfl, h⟩
    · exact ⟨Equiv.swap 0 1, by decide, by simpa using h⟩
  obtain ⟨ρ, hρ, hc⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = 0 ∧ c (ρ 1) ≤ c (ρ 2) := by
    rcases le_total (c 1) (c 2) with h | h
    · exact ⟨Equiv.refl _, rfl, h⟩
    · exact ⟨Equiv.swap 1 2, by decide, by simpa using h⟩
  exact ⟨Tuple.sort a, τ, ρ, hτ, hρ, Tuple.monotone_sort a (by decide : (0 : Fin 3) ≤ 1),
    Tuple.monotone_sort a (by decide : (1 : Fin 3) ≤ 2), hb, hc⟩

/-- The two retained rows and the removed row account for the full sum. -/
private theorem delete_sum (d : Fin 3 → ℝ) (p : Fin 3) :
    delete_weight d p 0 + delete_weight d p 1 + d p = d 0 + d 1 + d 2 := by
  fin_cases p
  · change d 1 + d 2 + d 0 = _
    ring
  · change d 0 + d 2 + d 1 = _
    ring
  · rfl

/-- Compress a slice supported on a single column. For a nonempty slice, remove
a triple of strictly positive weight and use the resulting negative binary total. -/
theorem compress_slice (ht : (∑ i, a i) + (∑ i, b i) + (∑ i, c i) ≤ 0)
    (hs : Supported X a b c) (hz : ∀ i j, j ≠ 2 → X i j 0 = 0) : Reducible X := by
  by_cases hx : ∃ i, X i 2 0 ≠ 0
  · obtain ⟨σ, τ, ρ, hτ, hρ, ha, ha', hb, hc⟩ := order_slice a b c
    let Y := move (reorder σ).val (reorder τ).val (reorder ρ).val X
    have sy : Supported Y (a ∘ σ) (b ∘ τ) (c ∘ ρ) := by
      intro i j k h
      unfold Y at h
      rw [reorder_move] at h
      exact hs _ _ _ h
    have zy : ∀ i j, j ≠ 2 → Y i j 0 = 0 := by
      intro i j hj
      unfold Y
      rw [reorder_move, hρ]
      exact hz _ _ (fun e => hj (τ.injective (e.trans hτ.symm)))
    have xy : ∃ i, Y i 2 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := hx
      exact ⟨σ.symm i, by simpa [Y, reorder_move, hτ, hρ] using hi⟩
    obtain ⟨U, p, hp, hd, hs', hz'⟩ :=
      compress_column (a := a ∘ σ) ha ha' sy zy xy
    have hn : delete_weight (a ∘ σ) p 0 + delete_weight (a ∘ σ) p 1 +
        (b ∘ τ) 0 + (b ∘ τ) 1 + (c ∘ ρ) 1 + (c ∘ ρ) 2 < 0 := by
      rw [← Equiv.sum_comp σ a, ← Equiv.sum_comp τ b, ← Equiv.sum_comp ρ c] at ht
      norm_num [Fin.sum_univ_succ] at ht
      linarith! only [delete_sum (a ∘ σ) p, ht, sy p 2 0 hp]
    apply reducible_move (reorder σ) (reorder τ) (reorder ρ)
    apply reducible_move U 1 1
    rcases binary_reduce hd (b := b ∘ τ) (c := c ∘ ρ) hb hc hn.le
      (fun i j k _ _ _ => hs' i j k) hz' with ⟨P, _, h⟩ | ⟨P, _, h⟩
    · exact ⟨P, 1, 1, h⟩
    · exact ⟨1, P, 1, h⟩
  apply compress_zero
  intro i j
  rcases eq_or_ne j 2 with rfl | hj
  · exact Classical.byContradiction fun h => hx ⟨i, h⟩
  exact hz i j hj

end ThreeLabel.Ternary
