/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BinarySlices

/-! The discarded coordinates force the weighted binary estimate. -/

@[expose] public section

namespace ThreeLabel.Binary
noncomputable section

/-- A mask of coordinates vanishing on the approximant contributes its full
diagonal mass to the squared error. Parseval bounds every mask at once. -/
private theorem discarded_le (α : ℂ) (Y : Cube) (U V W : Leg)
    (mask : Bool → Bool → Bool → Bool)
    (zero : ∀ i j k, mask i j k → coords U V W Y i j k = 0) :
    (∑ i, ∑ j, ∑ k, if mask i j k then cell α U V W i j k else 0) ≤
      dist (α • low + high) Y ^ 2 := by
  rw [dist_eq_norm_sub, ← parseval U V W]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i hk
    rw [coords_sub, zero i j k hk, sub_zero, coords_diag]
    exact le_rfl
  · exact sq_nonneg _

/-- A dominant weight discards the corresponding lower slice, including ties.
Otherwise the four cells with at most one upper label must vanish. -/
theorem support_loss : SupportLoss positive low high := by
  intro α Y hY
  obtain ⟨U, V, W, a, b, c, ha, hb, hc, h⟩ := hY
  have bound := discarded_le α Y U V W
  by_cases ha₀ : b + c ≤ a
  · refine Or.inl ⟨U, ?_⟩
    rw [← low_slice α U V W]
    have zero (i j k : Bool) (hi : (!i) = true) : coords U V W Y i j k = 0 := by
      apply h
      simp at hi
      subst i
      cases j <;> cases k <;> simp [signed] <;> linarith
    simpa [Fintype.sum_bool, add_assoc, add_comm, add_left_comm] using bound (fun i _ _ => !i) zero
  by_cases hb₀ : a + c ≤ b
  · refine Or.inl ⟨V, ?_⟩
    rw [← low_slice α V U W]
    have zero (i j k : Bool) (hj : (!j) = true) : coords U V W Y i j k = 0 := by
      apply h
      simp at hj
      subst j
      cases i <;> cases k <;> simp [signed] <;> linarith
    simpa [Fintype.sum_bool, swap12 α V U W, add_assoc, add_comm, add_left_comm] using
      bound (fun _ j _ => !j) zero
  by_cases hc₀ : a + b ≤ c
  · refine Or.inl ⟨W, ?_⟩
    rw [← low_slice α W V U]
    have zero (i j k : Bool) (hk : (!k) = true) : coords U V W Y i j k = 0 := by
      apply h
      simp at hk
      subst k
      cases i <;> cases j <;> simp [signed] <;> linarith
    simpa [Fintype.sum_bool, swap13 α W V U, add_assoc, add_comm, add_left_comm] using
      bound (fun _ _ k => !k) zero
  refine Or.inr ⟨U, V, W, ?_⟩
  let lower (i j k : Bool) := !((i && j) || (i && k) || (j && k))
  have zero (i j k : Bool) (hl : lower i j k) : coords U V W Y i j k = 0 := by
    apply h
    cases i <;> cases j <;> cases k <;> simp [lower, signed] at hl ⊢ <;> linarith
  simpa [Fintype.sum_bool, lower, cell, Leg.left, Leg.right, add_assoc, add_comm,
    add_left_comm] using bound lower zero

/-- The weighted binary distance bound for the strict support set. -/
theorem positive_estimate : BinaryEstimate positive low high :=
  binary_of_support positive_nonempty support_loss

end
end ThreeLabel.Binary
