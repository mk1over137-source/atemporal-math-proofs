/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BinaryCoords

/-! Binary tensors with support certified by sorted centered real weights. -/

@[expose] public section

namespace ThreeLabel.Binary
noncomputable section

/-- Centered weights on one binary leg, in increasing order for nonnegative input. -/
def signed (a : ℝ) (i : Bool) : ℝ := if i then a else -a

/-- Tensors supported on strictly positive weights in some binary product basis. -/
def positive : Set Cube := {Y | ∃ (U V W : Leg) (a b c : ℝ),
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ i j k,
    signed a i + signed b j + signed c k ≤ 0 → coords U V W Y i j k = 0}

/-- Squared modulus of one rotated coordinate of the weighted diagonal. -/
def cell (α : ℂ) (U V W : Leg) (i j k : Bool) : ℝ :=
  entry α (U.left i) (U.right i) (V.left j) (V.right j) (W.left k) (W.right k)

/-- The mass of the first lower slice depends only on its own basis change. -/
theorem low_slice (α : ℂ) (U V W : Leg) :
    cell α U V W false false false + cell α U V W false false true +
    cell α U V W false true false + cell α U V W false true true =
      ‖α‖ ^ 2 * ‖U.x‖ ^ 2 + ‖U.z‖ ^ 2 := by
  let h (j : Bool) := W.energy (α * (U.x * V.left j)) (U.y * V.right j)
  have aux (j : Bool) :
      cell α U V W false j false + cell α U V W false j true =
        ‖α * (U.x * V.left j)‖ ^ 2 + ‖U.y * V.right j‖ ^ 2 := by
    rw [← h j]
    simp only [cell, entry, Leg.mix, Leg.left, Leg.right, Bool.false_eq_true, ite_false, ite_true]
    congr 2 <;> ring_nf
  rw [add_assoc (_ + _), aux false, aux true]
  change ‖α * (U.x * V.x)‖ ^ 2 + ‖U.y * V.y‖ ^ 2 +
    (‖α * (U.x * V.z)‖ ^ 2 + ‖U.y * V.w‖ ^ 2) = _
  simp only [norm_mul, mul_pow, U.swap₁, V.swap₁, V.swap₂]
  linear_combination (‖α‖ ^ 2 * ‖U.x‖ ^ 2 + ‖U.z‖ ^ 2) * V.total

/-- Exchange the first two legs along with their coordinates. -/
theorem swap12 (α : ℂ) (U V W : Leg) (i j k : Bool) :
    cell α U V W i j k = cell α V U W j i k := by
  unfold cell entry
  rw [mul_comm (U.left i) (V.left j), mul_comm (U.right i) (V.right j)]

/-- Exchange the outer legs along with their coordinates. -/
theorem swap13 (α : ℂ) (U V W : Leg) (i j k : Bool) :
    cell α U V W i j k = cell α W V U k j i := by
  unfold cell entry
  rw [show U.left i * V.left j * W.left k = W.left k * V.left j * U.left i by ring,
      show U.right i * V.right j * W.right k = W.right k * V.right j * U.right i by ring]

/-- Zero has empty support and witnesses nonemptiness. -/
theorem positive_nonempty : positive.Nonempty := by
  let I : Leg := ⟨1, 0, 0, 1, by simp, rfl, rfl, by simp⟩
  refine ⟨0, I, I, I, 0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
  intro i j k _
  simp [coords, second, first, Leg.mix]

end
end ThreeLabel.Binary
