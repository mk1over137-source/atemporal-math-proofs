/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockDistance
public import GHZ.BinaryArithmetic

/-! The remaining binary geometry as a precise hypothesis. -/

@[expose] public section

namespace ThreeLabel.Binary

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Either an entire slice or the four coordinates with at most one upper label
are discarded in a witnessing orthonormal basis. Only the corresponding lower
bound on squared distance is needed. -/
def SupportLoss (N : Set H) (e f : H) : Prop :=
  ∀ (α : ℂ) (Y : H), Y ∈ N →
    (∃ U : Leg, ‖α‖ ^ 2 * ‖U.x‖ ^ 2 + ‖U.z‖ ^ 2 ≤ dist (α • e + f) Y ^ 2) ∨
    (∃ U V W : Leg,
      entry α U.x U.y V.x V.y W.x W.y +
      entry α U.z U.w V.x V.y W.x W.y +
      entry α U.x U.y V.z V.w W.x W.y +
      entry α U.x U.y V.x V.y W.z W.w ≤ dist (α • e + f) Y ^ 2)

/-- Passing from the binary support alternatives to the exact input used in
the metric estimate. No minimizer or closedness hypothesis is required. -/
theorem binary_of_support {N : Set H} {e f : H} (hne : N.Nonempty)
    (hs : SupportLoss N e f) : BinaryEstimate N e f := by
  intro α
  apply (Metric.le_infDist hne).mpr
  intro Y hY
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [div_pow, Real.sq_sqrt (by positivity)]
  rcases hs α Y hY with ⟨U, h⟩ | ⟨U, V, W, h⟩
  · refine (whole_slice ‖α‖).trans (le_trans ?_ h)
    calc
      min 1 (‖α‖ ^ 2) = min 1 (‖α‖ ^ 2) * (‖U.x‖ ^ 2 + ‖U.z‖ ^ 2) := by rw [U.total, mul_one]
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq (one_mul _))
  · exact (four_entries α U V W).trans h

end

end ThreeLabel.Binary
