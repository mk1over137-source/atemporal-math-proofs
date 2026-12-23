/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BinaryBridge

/-! Final conditional chain from the binary support disjunction, including small retained mass. -/

@[expose] public section

open scoped InnerProductSpace

namespace ThreeLabel
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The distinguished slice is always available. Only its large-mass branch
requires recovering a complementary block. All geometry remains explicit. -/
theorem conditional_loss {p loss : ℝ} (slice : 1 - p ≤ loss)
    (block : 1 / 2 < p → ∃ (N : Set H) (e f X : H) (r q w t S : ℝ),
      N.Nonempty ∧ Binary.SupportLoss N e f ∧ ‖e‖ = 1 ∧ ‖X‖ = 1 ∧
      ProductPair ‖⟪X, e⟫_ℂ‖ ‖⟪X, f⟫_ℂ‖ ∧ ‖⟪X, f⟫_ℂ‖ ≤ ‖⟪X, e⟫_ℂ‖ ∧
      r ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      t = r * q * w ∧ S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + w ^ 2)) = 1 ∧
      p = S * ‖1 + (t : ℂ) * (⟪X, e⟫_ℂ + ⟪X, f⟫_ℂ)‖ ^ 2 ∧
      1 - p + S * Metric.infDist (e + f - (t : ℂ) • X) N ^ 2 ≤ loss) :
    1 / 2 ≤ loss := by
  by_cases hp : 1 / 2 < p
  · obtain ⟨N, e, f, X, r, q, w, t, S, ne, hs, he, hX, pair, ord,
      hr, hq, hw, ht, hS, hp', hL⟩ := block hp
    exact metric_loss (Binary.binary_of_support ne hs) he hX pair ord hr hq hw ht hS hp' hL
  · linarith only [hp, slice]

end
end ThreeLabel
