/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ

/-!
# Proofs for the three-level GHZ challenge

Each statement below is proved in the `ThreeLabel.Ternary` namespace. The source modules
are `GHZ.SupportBound`, `GHZ.SupportNormalized` and `GHZ.Sharp`. The names in this file
are the eight entry points for Comparator.
-/

public section

namespace GHZ
open ThreeLabel.Ternary
open scoped InnerProductSpace

/-- Lemma 2. The null cone consists of the six possible orientations of one support
pattern under local unitary transformations. -/
theorem support_reduction (X : Tensor) : X ∈ nullCone ↔ Pattern X :=
  ThreeLabel.Ternary.support_reduction X

/-- Theorem 1. The displayed candidate R₃ is in the null cone. -/
theorem nearest_mem : nearest ∈ nullCone :=
  ThreeLabel.Ternary.nearest_mem

/-- Theorem 1. The squared Frobenius error of R₃ is one half. -/
theorem nearest_error : energy (diagonalTensor - nearest) = 1 / 2 :=
  ThreeLabel.Ternary.nearest_error

/-- Theorem 1. The squared distance from the unnormalized diagonal D₃ is one half. -/
theorem distance_exact :
    Metric.infDist (vectorize diagonalTensor) frobeniusCone ^ 2 = 1 / 2 :=
  ThreeLabel.Ternary.distance_exact

/-- Theorem 1. The squared distance from the unit GHZ vector is one sixth. -/
theorem normalized_distance_exact : Metric.infDist ghz frobeniusCone ^ 2 = 1 / 6 :=
  ThreeLabel.Ternary.normalized_distance_exact

/-- The GHZ vector has unit norm. -/
theorem norm_ghz : ‖ghz‖ = 1 :=
  ThreeLabel.Ternary.norm_ghz

/-- Theorem 1. Every unit null tensor has squared overlap at most five sixths. -/
theorem fidelity_upper {Y : Frobenius} (hy : Y ∈ frobeniusCone) (hu : ‖Y‖ = 1) :
    ‖⟪ghz, Y⟫_ℂ‖ ^ 2 ≤ 5 / 6 :=
  ThreeLabel.Ternary.fidelity_upper hy hu

/-- Theorem 1. Some unit null tensor attains squared overlap five sixths. -/
theorem fidelity_attained :
    ∃ Y ∈ frobeniusCone, ‖Y‖ = 1 ∧ ‖⟪ghz, Y⟫_ℂ‖ ^ 2 = 5 / 6 :=
  ThreeLabel.Ternary.fidelity_attained

end GHZ
