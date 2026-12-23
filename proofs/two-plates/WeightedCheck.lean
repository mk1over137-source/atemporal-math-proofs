-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTheorem

@[expose] public section

/-! # Independent statement check for Theorem 1

The statement uses finite arrays of shell parameters and the two real profiles.
All predicates, the energy, and the extended infimum are written out here.
The proof checks the bundled theorem against this type by definitional equality.
-/

noncomputable section
namespace Weighted

open Metric MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace

/-- The two comparisons, ordered attainment at finite values, and uniqueness modulo
constants for all centers in the inner ball. Use zero shells for the constant density. -/
theorem obstacle_explicit {n k : ℕ} (a R : Fin k → ℝ) (L U : ℝ → ℝ)
    (K : ℝ≥0) (s B b r t : ℝ) (p q e : Space n)
    (ha : ∀ i, 0 ≤ a i) (hR : ∀ i, 0 < R i) (hB : 0 < B)
    (hb : b ≤ B) (hbR : ∀ i, b ≤ R i)
    (hL : LipschitzWith K L) (hU : LipschitzWith K U) (hd : Antitone L) (hu : Monotone U)
    (bL : ∀ z, L z ∈ Icc 0 s) (bU : ∀ z, U z ∈ Icc 0 s)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    let Ω := ball (0 : Space n) B
    let w := Ω.indicator fun x => Real.exp (-(∑ i, a i / 2 * (max 0 (‖x‖ - R i)) ^ 2))
    let graph := fun (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) =>
      AEStronglyMeasurable u volume ∧
      MemLp u 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
        (∫ x in Ω, (v x - u x) ^ 2) ≤ ε ∧ (∫ x in Ω, ‖fderiv ℝ v x - G x‖ ^ 2) ≤ ε
    let feasible := fun (x y : Space n) (u : Space n → ℝ) =>
      ∀ᵐ z, ‖z‖ < B → L ‖z - x‖ ≤ u z ∧ u z ≤ U ‖z - y‖
    let E := fun G : Space n → Space n →L[ℝ] ℝ =>
      ENNReal.ofReal (∫ x, w x * ‖G x‖ ^ 2)
    let value := fun x y : Space n =>
      ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ)
        (_ : graph u G) (_ : feasible x y u), E G
    let minimizes := fun x y u G => graph u G ∧ feasible x y u ∧ E G = value x y
    let aligned := fun (x y : Space n) (u : Space n → ℝ) =>
      ∀ (ρ τ : ℝ) (d : Space n), ‖d‖ = 1 → ρ ∈ Icc 0 b → τ ∈ Icc 0 b →
        x = ρ • d → y = (-τ) • d → ∀ c ∈ Icc (-τ) ρ, ∀ z z' : Space n,
          ‖z - c • d‖ = ‖z' - c • d‖ → ⟪z', d⟫_ℝ ≤ ⟪z, d⟫_ℝ → u z' ≤ u z
    value (r • e) ((-t) • e) ≤ value (‖p‖ • e) ((-‖q‖) • e) ∧
    value (‖p‖ • e) ((-‖q‖) • e) ≤ value p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → value x y ≠ ⊤ →
      ∃ u, (LipschitzWith K u ∧ ∀ z, u z ∈ Icc 0 s) ∧ aligned x y u ∧
        minimizes x y u (fderiv ℝ u)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → ∀ u v G H,
      minimizes x y u G → minimizes x y v H → ∃ c : ℝ, ∀ᵐ z, ‖z‖ < B → u z - v z = c) :=
  Shells.obstacle (ι := Fin k) ⟨a, R, ha, hR⟩ ⟨s, K, L, U, hL, hU, hd, hu, bL, bU⟩
    hB hb hbR he hp hq hr ht

end Weighted
