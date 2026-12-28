-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

/-!
# Definitions

These are the definitions of `Challenge.lean`, word for word.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LogGas1D

/-! ## Definitions -/

section general

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {N : ℕ}

/-- The interaction energy `∑ i < j, -log (dist (x i) (x j))`, one term for every pair. In Lean
`log 0 = 0`, so the value is not the intended one if two points coincide. This is a null set for
every joint density below. For general laws the statements assume that the points are distinct. -/
def pairEnergy (x : Fin N → X) : ℝ := ∑ i, ∑ j ∈ Ioi i, -log (dist (x i) (x j))

/-- `∫ f log f`, with respect to `ν`. -/
def entropy {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℝ) : ℝ :=
  ∫ y, f y * log (f y) ∂ν

/-- The energy `D ρ = ∬ ρ x ρ y (-log (dist x y))` of a density with itself. -/
def selfEnergy (ν : Measure X) (ρ : X → ℝ) : ℝ :=
  ∫ x, ∫ y, ρ x * ρ y * -log (dist x y) ∂ν ∂ν

/-- The potential `U x = ∫ ρ y (-log (dist x y))` of a density. -/
def potential (ν : Measure X) (ρ : X → ℝ) (x : X) : ℝ := ∫ y, ρ y * -log (dist x y) ∂ν

/-- The marginals of the law `P` of `N` points add up to `ρ` times `ν`. -/
def HasDensity (ν : Measure X) (P : Measure (Fin N → X)) (ρ : X → ℝ) : Prop :=
  ∑ i, P.map (fun x => x i) = ν.withDensity fun y => ENNReal.ofReal (ρ y)

/-- An admissible density of mass `N` with respect to `ν`: `∫ ρ log⁺ ρ` is finite. -/
structure Admissible (ν : Measure X) (N : ℕ) (ρ : X → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  mass : ∫ x, ρ x ∂ν = N
  posLog : Integrable (fun x => ρ x * log⁺ (ρ x)) ν

/-- `N`-fold product of the reference measure. -/
def product (ν : Measure X) (N : ℕ) : Measure (Fin N → X) := Measure.pi fun _ => ν

/-- `P` is a probability density on configurations and its marginals add up to `ρ`. -/
structure IsJointDensity (ν : Measure X) (P : (Fin N → X) → ℝ) (ρ : X → ℝ) : Prop where
  measurable : Measurable P
  nonneg : ∀ x, 0 ≤ P x
  mass : ∫ x, P x ∂product ν N = 1
  marginals : HasDensity ν ((product ν N).withDensity fun x => ENNReal.ofReal (P x)) ρ

/-- The integral with values in `[-∞, ∞]`, the integral of the positive part minus the integral of
the negative part. In Lean `∞ - ∞ = -∞`, so a lower bound by a real number also says that the
negative part has a finite integral. -/
def extendedIntegral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ) : EReal :=
  ((∫⁻ y, ENNReal.ofReal (f y) ∂μ) : EReal) - ((∫⁻ y, ENNReal.ofReal (-f y) ∂μ) : EReal)

/-- The free energy `β E H + Ent P` of a joint density, possibly `+∞`. -/
def freeEnergy (ν : Measure X) (β : ℝ) (P : (Fin N → X) → ℝ) : EReal :=
  (β : EReal) * extendedIntegral (product ν N) (fun x => P x * pairEnergy x) +
    extendedIntegral (product ν N) (fun x => P x * log (P x))

/-- The part `(β / 2) D ρ + (1 - β / 2) Ent ρ` of the lower bound that depends on the density. -/
def densityPart (ν : Measure X) (β : ℝ) (ρ : X → ℝ) : ℝ :=
  β / 2 * selfEnergy ν ρ + (1 - β / 2) * entropy ν ρ

/-- The probability density proportional to
`(∏ i < j, dist (x i) (x j)) ^ (2 γ) * ∏ i, exp (2 γ U (x i)) (ρ (x i) / N) ^ (1 - γ)`. -/
def gibbs (ν : Measure X) (γ : ℝ) (ρ : X → ℝ) (x : Fin N → X) : ℝ :=
  let W := fun x : Fin N → X => (∏ i, ∏ j ∈ Ioi i, dist (x i) (x j)) ^ (2 * γ) *
    ∏ i, exp (2 * γ * potential ν ρ (x i)) * (ρ (x i) / N) ^ (1 - γ)
  W x / ∫ y, W y ∂product ν N

/-- The relative entropy `∫ P log (P / Q)` of two densities. -/
def relativeEntropy {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (P Q : Y → ℝ) : ℝ :=
  ∫ y, P y * log (P y / Q y) ∂μ

end general

/-- On the line an admissible density has in addition a finite logarithmic moment. -/
def AdmissibleLine (N : ℕ) (ρ : ℝ → ℝ) : Prop :=
  Admissible volume N ρ ∧ Integrable fun x => ρ x * log (1 + |x|)

/-- Arc length on the unit circle, of total mass `2 π`. -/
def arc : Measure Circle := (volume.restrict (Set.Ioc 0 (2 * π))).map Circle.exp

/-- The constant of the free energy bound, with `γ = β / 2`. It is
`γ N log (2 π) + log (Γ (1 + γ N) / Γ (1 + γ) ^ N) + (1 - γ) N log N` for `β ≤ 2` and
`γ N log (2 π) + log N!` for `β > 2`. -/
def cost (N : ℕ) (β : ℝ) : ℝ :=
  β / 2 * N * log (2 * π) +
    if β ≤ 2 then log (Gamma (1 + β / 2 * N) / Gamma (1 + β / 2) ^ N) + (1 - β / 2) * N * log N
    else log N.factorial

/-- The numbers `c` for which the free energy bound with the constant `c` holds for all joint
densities on the line. -/
def lineCosts (N : ℕ) (β : ℝ) : Set ℝ :=
  {c | ∀ (ρ : ℝ → ℝ) (P : (Fin N → ℝ) → ℝ), AdmissibleLine N ρ → IsJointDensity volume P ρ →
    ((densityPart volume β ρ - c : ℝ) : EReal) ≤ freeEnergy volume β P}

/-- The numbers `c` for which the free energy bound with the constant `c` holds for all joint
densities on the circle. -/
def circleCosts (N : ℕ) (β : ℝ) : Set ℝ :=
  {c | ∀ (ρ : Circle → ℝ) (P : (Fin N → Circle) → ℝ), Admissible arc N ρ → IsJointDensity arc P ρ →
    ((densityPart arc β ρ - c : ℝ) : EReal) ≤ freeEnergy arc β P}

/-- The Poisson kernel of the unit disk, with mass one for arc length. -/
def poisson (a : ℂ) (z : Circle) : ℝ := (1 - ‖a‖ ^ 2) / (2 * π * ‖(z : ℂ) - a‖ ^ 2)

/-- The Cauchy density on the line for a point of the upper half plane. -/
def cauchy (w : ℂ) (x : ℝ) : ℝ := w.im / (π * ‖(x : ℂ) - w‖ ^ 2)

/-- The circular `β`-ensemble with its normalising constant from Dyson's integral, as a density for
the product of the arc length measures. -/
def circularEnsemble (N : ℕ) (β : ℝ) (x : Fin N → Circle) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, dist (x i) (x j)) ^ β /
    ((2 * π) ^ N * (Gamma (1 + β / 2 * N) / Gamma (1 + β / 2) ^ N))

/-- The free energy on the circle minus its lower bound,
`β E H + Ent P - ((β / 2) D ρ + (1 - β / 2) Ent ρ - cost N β)`. This is meant for finite integrals
over configurations, as assumed in `circle_stability`. -/
def deficit {N : ℕ} (β : ℝ) (P : (Fin N → Circle) → ℝ) (ρ : Circle → ℝ) : ℝ :=
  β * ∫ x, P x * pairEnergy x ∂product arc N + entropy (product arc N) P -
    (densityPart arc β ρ - cost N β)

end LogGas1D
