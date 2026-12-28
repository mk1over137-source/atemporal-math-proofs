-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import Mathlib

/-!
# Sharp bounds for the logarithmic gas with a prescribed one-particle density

`N` particles on the line or on the unit circle repel each other with the energy
`H x = ∑ i < j, -log |x i - x j|`. On the circle the distance is the length of the chord. The
*density* `ρ` of a law `P` of `N` points is the sum of its `N` marginals, so its mass is `N`. No
symmetry of `P` is assumed. Write

* `Ent f = ∫ f log f`, for `ρ` and for the joint density `P`,
* `D ρ = ∬ ρ x ρ y (-log |x - y|)`, with no factor `1/2`.

**The energy** (Theorem 1 (a) of the paper). For every law with density `ρ`,
`E H ≥ D ρ / 2 - Ent ρ / 2 - (N / 2) log (2 π)`. This is an inequality of Lieb-Oxford type. The
constant is attained for every `N`.

**The free energy** (Theorems 2 and 3). For every joint density `P` and inverse temperature `β > 0`,
`β E H + Ent P ≥ (β / 2) D ρ + (1 - β / 2) Ent ρ - cost N β`. The number `cost N β` is explicit and
is the least possible one for every `N ≥ 1` and `β > 0`. The cases of equality are determined.

**Stability** (part of Theorem S8). For `β < 2` a small deficit in this inequality on the circle
controls the relative entropy with respect to the circular `β`-ensemble, if `∫ z ρ z = 0`.

**A discriminant inequality** (inequalities of Theorem 7).

For `N = 1` the bounds are the logarithmic Hardy-Littlewood-Sobolev inequality in dimension one with
the constant of Carlen and Loss (1992). Nothing is assumed beyond the hypotheses in the statements.
The definitions are those of the paper, except that a point of the circle is a complex number of
modulus one instead of an angle.

Theorem numbers refer to M. Kolli, *Sharp Lieb-Oxford and free-energy bounds for the one-dimensional
log gas*, https://hexagonmath.org/2612.09804v1. Numbers with S refer to its supplement,
https://hexagonmath.org/2612.09489v1.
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

/-! ## The energy -/

/-- For admissible densities on the line `Ent ρ` and `D ρ` are given by integrable functions. -/
theorem line_finite {N : ℕ} (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : AdmissibleLine N ρ) :
    Integrable (fun x => ρ x * log (ρ x)) ∧
      Integrable fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * -log (dist z.1 z.2) := by
  sorry

/-- For admissible densities on the circle `Ent ρ` and `D ρ` are given by integrable functions. -/
theorem circle_finite {N : ℕ} (hN : 0 < N) {ρ : Circle → ℝ} (hρ : Admissible arc N ρ) :
    Integrable (fun z => ρ z * log (ρ z)) arc ∧
      Integrable (fun z : Circle × Circle => ρ z.1 * ρ z.2 * -log (dist z.1 z.2)) (arc.prod arc) := by
  sorry

/-- **Theorem 1 (a) on the line.** For every law of `N` points with density `ρ`,
`E H ≥ D ρ / 2 - Ent ρ / 2 - (N / 2) log (2 π)`. If the points are not almost surely distinct or `H`
is not integrable, then the energy is `+∞` and there is nothing to prove. -/
theorem line_energy_bound {N : ℕ} (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : AdmissibleLine N ρ)
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (hP : HasDensity volume P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) ≤
      ∫ x, pairEnergy x ∂P := by
  sorry

/-- **Theorem 1 (a) on the circle.** -/
theorem circle_energy_bound {N : ℕ} (hN : 0 < N) {ρ : Circle → ℝ} (hρ : Admissible arc N ρ)
    (P : Measure (Fin N → Circle)) [IsProbabilityMeasure P] (hP : HasDensity arc P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) ≤ ∫ x, pairEnergy x ∂P := by
  sorry

/-- The bound on the line is an equality for some law with the density `N / (π (1 + x ^ 2))`. So the
constant `(N / 2) log (2 π)` is the best one for every `N`. -/
theorem line_energy_attained {N : ℕ} (hN : 0 < N) :
    let ρ : ℝ → ℝ := fun x => N / (π * (1 + x ^ 2))
    AdmissibleLine N ρ ∧ ∃ P : Measure (Fin N → ℝ), IsProbabilityMeasure P ∧
      HasDensity volume P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) := by
  sorry

/-- The bound on the circle is an equality for some law with constant density. -/
theorem circle_energy_attained {N : ℕ} (hN : 0 < N) :
    let ρ : Circle → ℝ := fun _ => N / (2 * π)
    Admissible arc N ρ ∧ ∃ P : Measure (Fin N → Circle), IsProbabilityMeasure P ∧
      HasDensity arc P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) := by
  sorry

/-! ## The free energy -/

/-- **Theorems 2 and 3 on the line, the inequality.** For every joint density `P` with density `ρ`
and every `β > 0`, `β E H + Ent P ≥ (β / 2) D ρ + (1 - β / 2) Ent ρ - cost N β`. -/
theorem line_free_energy_bound {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : ℝ → ℝ}
    {P : (Fin N → ℝ) → ℝ} (hρ : AdmissibleLine N ρ) (hP : IsJointDensity volume P ρ) :
    ((densityPart volume β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy volume β P := by
  sorry

/-- **Theorems 2 and 3 on the circle, the inequality.** -/
theorem circle_free_energy_bound {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy arc β P := by
  sorry

/-- **Theorems 2 and 3 on the line, the constant.** No smaller constant works, for any `N` and
`β`. -/
theorem line_cost_least {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    IsLeast (lineCosts N β) (cost N β) := by
  sorry

/-- **Theorems 2 and 3 on the circle, the constant.** -/
theorem circle_cost_least {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    IsLeast (circleCosts N β) (cost N β) := by
  sorry

/-- **Theorems 2 and 3 on the line, equality.** For `β > 2` and `N ≥ 2` equality never holds.
Otherwise it holds if and only if `ρ` is a sum of `N` Cauchy densities, all equal if `β < 2`, and `P`
is the Gibbs density determined by `ρ`. -/
theorem line_equality_iff {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : ℝ → ℝ}
    {P : (Fin N → ℝ) → ℝ} (hρ : AdmissibleLine N ρ) (hP : IsJointDensity volume P ρ) :
    ((densityPart volume β ρ - cost N β : ℝ) : EReal) = freeEnergy volume β P ↔
      (β ≤ 2 ∨ N = 1) ∧
      (∃ w : Fin N → ℂ, (∀ j, 0 < (w j).im) ∧ (β < 2 → ∀ i j, w i = w j) ∧
        ρ =ᵐ[volume] fun x => ∑ j, cauchy (w j) x) ∧
      P =ᵐ[product volume N] gibbs volume (min (β / 2) 1) ρ := by
  sorry

/-- **Theorems 2 and 3 on the circle, equality.** The same with Poisson kernels. -/
theorem circle_equality_iff {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P ↔
      (β ≤ 2 ∨ N = 1) ∧
      (∃ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) ∧ (β < 2 → ∀ i j, a i = a j) ∧
        ρ =ᵐ[arc] fun z => ∑ j, poisson (a j) z) ∧
      P =ᵐ[product arc N] gibbs arc (min (β / 2) 1) ρ := by
  sorry

/-- Every density in `line_equality_iff` occurs: its Gibbs density has the right marginals and gives
equality. -/
theorem line_equality_attained {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {w : Fin N → ℂ} (hw : ∀ j, 0 < (w j).im) (he : β < 2 → ∀ i j, w i = w j) :
    let ρ := fun x => ∑ j, cauchy (w j) x
    let P : (Fin N → ℝ) → ℝ := gibbs volume (min (β / 2) 1) ρ
    AdmissibleLine N ρ ∧ IsJointDensity volume P ρ ∧
      ((densityPart volume β ρ - cost N β : ℝ) : EReal) = freeEnergy volume β P := by
  sorry

/-- Every density in `circle_equality_iff` occurs. -/
theorem circle_equality_attained {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {a : Fin N → ℂ} (ha : ∀ j, ‖a j‖ < 1) (he : β < 2 → ∀ i j, a i = a j) :
    let ρ := fun z => ∑ j, poisson (a j) z
    let P : (Fin N → Circle) → ℝ := gibbs arc (min (β / 2) 1) ρ
    Admissible arc N ρ ∧ IsJointDensity arc P ρ ∧
      ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P := by
  sorry

/-! ## Stability and a discriminant inequality -/

/-- **Theorem S8, for a centred density.** Let `0 < β < 2` and let `P` have finite entropy and finite
energy. There is `c > 0`, depending only on `N`
and `β`, with the following property. If `∫ z ρ z = 0` and the deficit `F` is less than `c`, then
`c K ≤ F ≤ K` for the relative entropy `K` of `P` with respect to the circular `β`-ensemble, and the
distance in `L¹` is at most `√(2 F / c)`. -/
theorem circle_stability {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (h2 : β < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Circle → ℝ) (P : (Fin N → Circle) → ℝ),
      Admissible arc N ρ → IsJointDensity arc P ρ →
      Integrable (fun x => P x * log (P x)) (product arc N) →
      Integrable (fun x => P x * pairEnergy x) (product arc N) →
      ∫ z, (ρ z : ℂ) * z ∂arc = 0 → deficit β P ρ < c →
      c * relativeEntropy (product arc N) P (circularEnsemble N β) ≤ deficit β P ρ ∧
        deficit β P ρ ≤ relativeEntropy (product arc N) P (circularEnsemble N β) ∧
        ∫ x, |P x - circularEnsemble N β x| ∂product arc N ≤ √(2 * deficit β P ρ / c) := by
  sorry

/-- **The inequality of Theorem 7 (b).** Points `x i` on the line and `w j` in the upper half
plane. -/
theorem line_discriminant {N : ℕ} (x : Fin N → ℝ) (w : Fin N → ℂ) (hw : ∀ j, 0 < (w j).im) :
    (∏ i, ∏ k ∈ Ioi i, |x i - x k| ^ 2) * ∏ j, ∏ l, ‖w j - conj (w l)‖ ≤
      ∏ i, ((∑ j, 2 * (w j).im / ‖(x i : ℂ) - w j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - w j‖ ^ 2) := by
  sorry

/-- **The inequality of Theorem 7 (a).** Points `x i` on the unit circle and `a j` in the open unit
disk. For `a = 0` this is the classical bound `N ^ N`. -/
theorem circle_discriminant {N : ℕ} (x : Fin N → Circle) (a : Fin N → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    (∏ i, ∏ k ∈ Ioi i, dist (x i) (x k) ^ 2) * ∏ j, ∏ l, ‖1 - conj (a j) * a l‖ ≤
      ∏ i, ((∑ j, (1 - ‖a j‖ ^ 2) / ‖(x i : ℂ) - a j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - a j‖ ^ 2) := by
  sorry

end LogGas1D
