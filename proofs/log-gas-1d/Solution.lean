-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import GasThermalLine

/-!
# Sharp bounds for the logarithmic gas with a prescribed one-particle density: the proofs

The statements are those of `Challenge.lean`. The definitions are in `GasDefinitions.lean`, which
repeats those of `Challenge.lean` word for word. The proofs are in the libraries `LogGas` and
`Thermal`. `GasStatic.lean`, `GasThermalCircle.lean` and `GasThermalLine.lean` rewrite them in the
notation used here.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LogGas1D

/-! ## The energy -/

/-- For admissible densities on the line `Ent ρ` and `D ρ` are given by integrable functions. -/
theorem line_finite {N : ℕ} (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : AdmissibleLine N ρ) :
    Integrable (fun x => ρ x * log (ρ x)) ∧
      Integrable fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * -log (dist z.1 z.2) := by
  exact line_facts hN hρ

/-- For admissible densities on the circle `Ent ρ` and `D ρ` are given by integrable functions. -/
theorem circle_finite {N : ℕ} (hN : 0 < N) {ρ : Circle → ℝ} (hρ : Admissible arc N ρ) :
    Integrable (fun z => ρ z * log (ρ z)) arc ∧
      Integrable (fun z : Circle × Circle => ρ z.1 * ρ z.2 * -log (dist z.1 z.2)) (arc.prod arc) := by
  exact circle_facts hN hρ

/-- **Theorem 1 (a) on the line.** For every law of `N` points with density `ρ`,
`E H ≥ D ρ / 2 - Ent ρ / 2 - (N / 2) log (2 π)`. If the points are not almost surely distinct or `H`
is not integrable, then the energy is `+∞` and there is nothing to prove. -/
theorem line_energy_bound {N : ℕ} (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : AdmissibleLine N ρ)
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (hP : HasDensity volume P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) ≤
      ∫ x, pairEnergy x ∂P := by
  exact (line_energy hN hρ P hP hne hH).2.2

/-- **Theorem 1 (a) on the circle.** -/
theorem circle_energy_bound {N : ℕ} (hN : 0 < N) {ρ : Circle → ℝ} (hρ : Admissible arc N ρ)
    (P : Measure (Fin N → Circle)) [IsProbabilityMeasure P] (hP : HasDensity arc P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) ≤ ∫ x, pairEnergy x ∂P := by
  exact (circle_energy hN hρ P hP hne hH).2

/-- The bound on the line is an equality for some law with the density `N / (π (1 + x ^ 2))`. So the
constant `(N / 2) log (2 π)` is the best one for every `N`. -/
theorem line_energy_attained {N : ℕ} (hN : 0 < N) :
    let ρ : ℝ → ℝ := fun x => N / (π * (1 + x ^ 2))
    AdmissibleLine N ρ ∧ ∃ P : Measure (Fin N → ℝ), IsProbabilityMeasure P ∧
      HasDensity volume P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) := by
  exact line_energy_sharp hN

/-- The bound on the circle is an equality for some law with constant density. -/
theorem circle_energy_attained {N : ℕ} (hN : 0 < N) :
    let ρ : Circle → ℝ := fun _ => N / (2 * π)
    Admissible arc N ρ ∧ ∃ P : Measure (Fin N → Circle), IsProbabilityMeasure P ∧
      HasDensity arc P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) := by
  exact circle_energy_sharp hN

/-! ## The free energy -/

/-- **Theorems 2 and 3 on the line, the inequality.** For every joint density `P` with density `ρ`
and every `β > 0`, `β E H + Ent P ≥ (β / 2) D ρ + (1 - β / 2) Ent ρ - cost N β`. -/
theorem line_free_energy_bound {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : ℝ → ℝ}
    {P : (Fin N → ℝ) → ℝ} (hρ : AdmissibleLine N ρ) (hP : IsJointDensity volume P ρ) :
    ((densityPart volume β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy volume β P := by
  exact line_bound hN hβ hρ hP

/-- **Theorems 2 and 3 on the circle, the inequality.** -/
theorem circle_free_energy_bound {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy arc β P := by
  exact circle_bound hN hβ hρ hP

/-- **Theorems 2 and 3 on the line, the constant.** No smaller constant works, for any `N` and
`β`. -/
theorem line_cost_least {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    IsLeast (lineCosts N β) (cost N β) := by
  exact line_least hN hβ

/-- **Theorems 2 and 3 on the circle, the constant.** -/
theorem circle_cost_least {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    IsLeast (circleCosts N β) (cost N β) := by
  exact circle_least hN hβ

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
  exact line_equality hN hβ hρ hP

/-- **Theorems 2 and 3 on the circle, equality.** The same with Poisson kernels. -/
theorem circle_equality_iff {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P ↔
      (β ≤ 2 ∨ N = 1) ∧
      (∃ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) ∧ (β < 2 → ∀ i j, a i = a j) ∧
        ρ =ᵐ[arc] fun z => ∑ j, poisson (a j) z) ∧
      P =ᵐ[product arc N] gibbs arc (min (β / 2) 1) ρ := by
  exact circle_equality hN hβ hρ hP

/-- Every density in `line_equality_iff` occurs: its Gibbs density has the right marginals and gives
equality. -/
theorem line_equality_attained {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {w : Fin N → ℂ} (hw : ∀ j, 0 < (w j).im) (he : β < 2 → ∀ i j, w i = w j) :
    let ρ := fun x => ∑ j, cauchy (w j) x
    let P : (Fin N → ℝ) → ℝ := gibbs volume (min (β / 2) 1) ρ
    AdmissibleLine N ρ ∧ IsJointDensity volume P ρ ∧
      ((densityPart volume β ρ - cost N β : ℝ) : EReal) = freeEnergy volume β P := by
  exact line_attained hN hβ h2 hw he

/-- Every density in `circle_equality_iff` occurs. -/
theorem circle_equality_attained {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {a : Fin N → ℂ} (ha : ∀ j, ‖a j‖ < 1) (he : β < 2 → ∀ i j, a i = a j) :
    let ρ := fun z => ∑ j, poisson (a j) z
    let P : (Fin N → Circle) → ℝ := gibbs arc (min (β / 2) 1) ρ
    Admissible arc N ρ ∧ IsJointDensity arc P ρ ∧
      ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P := by
  exact circle_attained hN hβ h2 ha he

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
  exact circle_stable hN hβ h2

/-- **The inequality of Theorem 7 (b).** Points `x i` on the line and `w j` in the upper half
plane. -/
theorem line_discriminant {N : ℕ} (x : Fin N → ℝ) (w : Fin N → ℂ) (hw : ∀ j, 0 < (w j).im) :
    (∏ i, ∏ k ∈ Ioi i, |x i - x k| ^ 2) * ∏ j, ∏ l, ‖w j - conj (w l)‖ ≤
      ∏ i, ((∑ j, 2 * (w j).im / ‖(x i : ℂ) - w j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - w j‖ ^ 2) := by
  exact discriminant_line x w hw

/-- **The inequality of Theorem 7 (a).** Points `x i` on the unit circle and `a j` in the open unit
disk. For `a = 0` this is the classical bound `N ^ N`. -/
theorem circle_discriminant {N : ℕ} (x : Fin N → Circle) (a : Fin N → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    (∏ i, ∏ k ∈ Ioi i, dist (x i) (x k) ^ 2) * ∏ j, ∏ l, ‖1 - conj (a j) * a l‖ ≤
      ∏ i, ((∑ j, (1 - ‖a j‖ ^ 2) / ‖(x i : ℂ) - a j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - a j‖ ^ 2) := by
  exact discriminant_circle x a ha

end LogGas1D
