-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import GasDefinitions
public import Thermal

/-!
# The free energy on the circle, in the notation of the statements
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LogGas1D

variable {N : ℕ} {β : ℝ}

theorem arc_real : arc.real Set.univ = 2 * π := by
  change Thermal.Cayley.angle.real Set.univ = _
  rw [Measure.real, Thermal.Cayley.angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]

instance : arc.IsHaarMeasure := Thermal.Cayley.angle_haar

theorem cost_eq (N : ℕ) (β : ℝ) : cost N β = Thermal.Cayley.cost N (β / 2) := by
  have h : β ≤ 2 ↔ β / 2 ≤ 1 := by constructor <;> intro h <;> linarith
  unfold cost Thermal.Cayley.cost Thermal.dysonCost Thermal.angleCost
  by_cases hb : β ≤ 2
  · rw [ite_eq_left hb, ite_eq_left (h.mp hb)]
    ring
  · rw [ite_eq_right hb, ite_eq_right fun k => hb (h.mpr k)]

theorem selfEnergy_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] (ν : Measure X)
    (ρ : X → ℝ) : selfEnergy ν ρ = ∫ x, ρ x * potential ν ρ x ∂ν := by
  simp only [selfEnergy, potential, mul_assoc, integral_const_mul]

theorem densityPart_arc (β : ℝ) (ρ : Circle → ℝ) :
    densityPart arc β ρ = β / 2 * (∫ y, ρ y * Thermal.circlePotential arc ρ y ∂arc) +
      (1 - β / 2) * ∫ y, ρ y * log (ρ y) ∂arc := by
  rw [densityPart, selfEnergy_eq]
  rfl

theorem circle_bound (hN : 0 < N) (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy arc β P := by
  rw [densityPart_arc, cost_eq]
  exact Thermal.circle_free_energy arc arc_real hβ hN hρ.measurable hρ.nonneg hP.measurable
    hP.nonneg hP.marginals hP.mass hρ.posLog

/-- The total mass of the density of a law. -/
theorem HasDensity.mass {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X}
    {P : Measure (Fin N → X)} [IsProbabilityMeasure P] {ρ : X → ℝ} (h : HasDensity ν P ρ)
    (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) : ∫ x, ρ x ∂ν = N := by
  have h1 := congrArg (fun μ : Measure X => μ Set.univ) h
  simp only [FunLike.coe_sum, Finset.sum_apply,
    Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ, measure_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, nsmul_eq_mul, mul_one] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, ← h1]
  simp

theorem IsJointDensity.isProbabilityMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν : Measure X} {P : (Fin N → X) → ℝ} {ρ : X → ℝ} (h : IsJointDensity ν P ρ) :
    IsProbabilityMeasure ((product ν N).withDensity fun x => ENNReal.ofReal (P x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)) (ae_of_all _ h.nonneg),
    h.mass, ENNReal.ofReal_one]⟩

theorem circle_least (hN : 0 < N) (hβ : 0 < β) : IsLeast (circleCosts N β) (cost N β) := by
  refine ⟨fun _ _ => circle_bound hN hβ, fun c hc => ?_⟩
  rw [cost_eq]
  refine (Thermal.circle_optimal hβ hN).2 fun P ρ hm h0 hP hp hd h1 hi => ?_
  have hj : IsJointDensity arc P ρ := ⟨hP, hp, h1, hd⟩
  have := hj.isProbabilityMeasure
  have h := hc ρ P ⟨hm, h0, hj.marginals.mass hm h0, hi⟩ hj
  rwa [densityPart_arc] at h

theorem poisson_eq (a : ℂ) (z : Circle) :
    poisson a z = Thermal.Mobius.K (conj a) z / (2 * π) := by
  have h : ‖(z : ℂ) - a‖ = ‖1 - conj a * z‖ := by
    rw [← Complex.norm_conj, map_sub, ← one_mul ‖_ - _‖, ← Circle.norm_coe z, ← norm_mul, mul_sub,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_comm (z : ℂ)]
  rw [poisson, Thermal.Mobius.K, h, Complex.norm_conj, div_div, mul_comm (2 * π)]

theorem sum_poisson (a : Fin N → ℂ) :
    (fun z => ∑ j, poisson (a j) z) = Thermal.Rational.profile fun j => conj (a j) := by
  ext z
  simp only [poisson_eq, Thermal.Rational.profile, Finset.sum_div]

theorem gibbs_arc (γ : ℝ) (ρ : Circle → ℝ) : (gibbs arc γ ρ : (Fin N → Circle) → ℝ) = fun x =>
    Thermal.gibbsWeight γ (Thermal.chordProduct (n := N)) ρ (Thermal.circlePotential arc ρ) x /
      ∫ y, Thermal.gibbsWeight γ (Thermal.chordProduct (n := N)) ρ (Thermal.circlePotential arc ρ) y
        ∂Measure.pi fun _ => arc := rfl

theorem profiles_iff {ρ : Circle → ℝ} :
    Thermal.Profiles arc N (min (β / 2) 1) ρ ↔
      ∃ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) ∧ (β < 2 → ∀ i j, a i = a j) ∧
        ρ =ᵐ[arc] fun z => ∑ j, poisson (a j) z := by
  have h : min (β / 2) 1 < 1 ↔ β < 2 := by
    rw [min_lt_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (lt_irrefl _)
    · exact fun h => Or.inl (by linarith)
  constructor
  · rintro ⟨a, ha, he, hr⟩
    refine ⟨fun j => conj (a j), fun j => by rw [Complex.norm_conj]; exact ha j,
      fun hb i j => congrArg _ (he (h.mpr hb) i j), ?_⟩
    rw [sum_poisson]
    simp only [Complex.conj_conj]
    exact hr
  · rintro ⟨a, ha, he, hr⟩
    refine ⟨fun j => conj (a j), fun j => by rw [Complex.norm_conj]; exact ha j,
      fun hb i j => congrArg _ (he (h.mp hb) i j), ?_⟩
    rwa [sum_poisson] at hr

theorem circle_equality (hN : 0 < N) (hβ : 0 < β) {ρ : Circle → ℝ}
    {P : (Fin N → Circle) → ℝ} (hρ : Admissible arc N ρ) (hP : IsJointDensity arc P ρ) :
    ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P ↔
      (β ≤ 2 ∨ N = 1) ∧
      (∃ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) ∧ (β < 2 → ∀ i j, a i = a j) ∧
        ρ =ᵐ[arc] fun z => ∑ j, poisson (a j) z) ∧
      P =ᵐ[product arc N] gibbs arc (min (β / 2) 1) ρ := by
  have hb : β ≤ 2 ↔ β / 2 ≤ 1 := by constructor <;> intro h <;> linarith
  rw [densityPart_arc, cost_eq, ← profiles_iff, hb]
  exact Thermal.circle_free_energy_eq_iff arc arc_real hβ hN hρ.measurable hρ.nonneg hP.measurable
    hP.nonneg hP.marginals hP.mass hρ.posLog

theorem posLog_eq {r : ℝ} (h0 : 0 ≤ r) : r * log⁺ r = max (r * log r) 0 := by
  change r * max 0 (log r) = _
  rw [mul_max_of_nonneg _ _ h0, mul_zero, max_comm]

theorem two_mul_half (β : ℝ) : 2 * (β / 2) = β := by ring

theorem attained (hN : 0 < N) (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {a : Fin N → ℂ} (ha : ∀ j, ‖a j‖ < 1) (he : β < 2 → ∀ i j, a i = a j) :
    let ρ := fun z => ∑ j, poisson (a j) z
    let P : (Fin N → Circle) → ℝ := gibbs arc (min (β / 2) 1) ρ
    Admissible arc N ρ ∧ IsJointDensity arc P ρ ∧ Thermal.AttainsBoth (β / 2) ρ P := by
  have hb : β / 2 ≤ 1 ∨ N = 1 := h2.imp_left fun h => by linarith
  have ha' : ∀ j, ‖conj (a j)‖ < 1 := fun j => by rw [Complex.norm_conj]; exact ha j
  have h := Thermal.realize_profiles (half_pos hβ) hb hN ha'
    fun h i j => congrArg _ (he (by linarith) i j)
  dsimp only at h ⊢
  rw [sum_poisson]
  set ρ := Thermal.Rational.profile fun j => conj (a j) with hr
  obtain ⟨hm, h1, h3⟩ := h
  have hc : Continuous ρ := Thermal.Rational.profile_continuous ha'
  have h0 : ∀ z, 0 ≤ ρ z := Thermal.Rational.profile_nonneg ha'
  have hV := Thermal.Poisson.measurable_circlePotential arc hc.measurable
  have hW : ∀ x, 0 ≤ Thermal.gibbsWeight (min (β / 2) 1) (Thermal.chordProduct (n := N)) ρ
      (Thermal.circlePotential arc ρ) x := fun x =>
    mul_nonneg (rpow_nonneg (Thermal.chordProduct_nonneg x) _) <| Finset.prod_nonneg fun i _ =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (div_nonneg (h0 _) (Nat.cast_nonneg _)) _)
  have hj : IsJointDensity arc (gibbs arc (min (β / 2) 1) ρ : (Fin N → Circle) → ℝ) ρ := by
    refine ⟨?_, fun x => div_nonneg (hW x) (integral_nonneg hW), h1, hm⟩
    have := hc.measurable
    rw [gibbs_arc]
    unfold Thermal.gibbsWeight Thermal.chordProduct
    fun_prop
  have := hj.isProbabilityMeasure
  refine ⟨⟨hc.measurable, h0, hj.marginals.mass hc.measurable h0, ?_⟩, hj, h3⟩
  have hp : Continuous fun z => ρ z * log⁺ (ρ z) := by
    simp only [posLog_eq (h0 _)]
    exact (continuous_mul_log.comp hc).max continuous_const
  exact hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem circle_attained (hN : 0 < N) (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {a : Fin N → ℂ} (ha : ∀ j, ‖a j‖ < 1) (he : β < 2 → ∀ i j, a i = a j) :
    let ρ := fun z => ∑ j, poisson (a j) z
    let P : (Fin N → Circle) → ℝ := gibbs arc (min (β / 2) 1) ρ
    Admissible arc N ρ ∧ IsJointDensity arc P ρ ∧
      ((densityPart arc β ρ - cost N β : ℝ) : EReal) = freeEnergy arc β P := by
  obtain ⟨h1, h3, -, h4, -⟩ := attained hN hβ h2 ha he
  refine ⟨h1, h3, ?_⟩
  rw [two_mul_half] at h4
  rw [densityPart_arc, cost_eq]
  exact h4

/-! ## Stability -/

theorem circularEnsemble_eq (hβ : 0 < β) :
    circularEnsemble N β = Thermal.Sharp.P N (β / 2) := by
  ext x
  have hz : 0 < Gamma (1 + β / 2 * N) / Gamma (1 + β / 2) ^ N :=
    div_pos (Gamma_pos_of_pos (by positivity)) (pow_pos (Gamma_pos_of_pos (by positivity)) _)
  have hpi := two_pi_pos
  have h : exp (-Thermal.angleCost N (β / 2)) / ((2 * π) ^ (1 - β / 2)) ^ N =
      ((2 * π) ^ N * (Gamma (1 + β / 2 * N) / Gamma (1 + β / 2) ^ N))⁻¹ := by
    rw [Thermal.angleCost, neg_add, exp_add, exp_neg (log _), exp_log hz, ← rpow_natCast,
      ← rpow_natCast, ← rpow_mul hpi.le, mul_inv, div_eq_mul_inv, mul_right_comm]
    congr 1
    rw [← rpow_neg hpi.le, ← rpow_natCast, ← rpow_neg hpi.le, rpow_def_of_pos hpi,
      rpow_def_of_pos hpi, ← exp_add]
    congr 1
    ring
  rw [Thermal.Sharp.P, h, two_mul_half, circularEnsemble, div_eq_inv_mul]
  rfl

theorem circle_stable (hN : 0 < N) (hβ : 0 < β) (h2 : β < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Circle → ℝ) (P : (Fin N → Circle) → ℝ),
      Admissible arc N ρ → IsJointDensity arc P ρ →
      Integrable (fun x => P x * log (P x)) (product arc N) →
      Integrable (fun x => P x * pairEnergy x) (product arc N) →
      ∫ z, (ρ z : ℂ) * z ∂arc = 0 → deficit β P ρ < c →
      c * relativeEntropy (product arc N) P (circularEnsemble N β) ≤ deficit β P ρ ∧
        deficit β P ρ ≤ relativeEntropy (product arc N) P (circularEnsemble N β) ∧
        ∫ x, |P x - circularEnsemble N β x| ∂product arc N ≤ √(2 * deficit β P ρ / c) := by
  obtain ⟨c, hc, h⟩ := Thermal.Stability.centred (ν := arc) (n := N) arc_real (half_pos hβ)
    (by linarith) hN
  refine ⟨c, hc, fun ρ P hρ hP hE hH hz hd => ?_⟩
  have hdef : deficit β P ρ = Thermal.Stability.deficit arc (β / 2) P ρ := by
    have hk : β / 2 ≤ 1 := by linarith
    rw [deficit, densityPart_arc, cost_eq, Thermal.Cayley.cost, ite_eq_left hk,
      Thermal.Stability.deficit, two_mul_half]
    rfl
  have hS : Integrable (fun y => ρ y * log (ρ y)) arc :=
    Thermal.entropy_of_posLog hρ.measurable hρ.nonneg hρ.posLog
  have hK : relativeEntropy (product arc N) P (circularEnsemble N β) =
      Thermal.Stability.joint arc (β / 2) P := by
    rw [circularEnsemble_eq hβ]
    exact (Thermal.Stability.joint_eq_integral arc (β / 2) hP.mass hE hH).2.symm
  rw [hK, hdef, circularEnsemble_eq hβ]
  rw [hdef] at hd
  obtain ⟨-, h1, h3, h4⟩ := h P ρ ⟨hρ.measurable, hρ.nonneg, hP.measurable, hP.nonneg,
    hP.marginals, hP.mass, hE, hH, hS⟩ (by simpa only [Complex.real_smul] using hz) hd
  exact ⟨h1, h3, h4⟩

end LogGas1D
