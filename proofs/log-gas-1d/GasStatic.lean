-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import GasThermalCircle
public import LogGas.Discriminant

/-!
# The energy bounds, in the notation of the statements

`LogGas` proves the bound on the circle for angles in `(0, 2 π]`. Here a point of the circle is
replaced by its angle and back.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LogGas1D

variable {N : ℕ}

theorem ordered_energy {X : Type*} [MetricSpace X] [MeasurableSpace X] (x : Fin N → X) :
    ∑ i, ∑ j ∈ univ.erase i, -log (dist (x i) (x j)) = 2 * pairEnergy x :=
  Thermal.Cayley.ordered_sum x

/-! ## The line -/

theorem line_energy (hN : 0 < N) {ρ : ℝ → ℝ} (hρ : AdmissibleLine N ρ)
    (P : Measure (Fin N → ℝ)) [IsProbabilityMeasure P] (hP : HasDensity volume P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    Integrable (fun x => ρ x * log (ρ x)) ∧
      Integrable (fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * log |z.1 - z.2|) ∧
      selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) ≤
        ∫ x, pairEnergy x ∂P := by
  have he (x : Fin N → ℝ) :
      ∑ i, ∑ j ∈ univ.erase i, -log |x i - x j| = 2 * pairEnergy x := by
    simpa only [Real.dist_eq] using ordered_energy x
  obtain ⟨h1, h2, h3⟩ := LogGas.theoremL_line hN hρ.1.measurable hρ.1.nonneg hρ.1.mass hρ.2
    hρ.1.posLog P hP (hne.mono fun x hx i j hij => hx.ne hij)
    (by simpa only [he] using hH.const_mul 2)
  refine ⟨h1, h2, ?_⟩
  simp only [he, integral_const_mul] at h3
  simp only [selfEnergy, entropy, Real.dist_eq]
  linarith

theorem posLog_div {r : ℝ} (hN : 0 < N) (h0 : 0 ≤ r) :
    r / N * log⁺ (r / N) ≤ r * log⁺ r := by
  have h : r / N ≤ r := div_le_self h0 (Nat.one_le_cast.mpr hN)
  have h' : 0 ≤ r / N := div_nonneg h0 (Nat.cast_nonneg _)
  exact mul_le_mul h (monotoneOn_posLog (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) h) posLog_nonneg h0

theorem admissible_div {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X}
    (hN : 0 < N) {ρ : X → ℝ} (h : Admissible ν N ρ) :
    Admissible ν 1 fun x => ρ x / N := by
  refine ⟨h.measurable.div_const _, fun x => div_nonneg (h.nonneg x) (Nat.cast_nonneg _), ?_, ?_⟩
  · rw [integral_div, h.mass, Nat.cast_one, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  · refine h.posLog.mono' ?_ (ae_of_all _ fun x => ?_)
    · have := h.measurable
      exact (by fun_prop : Measurable fun x => ρ x / N * log⁺ (ρ x / N)).aestronglyMeasurable
    · rw [norm_of_nonneg (mul_nonneg (div_nonneg (h.nonneg x) (Nat.cast_nonneg _)) posLog_nonneg)]
      exact posLog_div hN (h.nonneg x)

/-- The law of one particle. -/
def single {X : Type*} [MeasurableSpace X] (ν : Measure X) (ρ : X → ℝ) : Measure (Fin 1 → X) :=
  (ν.withDensity fun x => ENNReal.ofReal (ρ x)).map fun x _ => x

theorem measurable_single {X : Type*} [MeasurableSpace X] :
    Measurable fun (x : X) (_ : Fin 1) => x := measurable_pi_iff.mpr fun _ => measurable_id

theorem single_prob {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X} {ρ : X → ℝ}
    (h : Admissible ν 1 ρ) : IsProbabilityMeasure (single ν ρ) := by
  have h1 : ∫ x, ρ x ∂ν = 1 := h.mass.trans Nat.cast_one
  have : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (ρ x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)) (ae_of_all _ h.nonneg), h1,
      ENNReal.ofReal_one]⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_single.aemeasurable).mpr this

theorem single_density {X : Type*} [MetricSpace X] [MeasurableSpace X] (ν : Measure X)
    (ρ : X → ℝ) : HasDensity ν (single ν ρ) ρ := by
  rw [HasDensity, Fin.sum_univ_one, single,
    Measure.map_map (measurable_pi_apply _) measurable_single]
  exact Measure.map_id

theorem pairEnergy_single {X : Type*} [MetricSpace X] [MeasurableSpace X] :
    (pairEnergy : (Fin 1 → X) → ℝ) = fun _ => 0 := by
  ext x
  simp [pairEnergy]

theorem scale_entropy {X : Type*} [MeasurableSpace X] {ν : Measure X} (hN : 0 < N) {ρ : X → ℝ}
    (hi : Integrable ρ ν) (h : Integrable (fun x => ρ x / N * log (ρ x / N)) ν) :
    Integrable (fun x => ρ x * log (ρ x)) ν := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ((h.const_mul (N : ℝ)).add (hi.mul_const (log N))).congr (ae_of_all _ fun x => ?_)
  rcases eq_or_ne (ρ x) 0 with h0 | h0
  · simp [h0]
  · simp only [Pi.add_apply, log_div h0 hN']
    field_simp
    ring

theorem line_facts (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) :
    Integrable (fun x => ρ x * log (ρ x)) ∧
      Integrable fun z : ℝ × ℝ => ρ z.1 * ρ z.2 * -log (dist z.1 z.2) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ha : AdmissibleLine 1 fun x => ρ x / N := by
    refine ⟨admissible_div hN h.1, (h.2.div_const (N : ℝ)).congr (ae_of_all _ fun x => ?_)⟩
    ring
  have := single_prob ha.1
  obtain ⟨h1, h2, -⟩ := line_energy one_pos ha _ (single_density volume _)
    (ae_of_all _ fun x => Function.injective_of_subsingleton x)
    (by rw [pairEnergy_single]; exact integrable_zero _ _ _)
  refine ⟨scale_entropy hN (Integrable.of_integral_ne_zero (h.1.mass.trans_ne hN')) h1,
    (h2.const_mul (-(N : ℝ) ^ 2)).congr (ae_of_all _ fun z => ?_)⟩
  simp only [Real.dist_eq]
  field_simp

theorem line_entropy (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) :
    Integrable (fun x => ρ x * log (ρ x)) := (line_facts hN h).1

theorem line_energy_sharp (hN : 0 < N) :
    let ρ : ℝ → ℝ := fun x => N / (π * (1 + x ^ 2))
    AdmissibleLine N ρ ∧ ∃ P : Measure (Fin N → ℝ), IsProbabilityMeasure P ∧
      HasDensity volume P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy volume ρ / 2 - entropy volume ρ / 2 - N / 2 * log (2 * π) := by
  have he (x : Fin N → ℝ) :
      ∑ i, ∑ j ∈ univ.erase i, -log |x i - x j| = 2 * pairEnergy x := by
    simpa only [Real.dist_eq] using ordered_energy x
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, ⟨h6, h7, h8⟩, h9⟩ := LogGas.theoremL_line_sharp hN
  simp only [he, integral_const_mul] at h8 h9
  refine ⟨⟨⟨h1, h2, h3, h5⟩, h4⟩, LogGas.cauchyLaw N, inferInstance, h6,
    h7.mono fun x hx i j hij => not_imp_not.mp (hx i j) hij, ?_, ?_⟩
  · refine (h8.const_mul (1 / 2)).congr (ae_of_all _ fun x => ?_)
    ring
  · change _ = selfEnergy volume (LogGas.cauchyDensity N) / 2 -
      entropy volume (LogGas.cauchyDensity N) / 2 - _
    simp only [selfEnergy, entropy, Real.dist_eq]
    linarith

/-! ## Angles -/

/-- The angle in `(0, 2 π]` of a point of the circle. -/
def angleOf (z : Circle) : ℝ :=
  if 0 < (z : ℂ).arg then (z : ℂ).arg else (z : ℂ).arg + 2 * π

theorem angleOf_mem (z : Circle) : angleOf z ∈ Set.Ioc 0 (2 * π) := by
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  have := pi_pos
  unfold angleOf
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem exp_angleOf (z : Circle) : Circle.exp (angleOf z) = z := by
  unfold angleOf
  split_ifs
  · exact Circle.exp_arg z
  · rw [Circle.periodic_exp, Circle.exp_arg]

theorem angleOf_exp {t : ℝ} (ht : t ∈ Set.Ioc 0 (2 * π)) : angleOf (Circle.exp t) = t := by
  have hs := angleOf_mem (Circle.exp t)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (exp_angleOf (Circle.exp t))
  have hp := two_pi_pos
  have h1 : (m : ℝ) < 1 := by
    by_contra! h
    nlinarith [ht.1, hs.2]
  have h2 : (-1 : ℝ) < m := by
    by_contra! h
    nlinarith [ht.2, hs.1]
  have h0 : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [hm, h0]
  simp

theorem measurable_angleOf : Measurable angleOf := by
  have h : Measurable fun z : Circle => (z : ℂ).arg :=
    Complex.measurable_arg.comp measurable_subtypeVal
  exact Measurable.ite (measurableSet_lt measurable_const h) h (h.add_const _)

theorem measurable_exp : Measurable Circle.exp := Circle.exp.continuous.measurable

theorem log_chord (s t : ℝ) :
    log |2 * sin ((s - t) / 2)| = log (dist (Circle.exp s) (Circle.exp t)) := by
  have h : log |2 * sin ((s - t) / 2)| = LogGas.chordLog (s - t) := by
    rw [log_abs, LogGas.chordLog]
  rw [h, LogGas.chordLog_eq_log_norm, ← dist_eq_norm]
  rfl

theorem integral_arc {g : Circle → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂arc = ∫ t in (0 : ℝ)..2 * π, g (Circle.exp t) := by
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  exact integral_map measurable_exp.aemeasurable hg.aestronglyMeasurable

theorem lintegral_arc {g : Circle → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂arc = ∫⁻ t in Set.Ioc 0 (2 * π), g (Circle.exp t) :=
  lintegral_map hg measurable_exp

theorem map_angleOf {ρ : Circle → ℝ} (hρ : Measurable ρ) :
    (arc.withDensity fun z => ENNReal.ofReal (ρ z)).map angleOf =
      (volume.restrict (Set.Ioc 0 (2 * π))).withDensity
        fun t => ENNReal.ofReal (ρ (Circle.exp t)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h1 : Measurable fun z => g (angleOf z) := hg.comp measurable_angleOf
  have h2 : Measurable fun z => ENNReal.ofReal (ρ z) * g (angleOf z) := hρ.ennreal_ofReal.mul h1
  rw [lintegral_map hg measurable_angleOf,
    lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal h1,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun t => ENNReal.ofReal (ρ (Circle.exp t)) from
        (hρ.comp measurable_exp).ennreal_ofReal) hg]
  refine (lintegral_arc h2).trans (setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  simp only [Pi.mul_apply, angleOf_exp ht]

theorem map_exp {ρ : Circle → ℝ} (hρ : Measurable ρ) :
    ((volume.restrict (Set.Ioc 0 (2 * π))).withDensity
      fun t => ENNReal.ofReal (ρ (Circle.exp t))).map Circle.exp =
      arc.withDensity fun z => ENNReal.ofReal (ρ z) := by
  rw [← map_angleOf hρ, Measure.map_map measurable_exp measurable_angleOf,
    show Circle.exp ∘ angleOf = id from funext exp_angleOf, Measure.map_id]

theorem map_marginals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (Fin N → X)) {T : X → Y} (hT : Measurable T) :
    ∑ i, (P.map fun x i => T (x i)).map (fun x => x i) =
      (∑ i, P.map fun x => x i).map T := by
  have hT' : Measurable fun (x : Fin N → X) i => T (x i) :=
    measurable_pi_iff.mpr fun i => hT.comp (measurable_pi_apply i)
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.map_sum hT.aemeasurable]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.map_map (measurable_pi_apply i) hT', Measure.map_map hT (measurable_pi_apply i)]
  rfl

/-! ## The circle -/

theorem measurable_pairEnergy : Measurable (pairEnergy : (Fin N → Circle) → ℝ) := by
  unfold pairEnergy
  fun_prop

theorem selfEnergy_arc {ρ : Circle → ℝ} (hρ : Measurable ρ) : selfEnergy arc ρ =
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      ρ (Circle.exp x) * ρ (Circle.exp y) * -log |2 * sin ((x - y) / 2)| := by
  have h1 (x : Circle) : Measurable fun y => ρ x * ρ y * -log (dist x y) := by fun_prop
  have h2 : Measurable fun x => ∫ y, ρ x * ρ y * -log (dist x y) ∂arc := by
    have h : Measurable fun z : Circle × Circle => ρ z.1 * ρ z.2 * -log (dist z.1 z.2) := by
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := arc)).measurable
  rw [selfEnergy, integral_arc h2]
  simp only [integral_arc (h1 _), log_chord]

theorem entropy_arc {ρ : Circle → ℝ} (hρ : Measurable ρ) : entropy arc ρ =
    ∫ x in (0 : ℝ)..2 * π, ρ (Circle.exp x) * log (ρ (Circle.exp x)) :=
  integral_arc (g := fun z => ρ z * log (ρ z)) (by fun_prop)

theorem angle_energy (x : Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, -log |2 * sin ((x i - x j) / 2)| =
      2 * pairEnergy fun i => Circle.exp (x i) := by
  simp only [log_chord]
  exact ordered_energy fun i => Circle.exp (x i)

theorem circle_energy (hN : 0 < N) {ρ : Circle → ℝ} (hρ : Admissible arc N ρ)
    (P : Measure (Fin N → Circle)) [IsProbabilityMeasure P] (hP : HasDensity arc P ρ)
    (hne : ∀ᵐ x ∂P, Function.Injective x) (hH : Integrable pairEnergy P) :
    IntegrableOn (fun z : ℝ × ℝ => ρ (Circle.exp z.1) * ρ (Circle.exp z.2) *
        log |2 * sin ((z.1 - z.2) / 2)|) (Set.Ioc 0 (2 * π) ×ˢ Set.Ioc 0 (2 * π)) ∧
      selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) ≤ ∫ x, pairEnergy x ∂P := by
  have hm := hρ.measurable
  have hT : Measurable fun (x : Fin N → Circle) i => angleOf (x i) :=
    measurable_pi_iff.mpr fun i => measurable_angleOf.comp (measurable_pi_apply i)
  let Q := P.map fun x i => angleOf (x i)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr ‹_›
  have hsum : Measurable fun x : Fin N → ℝ =>
      ∑ i, ∑ j ∈ univ.erase i, -log |2 * sin ((x i - x j) / 2)| := by fun_prop
  have he (x : Fin N → Circle) : ∑ i, ∑ j ∈ univ.erase i,
      -log |2 * sin ((angleOf (x i) - angleOf (x j)) / 2)| = 2 * pairEnergy x := by
    rw [angle_energy fun i => angleOf (x i)]
    simp only [exp_angleOf]
  have hQ : ∑ i, Q.map (fun x => x i) = (volume.restrict (Set.Ioc 0 (2 * π))).withDensity
      fun t => ENNReal.ofReal (ρ (Circle.exp t)) := by
    rw [map_marginals P measurable_angleOf, hP, map_angleOf hm]
  have hd : ∀ᵐ x ∂Q, ∀ i j, i ≠ j → x i ≠ x j := by
    refine (ae_map_iff hT.aemeasurable ?_).mpr ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
        fun _ => (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    · filter_upwards [hne] with x hx i j hij hs
      exact hx.ne hij (by rw [← exp_angleOf (x i), hs, exp_angleOf])
  have hi : Integrable (fun x : Fin N → ℝ =>
      ∑ i, ∑ j ∈ univ.erase i, -log |2 * sin ((x i - x j) / 2)|) Q := by
    refine (integrable_map_measure hsum.aestronglyMeasurable hT.aemeasurable).mpr ?_
    simpa only [Function.comp_def, he] using hH.const_mul 2
  have hmass : ∫ x in (0 : ℝ)..2 * π, ρ (Circle.exp x) = N := (integral_arc hm).symm.trans hρ.mass
  have hent : IntegrableOn (fun x => ρ (Circle.exp x) * log⁺ (ρ (Circle.exp x)))
      (Set.Ioc 0 (2 * π)) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_exp.aemeasurable).mp hρ.posLog
  obtain ⟨-, h2, h3⟩ := LogGas.theoremL_circle hN (hm.comp measurable_exp)
    (fun x => hρ.nonneg _) hmass hent Q hQ hd hi
  refine ⟨h2, ?_⟩
  rw [integral_map hT.aemeasurable hsum.aestronglyMeasurable] at h3
  simp only [he, integral_const_mul] at h3
  rw [selfEnergy_arc hm, entropy_arc hm]
  simp only [Function.comp_apply] at h3
  linarith

theorem circle_facts (hN : 0 < N) {ρ : Circle → ℝ} (h : Admissible arc N ρ) :
    Integrable (fun z => ρ z * log (ρ z)) arc ∧
      Integrable (fun z : Circle × Circle => ρ z.1 * ρ z.2 * -log (dist z.1 z.2)) (arc.prod arc) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm := h.measurable
  refine ⟨Thermal.entropy_of_posLog hm h.nonneg h.posLog, ?_⟩
  have ha := admissible_div hN h
  have := single_prob ha
  obtain ⟨h2, -⟩ := circle_energy one_pos ha _ (single_density arc _)
    (ae_of_all _ fun x => Function.injective_of_subsingleton x)
    (by rw [pairEnergy_single]; exact integrable_zero _ _ _)
  have hp : arc.prod arc = ((volume.restrict (Set.Ioc 0 (2 * π))).prod
      (volume.restrict (Set.Ioc 0 (2 * π)))).map (Prod.map Circle.exp Circle.exp) :=
    Measure.map_prod_map _ _ measurable_exp measurable_exp
  rw [hp, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (measurable_exp.prodMap measurable_exp).aemeasurable, Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod] at h2
  refine (h2.const_mul (-(N : ℝ) ^ 2)).congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, log_chord]
  field_simp

theorem lattice_mem (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (i : Fin N) :
    LogGas.latticePoint N t i ∈ Set.Ioc 0 (2 * π) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < 2 * π / N := div_pos two_pi_pos hN'
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  refine ⟨mul_pos hc (by linarith [ht.1]), ?_⟩
  calc 2 * π / N * (t + i) ≤ 2 * π / N * N :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc.le
    _ = 2 * π := div_mul_cancel₀ _ hN'.ne'

theorem circle_energy_sharp (hN : 0 < N) :
    let ρ : Circle → ℝ := fun _ => N / (2 * π)
    Admissible arc N ρ ∧ ∃ P : Measure (Fin N → Circle), IsProbabilityMeasure P ∧
      HasDensity arc P ρ ∧ (∀ᵐ x ∂P, Function.Injective x) ∧ Integrable pairEnergy P ∧
      ∫ x, pairEnergy x ∂P =
        selfEnergy arc ρ / 2 - entropy arc ρ / 2 - N / 2 * log (2 * π) := by
  intro ρ
  have hm : Measurable ρ := measurable_const
  have h0 (z : Circle) : 0 ≤ ρ z := by positivity
  obtain ⟨h1, -, h3, h4⟩ := LogGas.theoremL_circle_sharp hN
  have hT : Measurable fun (x : Fin N → ℝ) i => Circle.exp (x i) :=
    measurable_pi_iff.mpr fun i => measurable_exp.comp (measurable_pi_apply i)
  let P := (LogGas.latticeLaw N).map fun x i => Circle.exp (x i)
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hd : HasDensity arc P ρ := by
    rw [HasDensity, map_marginals _ measurable_exp, h1]
    exact map_exp hm
  simp only [angle_energy] at h3 h4
  refine ⟨⟨hm, h0, hd.mass hm h0,
    integrable_const (N / (2 * π) * log⁺ (N / (2 * π)))⟩, P, hP, hd, ?_, ?_, ?_⟩
  · have hs : MeasurableSet {x : Fin N → Circle | Function.Injective x} := by
      have : {x : Fin N → Circle | Function.Injective x} =
          ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {x | x i ≠ x j} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j hij => h.ne hij, fun h i j hij => not_imp_not.mp (h i j) hij⟩
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
        fun _ => (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    refine (ae_map_iff hT.aemeasurable hs).mpr ?_
    refine (ae_map_iff LogGas.measurable_latticePoint.aemeasurable (hT hs)).mpr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht i j hij => ?_)
    have hr := congrArg angleOf hij
    rw [angleOf_exp (lattice_mem hN ht i), angleOf_exp (lattice_mem hN ht j)] at hr
    exact not_imp_not.mp (LogGas.latticePoint_ne t) hr
  · refine (integrable_map_measure measurable_pairEnergy.aestronglyMeasurable
      hT.aemeasurable).mpr ?_
    refine (h3.const_mul (1 / 2)).congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply]
    ring
  · rw [selfEnergy_arc hm, entropy_arc hm,
      integral_map hT.aemeasurable measurable_pairEnergy.aestronglyMeasurable]
    rw [integral_const_mul] at h4
    linarith

/-! ## The discriminant inequalities -/

theorem discriminant_line (x : Fin N → ℝ) (w : Fin N → ℂ) (hw : ∀ j, 0 < (w j).im) :
    (∏ i, ∏ k ∈ Ioi i, |x i - x k| ^ 2) * ∏ j, ∏ l, ‖w j - conj (w l)‖ ≤
      ∏ i, ((∑ j, 2 * (w j).im / ‖(x i : ℂ) - w j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - w j‖ ^ 2) := by
  have h := LogGas.discriminant_inequality_line x w hw
  rw [prod_mul_distrib, mul_comm (∏ i, ∑ j, _)]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  rw [sq_abs]
  ring

theorem discriminant_circle (x : Fin N → Circle) (a : Fin N → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    (∏ i, ∏ k ∈ Ioi i, dist (x i) (x k) ^ 2) * ∏ j, ∏ l, ‖1 - conj (a j) * a l‖ ≤
      ∏ i, ((∑ j, (1 - ‖a j‖ ^ 2) / ‖(x i : ℂ) - a j‖ ^ 2) * ∏ j, ‖(x i : ℂ) - a j‖ ^ 2) := by
  have h := LogGas.discriminant_inequality_circle (fun i => (x i : ℂ)) a
    (fun i => Circle.norm_coe _) ha
  rw [prod_mul_distrib, mul_comm (∏ i, ∑ j, _)]
  refine le_of_eq_of_le ?_ h
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
    rw [dist_comm, ← dist_eq_norm]
    rfl
  · exact Finset.prod_comm

end LogGas1D
