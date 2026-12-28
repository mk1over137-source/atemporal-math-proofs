-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import GasStatic

/-!
# The free energy on the line, in the notation of the statements

The stereographic coordinate `x ↦ (1 + i x) / (1 - i x)` carries the Gibbs density and the Cauchy
densities on the line to the Gibbs density and the Poisson kernels on the circle.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LogGas1D

open Thermal.Cayley (point points jac det density joint pull_density pull_joint point_change
  configuration_change lineDensity lineJoint)

variable {N : ℕ} {β : ℝ}

theorem densityPart_line (β : ℝ) (ρ : ℝ → ℝ) :
    densityPart volume β ρ = β / 2 * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
      (1 - β / 2) * ∫ x, ρ x * log (ρ x) := by
  simp only [densityPart, selfEnergy, entropy, Real.dist_eq]

theorem line_bound (hN : 0 < N) (hβ : 0 < β) {ρ : ℝ → ℝ}
    {P : (Fin N → ℝ) → ℝ} (hρ : AdmissibleLine N ρ) (hP : IsJointDensity volume P ρ) :
    ((densityPart volume β ρ - cost N β : ℝ) : EReal) ≤ freeEnergy volume β P := by
  rw [densityPart_line, cost_eq]
  exact Thermal.line_free_energy hβ hN hP.measurable hP.nonneg hP.mass hρ.1.measurable hρ.1.nonneg
    hP.marginals hρ.2 hρ.1.posLog

theorem line_least (hN : 0 < N) (hβ : 0 < β) : IsLeast (lineCosts N β) (cost N β) := by
  refine ⟨fun _ _ => line_bound hN hβ, fun c hc => ?_⟩
  rw [cost_eq]
  refine (Thermal.line_optimal hβ hN).2 fun P ρ hP hp h1 hm h0 hd hl hi => ?_
  have hj : IsJointDensity volume P ρ := ⟨hP, hp, h1, hd⟩
  have := hj.isProbabilityMeasure
  have h := hc ρ P ⟨⟨hm, h0, hj.marginals.mass hm h0, hi⟩, hl⟩ hj
  rwa [densityPart_line] at h

/-! ## Cauchy densities and Poisson kernels -/

theorem coe_point (x : ℝ) : (point x : ℂ) = (1 + Complex.I * x) / (1 - Complex.I * x) := by
  have hc : cos (arctan x) ≠ 0 := (cos_arctan_pos x).ne'
  have ht : sin (arctan x) = x * cos (arctan x) := by
    rw [← tan_mul_cos hc, tan_arctan]
  have hd : (1 - Complex.I * x : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have h1 : Complex.exp (arctan x * Complex.I) =
      cos (arctan x) * (1 + Complex.I * x) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ht]
    push_cast
    ring
  have h2 : Complex.exp (-(arctan x * Complex.I)) =
      cos (arctan x) * (1 - Complex.I * x) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ht]
    push_cast
    ring
  have hc' : (cos (arctan x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [eq_div_iff hd]
  apply mul_left_cancel₀ hc'
  rw [← h1, mul_left_comm, ← h2, point, Circle.coe_exp, LogGas.cayley, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The parameter in the disk of a point of the upper half plane. -/
def toDisk (w : ℂ) : ℂ := (1 + Complex.I * w) / (1 - Complex.I * w)

/-- The inverse of `toDisk`. -/
def toPlane (a : ℂ) : ℂ := Complex.I * (1 - a) / (1 + a)

theorem normSq_minus (w : ℂ) : ‖1 - Complex.I * w‖ ^ 2 = (1 + w.im) ^ 2 + w.re ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem normSq_plus (w : ℂ) : ‖1 + Complex.I * w‖ ^ 2 = (1 - w.im) ^ 2 + w.re ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem minus_pos {w : ℂ} (hw : 0 ≤ w.im) : 0 < ‖1 - Complex.I * w‖ ^ 2 := by
  rw [normSq_minus]
  positivity

theorem one_sub_toDisk {w : ℂ} (hw : 0 ≤ w.im) :
    1 - ‖toDisk w‖ ^ 2 = 4 * w.im / ‖1 - Complex.I * w‖ ^ 2 := by
  rw [toDisk, norm_div, div_pow, eq_div_iff (minus_pos hw).ne', sub_mul,
    div_mul_cancel₀ _ (minus_pos hw).ne', normSq_minus, normSq_plus]
  ring

theorem toDisk_lt {w : ℂ} (hw : 0 < w.im) : ‖toDisk w‖ < 1 := by
  have h := one_sub_toDisk hw.le
  have h' : 0 < 4 * w.im / ‖1 - Complex.I * w‖ ^ 2 := div_pos (by linarith) (minus_pos hw.le)
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (by linarith)

theorem one_add_ne {a : ℂ} (ha : ‖a‖ < 1) : 1 + a ≠ 0 := fun h => by
  rw [show a = -1 by linear_combination h, norm_neg, norm_one] at ha
  exact lt_irrefl _ ha

theorem toDisk_toPlane {a : ℂ} (ha : ‖a‖ < 1) : toDisk (toPlane a) = a := by
  have h := one_add_ne ha
  have h1 : Complex.I * toPlane a = -(1 - a) / (1 + a) := by
    rw [toPlane, ← mul_div_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [toDisk, h1]
  field_simp
  ring

theorem toPlane_im {a : ℂ} (ha : ‖a‖ < 1) : 0 < (toPlane a).im := by
  have h : 0 < Complex.normSq (1 + a) := Complex.normSq_pos.mpr (one_add_ne ha)
  have h2 : ‖a‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).mpr ha
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  have he : (toPlane a).im = (1 - (a.re * a.re + a.im * a.im)) / Complex.normSq (1 + a) := by
    rw [toPlane, Complex.div_im]
    simp
    ring
  rw [he]
  exact div_pos (by linarith) h

theorem jac_poisson {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    jac x * poisson (toDisk w) (point x) = cauchy w x := by
  have h1 : (1 - Complex.I * w : ℂ) ≠ 0 := fun h => by
    have := minus_pos hw.le
    rw [h] at this
    simp at this
  have h2 : (1 - Complex.I * x : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have h3 : ‖1 - Complex.I * (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
    rw [normSq_minus]
    simp
  have hd : (point x : ℂ) - toDisk w =
      2 * Complex.I * (x - w) / ((1 - Complex.I * x) * (1 - Complex.I * w)) := by
    rw [coe_point, toDisk]
    field_simp
    ring
  have h4 : ‖(point x : ℂ) - toDisk w‖ ^ 2 =
      4 * ‖(x : ℂ) - w‖ ^ 2 / ((1 + x ^ 2) * ‖1 - Complex.I * w‖ ^ 2) := by
    rw [hd, norm_div, norm_mul, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, mul_pow, h3]
    norm_num
  have h5 : 0 < ‖(x : ℂ) - w‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr fun h => ?_) 2
    have := congrArg Complex.im h
    simp at this
    exact hw.ne' this
  have h6 := minus_pos hw.le
  rw [poisson, one_sub_toDisk hw.le, h4, cauchy, jac]
  field_simp

theorem sum_cauchy {w : Fin N → ℂ} (hw : ∀ j, 0 < (w j).im) :
    (fun x => ∑ j, cauchy (w j) x) = lineDensity fun z => ∑ j, poisson (toDisk (w j)) z := by
  ext x
  simp only [lineDensity, Finset.mul_sum, jac_poisson (hw _)]

/-! ## Almost everywhere equality -/

theorem transfer_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {J : X → ℝ} {q r : Y → ℝ} {p s : X → ℝ}
    (h : Thermal.Cayley.Jacobian μ ν T J) (hq : Measurable q) (hr : Measurable r)
    (hp : ∀ x, J x * q (T x) = p x) (hs : ∀ x, J x * r (T x) = s x) :
    q =ᵐ[ν] r ↔ p =ᵐ[μ] s := by
  rw [← h.map]
  refine (ae_map_iff h.forward.aemeasurable (measurableSet_eq_fun hq hr)).trans ?_
  refine (ae_withDensity_iff h.measurable.ennreal_ofReal).trans ?_
  refine Filter.eventually_congr (ae_of_all _ fun x => ?_)
  have hj := h.positive x
  rw [← hp, ← hs, mul_right_inj' hj.ne']
  exact ⟨fun k => k (ENNReal.ofReal_pos.mpr hj).ne', fun k _ => k⟩

theorem measurable_poisson (a : ℂ) : Measurable (poisson a) := by
  unfold poisson
  exact measurable_const.div (measurable_const.mul
    ((measurable_subtypeVal.sub_const a).norm.pow_const 2))

theorem profile_line {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    (∃ a : Fin N → ℂ, (∀ j, ‖a j‖ < 1) ∧ (β < 2 → ∀ i j, a i = a j) ∧
        density ρ =ᵐ[arc] fun z => ∑ j, poisson (a j) z) ↔
      ∃ w : Fin N → ℂ, (∀ j, 0 < (w j).im) ∧ (β < 2 → ∀ i j, w i = w j) ∧
        ρ =ᵐ[volume] fun x => ∑ j, cauchy (w j) x := by
  have key (w : Fin N → ℂ) (hw : ∀ j, 0 < (w j).im) :
      (density ρ =ᵐ[arc] fun z => ∑ j, poisson (toDisk (w j)) z) ↔
        ρ =ᵐ[volume] fun x => ∑ j, cauchy (w j) x :=
    transfer_ae point_change (Thermal.Cayley.measurable_density hρ)
      (Finset.measurable_fun_sum _ fun j _ => measurable_poisson _) (pull_density ρ)
      fun x => (congrFun (sum_cauchy hw) x).symm
  constructor
  · rintro ⟨a, ha, he, hr⟩
    refine ⟨fun j => toPlane (a j), fun j => toPlane_im (ha j),
      fun hb i j => congrArg _ (he hb i j), (key _ fun j => toPlane_im (ha j)).mp ?_⟩
    simpa only [toDisk_toPlane (ha _)] using hr
  · rintro ⟨w, hw, he, hr⟩
    exact ⟨fun j => toDisk (w j), fun j => toDisk_lt (hw j),
      fun hb i j => congrArg _ (he hb i j), (key w hw).mpr hr⟩

/-! ## The Gibbs density -/

theorem AdmissibleLine.integrable (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) :
    Integrable ρ :=
  Integrable.of_integral_ne_zero (h.1.mass.trans_ne (Nat.cast_ne_zero.mpr hN.ne'))

theorem integrable_chord {ρ : Circle → ℝ} (hi : Integrable ρ arc) (h0 : ∀ z, 0 ≤ ρ z)
    (hS : Integrable (fun z => ρ z * log (ρ z)) arc) (x : Circle) :
    Integrable (fun y => ρ y * -log (dist x y)) arc := by
  have := Thermal.Weighted.haar_nullSingleton arc
  refine (((hi.mul_const (log 2)).add (hS.abs.const_mul 2)).add
    ((Thermal.Poisson.singular_integrable arc x).const_mul 2)).mono'
    (hi.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [arc.ae_ne x] with y hy
  have hd : dist x y ≤ 2 := by
    change dist (x : ℂ) y ≤ 2
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Circle.norm_coe]
    norm_num
  exact Thermal.Poisson.log_bound (h0 y) (dist_pos.mpr (Ne.symm hy)) hd
    (by linarith [dist_nonneg (x := x) (y := y)])

theorem density_facts (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) :
    Integrable (density ρ) arc ∧ Integrable (fun z => density ρ z * log (density ρ z)) arc ∧
      Integrable fun x => ρ x * log (jac x) := by
  have hi := h.integrable hN
  have ha := Thermal.Cayley.integrable_log_jac h.1.measurable h.1.nonneg hi h.2
  have hm := Thermal.Cayley.measurable_density h.1.measurable
  refine ⟨(point_change.integrable hm).mpr (by simpa only [pull_density] using hi),
    (point_change.entropy hm (pull_density ρ)
      (line_entropy hN h) ha).1, ha⟩

theorem potential_line (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) (x : ℝ) :
    potential volume ρ x = potential arc (density ρ) (point x) + N / 2 * log (jac x) +
      (∫ y, ρ y * log (jac y)) / 2 := by
  obtain ⟨h1, h2, h3⟩ := density_facts hN h
  have hd0 := Thermal.Cayley.density_nonneg h.1.nonneg
  have hm : Measurable fun z => density ρ z * -log (dist (point x) z) :=
    (Thermal.Cayley.measurable_density h.1.measurable).mul (by fun_prop)
  have hc := (point_change.integrable hm).mp (integrable_chord h1 hd0 h2 (point x))
  have hi := h.integrable hN
  have hu : potential arc (density ρ) (point x) =
      ∫ y, jac y * (density ρ (point y) * -log (dist (point x) (point y))) :=
    point_change.integral hm
  have he : potential volume ρ x =
      ∫ y, jac y * (density ρ (point y) * -log (dist (point x) (point y))) +
        ρ y * (log (jac x) / 2) + ρ y * log (jac y) / 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    rw [← mul_assoc (jac y), pull_density, Thermal.Cayley.kernel hy.symm]
    ring
  have h5 := hi.mul_const (log (jac x) / 2)
  have h6 : Integrable fun y => jac y * (density ρ (point y) *
      -log (dist (point x) (point y))) + ρ y * (log (jac x) / 2) := hc.add h5
  rw [he, hu, integral_add h6 (h3.div_const 2), integral_add hc h5, integral_mul_const, h.1.mass, integral_div]
  ring

/-- The weight in the definition of `gibbs`. -/
def weight {X : Type*} [MetricSpace X] [MeasurableSpace X] (ν : Measure X) (γ : ℝ) (ρ : X → ℝ)
    (x : Fin N → X) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, dist (x i) (x j)) ^ (2 * γ) *
    ∏ i, exp (2 * γ * potential ν ρ (x i)) * (ρ (x i) / N) ^ (1 - γ)

theorem weight_zero {X : Type*} [MetricSpace X] [MeasurableSpace X] (ν : Measure X) {γ : ℝ}
    (hγ : 0 < γ) (ρ : X → ℝ) {x : Fin N → X} (hx : ¬Function.Injective x) :
    weight ν γ ρ x = 0 := by
  have h : ∏ i, ∏ j ∈ Ioi i, dist (x i) (x j) = 0 := by
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, he, hne⟩ := hx
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact prod_eq_zero (mem_univ i) (prod_eq_zero (Finset.mem_Ioi.mpr hl) (by rw [he, dist_self]))
    · exact prod_eq_zero (mem_univ j) (prod_eq_zero (Finset.mem_Ioi.mpr hl) (by rw [he, dist_self]))
  rw [weight, h, zero_rpow (by linarith), zero_mul]

theorem chord_line {x : Fin N → ℝ} (hx : Function.Injective x) (γ : ℝ) :
    (∏ i, ∏ j ∈ Ioi i, dist (x i) (x j)) ^ (2 * γ) =
      (∏ i, ∏ j ∈ Ioi i, dist (points x i) (points x j)) ^ (2 * γ) *
        exp (-γ * (N - 1) * log (det x)) := by
  have hy : Function.Injective (points x) := (Function.LeftInverse.injective Thermal.Cayley.back_point).comp hx
  have h := Thermal.Cayley.pairSum_points hx
  rw [Thermal.pairSum_eq hx, Thermal.pairSum_eq hy] at h
  change Thermal.chordProduct x ^ _ = Thermal.chordProduct (points x) ^ _ * _
  rw [rpow_def_of_pos (Thermal.chordProduct_pos hx), rpow_def_of_pos (Thermal.chordProduct_pos hy),
    ← exp_add]
  congr 1
  linear_combination γ * h

theorem weight_line (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) {γ : ℝ} (hγ : 0 < γ)
    (x : Fin N → ℝ) :
    weight volume γ ρ x = exp (γ * N * ∫ y, ρ y * log (jac y)) *
      (det x * weight arc γ (density ρ) (points x)) := by
  by_cases hx : Function.Injective x
  swap
  · have hy : ¬Function.Injective (points x) := fun k => hx (k.of_comp)
    rw [weight_zero _ hγ _ hx, weight_zero _ hγ _ hy, mul_zero, mul_zero]
  set A := ∫ y, ρ y * log (jac y) with hA
  have hf (i : Fin N) : exp (2 * γ * potential volume ρ (x i)) * (ρ (x i) / N) ^ (1 - γ) =
      exp (γ * A) * exp ((γ * N + (1 - γ)) * log (jac (x i))) *
        (exp (2 * γ * potential arc (density ρ) (points x i)) *
          (density ρ (points x i) / N) ^ (1 - γ)) := by
    have hj := Thermal.Cayley.jac_pos (x i)
    have hd := Thermal.Cayley.density_nonneg h.1.nonneg (point (x i))
    rw [show ρ (x i) / N = jac (x i) * (density ρ (point (x i)) / N) by
        rw [← mul_div_assoc, pull_density],
      mul_rpow hj.le (div_nonneg hd (Nat.cast_nonneg _)), potential_line hN h, ← hA,
      rpow_def_of_pos hj]
    change _ = _ * (exp (2 * γ * potential arc (density ρ) (point (x i))) *
      (density ρ (point (x i)) / N) ^ (1 - γ))
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    ring
  rw [weight, weight, chord_line hx, Finset.prod_congr rfl fun i _ => hf i, prod_mul_distrib,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_natCast_mul, ← exp_sum, ← mul_sum,
    ← Thermal.Cayley.log_det]
  have hdet : det x = exp (log (det x)) := (exp_log (Thermal.Cayley.det_pos x)).symm
  have he : exp (γ * N * A) * det x = exp (-γ * (N - 1) * log (det x)) *
      (exp (N * (γ * A)) * exp ((γ * N + (1 - γ)) * log (det x))) := by
    conv_lhs => rw [hdet]
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [← mul_assoc (exp (γ * N * A)), he]
  ring

theorem measurable_potential {ρ : Circle → ℝ} (hρ : Measurable ρ) :
    Measurable (potential arc ρ) := Thermal.Poisson.measurable_circlePotential arc hρ

theorem measurable_weight {ρ : Circle → ℝ} (hρ : Measurable ρ) (γ : ℝ) :
    Measurable (weight arc γ ρ : (Fin N → Circle) → ℝ) := by
  have := measurable_potential hρ
  unfold weight
  fun_prop

theorem gibbs_line (hN : 0 < N) {ρ : ℝ → ℝ} (h : AdmissibleLine N ρ) {γ : ℝ} (hγ : 0 < γ)
    (x : Fin N → ℝ) :
    det x * gibbs arc γ (density ρ) (points x) = gibbs volume γ ρ x := by
  have hm := measurable_weight (N := N) (Thermal.Cayley.measurable_density h.1.measurable) γ
  have hz : ∫ y, weight volume γ ρ y ∂product volume N =
      exp (γ * N * ∫ y, ρ y * log (jac y)) *
        ∫ y, weight arc γ (density ρ) y ∂product arc N := by
    simp only [weight_line hN h hγ, integral_const_mul]
    congr 1
    exact (configuration_change.integral hm).symm
  change det x * (weight arc γ (density ρ) (points x) / ∫ y, weight arc γ (density ρ) y
    ∂product arc N) = weight volume γ ρ x / ∫ y, weight volume γ ρ y ∂product volume N
  rw [hz, weight_line hN h hγ, mul_div_mul_left _ _ (exp_pos _).ne', mul_div_assoc]

theorem line_equality (hN : 0 < N) (hβ : 0 < β) {ρ : ℝ → ℝ}
    {P : (Fin N → ℝ) → ℝ} (hρ : AdmissibleLine N ρ) (hP : IsJointDensity volume P ρ) :
    ((densityPart volume β ρ - cost N β : ℝ) : EReal) = freeEnergy volume β P ↔
      (β ≤ 2 ∨ N = 1) ∧
      (∃ w : Fin N → ℂ, (∀ j, 0 < (w j).im) ∧ (β < 2 → ∀ i j, w i = w j) ∧
        ρ =ᵐ[volume] fun x => ∑ j, cauchy (w j) x) ∧
      P =ᵐ[product volume N] gibbs volume (min (β / 2) 1) ρ := by
  have hb : β ≤ 2 ↔ β / 2 ≤ 1 := by constructor <;> intro h <;> linarith
  have hr : 0 < min (β / 2) 1 := lt_min (half_pos hβ) one_pos
  have hd := Thermal.Cayley.measurable_density hρ.1.measurable
  have hg : joint P =ᵐ[product arc N] gibbs arc (min (β / 2) 1) (density ρ) ↔
      P =ᵐ[product volume N] gibbs volume (min (β / 2) 1) ρ :=
    transfer_ae configuration_change (Thermal.Cayley.measurable_joint hP.measurable)
      ((measurable_weight hd _).div_const _) (pull_joint P) (gibbs_line hN hρ hr)
  rw [densityPart_line, cost_eq, ← profile_line hρ.1.measurable, ← profiles_iff, hb, ← hg]
  exact Thermal.line_free_energy_eq_iff hβ hN hP.measurable hP.nonneg hP.mass hρ.1.measurable
    hρ.1.nonneg hP.marginals hρ.2 hρ.1.posLog

theorem line_attained (hN : 0 < N) (hβ : 0 < β) (h2 : β ≤ 2 ∨ N = 1)
    {w : Fin N → ℂ} (hw : ∀ j, 0 < (w j).im) (he : β < 2 → ∀ i j, w i = w j) :
    let ρ := fun x => ∑ j, cauchy (w j) x
    let P : (Fin N → ℝ) → ℝ := gibbs volume (min (β / 2) 1) ρ
    AdmissibleLine N ρ ∧ IsJointDensity volume P ρ ∧
      ((densityPart volume β ρ - cost N β : ℝ) : EReal) = freeEnergy volume β P := by
  obtain ⟨h1, -, h3, -, h4⟩ := attained hN hβ h2 (fun j => toDisk_lt (hw j))
    fun hb i j => congrArg _ (he hb i j)
  rw [← sum_cauchy hw] at h3 h4
  dsimp only at h3 h4 ⊢
  set ρ := fun x => ∑ j, cauchy (w j) x with hr
  have hρ : AdmissibleLine N ρ :=
    ⟨⟨h3.measurable, h3.positive, h3.intensity, h3.entropy⟩, h3.moment⟩
  have hd : density ρ =ᵐ[arc] fun z => ∑ j, poisson (toDisk (w j)) z := by
    rw [hr, sum_cauchy hw]
    exact Thermal.Cayley.recover_density h1.measurable
  have hu : potential arc (density ρ) =
      potential arc fun z => ∑ j, poisson (toDisk (w j)) z := by
    ext x
    refine integral_congr_ae ?_
    filter_upwards [hd] with y hy
    rw [hy]
  have hq (x : Fin N → ℝ) : weight arc (min (β / 2) 1) (density ρ) (points x) =
      weight arc (min (β / 2) 1) (fun z => ∑ j, poisson (toDisk (w j)) z) (points x) := by
    have hx (y : ℝ) : density ρ (point y) = ∑ j, poisson (toDisk (w j)) (point y) := by
      apply mul_left_cancel₀ (Thermal.Cayley.jac_pos y).ne'
      rw [pull_density, hr, sum_cauchy hw]
      rfl
    unfold weight
    rw [hu]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    change _ * (density ρ (point (x i)) / N) ^ _ = _
    rw [hx]
    rfl
  have hm := measurable_weight (N := N) (Thermal.Cayley.measurable_density hρ.1.measurable)
    (min (β / 2) 1)
  have hm' := measurable_weight (N := N) h1.measurable (min (β / 2) 1)
  have hP : (gibbs volume (min (β / 2) 1) ρ : (Fin N → ℝ) → ℝ) =
      lineJoint (gibbs arc (min (β / 2) 1) fun z => ∑ j, poisson (toDisk (w j)) z) := by
    ext x
    rw [← gibbs_line hN hρ (lt_min (half_pos hβ) one_pos)]
    change det x * (weight _ _ _ _ / ∫ y, weight _ _ _ y ∂product arc N) =
      det x * (weight _ _ _ _ / ∫ y, weight _ _ _ y ∂product arc N)
    have hi : ∫ y, weight arc (min (β / 2) 1) (density ρ) y ∂product arc N =
        ∫ y, weight arc (min (β / 2) 1) (fun z => ∑ j, poisson (toDisk (w j)) z) y
          ∂product arc N := by
      refine (configuration_change.integral hm).trans
        (Eq.trans ?_ (configuration_change.integral hm').symm)
      simp only [hq]
    rw [hq, hi]
  rw [hP]
  refine ⟨hρ, ⟨h3.law, h3.nonneg, h3.mass, h3.marginal⟩, ?_⟩
  rw [two_mul_half] at h4
  rw [densityPart_line, cost_eq]
  exact h4

end LogGas1D
