module
-- mk1over137-source · ORCID https://orcid.org/0009-0008-0270-2045
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# Global packing from a local loss estimate

The overlap envelope is integrated using the radial integration formula in
three dimensions. The density and loss are integrated in ordinary volume.
The local estimate includes the factor 3/(4π) from the normalized energy.
-/

open MeasureTheory Real Set
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Radial profile of the overlap envelope, without the outer factor B³. -/
noncomputable def packingProfile (a b : ℝ) : ℝ → ℝ :=
  (Iic b).indicator (fun s ↦ (max a s ^ 3)⁻¹)

private lemma packing_radial {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioi (0 : ℝ), t^2 * packingProfile a b t) =
      1/3 + Real.log (b/a) := by
  have hb := ha.trans_le hab
  let p := fun t : ℝ ↦ t^2 * (max a t ^ 3)⁻¹
  have hc : Continuous p := by
    unfold p
    exact (continuous_id'.pow 2).mul
      (((continuous_const.max continuous_id').pow 3).inv₀
        (fun s => (pow_ne_zero 3 (ha.trans_le (le_max_left a s)).ne')))
  have heq (t : ℝ) : t^2 * packingProfile a b t = (Iic b).indicator p t := by
    by_cases h : t ∈ Iic b <;> simp [p, packingProfile, h]
  simp_rw [heq]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hb.le, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0:ℝ) a) (hc.intervalIntegrable a b)]
  congr 1
  · have h0 : Set.EqOn p (fun t : ℝ ↦ t^2 * (a^3)⁻¹) (uIcc 0 a) := by
      rw [uIcc_of_le ha.le]
      intro t ht
      simp only [p, max_eq_left ht.2]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
    field_simp
  · have h1 : Set.EqOn p (fun t : ℝ ↦ t⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro t ht
      have ht0 := ha.trans_le ht.1
      simp only [p, max_eq_right ht.1]
      field_simp
    rw [intervalIntegral.integral_congr h1, integral_inv_of_pos ha hb]

theorem packing_envelope_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : V) :
    (∫ y : V, packingProfile a b ‖x-y‖) =
      (4 * π / 3) * (1 + 3 * Real.log (b/a)) := by
  rw [integral_sub_left_eq_self (fun t : V => packingProfile a b ‖t‖) volume x,
    integral_fun_norm_addHaar (volume : Measure V) (packingProfile a b)]
  simp only [finrank_euclideanSpace_fin, show (3 : ℕ)-1 = 2 by norm_num, smul_eq_mul,
    nsmul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 by norm_num), packing_radial ha hab]
  norm_num
  ring

theorem packing_envelope_integrable {a b : ℝ} (ha : 0 < a) (x : V) :
    Integrable (fun y : V => packingProfile a b ‖x-y‖) := by
  apply Integrable.comp_sub_left (f := fun z : V => packingProfile a b ‖z‖)
  have hc : Continuous (fun z : V => (max a ‖z‖ ^ 3)⁻¹) := by
    exact ((continuous_const.max continuous_norm).pow 3).inv₀
      (fun z => pow_ne_zero 3 (ha.trans_le (le_max_left a ‖z‖)).ne')
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0:V) b)
  have heq : (fun z : V => packingProfile a b ‖z‖) =
      (Metric.closedBall (0:V) b).indicator (fun z => (max a ‖z‖ ^ 3)⁻¹) := by
    ext z
    simp [packingProfile, indicator, Metric.mem_closedBall]
  rw [heq]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr hi

/-- The unnormalized overlap kernel. The first argument of the pair is the
point where the density is measured, the second is the ball center. -/
noncomputable def packingKernel (B e : ℝ) (r : V → ℝ) (x y : V) : ℝ := by
  classical
  exact if ‖x-y‖ ≤ B*r y ∧ (1-e)*r y ≤ r x ∧ r x ≤ (1+e)*r y then
    (r y ^ 3)⁻¹ else 0

theorem packingKernel_measurable {B e : ℝ} {r : V → ℝ} (hr : Measurable r) :
    Measurable (fun p : V × V => packingKernel B e r p.1 p.2) := by
  unfold packingKernel
  apply Measurable.ite
  · have hx : Measurable (fun p : V × V => r p.1) := hr.comp measurable_fst
    have hy : Measurable (fun p : V × V => r p.2) := hr.comp measurable_snd
    exact (measurableSet_le (measurable_fst.sub measurable_snd).norm
      (measurable_const.mul hy)).inter
      ((measurableSet_le (measurable_const.mul hy) hx).inter
        (measurableSet_le hx (measurable_const.mul hy)))
  · fun_prop
  · exact measurable_const

theorem packingKernel_nonneg {B e : ℝ} {r : V → ℝ} (hr0 : ∀ y, 0 < r y)
    (x y : V) : 0 ≤ packingKernel B e r x y := by
  have := hr0 y
  unfold packingKernel
  split <;> positivity

theorem packingKernel_le {B e : ℝ} {r : V → ℝ} (hr0 : ∀ y, 0 < r y)
    (hB : 0 < B) (he : 0 ≤ e) (he' : e < 1) (x y : V) :
    packingKernel B e r x y ≤ B^3 * packingProfile (B*(r x/(1+e))) (B*(r x/(1-e))) ‖x-y‖ := by
  have hme : 0 < 1-e := by linarith
  have hpe : 0 < 1+e := by positivity
  have hx := hr0 x
  have hy := hr0 y
  have hpos : 0 < B*(r x/(1+e)) := by positivity
  have hmaxpos := hpos.trans_le (le_max_left _ ‖x-y‖)
  unfold packingKernel
  split
  · rename_i h
    obtain ⟨hs,hlo,hhi⟩ := h
    have hmem : ‖x-y‖ ∈ Iic (B * (r x / (1-e))) := by
      exact hs.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' hme).mpr hlo) hB.le)
    rw [packingProfile, indicator_of_mem hmem]
    have hmax : max (B*(r x/(1+e))) ‖x-y‖ ≤ B*r y :=
      max_le (mul_le_mul_of_nonneg_left ((div_le_iff₀' hpe).mpr hhi) hB.le) hs
    calc
      _ = B^3 * ((B*r y)^3)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ hmaxpos.le hmax 3)) (by positivity)
  · rw [packingProfile, indicator]
    split <;> positivity

theorem packing_overlap {r : V → ℝ} {B e : ℝ}
    (hr : Measurable r) (hr0 : ∀ y, 0 < r y)
    (hB : 0 < B) (he : 0 ≤ e) (he' : e < 1) (x : V) :
    Integrable (packingKernel B e r x) ∧
      (∫ y, packingKernel B e r x y) ≤ B^3 * ((4*π/3) * (1 + 3 * log ((1+e)/(1-e)))) := by
  let a := B*(r x/(1+e))
  let b := B*(r x/(1-e))
  have hme : 0 < 1-e := by linarith
  have hpe : 0 < 1+e := by positivity
  have hx := hr0 x
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hx.le hme (by linarith)) hB.le
  have hi := (packing_envelope_integrable (b := b) ha x).const_mul (B^3)
  have hm : Measurable (packingKernel B e r x) :=
    by
      unfold packingKernel
      apply Measurable.ite
      · exact (measurableSet_le (measurable_const.sub measurable_id).norm (measurable_const.mul hr)).inter
          ((measurableSet_le (measurable_const.mul hr) measurable_const).inter
          (measurableSet_le measurable_const (measurable_const.mul hr)))
      · fun_prop
      · exact measurable_const
  have hk : Integrable (packingKernel B e r x) := by
    refine hi.mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (packingKernel_nonneg (B := B) (e := e) hr0 x y)]
    exact packingKernel_le hr0 hB he he' x y
  refine ⟨hk, ?_⟩
  have hh : (∫ y, packingKernel B e r x y) ≤
      (∫ y, B^3 * packingProfile a b ‖x-y‖) := by
    apply integral_mono hk hi
    exact fun y => packingKernel_le hr0 hB he he' x y
  refine hh.trans_eq ?_
  rw [integral_const_mul, packing_envelope_integral ha hab x,
    show b/a = (1+e)/(1-e) by unfold b a; field_simp]



/-- Integrating a local upper bound against a nonnegative kernel with bounded
overlap. The density only needs to be a.e. strongly measurable and integrable. -/
theorem packing_fubini {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {k : X → X → ℝ} {g ℓ : X → ℝ} {C P : ℝ}
    (hk : Measurable (fun p : X × X => k p.1 p.2)) (hk0 : ∀ x y, 0 ≤ k x y)
    (hover : ∀ x, Integrable (k x) μ ∧ (∫ y, k x y ∂μ) ≤ C)
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) (hℓ : Integrable ℓ μ)
    (hP : 0 ≤ P) (hlocal : ∀ y, ℓ y ≤ P * (∫ x, k x y * g x ∂μ)) :
    (∫ y, ℓ y ∂μ) ≤ P * C * (∫ x, g x ∂μ) := by
  let H := fun p : X × X => k p.1 p.2 * g p.1
  have hm : AEStronglyMeasurable H (μ.prod μ) :=
    hk.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst
  have h0 (x y : X) : 0 ≤ H (x,y) := mul_nonneg (hk0 x y) (hg0 x)
  have hhi (x : X) : (∫ y, H (x,y) ∂μ) ≤ C * g x := by
    unfold H
    simp only [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hover x).2 (hg0 x)
  have hi : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall (fun x => (hover x).1.mul_const (g x)), ?_⟩
    simp_rw [Real.norm_of_nonneg (h0 _ _)]
    refine (hg.const_mul C).mono' hm.integral_prod_right' (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (h0 x))]
    exact hhi x
  calc
    _ ≤ ∫ y, P * (∫ x, H (x,y) ∂μ) ∂μ :=
      integral_mono hℓ (hi.integral_prod_right.const_mul P) hlocal
    _ = P * (∫ x, (∫ y, H (x,y) ∂μ) ∂μ) := by
      rw [integral_const_mul, ← integral_prod_symm H hi, integral_prod H hi]
    _ ≤ P * (∫ x, C * g x ∂μ) := mul_le_mul_of_nonneg_left
      (integral_mono hi.integral_prod_left (hg.const_mul C) hhi) hP
    _ = _ := by rw [integral_const_mul, mul_assoc]

private lemma packing_local_eq {r g : V → ℝ} {B e : ℝ} (hr : Measurable r) (y : V) :
    (∫ x, packingKernel B e r x y * g x) = (r y ^ 3)⁻¹ *
      (∫ x in {x | ‖x-y‖ ≤ B*r y ∧ (1-e)*r y ≤ r x ∧ r x ≤ (1+e)*r y}, g x) := by
  let s := {x | ‖x-y‖ ≤ B*r y ∧ (1-e)*r y ≤ r x ∧ r x ≤ (1+e)*r y}
  have hs : MeasurableSet s :=
    (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const).inter
      ((measurableSet_le measurable_const hr).inter
        (measurableSet_le hr measurable_const))
  have heq : (fun x => packingKernel B e r x y * g x) =
      (fun x => (r y ^ 3)⁻¹ * s.indicator g x) := by
    ext x
    by_cases h : x ∈ s
    · rw [indicator_of_mem h, packingKernel]
      simp only [s, mem_ofPred_eq] at h
      rw [ite_eq_left h]
    · rw [indicator_of_notMem h, packingKernel]
      simp only [s, mem_ofPred_eq] at h
      rw [ite_eq_right h, mul_zero, zero_mul]
  rw [heq, integral_const_mul, integral_indicator hs]

/-- From pointwise control by local normalized energy to the global packing
inequality in ordinary volume. Multiplying both sides by 3/(4π) gives the
equivalent statement in the normalized volume of the paper. -/
theorem packing_tonelli {r g ℓ : V → ℝ} {B e P : ℝ} (hr : Measurable r)
    (hr0 : ∀ y, 0 < r y) (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hℓ : Integrable ℓ)
    (hB : 0 < B) (he : 0 ≤ e) (he' : e < 1) (hP : 0 ≤ P)
    (hlocal : ∀ y, ℓ y ≤ P * (r y ^ 3)⁻¹ * (3 / (4 * Real.pi)) *
      (∫ x in {x | ‖x-y‖ ≤ B*r y ∧ (1-e)*r y ≤ r x ∧ r x ≤ (1+e)*r y}, g x)) :
    (∫ y, ℓ y) ≤ P * B^3 * (1 + 3 * Real.log ((1+e)/(1-e))) * (∫ x, g x) := by
  have hlo : ∀ y, ℓ y ≤ (P * (3 / (4 * Real.pi))) *
      (∫ x, packingKernel B e r x y * g x) := by
    intro y
    rw [packing_local_eq hr]
    exact (hlocal y).trans_eq (by ring)
  have hglobal := packing_fubini (k := packingKernel B e r)
    (packingKernel_measurable hr) (packingKernel_nonneg hr0)
    (packing_overlap hr hr0 hB he he') hg hg0 hℓ (by positivity) hlo
  refine hglobal.trans_eq ?_
  field_simp

end Neumann
