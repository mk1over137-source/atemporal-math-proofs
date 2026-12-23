module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportInt

@[expose] public section

/-!
# Integrated transport comparison

Integrate the single-site comparison over the spatial law and exchange the order of
integration to express the error in terms of the active-site count.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {r S R : V → ℝ} {μ : Measure V} [IsFiniteMeasure μ]

lemma site_comparison (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4) packVolume) (he : Integrable (error r) packVolume)
    (hradii : ∀ x, 0 ≤ R x ∧ ell*R x ≤ S x ∧ S x ≤ R x)
    (hcomp : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hdom : ∀ x y, ‖y-x‖ < r y → relativeOsc r 2.415 y ≤ 0.08 →
      r y ≤ R x ∧ (1-relativeOsc r 2.415 y)*R x ≤ S x)
    (x : V) :
    (∫ y, κ * (weight r y * ((r y)⁻¹)^4) * hit r y x ∂packVolume) ≤
    (∫ y, ((r y)⁻¹)^4 * Ω S y x ∂packVolume) +
      cost * ∫ y, error r y * active S y x ∂packVolume := by
  have hl : Integrable (fun y => κ * (weight r y * ((r y)⁻¹)^4) * hit r y x) packVolume :=
    ((weight_int hr.continuous hr0 hi).const_mul κ).mul_bdd
      ((hit_meas hr.continuous).comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y => hit_abs r y x)
  refine (integral_mono hl (ballWeight_int S x (R x) hi) ?_).trans ?_
  · intro y
    change κ * (weight r y * ((r y)⁻¹)^4) * hit r y x ≤ _
    rw [show κ * (weight r y * ((r y)⁻¹)^4) * hit r y x =
      ((r y)⁻¹)^4 * (κ*weight r y*hit r y x) by ring]
    exact mul_le_mul_of_nonneg_left (hit_le hr0 hradii hdom x y) (by positivity)
  · obtain ⟨hrx,ha,hb⟩ := hradii x
    rcases hrx.eq_or_lt with hx|hx
    · have hs : S x = 0 := by rw [← hx] at ha hb; linarith
      have hz (y : V) : ¬ ‖y-x‖ < 0 := not_lt_of_ge (norm_nonneg _)
      simp [ballWeight, Ω, active,← hx,hs,hz]
    · exact site_transport hr hr0 hi he hx ha hb
        (fun y hy => (hcomp x (lt_of_lt_of_le (mul_pos (by norm_num [ell]) hx) ha) y hy).1)

lemma transfer {ν : Measure V} [SFinite ν] (f g h : V → V → ℝ)
    (hf : Integrable (Function.uncurry f) (ν.prod μ))
    (hg : Integrable (Function.uncurry g) (ν.prod μ))
    (hh : Integrable (Function.uncurry h) (ν.prod μ))
    (hsite : ∀ x, (∫ y, f y x ∂ν) ≤ (∫ y, g y x ∂ν) + cost * ∫ y, h y x ∂ν) :
    (∫ y, ∫ x, f y x ∂μ ∂ν) ≤
      (∫ y, ∫ x, g y x ∂μ ∂ν) + cost * ∫ y, ∫ x, h y x ∂μ ∂ν := by
  have hg' : Integrable (fun x => ∫ y, g y x ∂ν) μ := hg.integral_prod_right
  have hh' : Integrable (fun x => ∫ y, h y x ∂ν) μ := hh.integral_prod_right
  rw [integral_integral_swap hf,integral_integral_swap hg,integral_integral_swap hh,
      ← integral_const_mul,← integral_add hg' (hh'.const_mul cost)]
  exact integral_mono hf.integral_prod_right (hg'.add (hh'.const_mul cost)) hsite

lemma aggregate (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4) packVolume) (he : Integrable (error r) packVolume)
    (hu : ∀ v, μ.real (ball v (r v)) = u) (hS : Measurable S)
    (hradii : ∀ x, 0 ≤ R x ∧ ell*R x ≤ S x ∧ S x ≤ R x)
    (hcomp : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hdom : ∀ x y, ‖y-x‖ < r y → relativeOsc r 2.415 y ≤ 0.08 →
      r y ≤ R x ∧ (1-relativeOsc r 2.415 y)*R x ≤ S x) :
    κ * weightedMass r * u ≤
      (∫ y, ((r y)⁻¹)^4 * (∫ x, Ω S y x ∂μ) ∂packVolume) +
       cost * ∫ y, error r y * (∫ x, active S y x ∂μ) ∂packVolume := by
  have : SFinite packVolume := by unfold packVolume; infer_instance
  have hf := (((weight_int hr.continuous hr0 hi).const_mul κ).comp_fst μ).mul_bdd
    (hit_meas hr.continuous).aestronglyMeasurable
    (Eventually.of_forall fun p => hit_abs r p.1 p.2)
  have hg := (hi.comp_fst μ).mul_bdd (Ω_meas hS).aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (Ω_bounds S p.1 p.2).1]
      exact (Ω_bounds _ _ _).2)
  have hh := (he.comp_fst μ).mul_bdd (active_meas hS).aestronglyMeasurable
    (Eventually.of_forall fun p => active_abs S p.1 p.2)
  have hb := transfer (ν := packVolume) (μ := μ)
    (fun y x => κ * (weight r y * ((r y)⁻¹)^4) * hit r y x)
    (fun y x => ((r y)⁻¹)^4 * Ω S y x)
    (fun y x => error r y * active S y x) hf hg hh
    (site_comparison hr hr0 hi he hradii hcomp hdom)
  have hhit (y : V) : (∫ x, hit r y x ∂μ) = u := by
    change (∫ x, (ball y (r y)).indicator (fun _ => (1:ℝ)) x ∂μ) = u
    rw [integral_indicator_const _ measurableSet_ball,hu,smul_eq_mul,mul_one]
  simp_rw [integral_const_mul, hhit,integral_mul_const] at hb
  rw [integral_const_mul] at hb
  exact hb

end Neumann.Endpoint.Transport
