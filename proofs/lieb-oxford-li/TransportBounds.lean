module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportAggregate
public import TransportActive

@[expose] public section

/-!
# Lower bound for the observed packing mass

The active-site estimate bounds the error after averaging the single-site transport.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {r S R : V → ℝ} {μ : Measure V} [IsFiniteMeasure μ]

lemma transport_arithmetic {W Z H E : ℝ} (hp : 0 ≤ E)
    (hw : κ * W * u ≤ Z + cost * H) (hh : H ≤ E*(u*(1+1.411/ell)^3)) :
    W - T * E ≤ Z / (κ*u) := by
  have hu : 0 < u := by norm_num [u,z]
  have he : 0 < ell := by norm_num [ell]
  have hk : 0 < k0 := by norm_num [k0]
  have hT : 0 < T := by unfold T; positivity
  have hb : cost*(E*(u*(1+1.411/ell)^3)) = T*E*(k0*u) := by
    unfold T cost
    field_simp
  have hh' := (mul_le_mul_of_nonneg_left hh cost_pos.le).trans_eq hb
  have hκ := κ_pos
  have hc := hh'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right κ_low.le hu.le) (mul_nonneg hT.le hp))
  rw [le_div_iff₀ (by positivity)]
  linarith only [hw,hc]

/-- The lower transport estimate for the actual radial packing weights. μ is
the finite measure counting sites in expectation. Its prescribed mass on
each radius ball is the one-body condition. -/
theorem transport_lower (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume)
    (hu : ∀ v, μ.real (ball v (r v)) = u) (hS : Measurable S)
    (hradii : ∀ x, 0 ≤ R x ∧ ell*R x ≤ S x ∧ S x ≤ R x)
    (hcomp : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hdom : ∀ x y, ‖y-x‖ < r y → relativeOsc r 2.415 y ≤ 0.08 →
      r y ≤ R x ∧ (1-relativeOsc r 2.415 y)*R x ≤ S x) :
    weightedMass r - T*Real.sqrt (mass4 r * radiusEnergy r) ≤
      (∫ y, ((r y)⁻¹)^4 * (∫ x, Ω S y x ∂μ) ∂packVolume)/(κ*u) := by
  obtain ⟨hi',he,hc⟩ := error_int hr.continuous hi
  have hw := aggregate hr hr0 hi' he hu hS hradii hcomp hdom
  refine transport_arithmetic (Real.sqrt_nonneg _) hw ?_
  let B := u*(1+1.411/ell)^3
  have hB : 0 ≤ B := by norm_num [B,u,z,ell]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hB)
  rw [← integral_mul_const]
  have hh := (he.comp_fst μ).mul_bdd (active_meas hS).aestronglyMeasurable
    (Eventually.of_forall fun p => active_abs S p.1 p.2)
  have hi'' : Integrable (fun y => error r y * (∫ x, active S y x ∂μ)) packVolume := by
    have h : Integrable (fun y => ∫ x, error r y * active S y x ∂μ) packVolume :=
      hh.integral_prod_left
    simpa only [integral_const_mul] using h
  refine integral_mono hi'' (he.mul_const B) (fun y => ?_)
  exact mul_le_mul_of_nonneg_left (active_count hr0 hS hcomp hu y)
    (by unfold error; positivity)

end Neumann.Endpoint.Transport
