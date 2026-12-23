-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHarmonicBase

@[expose] public section

/-! # Zero divergence of the exterior dipole field -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {δ : ℝ} {p e x : Space n}

/- The unregularized dipole is harmonic in the constant-direction case
of Tau Ceti's harmonicAt_doubleLayerKernel_const. Here we need the trace
of the derivative of a particular globally defined field. -/

theorem field_differentiable (hδ : 0 < δ) (hx : δ < ‖x - p‖) (e : Space n) :
    DifferentiableAt ℝ (dipoleField δ p e) x := by
  let f := fun z : Space n => (‖z - p‖ ^ n)⁻¹ • e -
    ((n : ℝ) * ⟪z - p, e⟫_ℝ / ‖z - p‖ ^ (n + 2)) • (z - p)
  have hp := hδ.trans hx
  have h : dipoleField δ p e =ᶠ[𝓝 x] f := by
    have hc : Continuous (fun z : Space n => ‖z - p‖) := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hx)] with z hz
    rw [dipoleField, max_eq_right (le_of_lt hz)]
  have hs : ContDiffAt ℝ 1 (fun z : Space n => z - p) x := by fun_prop
  have ht := hs.norm ℝ (norm_pos_iff.mp hp)
  have hc : ContDiffAt ℝ 1 f x :=
    (((ht.pow n).inv (pow_pos hp n).ne').fun_smul contDiffAt_const).sub
      (((contDiffAt_const.mul (hs.inner ℝ contDiffAt_const)).fun_div
        (ht.pow (n + 2)) (pow_pos hp _).ne').fun_smul hs)
  exact (hc.differentiableAt one_ne_zero).congr_of_eventuallyEq h

private theorem field_coefficient {y : ℝ → Space n} {v : Space n}
    (hy : HasDerivAt y v 0) (hp : 0 < ‖y 0‖) (e : Space n) :
    HasDerivAt (fun t => (n : ℝ) * ⟪y t, e⟫_ℝ / ‖y t‖ ^ (n + 2))
      (n * (⟪v, e⟫_ℝ * ‖y 0‖ ^ 2 - ((n : ℝ) + 2) * ⟪y 0, e⟫_ℝ * ⟪y 0, v⟫_ℝ) /
        ‖y 0‖ ^ (n + 4)) 0 := by
  have hd := flux_quotient_deriv (hy.inner ℝ (hasDerivAt_const _ e)) hy hp
  have ht := (hd.const_mul (n : ℝ)).fun_div hy.norm_sq (sq_pos_of_pos hp).ne'
  have hfun : (fun t => (n : ℝ) * ⟪y t, e⟫_ℝ / ‖y t‖ ^ (n + 2)) =
      (fun t => n * (⟪y t, e⟫_ℝ / ‖y t‖ ^ n) / ‖y t‖ ^ 2) := by
    ext t
    rw [pow_add, ← mul_div_assoc, div_mul_eq_div_div]
  rw [hfun]
  refine ht.congr_deriv ?_
  simp only [inner_zero_right, zero_add, pow_add]
  field_simp
  ring

private theorem field_deriv (hδ : 0 < δ) (hx : δ < ‖x - p‖) (e v : Space n) :
    fderiv ℝ (dipoleField δ p e) x v =
      (-(n : ℝ) * ⟪x - p, v⟫_ℝ / ‖x - p‖ ^ (n + 2)) • e -
      (((n : ℝ) * ⟪x - p, e⟫_ℝ / ‖x - p‖ ^ (n + 2)) • v +
      (n * (⟪v, e⟫_ℝ * ‖x - p‖ ^ 2 - ((n : ℝ) + 2) * ⟪x - p, e⟫_ℝ * ⟪x - p, v⟫_ℝ) /
        ‖x - p‖ ^ (n + 4)) • (x - p)) := by
  let y := fun t : ℝ => x + t • v - p
  have hy : HasDerivAt y v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).sub_const p
  have hp : 0 < ‖y 0‖ := by simpa [y] using hδ.trans hx
  have h₁ := flux_quotient_deriv (hasDerivAt_const 0 (1 : ℝ)) hy hp
  have h₂ := field_coefficient hy hp e
  have hd := (h₁.smul_const e).fun_sub (h₂.fun_smul hy)
  have hc := (field_differentiable hδ hx e).hasFDerivAt.hasLineDerivAt v
  simp only [zero_mul, mul_one, zero_sub, ← neg_mul] at hd
  have hd' := hd.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => dipoleField δ p e (x + t • v)) (by
      filter_upwards [hy.continuousAt.norm.eventually
        (lt_mem_nhds (show δ < ‖y 0‖ by simpa [y] using hx))] with t ht
      simp only [dipoleField, ← one_div, y, max_eq_right (show δ ≤ ‖y t‖ from le_of_lt ht)])
  simpa only [y, zero_smul, add_zero] using hc.unique hd'

private theorem field_trace_term (hδ : 0 < δ) (hx : δ < ‖x - p‖) (e : Space n)
    {v : Space n} (hv : ‖v‖ = 1) :
    ⟪fderiv ℝ (dipoleField δ p e) x v, v⟫_ℝ =
      (n : ℝ) / ‖x - p‖ ^ (n + 4) *
        ((((n : ℝ) + 2) * ⟪x - p, e⟫_ℝ) * (⟪x - p, v⟫_ℝ * ⟪v, x - p⟫_ℝ) -
          ‖x - p‖ ^ 2 * (2 * (⟪x - p, v⟫_ℝ * ⟪v, e⟫_ℝ) + ⟪x - p, e⟫_ℝ)) := by
  have hp := hδ.trans hx
  rw [field_deriv hδ hx, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm e v, real_inner_comm v (x - p)]
  simp only [pow_add]
  field_simp
  ring

/-- The extended field has vanishing divergence outside the core. -/
theorem dipoleField_divergence (hδ : 0 < δ) (hx : δ < ‖x - p‖) (e : Space n) :
    (∑ i, ⟪fderiv ℝ (dipoleField δ p e) x (EuclideanSpace.basisFun (Fin n) ℝ i),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change (∑ i, ⟪fderiv ℝ (dipoleField δ p e) x (b i), b i⟫_ℝ) = 0
  simp_rw [fun i => field_trace_term hδ hx e (b.norm_eq_one i)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    b.sum_inner_mul_inner, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real_inner_self_eq_norm_sq]
  ring

end Weighted
