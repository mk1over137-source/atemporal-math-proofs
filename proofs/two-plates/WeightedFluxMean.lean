-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedFluxRotation
public import WeightedFluxDipole

@[expose] public section

/-! # Vanishing spherical mean and sign of the dipole pairing

For each basis vector, differentiate the spherical integral of its coordinate
divided by the nth power of the distance from the pole. The integral is
rotation invariant, while summing the tangential derivatives yields twice
the scaled normal derivative.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace

variable {n : ℕ} {R r t : ℝ} {v x e : Space n} {u : Space n → ℝ}

/-- One tangential derivative of a coordinate divided by a radial power. -/
private def fluxTerm (r : ℝ) (e v x : Space n) : ℝ :=
  2 * ((⟪x, v⟫_ℝ * ⟪v, e⟫_ℝ - ⟪x, e⟫_ℝ) * ‖x - r • e‖ ^ 2 +
    n * r * (⟪x, v⟫_ℝ * ⟪v, x⟫_ℝ - ⟪x, v⟫_ℝ * ⟪v, e⟫_ℝ * ⟪x, e⟫_ℝ)) /
    ‖x - r • e‖ ^ (n + 2)

/-- Differentiate before taking the spherical integral. -/
private theorem fluxTerm_deriv (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hp : 0 < ‖x - r • e‖) :
    HasDerivAt (fun t => ⟪fluxRotation v e t x, v⟫_ℝ / ‖fluxRotation v e t x - r • e‖ ^ n)
      (fluxTerm r e v x) 0 := by
  have hd := fluxRotation_velocity hv e x
  have h := flux_quotient_deriv (hd.inner ℝ (hasDerivAt_const _ v))
    (hd.sub_const (r • e)) (by rwa [fluxRotation_zero])
  refine h.congr_deriv ?_
  simp only [fluxTerm, fluxRotation_zero, inner_zero_right, zero_add, inner_add_left,
    inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, hv, real_inner_comm e v, real_inner_comm v x]
  ring

/-- Each coordinate term integrates to zero by invariance under rotation. -/
private theorem fluxTerm_zero (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hr : 0 ≤ r) (hR : r < R) :
    Integrable (fun w : sphere (0 : Space n) 1 => fluxTerm r e v (R • (w : Space n)))
      volume.toSphere ∧
    (∫ w : sphere (0 : Space n) 1, fluxTerm r e v (R • (w : Space n)) ∂volume.toSphere) = 0 := by
  refine sphere_rotation_deriv hv he (hr.trans hR.le)
    (f := fun x => ⟪x, v⟫_ℝ / ‖x - r • e‖ ^ n) (g := fluxTerm r e v) ?_ ?_ ?_
  · intro x hx
    have hp := flux_distance_pos hr hR he hx
    have h : ContDiffAt ℝ 1 (fun y : Space n => y - r • e) x := by fun_prop
    exact (contDiffAt_id.inner ℝ contDiffAt_const).fun_div
      ((h.norm ℝ (norm_pos_iff.mp hp)).pow n) (pow_pos hp n).ne'
  · unfold fluxTerm
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx =>
      (pow_pos (flux_distance_pos hr hR he (mem_sphere_zero_iff_norm.mp hx)) _).ne')
  · exact fun x hx => fluxTerm_deriv hv he (flux_distance_pos hr hR he hx)

/-- The sum over an orthonormal basis is twice the scaled normal derivative. -/
private theorem fluxTerm_sum (hr : 0 ≤ r) (he : ‖e‖ = 1) (hx : ‖x‖ = R)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    (∑ i, fluxTerm r e (b i) x) = 2 * dipoleFlux R r e x := by
  simp only [fluxTerm, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib, b.sum_inner_mul_inner, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real_inner_self_eq_norm_sq]
  rw [dipoleFlux, fluxNumerator, norm_sub_sq_real, real_inner_smul_right, norm_smul_of_nonneg hr,
    he, hx]
  ring

/-- The scaled normal derivative has zero spherical integral. -/
theorem dipoleFlux_zero (hr : 0 ≤ r) (hR : r < R) (he : ‖e‖ = 1) :
    (∫ w : sphere (0 : Space n) 1, dipoleFlux R r e (R • (w : Space n)) ∂volume.toSphere) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hi (i : Fin n) := fluxTerm_zero (b.norm_eq_one i) he hr hR
  have hx (w : sphere (0 : Space n) 1) : ‖R • (w : Space n)‖ = R := by
    rw [norm_smul_of_nonneg (hr.trans hR.le), norm_eq_of_mem_sphere, mul_one]
  apply (mul_eq_zero_iff_left (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [← integral_const_mul]
  simp_rw [fun w => (fluxTerm_sum hr he (hx w) b).symm]
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

/-- The flux is continuous on the parametrized sphere since the pole lies strictly inside. -/
theorem dipoleFlux_continuous (hr : 0 ≤ r) (hR : r < R) (he : ‖e‖ = 1) :
    Continuous (fun w : sphere (0 : Space n) 1 => dipoleFlux R r e (R • (w : Space n))) := by
  unfold dipoleFlux fluxNumerator
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro w
  exact (pow_pos (flux_distance_pos hr hR he (by
    rw [norm_smul_of_nonneg (hr.trans hR.le), norm_eq_of_mem_sphere, mul_one])) _).ne'

/-- On the line the scaled normal derivative vanishes at each endpoint. -/
theorem dipoleFlux_line {e x : Space 1} (he : ‖e‖ = 1) (hx : ‖x‖ = R) :
    dipoleFlux R r e x = 0 := by
  have h : ⟪x, e⟫_ℝ ^ 2 = ⟪x, x⟫_ℝ * ⟪e, e⟫_ℝ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply]
    ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, he, one_pow, mul_one] at h
  rw [dipoleFlux, fluxNumerator, h, Nat.cast_one]
  ring

/-- The line has zero outer pairing even for arbitrary endpoint values. -/
theorem dipoleFlux_line_integral {e : Space 1} (hR : 0 ≤ R) (he : ‖e‖ = 1) (u : Space 1 → ℝ) :
    (∫ w : sphere (0 : Space 1) 1,
      u (R • (w : Space 1)) * dipoleFlux R r e (R • (w : Space 1)) ∂volume.toSphere) = 0 := by
  have hx (w : sphere (0 : Space 1) 1) : ‖R • (w : Space 1)‖ = R := by
    rw [norm_smul_of_nonneg hR, norm_eq_of_mem_sphere, mul_one]
  simp only [fun w => dipoleFlux_line (r := r) he (hx w), mul_zero, integral_zero]

/-- The flux pairs nonpositively with an ordered continuous function. -/
theorem dipoleFlux_integral_nonpos (hn : 1 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hR : r < R) (he : ‖e‖ = 1) (hu : Ordered r t e u) (hc : Continuous u) :
    (∫ w : sphere (0 : Space n) 1,
      u (R • (w : Space n)) * dipoleFlux R r e (R • (w : Space n)) ∂volume.toSphere) ≤ 0 := by
  rcases hn.eq_or_lt with h | h
  · subst n
    exact (dipoleFlux_line_integral (r := r) (hr.trans hR.le) he u).le
  have hf := dipoleFlux_continuous hr hR he
  have hx : Continuous (fun w : sphere (0 : Space n) 1 => u (R • (w : Space n))) := by fun_prop
  refine dipoleFlux_nonpos (x := fun w : sphere (0 : Space n) 1 => R • (w : Space n))
    h hr ht hR he hu ?_ (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hx.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)) (dipoleFlux_zero hr hR he)
  filter_upwards with w
  rw [norm_smul_of_nonneg (hr.trans hR.le), norm_eq_of_mem_sphere, mul_one]

end Weighted
