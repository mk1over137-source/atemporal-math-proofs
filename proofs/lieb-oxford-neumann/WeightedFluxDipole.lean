-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDipole
public import WeightedFlux

@[expose] public section

/-! # The radial derivative of the dipole

The same scalar quotient rule computes the radial derivative and the
tangential derivatives needed in the spherical mean calculation.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace

variable {n : ℕ} {R r δ : ℝ} {x e : Space n}

/-- Compute the directional derivative of a scalar divided by a radial power. -/
theorem flux_quotient_deriv {f : ℝ → ℝ} {a : ℝ} {y : ℝ → Space n} {v : Space n}
    (hf : HasDerivAt f a 0) (hy : HasDerivAt y v 0) (hp : 0 < ‖y 0‖) :
    HasDerivAt (fun t => f t / ‖y t‖ ^ n)
      ((a * ‖y 0‖ ^ 2 - n * f 0 * ⟪y 0, v⟫_ℝ) / ‖y 0‖ ^ (n + 2)) 0 := by
  have hd := hy.norm_sq.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  have h := hf.fun_div (hd.pow n) (show ‖y 0‖ ^ n ≠ 0 from (pow_pos hp n).ne')
  simp only [Pi.pow_apply] at h
  refine h.congr_deriv ?_
  generalize ‖y 0‖ = d at hp ⊢
  cases n with
  | zero => simp; field_simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_add, pow_succ]
    field_simp
    ring

/-- The derivative in the radial direction is the quadratic flux.
The sphere is outside the regularizing ball. -/
theorem dipole_radial (hr : 0 ≤ r) (hR : r < R) (he : ‖e‖ = 1)
    (hδ : δ < R - r) (hx : ‖x‖ = R) :
    fderiv ℝ (dipole δ (r • e) e) x x = dipoleFlux R r e x := by
  let f := fun y : Space n => ⟪y - r • e, e⟫_ℝ / ‖y - r • e‖ ^ n
  have hp := flux_distance_pos hr hR he hx
  have hb := norm_sub_norm_le x (r • e)
  rw [norm_smul_of_nonneg hr, he, mul_one, hx] at hb
  have h : dipole δ (r • e) e =ᶠ[𝓝 x] f := by
    have hc : Continuous (fun y : Space n => ‖y - r • e‖) := by fun_prop
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds (hδ.trans_le hb))] with y hy
    rw [dipole, max_eq_right (le_of_lt hy)]
  rw [h.fderiv_eq]
  have hs : ContDiffAt ℝ 1 (fun y : Space n => y - r • e) x := by fun_prop
  have hc : ContDiffAt ℝ 1 f x := (hs.inner ℝ contDiffAt_const).fun_div
    ((hs.norm ℝ (norm_pos_iff.mp hp)).pow n) (pow_pos hp n).ne'
  have hf := hc.differentiableAt one_ne_zero
  have hy := ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add x
  have ht := hy.sub_const (r • e)
  simp only [one_smul] at ht hy
  have hd := flux_quotient_deriv (ht.inner ℝ (hasDerivAt_const _ e)) ht
    (by simpa only [zero_smul, add_zero] using hp)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • x) := by
    simpa using hf.hasFDerivAt
  have hv : HasDerivAt (fun t : ℝ => f (x + t • x)) (fderiv ℝ f x x) 0 :=
    hf'.comp_hasDerivAt (f := fun t : ℝ => x + t • x) (l := f) 0 hy
  refine (hv.unique hd).trans ?_
  simp only [dipoleFlux, fluxNumerator, zero_smul, add_zero, inner_zero_right, zero_add,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_smul_right, norm_smul_of_nonneg hr, hx, he, real_inner_comm e x]
  ring

end Weighted
