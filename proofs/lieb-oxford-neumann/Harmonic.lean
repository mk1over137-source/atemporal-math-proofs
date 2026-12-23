module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import HarmonicHessian

@[expose] public section

/-! The closed correction has vanishing gradient divergence near the control ball. -/
open Real Set Topology Filter InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace Neumann
noncomputable section

namespace ClosedKernel

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem orth_sq (e : OrthonormalBasis (Fin 3) ℝ V) (x : V) :
    ∑ i, ⟪x,e i⟫_ℝ^2 = ⟪x,x⟫_ℝ := by
  calc
    _ = ∑ i, ⟪x,e i⟫_ℝ * ⟪e i,x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sq, real_inner_comm (e i) x]
    _ = _ := e.sum_inner_mul_inner x x

theorem value_laplacian {x u : V} (hx : ‖x‖ * ‖u‖ < 1) : Δ (value u) x = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, value_sq hx,
    e.norm_eq_one, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, orth_sq e, G_sq hx, W_sq hx, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := D_pos hx
  have hz := Z_pos hx
  norm_num
  field_simp
  ring

theorem value_harmonic {x u : V} (hx : ‖x‖ * ‖u‖ < 1) : HarmonicAt (value u) x := by
  refine ⟨smooth hx, ?_⟩
  have hc : Continuous (fun y : V => ‖y‖ * ‖u‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact value_laplacian hy

end ClosedKernel

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Harmonicity with respect to the evaluation point on a neighborhood of
the closed ball. The case c = 0 is included. -/
theorem regKernel_harmonic {B : ℝ} {c x : V} (hc : ‖c‖ < B) (hx : ‖x‖ ≤ B) :
    HarmonicAt (fun y => regKernel B y c) x := by
  have hB := (norm_nonneg c).trans_lt hc
  let u : V := (B^2)⁻¹ • c
  have he (y : V) : ‖y‖ * ‖u‖ = ‖y‖ * ‖c‖ / B^2 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have ht : ‖x‖ * ‖u‖ < 1 := by
    rw [he, div_lt_one (by positivity), sq]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg c)).trans_lt
      (mul_lt_mul_of_pos_left hc hB)
  have heq : (fun y => regKernel B y c) =ᶠ[𝓝 x] B⁻¹ • ClosedKernel.value u := by
    have hcont : Continuous (fun y : V => ‖y‖ * ‖u‖) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    have hr : ‖y‖ * ‖c‖ / B^2 < 1 := by rw [← he]; exact hy
    have ha : |⟪y,c⟫_ℝ / B^2| ≤ ‖y‖ * ‖c‖ / B^2 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg B)]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
    have hu : ⟪y,u⟫_ℝ = ⟪y,c⟫_ℝ / B^2 := by
      unfold u
      rw [ real_inner_smul_right, div_eq_inv_mul]
    rw [regKernel, regValue_closed B ha hr, Pi.smul_apply, smul_eq_mul,
      ClosedKernel.value, ClosedKernel.Z, ClosedKernel.D, ClosedKernel.rad, hu,
      ← he, mul_pow, mul_comm (‖y‖^2) (‖u‖^2), div_eq_inv_mul _ B]
  exact (harmonicAt_congr_nhds heq).mpr (ClosedKernel.value_harmonic ht).const_smul

theorem regKernel_div {B : ℝ} {c x : V} (hc : ‖c‖ < B) (hx : ‖x‖ ≤ B) :
    ∑ i : Fin 3, ⟪fderiv ℝ (gradient (fun y => regKernel B y c)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i), EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = 0 :=
  harmonic_gradient_div (regKernel_harmonic hc hx) (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem regKernel_gradient_C1 {B : ℝ} {c x : V} (hc : ‖c‖ < B) (hx : ‖x‖ ≤ B) :
    ContDiffAt ℝ 1 (gradient (fun y => regKernel B y c)) x :=
  harmonic_gradient_C1 (regKernel_harmonic hc hx)

end
end Neumann
