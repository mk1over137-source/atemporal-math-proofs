-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedExterior
public import WeightedForce

@[expose] public section

/-! # Differentiating the confining density, including its interfaces -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι)

private theorem Shells.trap_error (x y : Space n) :
    |S.V y - S.V x - ⟪S.force x, y - x⟫_ℝ| ≤
      ‖y - x‖ * (S.A * ‖y - x‖ + ‖S.force y - S.force x‖) := by
  have hl := S.trapezoid y x
  have hu := S.trapezoid x y
  rw [norm_sub_rev, ← neg_sub y x, inner_neg_left, inner_add_right] at hl
  rw [inner_add_right] at hu
  have h := abs_real_inner_le_norm (y - x) (S.force y - S.force x)
  rw [inner_sub_right, abs_le] at h
  rw [real_inner_comm, abs_le]
  have h₁ := mul_nonneg S.A_nn (sq_nonneg ‖y - x‖)
  have h₂ := mul_nonneg (norm_nonneg (y - x)) (norm_nonneg (S.force y - S.force x))
  constructor <;> linarith only [hl, hu, h.1, h.2, h₁, h₂]

/-- The two orientations of the trapezoid estimate imply differentiability
also at the spheres where the active set of shells changes. -/
theorem Shells.hasGradientV (x : Space n) : HasGradientAt S.V (S.force x) x := by
  change HasFDerivAt S.V (InnerProductSpace.toDual ℝ _ (S.force x)) x
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun y => S.A * ‖y - x‖ + ‖S.force y - S.force x‖) := by
    have := S.cont_force (n := n)
    fun_prop
  filter_upwards [(hc.continuousAt (x := x)).eventually_lt continuousAt_const
    (by simpa using hε)] with y hy
  rw [Real.norm_eq_abs, mul_comm ε]
  exact (S.trap_error x y).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))

theorem Shells.deriv_weight (x v : Space n) :
    fderiv ℝ S.weight x v = -S.weight x * ⟪S.force x, v⟫_ℝ := by
  have hd := (S.hasGradientV x).hasFDerivAt.neg.exp
  change fderiv ℝ (fun y => Real.exp ((-S.V) y)) x v = _
  rw [hd.fderiv]
  change S.weight x * -⟪S.force x, v⟫_ℝ = _
  ring

theorem Shells.c1_weight : ContDiff ℝ 1 (S.weight (n := n)) := by
  have hv : ContDiff ℝ 1 (S.V (n := n)) := by
    refine contDiff_one_iff_fderiv.mpr
      ⟨fun x => (S.hasGradientV x).hasFDerivAt.differentiableAt, ?_⟩
    have he : fderiv ℝ (S.V (n := n)) = (InnerProductSpace.toDual ℝ _) ∘ S.force :=
      funext fun x => (S.hasGradientV x).hasFDerivAt.fderiv
    rw [he]
    exact (InnerProductSpace.toDual ℝ _).continuous.comp S.cont_force
  exact hv.neg.exp

/-- The drift cancels the derivative of the weight inside the weak pairing. -/
theorem Shells.cancel_weight {φ : Space n → ℝ} (hd : ContDiff ℝ 1 φ)
    (x : Space n) (A : Space n →L[ℝ] ℝ) :
    A (gradient (S.weight * φ) x) + (S.weight x * φ x) * A (S.force x) =
      S.weight x * A (gradient φ x) := by
  have hg : gradient (S.weight * φ) x =
      S.weight x • gradient φ x - (S.weight x * φ x) • S.force x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
      inner_gradient_left, fderiv_mul (S.c1_weight.differentiable one_ne_zero x)
        (hd.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply,
      smul_eq_mul, S.deriv_weight]
    ring
  rw [hg, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_add_cancel]

end Weighted
