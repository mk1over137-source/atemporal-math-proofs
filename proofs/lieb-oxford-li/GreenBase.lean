module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! Integrate the derivative of an integrable field by translation. We allow
the slope bound to blow up at a finite number of points, provided it is in L¹. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Trace of the spatial derivative in the standard orthonormal basis of three-space. -/
def fluxDiv (W : V₃ → V₃) (x : V₃) : ℝ :=
  ∑ i : Fin 3, ⟪fderiv ℝ W x (δ i), δ i⟫_ℝ

lemma measurable_fluxDiv (W : V₃ → V₃) : Measurable (fluxDiv W) := by
  unfold fluxDiv
  have hf := measurable_fderiv ℝ W
  fun_prop

lemma fluxDiv_smul {f : V₃ → ℝ} {W : V₃ → V₃} {x : V₃}
    (hf : DifferentiableAt ℝ f x) (hW : DifferentiableAt ℝ W x) :
    fluxDiv (fun x => f x • W x) x = f x * fluxDiv W x + fderiv ℝ f x (W x) := by
  unfold fluxDiv
  rw [show (fun y => f y • W y) = f • W from rfl,
    (hf.hasFDerivAt.smul hW.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp_rw [← inner_gradient_left (f := f) (x := x), real_inner_comm _ (W x)]
  exact (δ).sum_inner_mul_inner _ _

theorem compact_flux_zero {W : V₃ → V₃} {g : V₃ → ℝ}
    (hi : Integrable W) (hg : Integrable g)
    (hlip : ∀ᵐ x, ∀ y, ‖y - x‖ ≤ 1 → ‖W y - W x‖ ≤ g x * ‖y - x‖)
    (hd : ∀ᵐ x, DifferentiableAt ℝ W x) :
    (∫ x, fluxDiv W x) = 0 := by
  have hOne (i : Fin 3) :
      Integrable (fun x => ⟪fderiv ℝ W x (δ i), δ i⟫_ℝ) ∧
      (∫ x, ⟪fderiv ℝ W x (δ i), δ i⟫_ℝ) = 0 := by
    let u := δ i
    have hu : ‖u‖ = 1 := (δ).norm_eq_one i
    let q := fun (t : ℝ) (x : V₃) => ⟪t⁻¹ • (W (x + t • u) - W x), u⟫_ℝ
    have hlim : ∀ᵐ x, Tendsto (fun t => q t x) (𝓝[>] 0)
        (𝓝 ⟪fderiv ℝ W x u, u⟫_ℝ) := by
      filter_upwards [hd] with x hx
      exact (hx.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.inner tendsto_const_nhds
    have hbound (x) (hx : ∀ y, ‖y - x‖ ≤ 1 → ‖W y - W x‖ ≤ g x * ‖y - x‖)
        (t : ℝ) (ht : 0 < t) (htt : t ≤ 1) : ‖q t x‖ ≤ g x := by
      rw [Real.norm_eq_abs]
      apply (abs_real_inner_le_norm _ _).trans
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      have h := hx (x + t • u) (by simpa [norm_smul,hu,abs_of_pos ht] using htt)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one] at h
      rwa [inv_mul_le_iff₀ ht, mul_comm t]
    have hqi (t : ℝ) : Integrable (q t) :=
      (((hi.comp_add_right _).sub hi).smul t⁻¹).inner_const u
    constructor
    · refine hg.mono' (by have hm := measurable_fderiv ℝ W; fun_prop) ?_
      filter_upwards [hlip,hlim] with x hx hlimx
      apply le_of_tendsto hlimx.norm
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact hbound x hx t ht.1 ht.2
    · have ht : Tendsto (fun t => ∫ x, q t x) (𝓝[>] 0)
          (𝓝 (∫ x, ⟪fderiv ℝ W x u, u⟫_ℝ)) := by
        refine tendsto_integral_filter_of_dominated_convergence g
          (.of_forall fun t => (hqi t).aestronglyMeasurable) ?_ hg hlim
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht'
        filter_upwards [hlip] with x hx
        exact hbound x hx t ht'.1 ht'.2
      have hz : (fun t => ∫ x, q t x) = fun _ => (0 : ℝ) := by
        funext t
        unfold q
        simp_rw [real_inner_smul_left, inner_sub_left]
        rw [integral_const_mul, integral_sub ((hi.comp_add_right _).inner_const u)
          (hi.inner_const u), integral_add_right_eq_self (fun x => ⟪W x, u⟫_ℝ)]
        simp
      rw [hz] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  unfold fluxDiv
  rw [integral_finsetSum _ (fun i _ => (hOne i).1)]
  exact Finset.sum_eq_zero fun i _ => (hOne i).2

end Neumann
