module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PairCentroid

@[expose] public section

/-!
# Averaging the per-configuration excess

The summands in Ω are bounded by one. Therefore N times the fourth
power of the reciprocal radius dominates the whole product integral.
No smoothness or independence of the particles is assumed.
-/
open MeasureTheory Metric Set Filter
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {N : ℕ} {P : Measure (Fin N → V)} [IsProbabilityMeasure P]
    {r S : V → ℝ} {loss : (Fin N → V) → ℝ}

theorem omega_joint (hs : Measurable S) :
    Measurable fun p : V × V => Ω S p.1 p.2 := by
  unfold Ω
  refine Measurable.ite (measurableSet_lt measurable_const (hs.comp measurable_snd)) ?_
    measurable_const
  fun_prop

theorem pair_integrable (hs : Measurable S) (hr : Continuous r)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume) :
    Integrable (fun p : V × (Fin N → V) =>
      ((r p.1)⁻¹)^4 * (∑ i, Ω S p.1 (p.2 i))) (packVolume.prod P) := by
  have hm : Measurable fun p : V × (Fin N → V) =>
      ((r p.1)⁻¹)^4 * (∑ i, Ω S p.1 (p.2 i)) := by
    apply Measurable.mul (by fun_prop)
    refine Finset.measurable_sum _ ?_
    intro i _
    exact (omega_joint hs).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine ((hi.comp_fst P).mul_const (N:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  have h0 : 0 ≤ ∑ i, Ω S p.1 (p.2 i) :=
    Finset.sum_nonneg (fun i _ => (omega_range S _ _).1)
  have h1 : (∑ i, Ω S p.1 (p.2 i)) ≤ ∑ _i : Fin N, (1:ℝ) :=
    Finset.sum_le_sum (fun i _ => (omega_range S _ _).2)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h0)]
  exact mul_le_mul_of_nonneg_left (by simpa using h1) (by positivity)

theorem pair_upper (hs : Measurable S) (hr : Continuous r) (_hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume)
    (hl : Integrable loss P)
    (hcfg : ∀ᵐ X ∂P, (∫ y, ((r y)⁻¹)^4 * (∑ i, Ω S y (X i)) ∂packVolume)/(κ*u) ≤
      mass4 r/(k0*u)+pair*loss X) :
    (∫ y, ((r y)⁻¹)^4 * (∫ X, ∑ i, Ω S y (X i) ∂P) ∂packVolume)/(κ*u)
      ≤ mass4 r/(k0*u) + pair*(∫ X, loss X ∂P) := by
  let : SFinite packVolume := by unfold packVolume; infer_instance
  have hf := pair_integrable (P:=P) hs hr hi
  have hint : Integrable (fun X => mass4 r/(k0*u) + pair*loss X) P :=
    (integrable_const _).add (hl.const_mul _)
  have h := integral_mono_ae (hf.integral_prod_right.div_const (κ*u)) hint hcfg
  rw [integral_div, integral_add (integrable_const _) (hl.const_mul _),
    integral_const, integral_const_mul] at h
  simp only [probReal_univ,one_smul] at h
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hf, integral_const_mul pair]
  exact h

end Neumann.Endpoint.Pair
