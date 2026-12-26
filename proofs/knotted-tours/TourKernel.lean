-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourBridge
public import PlaneNullKernel

/-!
# The operator of the mean linking number

The crossing sum of the statements agrees almost everywhere with the one of the other files, so both
define the same operator.
-/

@[expose] public section

namespace KnottedTours

open PlaneNull MeasureTheory KernelRank InfiniteRank

variable {μ : Measure Space}

/-- For fixed corners with different first coordinates the two crossing sums agree. -/
theorem triangleLinking_eq (e f z : Space × Space) (h₁ : e.1 0 ≠ e.2 0) (h₂ : e.2 0 ≠ z.1 0)
    (h₃ : z.1 0 ≠ e.1 0) (h₄ : f.1 0 ≠ f.2 0) (h₅ : f.2 0 ≠ z.2 0) (h₆ : z.2 0 ≠ f.1 0) :
    (triangleLinking ![e.1, e.2, z.1] ![f.1, f.2, z.2] : ℝ) = integrand signed e f z := by
  rw [integrand, Int.cast_inj, pairSum, triangleLinking]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  fin_cases i <;> fin_cases j <;> exact overSign_eq ‹_› ‹_›

/-- Two independent points have different first coordinates. -/
private theorem ae_first [SFinite μ] (h : PlanesNull μ) (p : Space) : ∀ᵐ q ∂μ, q 0 ≠ p 0 := by
  let f : Space →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  have hf : f ≠ 0 := by
    intro e
    have hv : f (WithLp.toLp 2 ![1, 0, 0]) = 1 := rfl
    simp [e] at hv
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h f hf _

private theorem ae_pair [SFinite μ] (h : PlanesNull μ) : ∀ᵐ e ∂μ.prod μ, e.1 0 ≠ e.2 0 := by
  have hm : MeasurableSet {e : Space × Space | e.1 0 ≠ e.2 0} :=
    (measurableSet_eq_fun ((coord_measurable 0).comp measurable_fst)
      ((coord_measurable 0).comp measurable_snd)).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact ae_of_all _ fun p => (ae_first h p).mono fun q hq => hq.symm

private theorem kernel_eq [IsProbabilityMeasure μ] (h : PlanesNull μ) (e f : Space × Space)
    (he : e.1 0 ≠ e.2 0) (hf : f.1 0 ≠ f.2 0) :
    linkingKernel μ e f = average μ (integrand signed) e f := by
  apply integral_congr_ae
  have h₁ : ∀ᵐ z ∂μ.prod μ, z.1 0 ≠ e.1 0 ∧ z.1 0 ≠ e.2 0 :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_first h _).and (ae_first h _))
  have h₂ : ∀ᵐ z ∂μ.prod μ, z.2 0 ≠ f.1 0 ∧ z.2 0 ≠ f.2 0 :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_first h _).and (ae_first h _))
  filter_upwards [h₁, h₂] with z hz hz'
  exact triangleLinking_eq e f z he hz.2.symm hz.1 hf hz'.2.symm hz'.1

/-- See `Solution.lean`. -/
theorem linking_infinite_rank' (μ : Measure Space) [IsProbabilityMeasure μ]
    (h : ∀ f : Space →ₗ[ℝ] ℝ, f ≠ 0 → ∀ b : ℝ, μ {p | f p = b} = 0) :
    ∃ T : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ),
      (∀ φ : Lp ℝ 2 (μ.prod μ),
        ∀ᵐ e ∂μ.prod μ, T φ e = ∫ f, linkingKernel μ e f * φ f ∂μ.prod μ) ∧
      ¬FiniteDimensional ℝ (LinearMap.range T.toLinearMap) := by
  have hp : PlanesNull μ := h
  refine ⟨signedOperator μ, fun φ => ?_, hp.signed_infinite_rank⟩
  have hs : Acts (average μ (integrand signed)) (signedOperator μ) := by
    unfold signedOperator averageOperator
    apply operator_acts
  filter_upwards [hs φ, ae_pair hp] with e he hne
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_pair hp] with f hf
  rw [kernel_eq hp e f hne hf]

end KnottedTours
