module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PairCount
public import PairLaw

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! Integrate the pair count over the observer and then the law of the particles. -/
variable {N : ℕ} {X : Fin N → V} {r S : V → ℝ}
local instance : SFinite packVolume := by unfold packVolume; infer_instance

/-- Positive part of the occupancy above one, weighted by the inverse fourth power of the
radius. -/
def excess (r : V → ℝ) (X : Fin N → V) (v : V) : ℝ :=
  (r v)⁻¹^4 * max (count r X v - 1) 0

lemma count_measurable (hr : Continuous r) (X : Fin N → V) : Measurable (count r X) := by
  classical
  have he : count r X = fun v => ∑ i, if ‖X i-v‖ < r v then (1:ℝ) else 0 := by
    ext v
    rw [Finset.sum_boole]
    rfl
  rw [he]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt (by fun_prop) hr.measurable)
    measurable_const measurable_const

lemma excess_integrable (hr : Continuous r)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume) (X : Fin N → V) :
    Integrable (excess r X) packVolume := by
  have hc := count_measurable hr X
  refine (hi.mul_const (N:ℝ)).mono' (by unfold excess; fun_prop) ?_
  filter_upwards with v
  have hn : count r X v ≤ (N:ℝ) := by
    unfold count
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  unfold excess
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by positivity)) (by positivity)

lemma observer_integral (hr0 : ∀ y, 0 < r y) (X : Fin N → V) (v : V) :
    (∫ y, budget r X y v ∂packVolume) = (1.42^3*price) * excess r X v := by
  unfold budget kernel excess
  rw [integral_mul_const, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    volume_ball _ (mul_nonneg (by norm_num) (hr0 v).le)]
  have hp := hr0 v
  field_simp

lemma budget_integrable (hr : Continuous r) (hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume) (X : Fin N → V) :
    Integrable (Function.uncurry (budget r X)) (packVolume.prod packVolume) := by
  have hm : Measurable (Function.uncurry (budget r X)) := by
    have hc := count_measurable hr X
    change Measurable (fun p : V × V => budget r X p.1 p.2)
    simp only [budget,kernel,indicator,mem_ball]
    apply Measurable.mul
    · exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
        measurable_const
    · fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with v
    have hf : packVolume (ball v (1.42*r v)) ≠ ⊤ := by
      rw [packVolume,smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    exact ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (C := price * (r v)⁻¹^7) hf)).mul_const (max (count r X v - 1) 0)
  · simp only [Function.uncurry, Real.norm_of_nonneg (budget_nn hr0 _ _ _),
      observer_integral hr0]
    exact (excess_integrable hr hi X).const_mul _

theorem config_excess (hr : Continuous r) (hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume)
    (hdom : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (X : Fin N → V) :
    (∫ y, (r y)⁻¹^4 * (∑ i, Ω S y (X i)) ∂packVolume) ≤
      mass4 r + (1.42^3 * price) * ∫ v, excess r X v ∂packVolume := by
  have hb := budget_integrable hr hr0 hi X
  have hj : Integrable (fun y => ∫ v, budget r X y v ∂packVolume) packVolume :=
    hb.integral_prod_left
  have hnn : 0 ≤ᵐ[packVolume] (fun y => (r y)⁻¹^4 * ∑ i, Ω S y (X i)) := by
    filter_upwards with y
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (omega_range S _ _).1)
  have he : (∫ y, (r y)⁻¹^4 * (∑ i, Ω S y (X i)) ∂packVolume) ≤
      ∫ y, ((r y)⁻¹^4 + ∫ v, budget r X y v ∂packVolume) ∂packVolume := by
    apply integral_mono_of_nonneg hnn (hi.add hj)
    filter_upwards [hb.prod_right_ae] with y hy
    exact pointwise hr0 hdom hy
  rw [integral_add hi hj, integral_integral_swap hb] at he
  simp_rw [observer_integral hr0] at he
  rw [integral_const_mul] at he
  exact he

theorem config_upper {L : ℝ} (hr : Continuous r) (hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume)
    (hdom : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hl : 0 ≤ L)
    (hocc : ENNReal.ofReal (g^2/6) * (∫⁻ v, ENNReal.ofReal
        ((r v)⁻¹^4 * max (count r X v-1) 0) ∂packVolume) ≤ ENNReal.ofReal L) :
    (∫ y, ((r y)⁻¹)^4 * (∑ i, Ω S y (X i)) ∂packVolume)/(κ*u) ≤
      mass4 r/(k0*u) + pair*L := by
  have hx : 0 ≤ᵐ[packVolume] excess r X := by
    filter_upwards with v
    exact mul_nonneg (by positivity) (le_max_right _ _)
  change ENNReal.ofReal (g^2/6) * (∫⁻ v, ENNReal.ofReal (excess r X v) ∂packVolume)
      ≤ ENNReal.ofReal L at hocc
  rw [← ofReal_integral_eq_lintegral_ofReal (excess_integrable hr hi X) hx,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hl] at hocc
  have hg : 0 < g := by norm_num [g,z]
  have he : (∫ v, excess r X v ∂packVolume) ≤ 6*L/g^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu : 0 < u := by norm_num [u,z]
  have hk : 0 < k0 := by norm_num [k0]
  have hc : 0 < (1.42:ℝ)^3 * price := mul_pos (by norm_num) price_pos
  have hh := (config_excess hr hr0 hi hdom X).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc.le))
  have hm : 0 ≤ mass4 r := integral_nonneg fun _ => by positivity
  have hn : 0 ≤ mass4 r + 1.42^3 * price * (6*L/g^2) :=
    add_nonneg hm (mul_nonneg hc.le (by positivity))
  refine (div_le_div_of_nonneg_right hh (mul_pos κ_pos hu).le).trans ?_
  refine (div_le_div_of_nonneg_left hn (mul_pos hk hu)
    (mul_le_mul_of_nonneg_right κ_low.le hu.le)).trans ?_
  unfold pair price
  exact le_of_eq (by ring)

theorem law_upper {P : Measure (Fin N → V)} [IsProbabilityMeasure P]
    {loss : (Fin N → V) → ℝ}
    (hs : Measurable S) (hr : Continuous r) (hr0 : ∀ y, 0 < r y)
    (hi : Integrable (fun y => ((r y)⁻¹)^4) packVolume)
    (hdom : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hl : Integrable loss P)
    (hn : ∀ᵐ X ∂P, 0 ≤ loss X)
    (hocc : ∀ᵐ X ∂P, ENNReal.ofReal (g^2/6) * (∫⁻ v, ENNReal.ofReal
        ((r v)⁻¹^4 * max (count r X v-1) 0) ∂packVolume) ≤ ENNReal.ofReal (loss X)) :
    (∫ y, ((r y)⁻¹)^4 * (∫ X, ∑ i, Ω S y (X i) ∂P) ∂packVolume)/(κ*u)
      ≤ mass4 r/(k0*u) + pair*(∫ X, loss X ∂P) := by
  apply pair_upper hs hr hi hl
  filter_upwards [hn,hocc] with X h1 h2
  exact config_upper hr hr0 hi hdom h1 h2

end Neumann.Endpoint.Pair
