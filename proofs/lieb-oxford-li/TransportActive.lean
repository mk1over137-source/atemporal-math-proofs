module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportSite

@[expose] public section

/-!
# Counting active sites by integrating over auxiliary balls

Each active site contributes the volume of a ball. A larger ball about the observer
contains all of these contributions and bounds their sum.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {r S : V → ℝ} {μ : Measure V} [IsFiniteMeasure μ]

lemma enclosing (hcomp : ∀ x, 0 < S x → ∀ v, ‖v-x‖ < D*S x →
      S x ≤ r v ∧ ell*r v ≤ S x) (y x : V) (hx : ‖y-x‖ < D*S x) :
    ball x (ell*r y) ⊆ ball y ((1.411+ell)*r y) ∧
    ∀ v ∈ ball x (ell*r y), x ∈ ball v (r v) := by
    have hS : 0 < S x := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) D_pos.le
    obtain ⟨hm,hm'⟩ := hcomp x hS y hx
    have hyx : ‖y-x‖ < 1.411*r y := hx.trans
      ((mul_lt_mul_of_pos_right D_high hS).trans_le (by gcongr))
    constructor
    · intro v hv
      rw [mem_ball,dist_eq_norm] at hv ⊢
      have h := norm_sub_le_norm_sub_add_norm_sub v x y
      rw [norm_sub_rev x y] at h
      linarith
    · intro v hv
      rw [mem_ball,dist_eq_norm] at hv ⊢
      rw [norm_sub_rev]
      have hvs := hv.trans_le hm'
      exact hvs.trans_le (hcomp x hS v
        (hvs.trans (by nlinarith [D_low]))).1

/-- Indicator that site `x` is active at `y` and its radius-`l` ball contains `v`. -/
def sweep (S : V → ℝ) (y : V) (l : ℝ) (x v : V) : ℝ :=
  active S y x * (ball x l).indicator (fun _ => (1:ℝ)) v

lemma sweep_int {ν : Measure V} [IsFiniteMeasure ν] (hs : Measurable S) (y : V) (l : ℝ) :
    Integrable (Function.uncurry (sweep S y l)) (μ.prod ν) := by
  have ha : Measurable (fun x => active S y x) :=
    by unfold active; exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have hm : Measurable (fun p : V × V => (ball p.1 l).indicator (fun _ => (1:ℝ)) p.2) := by
    simp only [indicator,mem_ball]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  refine (integrable_const (1:ℝ)).mono' ((ha.comp measurable_fst).mul hm).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [Function.uncurry,sweep,indicator,active]
  split_ifs <;> simp

lemma sweep_upper (hs : Measurable S)
    (hcomp : ∀ x, 0 < S x → ∀ v, ‖v-x‖ < D*S x → S x ≤ r v ∧ ell*r v ≤ S x)
    (hu : ∀ v, μ.real (ball v (r v)) = u) (y v : V) :
    (∫ x, sweep S y (ell*r y) x v ∂μ) ≤ u := by
  let l := ell*r y
  let f := sweep S y l
  have hball := enclosing hcomp y
  have ha : Measurable (fun x => active S y x) :=
    by unfold active; exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have hi' : Integrable (fun x => f x v) μ := by
    have hm : Measurable (fun x => (ball x l).indicator (fun _ => (1:ℝ)) v) := by
      simp only [indicator,mem_ball]
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        measurable_const measurable_const
    refine (integrable_const (1:ℝ)).mono' (ha.mul hm).aestronglyMeasurable ?_
    filter_upwards with x
    simp only [f,sweep,indicator,active]
    split_ifs <;> simp
  change (∫ x, f x v ∂μ) ≤ u
  rw [← hu v, ← integral_indicator_one measurableSet_ball]
  refine integral_mono hi' ((integrable_const (1:ℝ)).indicator measurableSet_ball) ?_
  intro x
  by_cases hx : ‖y-x‖ < D*S x
  · by_cases hv : v ∈ ball x l
    · simp [f,sweep,active,hx,hv,(hball x hx).2 v hv]
    · simp [f,sweep,active,hx,hv,indicator]; split_ifs <;> norm_num
  · simp [f,sweep,active,hx,indicator]; split_ifs <;> norm_num

lemma sweep_lower (hr0 : ∀ y, 0 < r y)
    (hcomp : ∀ x, 0 < S x → ∀ v, ‖v-x‖ < D*S x → S x ≤ r v ∧ ell*r v ≤ S x)
    (y x : V) :
    (∫ v in ball y ((1.411+ell)*r y), sweep S y (ell*r y) x v) =
     active S y x * ((ell*r y)^3 * (Real.pi*4/3)) := by
  have hball := enclosing hcomp y
  have hl : 0 < ell*r y := mul_pos (by norm_num [ell]) (hr0 _)
  unfold sweep
  rw [integral_const_mul]
  by_cases hx : ‖y-x‖ < D*S x
  · rw [setIntegral_indicator measurableSet_ball,inter_eq_self_of_subset_right (hball x hx).1,
      setIntegral_const,Measure.real_def,EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hl.le,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_one]
  · simp [active,hx]

lemma active_count (hr0 : ∀ y, 0 < r y) (hs : Measurable S)
    (hcomp : ∀ x, 0 < S x → ∀ v, ‖v-x‖ < D*S x → S x ≤ r v ∧ ell*r v ≤ S x)
    (hu : ∀ v, μ.real (ball v (r v)) = u) (y : V) :
    (∫ x, active S y x ∂μ) ≤ u*(1+1.411/ell)^3 := by
  let l := ell*r y
  let L := (1.411+ell)*r y
  let ν := volume.restrict (ball y L)
  have hl : 0 < l := mul_pos (by norm_num [ell]) (hr0 _)
  have hL : 0 < L := mul_pos (by norm_num [ell]) (hr0 _)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let f := sweep S y l
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := sweep_int hs _ _
  have hupper (v : V) : (∫ x, f x v ∂μ) ≤ u := sweep_upper hs hcomp hu _ _
  have he (x : V) : (∫ v, f x v ∂ν) = active S y x * (l^3 * (Real.pi*4/3)) :=
    sweep_lower hr0 hcomp _ _
  have hh := integral_mono hi.integral_prod_right (integrable_const u) hupper
  change (∫ v, ∫ x, f x v ∂μ ∂ν) ≤ ∫ _ : V, u ∂ν at hh
  rw [← integral_integral_swap hi] at hh
  simp_rw [he] at hh
  unfold ν at hh
  rw [integral_mul_const,setIntegral_const,Measure.real_def,EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < l^3 * (Real.pi*4/3))
  refine hh.trans_eq ?_
  unfold l L ell
  ring

end Neumann.Endpoint.Transport
