module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportSite

@[expose] public section

/-!
# Integrability of the transport comparison

The oscillation weight and the ball indicator localize the comparison. The reciprocal
radius and its gradient give the integrable majorant for the transport error.
-/

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Cubic packing weight for the relative radius oscillation near `y`, cut off above 8%. -/
def weight (r : V → ℝ) (y : V) := packWeight 0.08 (relativeOsc r 2.415 y)

/-- Indicator that the open ball of the observer `y` contains the site `x`. -/
def hit (r : V → ℝ) (y x : V) : ℝ := (ball y (r y)).indicator (fun _ => 1) x

variable {r R S : V → ℝ}

lemma hit_meas (hr : Continuous r) :
    Measurable (fun p : V × V => hit r p.1 p.2) := by
  simp only [hit,indicator,mem_ball]
  exact Measurable.ite (measurableSet_lt (by fun_prop) (hr.measurable.comp measurable_fst))
    measurable_const measurable_const

lemma hit_abs (r : V → ℝ) (y x : V) : ‖hit r y x‖ ≤ 1 := by
  unfold hit indicator
  split_ifs <;> simp

lemma weight_int (hr : Continuous r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4) packVolume) :
    Integrable (fun y => weight r y * ((r y)⁻¹)^4) packVolume := by
  have hb : (0:ℝ) < 2.415 := by norm_num
  have hm : Measurable (weight r) := by
    unfold weight packWeight
    simp_rw [← packOsc_physical hr hr0 hb]
    have hc := packOsc_continuous hr hr0 2.415
    exact Measurable.ite (measurableSet_le hc.measurable measurable_const)
      (by fun_prop) measurable_const
  refine hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with z
  have hw : 0 ≤ weight r z ∧ weight r z ≤ 1 := by
    simp only [weight,← packOsc_physical hr hr0 hb]
    exact packWeight_le (by norm_num) (packOsc_nonneg hr hr0 hb z)
  rw [norm_mul,Real.norm_of_nonneg hw.1,Real.norm_of_nonneg (by positivity : 0 ≤ ((r z)⁻¹)^4)]
  exact mul_le_of_le_one_left (by positivity) hw.2

lemma error_int (hr : Continuous r)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    Integrable (fun z => ((r z)⁻¹)^4) packVolume ∧ Integrable (error r) packVolume ∧
      (∫ y, error r y ∂packVolume) ≤ Real.sqrt (mass4 r * radiusEnergy r) := by
  let q := fun z => (r z)⁻¹
  let f := fun z => q z^2
  let g := fun z => ‖gradient q z‖
  have h₁ : Integrable (fun z => ((r z)⁻¹)^4) packVolume := by
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((r z)⁻¹)^4)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : Integrable (fun z => g z^2) packVolume := by
    refine (hi.sub h₁).congr (Eventually.of_forall fun z => ?_)
    simp [g,q]
  have hf : MemLp f 2 packVolume := by
    apply (memLp_two_iff_integrable_sq (by unfold f q; fun_prop)).mpr
    simpa only [f,q,←pow_mul] using h₁
  have hg : MemLp g 2 packVolume := by
    rw [memLp_two_iff_integrable_sq]
    · exact h₂
    · have hm := measurable_fderiv ℝ q
      simp only [g,gradient,LinearIsometryEquiv.norm_map]
      exact hm.norm.aestronglyMeasurable
  refine ⟨h₁,hf.integrable_mul hg,?_⟩
  have hp := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := packVolume) (Eventually.of_forall fun z => sq_nonneg _)
    (Eventually.of_forall fun z => norm_nonneg _) (by simpa using hf) (by simpa using hg)
  rw [Real.sqrt_mul (by unfold mass4; exact integral_nonneg fun _ => by positivity),
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  norm_cast at hp
  simpa only [error,f,g,q,mass4,radiusEnergy,←pow_mul,Real.rpow_two] using hp

lemma hit_le (hr0 : ∀ y, 0 < r y)
    (hradii : ∀ x, 0 ≤ R x ∧ ell*R x ≤ S x ∧ S x ≤ R x)
    (hdom : ∀ x y, ‖y-x‖ < r y → relativeOsc r 2.415 y ≤ 0.08 →
      r y ≤ R x ∧ (1-relativeOsc r 2.415 y)*R x ≤ S x)
    (x y : V) :
    κ * weight r y * hit r y x ≤ ballWeight S x (R x) y := by
  obtain ⟨hR,hs,_⟩ := hradii x
  have hS := (mul_nonneg (by norm_num [ell]) hR).trans hs
  have hnn : 0 ≤ ballWeight S x (R x) y := by
    unfold ballWeight mass
    have := D_pos
    split_ifs <;> positivity
  by_cases hy : x ∈ ball y (r y)
  · rw [hit,indicator_of_mem hy,mul_one,weight,packWeight]
    split_ifs with ho
    · rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
      obtain ⟨ha,hb⟩ := hdom x y hy ho
      rw [ballWeight,ite_eq_left (hy.trans_le ha),mass,κ]
      have hd : D*(1-relativeOsc r 2.415 y) ≤ D*S x / R x := by
        rw [le_div_iff₀ ((hr0 y).trans_le ha),mul_assoc]
        exact mul_le_mul_of_nonneg_left hb D_pos.le
      have h := pow_le_pow_left₀ (mul_nonneg D_pos.le (by linarith)) hd 3
      rw [mul_pow] at h
      linarith
    · simpa using hnn
  · simpa [hit,hy] using hnn

end Neumann.Endpoint.Transport
