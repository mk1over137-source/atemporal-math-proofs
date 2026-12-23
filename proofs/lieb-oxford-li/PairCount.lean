module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PairCentroid

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!
Count the included pairs by fixing their first index. If that site is
counted, at most K-1 other indices can contribute. The integral on the
right of pointwise is exchanged with the observer integral in PairBounds.
-/

variable {N : ℕ} {r S : V → ℝ} {y x z v : V} {X : Fin N → V}

/-- Number of sites in the open ball centered at `v`, expressed as a real number. -/
def count (r : V → ℝ) (X : Fin N → V) (v : V) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i : Fin N => ‖X i - v‖ < r v)).card : ℝ)

/-- Cost of assigning a lens after comparing the two radius scales. -/
def price : ℝ := lens / (ell^7 * 0.96^3)

lemma price_pos : 0 < price := div_pos lens_pos (by norm_num [ell])

/-- Radial cost density for observers within `1.42` local radii of `v`. -/
def kernel (r : V → ℝ) (y v : V) :=
  (ball v (1.42*r v)).indicator (fun _ => price * (r v)⁻¹^7) y

/-- Observer cost weighted by the number of sites in excess of one. -/
def budget (r : V → ℝ) (X : Fin N → V) (y v : V) : ℝ :=
  kernel r y v * max (count r X v - 1) 0

lemma kernel_nn (hr : ∀ y, 0 < r y) (y v : V) : 0 ≤ kernel r y v := by
  unfold kernel
  exact indicator_nonneg (fun _ _ => mul_nonneg price_pos.le (pow_nonneg
    (inv_nonneg.mpr (hr _).le) _)) _

lemma budget_nn (hr : ∀ y, 0 < r y) (X : Fin N → V) (y v : V) :
    0 ≤ budget r X y v :=
  mul_nonneg (kernel_nn hr y v) (le_max_right _ _)

/-- Density allocated to a pair on the part of its lens near the observer. -/
def assigned (r S : V → ℝ) (y x z : V) : V → ℝ :=
  (sectionLens y x z (rad S x z)).indicator
    (fun _ => (r y)⁻¹ ^ 4 * lens / rad S x z ^ 3)

lemma assigned_integrable (r S : V → ℝ) (y x z : V) :
    Integrable (assigned r S y x z) packVolume := by
  apply (integrable_indicator_iff (sectionLens_measurable _ _ _ _)).mpr
  refine integrableOn_const ?_
  rw [packVolume,smul_apply,smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sectionLens_finite _ _ _ _).ne

lemma pair_assignment (r : V → ℝ)
    (hx : 0 < S x ∧ ‖y-x‖ < D*S x) (hz : 0 < S z ∧ ‖y-z‖ < D*S z) :
    (r y)⁻¹^4 * deficit S x z ≤ ∫ v, assigned r S y x z v ∂packVolume := by
  have hr : 0 < rad S x z := rad_pos hx.1
  have hd : D^2 ≤ 2 := by rw [D_sq]; norm_num [a]
  have he : ‖y-x‖^2 + ‖y-z‖^2 ≤ 4*rad S x z^2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hx.2.le 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2
    rw [mul_pow] at hp hq
    rw [rad_sq]
    linarith only [hp,hq,mul_le_mul_of_nonneg_right hd (sq_nonneg (S x)),
      mul_le_mul_of_nonneg_right hd (sq_nonneg (S z))]
  have hh := (le_max_left _ _).trans (lens_bound hr he)
  rw [assigned,integral_indicator (sectionLens_measurable _ _ _ _),setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (r y)⁻¹^4 by positivity)).trans
    (le_of_eq (by ring))

private lemma price_bound {R ry rv : ℝ} (hm : ell*rv ≤ ry)
    (hs : 0.96*(ell*rv) ≤ R) (hp : 0 < rv) :
    ry⁻¹ ^ 4 * lens / R^3 ≤ price * rv⁻¹ ^ 7 := by
  have he : 0 < ell := by norm_num [ell]
  have hy : 0 < ry := (mul_pos he hp).trans_le hm
  have hr : 0 < R := (show 0 < 0.96*(ell*rv) by positivity).trans_le hs
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hm 4)
    (pow_le_pow_left₀ (by positivity) hs 3) (by positivity) (by positivity)
  unfold price
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh lens_pos.le, hh]

lemma assigned_support
    (hdom : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hx : 0 < S x ∧ ‖y-x‖ < D*S x) (hz : 0 < S z ∧ ‖y-z‖ < D*S z)
    (hv : v ∈ sectionLens y x z (rad S x z)) :
    ‖x-v‖ < r v ∧ ‖z-v‖ < r v ∧ y ∈ ball v (1.42*r v) ∧
      ell*r v ≤ r y ∧ 0.96*(ell*r v) ≤ rad S x z := by
  obtain ⟨hx1,hx2⟩ := hdom x hx.1 y hx.2
  obtain ⟨hz1,hz2⟩ := hdom z hz.1 y hz.2
  simp only [sectionLens,mem_inter_iff,mem_ball,dist_eq_norm] at hv
  have he : 0 < ell := by norm_num [ell]
  have hm : max (S x) (S z) ≤ r y := max_le hx1 hz1
  have hpos := hx.1.trans_le (le_max_left (S x) (S z))
  have ha : rad S x z ≤ max (S x) (S z) := by
    apply le_of_sq_le_sq _ hpos.le
    rw [rad_sq]
    linarith only [pow_le_pow_left₀ hx.1.le (le_max_left (S x) (S z)) 2,
      pow_le_pow_left₀ hz.1.le (le_max_right (S x) (S z)) 2]
  have hl : 0.96*max (S x) (S z) ≤ rad S x z := by
    apply le_of_sq_le_sq _ (rad_pos hx.1).le
    rw [rad_sq]
    have hxm := (mul_le_mul_of_nonneg_left hm he.le).trans hx2
    have hzm := (mul_le_mul_of_nonneg_left hm he.le).trans hz2
    rcases le_total (S x) (S z) with h|h
    · rw [max_eq_right h] at hxm ⊢
      unfold ell at hxm
      nlinarith [pow_le_pow_left₀ (show 0 ≤ 0.92*S z from mul_nonneg (by norm_num) hz.1.le) hxm 2]
    · rw [max_eq_left h] at hzm ⊢
      unfold ell at hzm
      nlinarith [pow_le_pow_left₀ (show 0 ≤ 0.92*S x from mul_nonneg (by norm_num) hx.1.le) hzm 2]
  have hd : rad S x z < D * max (S x) (S z) :=
    ha.trans_lt (lt_mul_of_one_lt_left hpos (by linarith [D_low]))
  have hb : max (S x) (S z) ≤ r v ∧ ell*r v ≤ max (S x) (S z) := by
    rcases le_total (S x) (S z) with h|h
    · rw [max_eq_right h] at hd ⊢
      exact hdom z hz.1 v (hv.1.2.trans hd)
    · rw [max_eq_left h] at hd ⊢
      exact hdom x hx.1 v (hv.1.1.trans hd)
  have hc := ha.trans hb.1
  rw [norm_sub_rev x, norm_sub_rev z, mem_ball, dist_eq_norm, norm_sub_rev y]
  exact ⟨hv.1.1.trans_le hc, hv.1.2.trans_le hc,
    hv.2.trans_le (mul_le_mul_of_nonneg_left hc (by norm_num)), hb.2.trans hm,
    (mul_le_mul_of_nonneg_left hb.2 (by norm_num : (0:ℝ) ≤ 0.96)).trans hl⟩

private lemma count_row {A K : Finset (Fin N)} {i : Fin N} {F : Fin N → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hF : ∀ j ∈ A.erase i, 0 < F j → i ∈ K ∧ j ∈ K ∧ F j ≤ c) :
    ∑ j ∈ A.erase i, F j ≤ c * max ((K.card : ℝ) - 1) 0 := by
  by_cases hi : i ∈ K
  · have hsub : ∑ j ∈ A.erase i, F j ≤ ∑ j ∈ A.erase i, if j ∈ K.erase i then c else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases h : 0 < F j
      · obtain ⟨_,hk,hle⟩ := hF j hj h
        rwa [ite_eq_left (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hk⟩)]
      · split <;> linarith
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm] at hsub
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hc)
    refine le_trans ?_ (le_max_left _ _)
    have ht := Finset.card_le_card (show (A.erase i).filter (fun j => j ∈ K.erase i) ⊆
        K.erase i from fun j hj => (Finset.mem_filter.mp hj).2)
    rw [Finset.card_erase_of_mem hi] at ht
    have hcast := (Nat.cast_le (α := ℝ)).mpr ht
    rwa [Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩),Nat.cast_one] at hcast
  · apply le_trans _ (mul_nonneg hc (le_max_right _ _))
    exact Finset.sum_nonpos fun j hj => le_of_not_gt fun h => hi (hF j hj h).1

theorem pointwise
    (hr : ∀ y, 0 < r y)
    (hdom : ∀ x, 0 < S x → ∀ y, ‖y-x‖ < D*S x → S x ≤ r y ∧ ell*r y ≤ S x)
    (hi : Integrable (budget r X y) packVolume) :
    (r y)⁻¹ ^ 4 * (∑ i, Ω S y (X i)) ≤
      (r y)⁻¹ ^ 4 + ∫ v, budget r X y v ∂packVolume := by
  apply weighted_centroid (by positivity) (integral_nonneg (budget_nn hr X y))
  intro i hi'
  let A := active S X y
  let f := fun j => assigned r S y (X i) (X j)
  have hf (j) (_ : j ∈ A.erase i) : Integrable (f j) packVolume :=
    assigned_integrable _ _ _ _ _
  refine (Finset.sum_le_sum fun j hj => pair_assignment r (active_iff.mp hi')
    (active_iff.mp (Finset.mem_erase.mp hj).2)).trans ?_
  rw [← integral_finsetSum _ hf]
  refine integral_mono (integrable_finsetSum _ hf) hi fun v => ?_
  let K := Finset.univ.filter fun j => ‖X j - v‖ < r v
  apply count_row (A := A) (i := i) (K := K) (F := fun j => f j v) (kernel_nn hr y v)
  intro j hj hp
  have hj' := (Finset.mem_erase.mp hj).2
  have hm : v ∈ sectionLens y (X i) (X j) (rad S (X i) (X j)) := by
    by_contra h
    simp [f,assigned,indicator_of_notMem h] at hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := assigned_support hdom (active_iff.mp hi') (active_iff.mp hj') hm
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,?_⟩
  unfold f assigned kernel
  rw [indicator_of_mem hm,indicator_of_mem h3]
  exact price_bound h4 h5 (hr v)

end Neumann.Endpoint.Pair
