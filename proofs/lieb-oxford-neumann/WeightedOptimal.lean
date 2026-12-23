-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel
public import WeightedJump
public import WeightedPair

@[expose] public section

/-! # Discrete optimality up to imbalance

This adapts Mohan Kolli's Neumann companion (`HeatTangent`, `HeatCost`, `HeatOptimal`).
First, reverse each ordered pair and estimate the asymmetry in the quadratic jump cost.
Then integrate its linear term in the destination variable. The stationary equation
turns that term into the tangent inequality for the two penalties, even if they cross.
-/

noncomputable section

namespace Weighted

open Set MeasureTheory
open scoped NNReal

variable {n : ℕ} {P : Profiles} {w u v : Space n → ℝ} {T : Space n → Space n}
  {h l s : ℝ} {p q : Space n}

private theorem abs_gap {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    |a - b| ≤ s := by
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

private theorem joint_int (hh : 0 < h) (hT : Measurable T) (hi : Integrable w) :
    Integrable (fun z : Space n × Space n => pair w T h z.1 z.2) (volume.prod volume) := by
  have hm : Measurable (fun z : Space n × Space n => heatDensity n h ‖T z.1 - z.2‖) := by
    unfold heatDensity
    fun_prop
  apply (integrable_prod_iff (hi.1.comp_fst.mul hm.aestronglyMeasurable)).mpr
  constructor
  · exact .of_forall fun x => (heatDensity_shift_int hh (T x)).const_mul (w x)
  · have he (x : Space n) : (∫ y, ‖w x * heatDensity n h ‖T x - y‖‖) = ‖w x‖ := by
      simp_rw [norm_mul, Real.norm_of_nonneg (heatDensity_nonneg n hh _)]
      rw [integral_const_mul, heatDensity_shift_mass hh, mul_one]
    simp only [Pi.mul_apply, he]
    exact hi.norm

private def squareDensity (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ)
    (u : Space n → ℝ) (z : Space n × Space n) :=
  pair w T h z.1 z.2 * (u z.1 - u z.2) ^ 2

private def crossDensity (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ)
    (u v : Space n → ℝ) (z : Space n × Space n) :=
  pair w T h z.1 z.2 * ((u z.1 - u z.2) * (v z.1 - u z.1))

private theorem square_int (hh : 0 < h) (hT : Measurable T) (hi : Integrable w)
    (hu : Measurable u) (bu : ∀ x, u x ∈ Icc 0 s) :
    Integrable (squareDensity w T h u) (volume.prod volume) := by
  have hm : Measurable (fun z : Space n × Space n => (u z.1 - u z.2) ^ 2) := by fun_prop
  apply (joint_int hh hT hi).mul_bdd hm.aestronglyMeasurable (c := s ^ 2)
  filter_upwards with z
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_gap (bu _) (bu _)) 2

private theorem cross_int (hh : 0 < h) (hT : Measurable T) (hi : Integrable w)
    (hu : Measurable u) (bu : ∀ x, u x ∈ Icc 0 s)
    (hv : Measurable v) (bv : ∀ x, v x ∈ Icc 0 s) :
    Integrable (crossDensity w T h u v) (volume.prod volume) := by
  have hm : Measurable (fun z : Space n × Space n => (u z.1 - u z.2) * (v z.1 - u z.1)) := by
    fun_prop
  apply (joint_int hh hT hi).mul_bdd hm.aestronglyMeasurable (c := s * s)
  filter_upwards with z
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (abs_gap (bu _) (bu _)) (abs_gap (bv _) (bu _))
    (abs_nonneg _) ((bu 0).1.trans (bu 0).2)

private theorem square_integral (hh : h ≠ 0)
    (hi : Integrable (squareDensity w T h u) (volume.prod volume)) :
    (∫ z, squareDensity w T h u z ∂volume.prod volume) = 2 * h * jump w T h u := by
  rw [integral_prod _ hi, jump, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [squareDensity, pair, mul_assoc, integral_const_mul]
  field_simp

private theorem cross_row (hh : 0 < h) (hu : Measurable u) (bu : ∀ x, u x ∈ Icc 0 s)
    (w : Space n → ℝ) (T : Space n → Space n) (v : Space n → ℝ) (x : Space n) :
    (∫ y, crossDensity w T h u v (x, y)) =
      w x * (u x - heatAverage h u (T x)) * (v x - u x) := by
  let k := fun y => heatDensity n h ‖T x - y‖
  have hk : Integrable k := heatDensity_shift_int hh _
  have hu' : Integrable (fun y => k y * u y) := by
    apply hk.mul_bdd hu.aestronglyMeasurable (c := s)
    filter_upwards with y
    rw [Real.norm_of_nonneg (bu y).1]
    exact (bu y).2
  have he (y : Space n) : crossDensity w T h u v (x, y) =
      w x * (k y * u x - k y * u y) * (v x - u x) := by
    simp only [crossDensity, pair, k, ← mul_sub, mul_assoc]
  simp_rw [he]
  rw [integral_mul_const, integral_const_mul, integral_sub (hk.mul_const _) hu',
    integral_mul_const, show (∫ y, k y) = 1 from heatDensity_shift_mass hh _, one_mul]
  rfl

private def jumpGap (w : Space n → ℝ) (T : Space n → Space n) (h : ℝ)
    (u v : Space n → ℝ) (z : Space n × Space n) :=
  squareDensity w T h u z - squareDensity w T h v z + 4 * crossDensity w T h u v z

private theorem jump_gap_one (hh : 0 < h) (hw : ∀ x, 0 ≤ w x) (T : Space n → Space n)
    (u v : Space n → ℝ) (x y : Space n) :
    jumpGap w T h u v (x, y) ≤
      2 * pair w T h x y * (u x - u y) * ((v x - u x) + (v y - u y)) := by
  have hp : 0 ≤ pair w T h x y := mul_nonneg (hw x) (heatDensity_nonneg n hh _)
  simp only [jumpGap, squareDensity, crossDensity]
  linarith only [mul_nonneg hp (sq_nonneg (v x - v y - (u x - u y)))]

private theorem jump_gap_pair (hh : 0 < h) (hw : ∀ x, 0 ≤ w x) (T : Space n → Space n)
    (hu : P.Good u) (bv : ∀ x, v x ∈ Icc 0 P.s) (z : Space n × Space n) :
    jumpGap w T h u v z + jumpGap w T h u v z.swap ≤ 4 * P.s * P.K * defect w T h z := by
  obtain ⟨x, y⟩ := z
  have hi : |u x - u y| ≤ P.K * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hu.1.norm_sub_le x y
  have hj : |(v x - u x) + (v y - u y)| ≤ P.s + P.s :=
    (abs_add_le ..).trans (add_le_add (abs_gap (bv x) (hu.2 x)) (abs_gap (bv y) (hu.2 y)))
  refine (add_le_add (jump_gap_one hh hw T u v x y) (jump_gap_one hh hw T u v y x)).trans ?_
  let a := pair w T h x y - pair w T h y x
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg a)) hj
    (abs_nonneg _) (mul_nonneg (abs_nonneg a) (by positivity))
  rw [← abs_mul, ← abs_mul] at h'
  simp only [defect]
  unfold a at h'
  linarith only [(le_abs_self _).trans h']

private theorem jump_bound (hh : 0 < h) (hw : ∀ x, 0 ≤ w x)
    (hu : P.Good u) (bv : ∀ x, v x ∈ Icc 0 P.s)
    (h₁ : Integrable (squareDensity w T h u) (volume.prod volume))
    (h₂ : Integrable (squareDensity w T h v) (volume.prod volume))
    (h₃ : Integrable (crossDensity w T h u v) (volume.prod volume))
    (h₄ : Integrable (defect w T h) (volume.prod volume)) :
    2 * h * (jump w T h u - jump w T h v) +
      4 * (∫ z, crossDensity w T h u v z ∂volume.prod volume) ≤
      2 * P.s * P.K * (∫ z, defect w T h z ∂volume.prod volume) := by
  let D := jumpGap w T h u v
  have hi : Integrable D (volume.prod volume) := (h₁.sub h₂).add (h₃.const_mul 4)
  have hs := integral_mono (hi.add hi.swap) (h₄.const_mul (4 * P.s * P.K))
    (jump_gap_pair hh hw T hu bv)
  simp only [Pi.add_apply, Function.comp_apply] at hs
  rw [integral_add hi (show Integrable (fun z => D z.swap) _ from hi.swap),
    integral_prod_swap, integral_const_mul] at hs
  have hd : Integrable (fun z => squareDensity w T h u z - squareDensity w T h v z)
      (volume.prod volume) := h₁.sub h₂
  simp only [D, jumpGap] at hs
  rw [integral_add hd (h₃.const_mul 4), integral_sub h₁ h₂, integral_const_mul,
    square_integral hh.ne' h₁, square_integral hh.ne' h₂] at hs
  linarith only [hs]

theorem positive_tangent (x y : ℝ) :
    2 * max x 0 * (y - x) ≤ (max y 0) ^ 2 - (max x 0) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    linarith only [sq_nonneg (max y 0)]
  rw [max_eq_left hx]
  linarith only [sq_nonneg (max y 0 - x), mul_le_mul_of_nonneg_left (le_max_left y 0) hx]

private theorem violation_tangent {L U a b c : ℝ} (hh : 0 < h) (hl : 0 ≤ l)
    (he : (a - c) / h = l * (max (L - a) 0 - max (a - U) 0)) :
    h * l * ((max (L - a) 0 ^ 2 + max (a - U) 0 ^ 2) -
      (max (L - b) 0 ^ 2 + max (b - U) 0 ^ 2)) ≤ 2 * (a - c) * (b - a) := by
  rw [div_eq_iff hh.ne'] at he
  rw [he]
  have h₁ := positive_tangent (L - a) (L - b)
  have h₂ := positive_tangent (a - U) (b - U)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_nonneg hh.le hl)]

private theorem violation_int (hi : Integrable w) {a b : Space n → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ba : ∀ x, a x ≤ s) (bb : ∀ x, 0 ≤ b x) :
    Integrable (fun x => w x * max (a x - b x) 0 ^ 2) := by
  have hm : Measurable (fun x => max (a x - b x) 0 ^ 2) := by fun_prop
  apply hi.mul_bdd hm.aestronglyMeasurable (c := (max s 0) ^ 2)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right ..)
    (max_le_max ((sub_le_self _ (bb x)).trans (ba x)) le_rfl) 2

private def penaltyDensity (P : Profiles) (w : Space n → ℝ)
    (p q : Space n) (u : Space n → ℝ) (x : Space n) :=
  w x * (max (P.L ‖x - p‖ - u x) 0 ^ 2 + max (u x - P.U ‖x - q‖) 0 ^ 2)

private theorem penalty_formula (hi : Integrable w) (hu : Measurable u)
    (bu : ∀ x, u x ∈ Icc 0 P.s) (p q : Space n) :
    Integrable (penaltyDensity P w p q u) ∧
      (∫ x, penaltyDensity P w p q u x) = penalty P w p q u := by
  have hL : Measurable (fun x => P.L ‖x - p‖) := P.hL.continuous.measurable.comp (by fun_prop)
  have hU : Measurable (fun x => P.U ‖x - q‖) := P.hU.continuous.measurable.comp (by fun_prop)
  have h₁ := violation_int hi hL hu (fun x => (P.bL _).2) (fun x => (bu x).1)
  have h₂ := violation_int hi hu hU (fun x => (bu x).2) (fun x => (P.bU _).1)
  unfold penaltyDensity
  simp only [mul_add, penalty, loss, neg_sub_neg]
  exact ⟨h₁.add h₂, integral_add h₁ h₂⟩

private theorem penalty_bound (hh : 0 < h) (hl : 0 ≤ l) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w) (hu : Measurable u) (bu : ∀ x, u x ∈ Icc 0 P.s)
    (hv : Measurable v) (bv : ∀ x, v x ∈ Icc 0 P.s)
    (he : ∀ x, (u x - heatAverage h u (T x)) / h =
      l * (max (P.L ‖x - p‖ - u x) 0 - max (u x - P.U ‖x - q‖) 0))
    (hj : Integrable (crossDensity w T h u v) (volume.prod volume)) :
    h * l * (penalty P w p q u - penalty P w p q v) ≤
      2 * (∫ z, crossDensity w T h u v z ∂volume.prod volume) := by
  obtain ⟨hiu, heu⟩ := penalty_formula hi hu bu p q
  obtain ⟨hiv, hev⟩ := penalty_formula hi hv bv p q
  rw [← heu, ← hev, ← integral_sub hiu hiv, ← integral_const_mul, integral_prod _ hj,
    ← integral_const_mul]
  apply integral_mono ((hiu.sub hiv).const_mul _) (hj.integral_prod_left.const_mul _)
  intro x
  simp only [Pi.sub_apply, penaltyDensity, cross_row hh hu bu]
  linarith only [mul_le_mul_of_nonneg_left (violation_tangent (b := v x) hh hl (he x)) (hw x)]

/-- A stationary solution minimizes jump cost plus the two soft penalties up to the
integrated defect. The trial need only be measurable and take values in the same interval. -/
theorem stationary_optimal (hh : 0 < h) (hl : 0 ≤ l) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w) (hT : Measurable T) (hu : P.Good u)
    (he : ∀ x, (u x - heatAverage h u (T x)) / h =
      l * (max (P.L ‖x - p‖ - u x) 0 - max (u x - P.U ‖x - q‖) 0))
    (hv : Measurable v) (bv : ∀ x, v x ∈ Icc 0 P.s)
    (hd : Integrable (defect w T h) (volume.prod volume)) :
    jump w T h u + l * penalty P w p q u ≤ jump w T h v + l * penalty P w p q v +
      P.s * P.K * (∫ z, defect w T h z ∂volume.prod volume) / h := by
  have hm := hu.1.continuous.measurable
  have hj := cross_int hh hT hi hm hu.2 hv bv
  have h₁ := jump_bound hh hw hu bv (square_int hh hT hi hm hu.2)
    (square_int hh hT hi hv bv) hj hd
  have h₂ := penalty_bound hh hl hw hi hm hu.2 hv bv he hj
  rw [← sub_le_iff_le_add', le_div_iff₀ hh]
  linarith only [h₁, h₂]

end Weighted
