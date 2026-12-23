module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PairGeometry

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!
A directed-row variant of the weighted-centroid argument in PR 294890, §4.
Symmetrizing the two directions yields precisely the weight
(Sᵢ⁻² + Sⱼ⁻²)/∑ Sₖ⁻². Consequently it suffices to charge each fixed
row to the occupancy excess. A diagonal entry pays for the constant 1.
-/
variable {N : ℕ}

/-- Sites with positive radius whose enlarged balls contain the observer `y`. -/
def active (S : V → ℝ) (X : Fin N → V) (y : V) : Finset (Fin N) :=
  Finset.univ.filter (fun i => 0 < S (X i) ∧ ‖y-X i‖ < D*S (X i))

/-- Root mean square of the two site radii. -/
def rad (S : V → ℝ) (x z : V) : ℝ :=
  Real.sqrt ((S x ^ 2 + S z ^ 2) / 2)

/-- One minus the square of the separation in units of `2 * a * rad S x z`. -/
def deficit (S : V → ℝ) (x z : V) : ℝ :=
  1 - (‖x-z‖/(2*rad S x z))^2/a^2

lemma active_iff {S : V → ℝ} {X : Fin N → V} {y : V} {i : Fin N} :
    i ∈ active S X y ↔ 0 < S (X i) ∧ ‖y-X i‖ < D*S (X i) := by simp [active]

lemma omega_range (S : V → ℝ) (x y : V) : Ω S y x ∈ Icc 0 1 := by
  unfold Ω
  split
  · refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact ⟨le_rfl, zero_le_one⟩

lemma rad_sq (S : V → ℝ) (x z : V) :
    rad S x z ^ 2 = (S x ^ 2 + S z ^ 2) / 2 := by
  rw [rad, Real.sq_sqrt (by positivity)]

lemma rad_pos {S : V → ℝ} {x z : V} (hx : 0 < S x) : 0 < rad S x z := by
  unfold rad
  positivity

private lemma omega_active {S : V → ℝ} {x y : V}
    (h : 0 < S x ∧ ‖y-x‖ < D*S x) :
    Ω S y x = 1 - ‖y-x‖^2/(D*S x)^2 := by
  rw [Ω, ite_eq_left h.1, max_eq_left]
  have hd := mul_pos D_pos h.1
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h.2.le 2

lemma sum_active (S : V → ℝ) (X : Fin N → V) (y : V) :
    (∑ i, Ω S y (X i)) = ∑ i ∈ active S X y, Ω S y (X i) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  unfold Ω
  split
  next hp =>
    have hh := le_of_not_gt fun hh => hi (active_iff.mpr ⟨hp,hh⟩)
    have hd := mul_pos D_pos hp
    rw [max_eq_right]
    rw [sub_nonpos,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hd.le hh 2
  rfl

private lemma directed_identity {S : V → ℝ} {x y z : V}
    (hx : 0 < S x ∧ ‖y-x‖ < D*S x) (hz : 0 < S z ∧ ‖y-z‖ < D*S z) :
    (S x)⁻¹^2 * (Ω S y z - deficit S x z) +
      (S z)⁻¹^2 * (Ω S y x - deficit S z x) =
    -(2/D^2)* ⟪(S x)⁻¹^2 • (y-x), (S z)⁻¹^2 • (y-z)⟫ := by
  have hp := hx.1
  have hq := hz.1
  have ha : 0 < a := by norm_num [a]
  rw [omega_active hx, omega_active hz, deficit,deficit,
    div_pow,div_pow,mul_pow,mul_pow,mul_pow,mul_pow,rad_sq,rad_sq,
    norm_sub_rev z x,show x-z=(y-z)-(y-x) by abel,norm_sub_sq_real (y-z),
    real_inner_comm (y-x) (y-z),real_inner_smul_left,real_inner_smul_right,D_sq]
  rw [add_comm (S z ^ 2) (S x ^ 2)]
  field_simp
  ring

theorem weighted_centroid {S : V → ℝ} {X : Fin N → V} {y : V}
    {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hrow : ∀ i ∈ active S X y,
      (∑ j ∈ (active S X y).erase i, q * deficit S (X i) (X j)) ≤ C) :
    q * (∑ i, Ω S y (X i)) ≤ q + C := by
  let A := active S X y
  let w := fun i => (S (X i))⁻¹^2
  let v := fun i => w i • (y-X i)
  let F := fun i j => w i * (Ω S y (X j)-deficit S (X i) (X j))
  have he : 2 * (∑ i ∈ A, ∑ j ∈ A, F i j) = -(2/D^2)* ‖∑ i ∈ A, v i‖^2 := by
    rw [two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← real_inner_self_eq_norm_sq, sum_inner,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib,inner_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      directed_identity (active_iff.mp hi) (active_iff.mp hj)
  have hf : (∑ i ∈ A, ∑ j ∈ A, F i j) ≤ 0 := by
    have hh : -(2/D^2)* ‖∑ i ∈ A, v i‖^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    linarith
  rw [sum_active]
  by_cases hA : A.Nonempty
  · have hw : 0 < ∑ i ∈ A, w i := by
      apply Finset.sum_pos _ hA
      intro i hi
      have hp := (active_iff.mp hi).1
      unfold w
      positivity
    apply le_of_mul_le_mul_left _ hw
    have hub : (∑ i ∈ A, w i) * (q * ∑ i ∈ A, Ω S y (X i)) -
        (∑ i ∈ A, w i) * (q+C) ≤ q * ∑ i ∈ A, ∑ j ∈ A, F i j := by
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := hrow i hi
      have ha := Finset.sum_erase_add A (fun j => q * deficit S (X i) (X j)) hi
      have hd : deficit S (X i) (X i) = 1 := by simp [deficit]
      rw [hd, mul_one] at ha
      conv_rhs at ha => rw [← Finset.mul_sum]
      have hsub : q * (∑ j ∈ A, deficit S (X i) (X j)) ≤ q+C := by linarith
      simp only [F, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hw' : 0 ≤ w i := by unfold w; positivity
      linarith only [mul_le_mul_of_nonneg_left hsub hw']
    exact sub_nonpos.mp (hub.trans (mul_nonpos_of_nonneg_of_nonpos hq hf))
  · change q * (∑ i ∈ A, Ω S y (X i)) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty, mul_zero]
    exact add_nonneg hq hC

end Neumann.Endpoint.Pair
