-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate
public import WeightedPenalized

@[expose] public section

/-! # Shrinking collars for the free-boundary condenser -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped NNReal Topology ENNReal

variable {n : ℕ} {D : Domain n} {p q : Space n} {α β ε C : ℝ}
  {u v : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}


/-- Squared weighted discrepancy on the closed plate, with zero weight off the domain. -/
def plateError (D : Domain n) (p : Space n) (α c : ℝ) (u : Space n → ℝ) :=
  ∫ x in closedBall p α, D.w x * (u x - c) ^ 2

theorem plateError_nn (D : Domain n) (p : Space n) (α c : ℝ) (u : Space n → ℝ) :
    0 ≤ plateError D p α c u :=
  integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)

namespace Condenser

/-- Linear cut-off from one to zero outside radius α with slope of magnitude k. -/
def ramp (α : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  max 0 (1 - (k : ℝ) * max 0 (a - α))

theorem ramp_lip (α : ℝ) (k : ℕ) : LipschitzWith k (ramp α k) := by
  apply LipschitzWith.const_max
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_sub_left, Real.dist_eq, ← mul_sub, abs_mul, Nat.abs_cast]
  have h := (collar_lipschitz α).dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  simpa only [NNReal.coe_natCast] using
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)

theorem ramp_range (α : ℝ) (k : ℕ) (a : ℝ) : ramp α k a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)))⟩

theorem ramp_down (α : ℝ) (k : ℕ) : Antitone (ramp α k) :=
  fun _ _ h => max_le_max_left _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (max_le_max_left _ (sub_le_sub_right h _)) (Nat.cast_nonneg _)) _)

/-- The unit-height collars used at slope k, also defined for k = 0. -/
def collars (α β : ℝ) (k : ℕ) : Profiles where
  s := 1
  K := k
  L := ramp α k
  U := fun a => 1 - ramp β k a
  hL := ramp_lip α k
  hU := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_sub_left]
    exact (ramp_lip β k).dist_le_mul a b
  down := ramp_down α k
  up := fun _ _ h => sub_le_sub_left (ramp_down β k h) _
  bL := ramp_range α k
  bU := fun a => ⟨sub_nonneg.mpr (ramp_range β k a).2, sub_le_self _ (ramp_range β k a).1⟩

private theorem inside (k : ℕ) {x : Space n} (h : x ∈ closedBall p α) :
    ramp α k ‖x - p‖ = 1 := by
  rw [mem_closedBall, dist_eq_norm] at h
  simp [ramp, max_eq_left (sub_nonpos.mpr h)]

private theorem outside {x : Space n} (h : x ∉ closedBall p α) :
    ∀ᶠ k : ℕ in atTop, ramp α k ‖x - p‖ = 0 := by
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  have hd := sub_pos.mpr h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (‖x - p‖ - α)))] with k hk
  rw [ramp, max_eq_right hd.le]
  exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hd).mp hk))

private theorem plate_lower (D : Domain n) (p : Space n) (α : ℝ) (k : ℕ)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    plateError D p α 1 u ≤ loss D.w (ramp α k) p u := by
  have hi := loss_integrable D.int D.off (ramp_lip α k).continuous hc p
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := closedBall p α) hi
    (.of_forall fun x => mul_nonneg (D.nn x) (sq_nonneg _)))
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  rw [inside k hx, max_eq_left (sub_nonneg.mpr (hu x).2), sub_sq_comm]

private theorem plate_limit (D : Domain n) (p : Space n) (α : ℝ)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => loss D.w (ramp α k) p u) atTop (𝓝 (plateError D p α 1 u)) := by
  unfold loss plateError
  rw [← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_of_dominated_convergence D.w
    (fun k => (loss_integrable D.int D.off (ramp_lip α k).continuous hc p).1) D.int ?_ ?_
  · intro k
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (D.nn x) (sq_nonneg _))]
    apply mul_le_of_le_one_right (D.nn _)
    exact pow_le_one₀ (le_max_right ..)
      (max_le ((sub_le_self _ (hu x).1).trans (ramp_range α k _).2) zero_le_one)
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ closedBall p α
    · filter_upwards with k
      simp only [indicator_of_mem hx, inside k hx, max_eq_left (sub_nonneg.mpr (hu x).2),
        sub_sq_comm (u x) 1]
    · filter_upwards [outside hx] with k hk
      simp [indicator_of_notMem hx, hk, (hu x).1]

private theorem complement (D : Domain n) (q : Space n) (β : ℝ) :
    plateError D q β 1 (fun x => 1 - u x) = plateError D q β 0 u := by
  simp only [plateError, sub_right_comm (1 : ℝ) (u _) 1, sub_self, zero_sub, neg_sq, sub_zero]

private theorem complement_penalty (D : Domain n) (p q : Space n) (α β : ℝ) (k : ℕ) :
    penalty (collars α β k) D.w p q u =
      loss D.w (ramp α k) p u + loss D.w (ramp β k) q (fun x => 1 - u x) := by
  unfold penalty collars loss
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  congr 3
  ring

private theorem complement_range (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    ∀ x, 1 - u x ∈ Icc (0 : ℝ) 1 :=
  fun x => ⟨sub_nonneg.mpr (hu x).2, sub_le_self _ (hu x).1⟩

theorem penalty_lower (D : Domain n) (p q : Space n) (α β : ℝ) (k : ℕ)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    plateError D p α 1 u + plateError D q β 0 u ≤ penalty (collars α β k) D.w p q u := by
  rw [complement_penalty, ← complement]
  exact add_le_add (plate_lower _ _ _ _ hc hu)
    (plate_lower _ _ _ _ (continuous_const.sub hc) (complement_range hu))

theorem penalty_limit (D : Domain n) (p q : Space n) (α β : ℝ)
    (hc : Continuous u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => penalty (collars α β k) D.w p q u) atTop
      (𝓝 (plateError D p α 1 u + plateError D q β 0 u)) := by
  simp only [complement_penalty, ← complement]
  exact (plate_limit _ _ _ hc hu).add
    (plate_limit _ _ _ (continuous_const.sub hc) (complement_range hu))

end Condenser

end Weighted
