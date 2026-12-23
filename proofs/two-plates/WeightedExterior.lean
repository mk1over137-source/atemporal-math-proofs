-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedMass

@[expose] public section

/-! # Removing the exterior confinement

The sphere argument adapts Mohan Kolli's Neumann companion `HeatTrialLimitWeight`.
Here the interior density is retained, and the limit includes both penalty terms.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology NNReal

variable {n : ℕ} {ι : Type} (S : Shells ι) {B m : ℝ}

/-- Add a shell on the outer sphere. The original shells retain their indices under `some`. -/
def Shells.exterior (B m : ℝ) (hB : 0 < B) (hm : 0 < m) : Shells (Option ι) where
  a := fun i => i.elim m S.a
  R := fun i => i.elim B S.R
  ha := by
    rintro (_ | i)
    · exact hm.le
    · exact S.ha i
  hR := by
    rintro (_ | i)
    · exact hB
    · exact S.hR i

variable [Fintype ι]

private theorem Shells.weight_anti (x y : Space n) (hxy : ‖x‖ ≤ ‖y‖) :
    S.weight y ≤ S.weight x := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine Finset.sum_le_sum fun i _ => ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (S.ha i) two_pos.le)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub hxy le_rfl)) 2

/-- Restrict the weighted measure to the open ball by extending its density by zero. -/
def Shells.domain (B : ℝ) (n : ℕ) : Domain n where
  B := B
  w := (ball (0 : Space n) B).indicator S.weight
  pos := by
    intro x hx
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    exact Real.exp_pos _
  off := by
    intro x hx
    exact indicator_of_notMem (mt mem_ball_zero_iff.mp hx.not_gt) _
  anti := by
    intro x y hxy
    rcases lt_or_ge ‖y‖ B with hy | hy
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hy),
        indicator_of_mem (mem_ball_zero_iff.mpr (hxy.trans_lt hy))]
      exact S.weight_anti x y hxy
    · rw [indicator_of_notMem (mt mem_ball_zero_iff.mp hy.not_gt)]
      exact indicator_nonneg (fun x _ => S.weight_nn x) _
  cont := by
    intro x hx
    apply S.cont_weight.continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact indicator_of_mem hy _
  int := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (S.cont_weight.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space n) B)).mono_set ball_subset_closedBall

theorem Shells.exterior_weight (hB : 0 < B) (hm : 0 < m) (x : Space n) :
    (S.exterior B m hB hm).weight x = Real.exp (-shell B m x) * S.weight x := by
  unfold weight V
  rw [Fintype.sum_option, neg_add, Real.exp_add]
  rfl

theorem Shells.weight_le (hB : 0 < B) (hm : 0 < m) (x : Space n) :
    (S.domain B n).w x ≤ (S.exterior B m hB hm).weight x := by
  rcases lt_or_ge ‖x‖ B with hx | hx
  · rw [S.exterior_weight hB hm, shell, max_eq_left (sub_nonpos.mpr hx.le)]
    simp [domain, mem_ball_zero_iff.mpr hx]
  · rw [(S.domain B n).off x hx]
    exact (S.exterior B m hB hm).weight_nn x

theorem Shells.exterior_limit (hB : 0 < B) :
    ∀ᵐ x : Space n, Tendsto (fun j : ℕ =>
      (S.exterior B (j + 1) hB (by positivity)).weight x) atTop (𝓝 ((S.domain B n).w x)) := by
  have hs : ∀ᵐ x : Space n, x ∉ sphere (0 : Space n) B := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      volume.addHaar_sphere_of_ne_zero (0 : Space n) hB.ne'
  filter_upwards [hs] with x hx
  rw [mem_sphere_zero_iff_norm] at hx
  rcases lt_or_gt_of_ne hx with hl | hl
  · change Tendsto _ _ (𝓝 ((ball (0 : Space n) B).indicator S.weight x))
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hl)]
    simp only [S.exterior_weight, shell, max_eq_left (sub_nonpos.mpr hl.le),
      zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero, one_mul]
    exact tendsto_const_nhds
  · rw [(S.domain B n).off x hl.le]
    have hp : 0 < (max 0 (‖x‖-B))^2/2 := by
      rw [max_eq_right (sub_nonneg.mpr hl.le)]
      exact div_pos (pow_pos (sub_pos.mpr hl) _) two_pos
    have hj : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun j : ℕ => -shell B (j + 1) x) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp (hj.const_mul_atTop hp)).congr' ?_
      exact .of_forall fun j => by simp only [Function.comp_apply, shell]; ring
    simp only [S.exterior_weight]
    simpa only [Function.comp_def, zero_mul] using!
      (Real.tendsto_exp_atBot.comp ht).mul_const (S.weight x)

private theorem Shells.integral_limit (hB : 0 < B) {g : Space n → ℝ} {C : ℝ}
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun j : ℕ =>
      ∫ x, (S.exterior B (j + 1) hB (by positivity)).weight x * g x) atTop
      (𝓝 (∫ x, (S.domain B n).w x * g x)) := by
  let H := S.exterior B 1 hB one_pos
  have hi : Integrable (H.weight (n := n)) := (H.moments none one_pos).1
  refine tendsto_integral_of_dominated_convergence (fun x => H.weight x * C)
    (fun j => ((S.exterior B (j + 1) hB (by positivity)).cont_weight.measurable.mul
      hg).aestronglyMeasurable) (hi.mul_const C) ?_ ?_
  · intro j
    filter_upwards with x
    let G := S.exterior B (j + 1) hB (by positivity)
    have hm : G.weight x ≤ H.weight x := by
      unfold G H
      rw [S.exterior_weight, S.exterior_weight]
      apply mul_le_mul_of_nonneg_right _ (S.weight_nn x)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg j)) two_pos.le)
        (sq_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg (G.weight_nn x)]
    exact mul_le_mul hm (hb x) (norm_nonneg _) (H.weight_nn x)
  · filter_upwards [S.exterior_limit hB] with x hx
    exact hx.mul_const (g x)

private theorem Shells.loss_limit (hB : 0 < B) {v : Space n → ℝ}
    {L : ℝ → ℝ} {a : ℝ} (hL : Continuous L) (hv : Continuous v)
    (p : Space n) (hb : ∀ x, L ‖x - p‖ - v x ≤ a) :
    Tendsto (fun j : ℕ =>
      loss (S.exterior B (j + 1) hB (by positivity)).weight L p v) atTop
      (𝓝 (loss (S.domain B n).w L p v)) := by
  apply S.integral_limit hB (C := max a 0 ^ 2)
    (Continuous.measurable (by fun_prop))
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hb x) le_rfl) 2

/-- The weighted energy and both penalties converge for every bounded Lipschitz test. -/
theorem Shells.cost_limit (hB : 0 < B) {P : Profiles} {J : ℝ≥0} {v : Space n → ℝ}
    (hv : LipschitzWith J v) (bv : ∀ x, v x ∈ Icc 0 P.s) (l : ℝ) (p q : Space n) :
    Tendsto (fun j : ℕ =>
      cost P (S.exterior B (j + 1) hB (by positivity)).weight l p q v) atTop
      (𝓝 (cost P (S.domain B n).w l p q v)) := by
  have he := S.integral_limit hB ((measurable_fderiv ℝ v).norm.pow_const (2 : ℕ))
    (C := (J : ℝ)^2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hv) 2)
  have hl := S.loss_limit hB P.hL.continuous hv.continuous p
    (a := P.s) fun x => (sub_le_self _ (bv x).1).trans (P.bL _).2
  have hu := S.loss_limit hB P.hU.continuous.neg hv.continuous.neg q
    (a := P.s) fun x => by
      simp only [Pi.neg_apply, neg_sub_neg]
      exact (sub_le_self _ (P.bU _).1).trans (bv x).2
  exact he.add ((hl.add hu).const_mul l)

end Weighted
