-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTiltBase

@[expose] public section

/-! # Uniform control of the tilted high plate from a bounded soft cost -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {α δ b η R m : ℝ} {p x : Space n} {D : Domain n}
  {P : Profiles} {u : Space n → ℝ}

private theorem core_minimum (D : Domain n) (hR : R < D.B) :
    ∃ m : ℝ, 0 < m ∧ ∀ y, ‖y‖ ≤ R → m ≤ D.w y := by
  rcases le_or_gt 0 R with hr | hr
  · have hc : ContinuousOn D.w (closedBall 0 R) := fun y hy =>
      (D.cont y ((mem_closedBall_zero_iff.mp hy).trans_lt hR)).continuousWithinAt
    obtain ⟨y, hy, hy'⟩ := (isCompact_closedBall (0 : Space n) R).exists_isMinOn
      ⟨0, mem_closedBall_self hr⟩ hc
    exact ⟨D.w y, D.pos _ ((mem_closedBall_zero_iff.mp hy).trans_lt hR),
      fun _ hz => hy' (mem_closedBall_zero_iff.mpr hz)⟩
  exact ⟨1, one_pos, fun y hy => (hr.not_ge ((norm_nonneg _).trans hy)).elim⟩

private theorem core_deficit (hu : P.Good u) (hK : P.K ≤ 2)
    (h : η < P.L ‖x - p‖ - u x) {y : Space n} (hy : dist y x ≤ η / 8) :
    η / 2 ≤ max (P.L ‖y - p‖ - u y) 0 := by
  have hl := P.hL.weaken hK
  have ha := hl.dist_le_mul ‖x - p‖ ‖y - p‖
  have hb := (hu.1.weaken hK).dist_le_mul y x
  have hc : dist ‖x - p‖ ‖y - p‖ ≤ dist y x := by
    rw [dist_comm y x, Real.dist_eq, dist_eq_norm]
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - p) (y - p)
  rw [Real.dist_eq, NNReal.coe_ofNat] at ha hb
  apply le_trans _ (le_max_left ..)
  linarith only [hy, h, hc, (le_abs_self _).trans ha, (le_abs_self _).trans hb]

private theorem core_loss (hu : P.Good u) (hK : P.K ≤ 2)
    (hm : 0 < m) (hw : ∀ y, ‖y‖ ≤ R + δ → m ≤ D.w y)
    (hη : 0 < η) (hδ : δ ≤ η / 8) (hx : ‖x‖ ≤ R) (h : η < P.L ‖x - p‖ - u x) :
    volume.real (ball (0 : Space n) δ) * (m * (η / 2) ^ 2) ≤ loss D.w P.L p u := by
  have hi := loss_integrable D.int D.off P.hL.continuous hu.1.continuous p
  rw [← Measure.addHaar_real_ball_center volume x δ, ← smul_eq_mul,
    ← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s := ball x δ) hi
    (.of_forall fun y => mul_nonneg (D.nn y) (sq_nonneg _)))
  refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hi.integrableOn measurableSet_ball ?_
  intro y hy
  have hd := (mem_ball.mp hy).le
  have hb : ‖y‖ ≤ R + δ := by
    rw [dist_eq_norm] at hd
    linarith only [hd, hx, norm_sub_norm_le y x]
  exact mul_le_mul (hw y hb)
    (pow_le_pow_left₀ (by positivity) (core_deficit hu hK h (hd.trans hδ)) 2)
    (sq_nonneg _) (hm.le.trans (hw _ hb))

/-- A bound for the whole soft cost controls the lower violation in the
interior, uniformly over centers and profiles of slope at most two. -/
theorem Domain.core_lower (D : Domain n) (hR : R < D.B) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {P : Profiles} {u : Space n → ℝ} {p q : Space n},
      P.K ≤ 2 → P.Good u → cost P D.w l p q u ≤ C →
        ∀ x, ‖x‖ ≤ R → P.L ‖x - p‖ - u x ≤ η := by
  let d := min (η / 8) ((D.B - R) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith only [hR])
  obtain ⟨m, hm, hw⟩ := core_minimum D
    (show R + d < D.B by linarith only [hR, show d ≤ (D.B - R) / 2 from min_le_right ..])
  let k := volume.real (ball (0 : Space n) d) * (m * (η / 2) ^ 2)
  have hk : 0 < k := mul_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ hd).ne' measure_ball_lt_top.ne) (by positivity)
  filter_upwards [eventually_gt_atTop (C / k), eventually_ge_atTop (0 : ℝ)] with l hl hnn
  intro P u p q hK hu hc x hx
  by_contra! h
  have hb : k ≤ loss D.w P.L p u := core_loss hu hK hm hw hη (min_le_left ..) hx h
  have hg : k ≤ penalty P D.w p q u :=
    hb.trans (le_add_of_nonneg_right (integral_nonneg fun y => mul_nonneg (D.nn y) (sq_nonneg _)))
  exact ((div_lt_iff₀ hk).mp hl).not_ge
    ((mul_le_mul_of_nonneg_left hg hnn).trans
      ((le_add_of_nonneg_left (integral_nonneg fun y => mul_nonneg (D.nn y)
        (sq_nonneg _))).trans hc))

/-- All soft trials of bounded cost lie near the prescribed height throughout
the core of the tilted plate. The penalty threshold is uniform in the tilt. -/
theorem Domain.tilt_core (D : Domain n) (hα : 0 ≤ α) (ha : δ ≤ α)
    (hb : b + δ < D.B) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s β ε : ℝ} (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1),
      ε * α ≤ η → ∀ {u : Space n → ℝ} {p q : Space n}, ‖p‖ ≤ b →
        (tiltProfiles α β ε hα hs hε).Good u →
        cost (tiltProfiles α β ε hα hs hε) D.w l p q u ≤ C →
          ∀ x, ‖x - p‖ ≤ δ → |u x - s| ≤ η := by
  filter_upwards [D.core_lower hb hη C] with l hl
  intro s β ε hs hε hε' u p q hp hu hc x hx
  have hx' : ‖x‖ ≤ b + δ := by linarith only [hp, hx, norm_sub_norm_le x p]
  have he := hl le_rfl hu hc x hx'
  have hL : s ≤ (tiltProfiles α β ε hα hs hε).L ‖x - p‖ := by
    simp only [tiltProfiles, max_eq_left (sub_nonpos.mpr (hx.trans ha)),
      sub_zero, max_eq_right hs]
    exact le_add_of_nonneg_right (mul_nonneg hε.1 (le_max_left ..))
  exact abs_le.mpr ⟨by linarith only [he, hL], by
    linarith only [hε', show u x ≤ s + ε * α from (hu.2 x).2]⟩

end Weighted
