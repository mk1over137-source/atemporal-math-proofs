module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import Quadratic

@[expose] public section

/-!
# Determining the second-order coefficient from local repairs

The repaired trial has the same gap as the original dipole and increases
the energy by at most C h⁷. Dividing its ratio deficit by the square of
the gap leaves a rational function regular at zero. Together with the
optimized comparison this determines the second-order coefficient.
-/

open Set Filter Metric
open scoped Topology
noncomputable section
namespace Neumann

/-- The deficit bound for the repaired trial divided by its squared gap,
with the removable singularity filled in. -/
def repairedFactor (Q C h : ℝ) : ℝ :=
  (3*Q^2 + 5*Q^3*h/4 + (8 + 3/4 * Q * gap Q h)*C*h^2) /
    ((8 + 3*Q*h + C*h^4)*(4 + Q*h)^2)

theorem repaired_factor_eq {Q C h : ℝ} (hh : 0 < h) (hq : 0 < 4 + Q*h)
    (hc : 0 < 8 + 3*Q*h + C*h^4) :
    (8 + 3/4 * Q * gap Q h - (gap Q h)^3 / (cost Q h + C*h^7)) /
      (gap Q h)^2 = repairedFactor Q C h := by
  have hg : gap Q h = h*(4 + Q*h) := by unfold gap; ring
  have he : cost Q h + C*h^7 = h^3*(8 + 3*Q*h + C*h^4) := by unfold cost; ring
  rw [repairedFactor, hg, he]
  have hden := mul_pos (pow_pos hh 3) hc
  rw [sub_div' hden.ne', div_div, div_eq_div_iff
    (mul_pos hden (pow_pos (mul_pos hh hq) 2)).ne'
    (mul_pos hc (pow_pos hq 2)).ne']
  ring

theorem repaired_factor_limit (Q C : ℝ) :
    Tendsto (repairedFactor Q C) (𝓝 0) (𝓝 (3*Q^2/128)) := by
  have hc : ContinuousAt (repairedFactor Q C) 0 := by
    unfold repairedFactor gap
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have he : repairedFactor Q C 0 = 3*Q^2/128 := by
    unfold repairedFactor
    ring
  rw [← he]
  exact hc

/-- The comparison and trial have matching quadratic deficits. The
intermediate value theorem gives a trial at every sufficiently small gap
without any regularity assumption on the repaired functions as h varies. -/
theorem exact_limit_of_trial {b B : ℝ} (hb : 0 < b) (hbB : b < B)
    (trialBound : ∃ C : ℝ, 0 ≤ C ∧ ∃ ε > 0, ∀ h : ℝ, 0 < h → h < ε →
      ∃ r ∈ gapRatios b B (gap (offset B b) h),
        (gap (offset B b) h)^3 / (cost (offset B b) h + C*h^7) ≤ r) :
    Tendsto (fun d => (8 + 3/4 * offset B b * d - gapEnvelope b B d) / d^2)
      (𝓝[>] 0) (𝓝 (3*(offset B b)^2/128)) := by
  let Q := offset B b
  obtain ⟨C, _, ε, hε, ht⟩ := trialBound
  obtain ⟨_, _, δ, hδ, hbase⟩ := small_gap_bounds hb hbB
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hl := tendsto_order.mp (optimized_factor_limit Q) |>.1 a ha
    filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hb,
      Ioo_mem_nhdsGT (sub_pos.mpr hbB), mem_nhdsWithin_of_mem_nhds hl] with d hd hdb hdB hlo
    exact lt_of_lt_of_le hlo
      (gap_optimized_factor hb hbB hd.1 (by linarith [hdB.2]) (by linarith [hdb.2])
        (hbase d hd.1 hd.2).1)
  · intro a ha
    have hu := tendsto_order.mp (repaired_factor_limit Q C) |>.2 a ha
    let S := {h : ℝ | 1 < 4+Q*h ∧ 0 < 8+3*Q*h+C*h^4 ∧ h < ε}
    have hopen : IsOpen S := by
      unfold S
      simp only [Set.ofPred_and]
      repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
    have hz : (0 : ℝ) ∈ S := by simp [S, hε]
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hopen.mem_nhds hz) hu)
    filter_upwards [Ioo_mem_nhdsGT hρ, Ioo_mem_nhdsGT hδ] with d hd hdδ
    have hi : Icc 0 d ⊆ ball (0 : ℝ) ρ := by
      intro h hh
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
      exact hh.2.trans_lt hd.2
    obtain ⟨h, hh, he⟩ := prescribed_gap (M := 0) (Q := Q) hd.1
      (by simp) (by simpa using (hsub (hi (right_mem_Icc.mpr hd.1.le))).1.1)
    simp only [normalizedGap, zero_mul, add_zero, div_one] at he
    obtain ⟨⟨hq, hc, heps⟩, hup⟩ := hsub (hi ⟨hh.1.le, hh.2⟩)
    obtain ⟨r, hr, hle⟩ := ht h hh.1 heps
    have hbdd := (hbase d hd.1 hdδ.2).2.1
    rw [← he] at hbdd ⊢
    have hrle : (gap Q h)^3 / (cost Q h + C*h^7) ≤ gapEnvelope b B (gap Q h) :=
      hle.trans (le_csSup hbdd hr)
    calc
      _ ≤ (8 + 3/4 * Q * gap Q h - (gap Q h)^3 / (cost Q h + C*h^7)) / (gap Q h)^2 :=
        div_le_div_of_nonneg_right (sub_le_sub_left hrle _) (sq_nonneg _)
      _ = repairedFactor Q C h := repaired_factor_eq hh.1 (zero_lt_one.trans hq) hc
      _ < _ := hup

end Neumann
