module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import NestedDefinitions
public import Paper

@[expose] public section

/-!
# The small-gap envelope for arbitrary pairs

Fix nested balls of radii 0 < b < B. We prescribe a difference d on a pair
in the closed inner ball. The pair need not realize the full oscillation.
The admissible functions have Lipschitz constant at most one on the closed
outer ball. The energy is the normalized Dirichlet integral on its interior.

The upper bound is the two-point inequality. For the matching lower bound,
a normalized antipodal trial attains every sufficiently small d > 0 by the
intermediate value theorem on [0,d]. A rational identity bounds its deficit.
-/

open Set Filter Metric MeasureTheory
open scoped Topology Asymptotics
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {b B d h Q M : ℝ}

/-- The two-point inequality forces positive energy, so division at a
positive gap is legitimate. -/
theorem gap_energy_bound (hb : 0 < b) (hbB : b < B) (hd : 0 < d) (hs : d < 4*(B-b))
    {f : V → ℝ} {v w : V} (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ dist x y) (he : f v - f w = d) :
    0 < dirichlet B f ∧ d^3 / dirichlet B f ≤ 8 + 3/4 * offset B b * d := by
  have hp := two_point hb hbB hv hw (L := 1) zero_lt_one
    (f := f) (by simpa only [one_mul] using hl) (he.symm ▸ hd)
    (by rw [he, mul_one]; exact hs)
  rw [he, mul_one] at hp
  have hen : 0 ≤ dirichlet B f := by
    rw [dirichlet_gradient]
    exact integral_nonneg fun _ => sq_nonneg _
  have hpos := pos_of_mul_pos_right ((pow_pos hd 3).trans_le hp)
    (pos_of_mul_pos_left ((pow_pos hd 3).trans_le hp) hen).le
  exact ⟨hpos, (div_le_iff₀ hpos).mpr hp⟩

/-- Normalized central gap of the antipodal trial. -/
def normalizedGap (Q M h : ℝ) := gap Q h / (1 + M*h^2)

/-- Ratio of the normalized antipodal trial after cancelling h³. -/
def normalizedRatio (Q M h : ℝ) :=
  (4 + Q*h)^3 / ((8+3*Q*h)*(1+M*h^2))

theorem trial_remainder (Q M h : ℝ) (hc : 0 < 8 + 3*Q*h) (hl : 0 < 1 + M*h^2) :
    8 + 3/4 * Q * normalizedGap Q M h - normalizedRatio Q M h =
    h^2 * (64*M + 3*Q^2 + (24*Q*M + 5*Q^3/4)*h) /
      ((8+3*Q*h)*(1+M*h^2)) := by
  have hx := mul_inv_cancel₀ hl.ne'
  have hy := mul_inv_cancel₀ hc.ne'
  simp only [normalizedGap, normalizedRatio, gap, div_eq_mul_inv, mul_inv_rev]
  linear_combination
    -8 * hx - (8*(1 + M*h^2) + (3*Q/4)*(4*h + Q*h^2)) * (1 + M*h^2)⁻¹ * hy

/-- This is an actual test function at the required gap, including its
Lipschitz bound on the entire closed outer ball and its energy. -/
theorem normalized_trial_mem (hb : 0 < b) (hbB : b < B)
    (hh : 0 < h) (hsmall : 4*h < b) (hB : b + h < B)
    (hl : 0 < 1 + slopeError B b * h^2) :
    normalizedRatio (offset B b) (slopeError B b) h ∈
      gapRatios b B (normalizedGap (offset B b) (slopeError B b) h) := by
  let v := b • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hv : ‖v‖ = b := by simp [v, norm_smul, Real.norm_of_nonneg hb.le]
  have hhb : h ≤ b := by linarith
  let c := 1 + slopeError B b * h^2
  have hcp : 0 < c := hl
  refine ⟨fun x => c⁻¹ * trial B h v x, v, -v, hv.le, by rw [norm_neg, hv], ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcp), inv_mul_le_iff₀ hcp]
    exact trial_lipschitz hbB hv hh hsmall.le hx hy
  · rw [← mul_sub, trial_gap hbB hv hh hhb, normalizedGap, div_eq_inv_mul]
  · rw [dirichlet_scaled, trial_dirichlet_of_green real_green hv hh hhb hB,
        trial_cost hbB hv hh hhb]
    have hcost : cost (offset B b) h = h^3 * (8 + 3 * offset B b * h) := by
      unfold cost
      ring
    rw [hcost]
    unfold c normalizedRatio normalizedGap gap
    field_simp

/-- The sign and size conditions on [0,d] give a trial with gap exactly d.
Only continuity and an endpoint comparison are needed. -/
theorem prescribed_gap (hd : 0 < d)
    (hl : ∀ h ∈ Icc 0 d, 0 < 1 + M*h^2) (hq : 1 + M*d^2 < 4 + Q*d) :
    ∃ h ∈ Ioc 0 d, normalizedGap Q M h = d := by
  have hcont : ContinuousOn (normalizedGap Q M) (Icc 0 d) := by
    unfold normalizedGap gap
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun h hh => (hl h hh).ne')
  have hzero : normalizedGap Q M 0 = 0 := by simp [normalizedGap, gap]
  have hright : d ≤ normalizedGap Q M d := by
    rw [normalizedGap, le_div_iff₀ (hl d (right_mem_Icc.mpr hd.le)), gap]
    linarith only [mul_lt_mul_of_pos_left hq hd]
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc hd.le hcont
    (show d ∈ Icc (normalizedGap Q M 0) (normalizedGap Q M d) from
      ⟨by rw [hzero]; exact hd.le, hright⟩)
  have hne : h ≠ 0 := by
    intro heq
    rw [heq, hzero] at he
    exact hd.ne he
  exact ⟨h, ⟨lt_of_le_of_ne hh.1 (Ne.symm hne), hh.2⟩, he⟩

/-- A single constant and a single interval work for all prescribed gaps.
In particular the supremum is taken over a nonempty, bounded set at every
such gap. -/
theorem small_gap_bounds (hb : 0 < b) (hbB : b < B) :
    ∃ C > 0, ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε →
      (gapRatios b B d).Nonempty ∧ BddAbove (gapRatios b B d) ∧
      0 ≤ 8 + 3/4 * offset B b * d - gapEnvelope b B d ∧
      8 + 3/4 * offset B b * d - gapEnvelope b B d ≤ C*d^2 := by
  let Q := offset B b
  let M := slopeError B b
  let C := 1 + |64*M + 3*Q^2|
  have hC : 0 < C := by unfold C; positivity
  let S := {h : ℝ | 4*h < b ∧ b+h < B ∧ 0 < 1+M*h^2 ∧
    1+M*h^2 < 4+Q*h ∧ 0 < 8+3*Q*h ∧
    64*M + 3*Q^2 + (24*Q*M + 5*Q^3/4)*h < C*((8+3*Q*h)*(1+M*h^2))}
  have hopen : IsOpen S := by
    unfold S
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hz : (0 : ℝ) ∈ S := by
    simp [S, hb, hbB]
    unfold C
    linarith only [le_abs_self (64*M + 3*Q^2), abs_nonneg (64*M + 3*Q^2)]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hz
  refine ⟨C, hC, min ε (4*(B-b)), lt_min hε (mul_pos (by norm_num) (sub_pos.mpr hbB)), ?_⟩
  intro d hd hsmall
  obtain ⟨hdε, hdB⟩ := lt_min_iff.mp hsmall
  have hS : Icc 0 d ⊆ S := by
    intro h hh
    apply hsub
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
    exact hh.2.trans_lt hdε
  obtain ⟨h, hh, he⟩ := prescribed_gap (M := M) (Q := Q) hd
    (fun _ hx => (hS hx).2.2.1) (hS (right_mem_Icc.mpr hd.le)).2.2.2.1
  obtain ⟨hhb, hhB, hl, _, hc, hp⟩ := hS ⟨hh.1.le, hh.2⟩
  have hmem : normalizedRatio Q M h ∈ gapRatios b B d := by
    rw [← he]
    exact normalized_trial_mem hb hbB hh.1 hhb hhB hl
  have hne := Set.nonempty_of_mem hmem
  have hu : ∀ r ∈ gapRatios b B d, r ≤ 8 + 3/4 * Q * d := by
    rintro _ ⟨f, v, w, hv, hw, hL, hg, rfl⟩
    exact (gap_energy_bound hb hbB hd hdB hv hw hL hg).2
  have hbd : BddAbove (gapRatios b B d) := ⟨_, hu⟩
  refine ⟨hne, hbd, sub_nonneg.mpr (csSup_le hne hu), ?_⟩
  calc
    8 + 3/4 * Q * d - gapEnvelope b B d ≤
        8 + 3/4 * Q * d - normalizedRatio Q M h :=
      sub_le_sub_left (le_csSup hbd hmem) _
    _ ≤ C*h^2 := by
      rw [← he, trial_remainder Q M h hc hl, div_le_iff₀ (mul_pos hc hl)]
      linarith only [mul_le_mul_of_nonneg_left hp.le (sq_nonneg h)]
    _ ≤ C*d^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le hh.2 2) hC.le

/-- The first two terms of the unrestricted fixed-pair-gap envelope,
with a quadratic remainder as d approaches zero through positive values. -/
theorem small_gap_expansion (hb : 0 < b) (hbB : b < B) :
    (fun d => gapEnvelope b B d - (8 + 3/4 * offset B b * d)) =O[𝓝[>] (0 : ℝ)]
      (fun d => d^2) := by
  obtain ⟨C, _, ε, hε, h⟩ := small_gap_bounds hb hbB
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT hε] with d hd
  obtain ⟨_, _, hpos, hle⟩ := h d hd.1 hd.2
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hpos, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]
  exact hle

end Neumann
