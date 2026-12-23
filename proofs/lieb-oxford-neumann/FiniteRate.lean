module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FiniteGap
public import FiniteAverage
public import FiniteCone
public import FinitePair

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

/-- An overshoot of the required gap is harmless, since the inner
ball is connected. Subtracting a constant anchors the new function. -/
theorem gapMinimum_le (hs : 0 < s) {a c : V} (ha : ‖a‖ ≤ b) (hc : ‖c‖ ≤ b)
    {g : V → ℝ} (hg : LipschitzWith 1 g) (h : s ≤ g a - g c) :
    gapMinimum b B s ≤ dirichlet B g := by
  obtain ⟨x,hx,he⟩ := (convex_closedBall (0:V) b).isPreconnected.intermediate_value
    (mem_closedBall_zero_iff.mpr hc) (mem_closedBall_zero_iff.mpr ha)
    (f := g) hg.continuous.continuousOn
    (show g c + s ∈ Icc (g c) (g a) from ⟨by linarith, by linarith⟩)
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨f,_,_,_,_,_,_,_,rfl⟩
    exact dirichlet_nonneg _ _
  · refine ⟨fun y => g y - g 0, x, c, ?_, sub_self _, mem_closedBall_zero_iff.mp hx, hc,
      by linarith, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro y z
      simpa only [dist_sub_right] using hg.dist_le_mul y z
    · unfold dirichlet
      congr 1
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      dsimp
      rw [fderiv_sub_const]

theorem repair_gap_cost (hb : 0 < b) (hB : 0 < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    {n : ℕ} (hsmall : 2*(step n)^2 < s) {f : V → ℝ} (hf : LipschitzWith 1 f)
    (hu : ‖v‖ ≤ b) (hv : ‖w‖ ≤ b) (he : |f v - f w - s| ≤ 2*(step n)^2) :
    gapMinimum b B s ≤ meshEnergy B n f + 9*B^2*step n + 36*B^2*gapError b (step n) := by
  have h₀ := (abs_le.mp he).1
  have hd : s - 2*(step n)^2 ≤ dist v w := by
    have h₁ : |f v - f w| ≤ dist v w := by simpa [Real.dist_eq] using hf.dist_le_mul v w
    linarith [(abs_le.mp h₁).2]
  obtain ⟨a,c,ha,hc,hac,hm⟩ := pair_repair hb hs hsb (step_pos n) hsmall hu hv hd
  obtain ⟨g,hg,hgf,hgE⟩ := meshEnergy_recovery_nine hf n hB.le
  have h₁ : |g a - g v| ≤ dist a v := by simpa [Real.dist_eq] using hg.dist_le_mul a v
  have h₂ : |g c - g w| ≤ dist c w := by simpa [Real.dist_eq] using hg.dist_le_mul c w
  have h₃ : g c + s ≤ g a + gapError b (step n) := by
    unfold gapError
    linarith only [hm, h₀, (abs_le.mp h₁).1, (abs_le.mp h₂).2,
      (abs_le.mp (hgf v)).1, (abs_le.mp (hgf w)).2]
  have hp : 0 ≤ gapError b (step n) := by
    have := step_pos n
    unfold gapError
    positivity
  refine (gapMinimum_le hs ha hc (max_cone_lip hg (g c+s) a) ?_).trans
    ((dirichlet_max_cone hB hg h₃ hp).trans (add_le_add_left hgE _))
  rw [dist_self, sub_zero, dist_comm c a, max_eq_left (show g c + s - dist a c ≤ g c by linarith)]
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact le_max_right _ _)

/-- A computable two-sided bound from one finite optimization level. -/
theorem finite_gap_bounds (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    {n : ℕ} (D : FiniteData b B n) (hsmall : 2*(step n)^2 < s) :
    finiteMinimum D s - 12*B^3*step n ≤ gapMinimum b B s ∧
    gapMinimum b B s ≤ finiteMinimum D s + 12*B^3*step n + 9*B^2*step n +
      36*B^2*gapError b (step n) := by
  have hB := hb.trans hbB
  refine ⟨sub_le_iff_le_add.mpr (finite_le_gap hB hs hsb D), ?_⟩
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply le_csInf (program_nonempty hB hs hsb D)
  intro e he
  obtain ⟨f,v,w,hf,_,hv,hw,hg,hm⟩ := program_lower hB he
  linarith only [hm, repair_gap_cost hb hB hs hsb hsmall hf hv hw hg]

/-- A single sufficiently fine level bounds the original optimum.
The lower energy endpoint is eventually positive. -/
theorem finite_ratio_bounds (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) {n : ℕ} (hsmall : 2*(step n)^2 < s)
    (hp : 0 < finiteMinimum (D n) s - 12*B^3*step n) :
    s^3 / (finiteMinimum (D n) s + 12*B^3*step n + 9*B^2*step n +
        36*B^2*gapError b (step n)) ≤ gapEnvelope b B s ∧
    gapEnvelope b B s ≤ s^3 / (finiteMinimum (D n) s - 12*B^3*step n) := by
  obtain ⟨hl,hu⟩ := finite_gap_bounds hb hbB hs hsb (D n) hsmall
  rw [(finite_gap_optimum hb hbB hs hsb D).2.1]
  exact ⟨div_le_div_of_nonneg_left (by positivity) (hp.trans_le hl) hu,
    div_le_div_of_nonneg_left (by positivity) hp hl⟩

theorem finite_ratio_eventually (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (D : ∀ n, FiniteData b B n) :
    ∀ᶠ n in atTop, 2*(step n)^2 < s ∧ 0 < finiteMinimum (D n) s - 12*B^3*step n := by
  have ht := (finiteMinimum_tendsto (hb.trans hbB) hs hsb D).sub
    (step_tendsto.const_mul (12*B^3))
  have ht' := (step_tendsto.pow 2).const_mul 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at ht ht'
  exact (ht'.eventually (gt_mem_nhds hs)).and
    (ht.eventually (lt_mem_nhds (gapMinimum_pos hb hbB hs hsb)))

end Neumann
