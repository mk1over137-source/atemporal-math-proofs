-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedEquivalence
public import WeightedTheorem

@[expose] public section

/-! # The obstacle problem for distributional competitors -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff ENNReal

variable {P : Profiles} {D : Domain n} {p q e : Space n}
  {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}

/-- The extended infimum with no condition outside the ball. -/
def weakValue (P : Profiles) (D : Domain n) (p q : Space n) : ℝ≥0∞ :=
  ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (_ : BallWeak D.B u G)
    (_ : Feasible P D p q u), ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2)

/-- A minimizing pair described exclusively by interior distributional tests. -/
def WeakMinimizes (P : Profiles) (D : Domain n) (p q : Space n) (u : Space n → ℝ)
    (G : Space n → Space n →L[ℝ] ℝ) : Prop :=
  BallWeak D.B u G ∧ Feasible P D p q u ∧
    ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2) = weakValue P D p q

private theorem BallWeak.localize (h : BallWeak D.B u G) (hB : 0 < D.B)
    (hf : Feasible P D p q u) :
    let U := (ball 0 D.B).indicator u
    H1 D U G ∧ Feasible P D p q U := by
  have he : (ball 0 D.B).indicator u =ᵐ[volume.restrict (ball 0 D.B)] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact indicator_of_mem hx _
  constructor
  · apply (h1_iff_weak hB).mpr
    refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_ball).mpr h.1.aestronglyMeasurable,
      (memLp_congr_ae he).mpr h.1, h.2.1, ?_⟩
    intro φ hd hc hs v
    refine (h.2.2 φ hd hc hs v).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [he] with x hx
    rw [hx]
  · filter_upwards [hf] with x hx
    intro hy
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hy)]
    exact hx hy

/-- Equality of the extended infima, including the empty case. -/
theorem M_eq_weakValue (hB : 0 < D.B) : M P D p q = weakValue P D p q := by
  apply le_antisymm
  · refine le_iInf fun u => le_iInf fun G => le_iInf fun h => le_iInf fun hf => ?_
    obtain ⟨ha, hb⟩ := h.localize hB hf
    exact le_trial ha hb
  · refine le_iInf fun u => le_iInf fun G => le_iInf fun h => le_iInf fun hf => ?_
    exact iInf_le_of_le u (iInf_le_of_le G (iInf_le_of_le h.weak.2 (iInf_le_of_le hf le_rfl)))

private theorem WeakMinimizes.localize (h : WeakMinimizes P D p q u G) (hB : 0 < D.B) :
    Minimizes P D p q ((ball 0 D.B).indicator u) G :=
  ⟨(h.1.localize hB h.2.1).1, (h.1.localize hB h.2.1).2, h.2.2.trans (M_eq_weakValue hB).symm⟩

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b r t : ℝ}

/-- Theorem 1 over distributional pairs on the ball, with arbitrary off-ball values. -/
theorem Shells.obstacle_weak (P : Profiles) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) :
    let D := S.domain B n
    let V := weakValue P D
    V (r • e) ((-t) • e) ≤ V (‖p‖ • e) ((-‖q‖) • e) ∧
    V (‖p‖ • e) ((-‖q‖) • e) ≤ V p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → V x y ≠ ⊤ →
      ∃ u, P.Good u ∧ Aligned b x y u ∧ WeakMinimizes P D x y u (fderiv ℝ u)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b →
      ∀ u v G H, WeakMinimizes P D x y u G → WeakMinimizes P D x y v H →
        ∃ c : ℝ, ∀ᵐ z, ‖z‖ < B → u z - v z = c) := by
  have hD : 0 < (S.domain B n).B := hB
  obtain ⟨h₁, h₂, ha, hu⟩ := S.obstacle P hB hb hR he hp hq hr ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [M_eq_weakValue hD] using h₁
  · simpa only [M_eq_weakValue hD] using h₂
  · intro x y hx hy hf
    obtain ⟨u, hg, ho, hm, hc, heq⟩ := ha x y hx hy (by rwa [M_eq_weakValue hD])
    exact ⟨u, hg, ho, hm.weak.2, hc, heq.trans (M_eq_weakValue hD)⟩
  · intro x y hx hy u v G H hm hn
    obtain ⟨c, hc⟩ := hu x y hx hy _ _ _ _ (hm.localize hD) (hn.localize hD)
    refine ⟨c, ?_⟩
    filter_upwards [hc] with z hz
    intro h
    have hm : z ∈ ball (0 : Space n) (S.domain B n).B := mem_ball_zero_iff.mpr h
    simpa only [indicator_of_mem hm] using hz h

end Weighted
