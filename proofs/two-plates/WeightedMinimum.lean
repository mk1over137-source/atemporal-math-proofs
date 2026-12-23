-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSelection
public import WeightedClip

@[expose] public section

/-! # Hard minima in the relaxed class -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {P : Profiles} {D : Domain n} {p q e : Space n} {b r t l C : ℝ}
variable {u : Space n → ℝ}

theorem upper_lipschitz (D : Domain n) {J : ℝ≥0} (hu : LipschitzWith J u) :
    Upper D u (energy D.w u) := by
  refine ⟨hu.continuous.aestronglyMeasurable, fun ε hε => ⟨J, u, hu, ?_, ?_, ?_⟩⟩
  · simp
  · simpa using hε.le
  · exact le_add_of_nonneg_right hε.le

/-- A uniform bound for every penalty, retaining the infimum even if the
approximating Lipschitz constants diverge. -/
private theorem soft_upper (hs : Selected P D b) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (h : (∃ u, Feasible P D p q u ∧ Upper D u C)) (l : ℝ) (hl : 0 < l) :
    ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧ (∀ x, v x ∈ Icc 0 P.s) ∧
      cost P D.w l p q v ≤ sInf {c | ∃ u, Feasible P D p q u ∧ Upper D u c} := by
  obtain ⟨v,hv,_,hmin⟩ := hs l hl p q hp hq
  refine ⟨P.K,v,hv.1,hv.2,le_csInf ⟨C,h⟩ ?_⟩
  rintro c ⟨u,hu,hE⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨J,g,hg,hb,hc⟩ := hE.cost_trial hu hl hε
  exact (hmin J g hg hb).trans hc

private theorem lower_bound (P : Profiles) (D : Domain n) (p q : Space n) :
    BddBelow {c | ∃ u, Feasible P D p q u ∧ Upper D u c} := by
  refine ⟨0,?_⟩
  rintro C ⟨u,_,h⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,_,_,_,_,hE⟩ := h.2 ε hε
  exact le_trans (integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)) hE

theorem Selected.fixed_upper (hs : Selected P D b) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hu : Feasible P D p q u) (hU : Upper D u C) :
    ∃ v, P.Good v ∧ Feasible P D p q v ∧ energy D.w v ≤ C := by
  obtain ⟨g,hg,_,hf,he⟩ := hs.hard_fixed hp hq
    (soft_upper hs hp hq (C := C) ⟨u,hu,hU⟩)
  exact ⟨g,hg,.of_forall hf,he.trans (csInf_le (lower_bound P D p q) ⟨u,hu,hU⟩)⟩

theorem Selected.compare_upper (hs : Selected P D b) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b)
    (hu : Feasible P D p q u) (hU : Upper D u C) :
    ∃ v, P.Good v ∧ Ordered r t e v ∧ Feasible P D (r • e) ((-t) • e) v ∧ energy D.w v ≤ C := by
  obtain ⟨g,hg,ho,hf,hc⟩ := hs.hard_compare he hp hq hr ht
    (soft_upper hs (hp.trans hr) (hq.trans ht) (C := C) ⟨u,hu,hU⟩)
  exact ⟨g,hg,ho,.of_forall hf,hc.trans (csInf_le (lower_bound P D p q) ⟨u,hu,hU⟩)⟩

theorem Selected.attain (hs : Selected P D b) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hu : Feasible P D p q u) (hU : Upper D u C) :
    ∃ v, P.Good v ∧ Aligned b p q v ∧
      (∀ x, ‖x‖ < D.B → P.L ‖x - p‖ ≤ v x ∧ v x ≤ P.U ‖x - q‖) ∧
      ∀ f c, Feasible P D p q f → Upper D f c → energy D.w v ≤ c := by
  obtain ⟨g,hg,ho,hf,he⟩ := hs.hard_fixed hp hq
    (soft_upper hs hp hq (C := C) ⟨u,hu,hU⟩)
  exact ⟨g,hg,ho,hf,fun f c h h' => he.trans (csInf_le (lower_bound P D p q) ⟨f,h,h'⟩)⟩

end Weighted
