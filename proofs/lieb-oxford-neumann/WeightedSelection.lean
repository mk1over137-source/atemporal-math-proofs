-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedLimit
public import WeightedExterior

@[expose] public section

/-! # Selection with no boundary data -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}

/-- Lipschitz competitors may have arbitrary slopes. Only the minimizer inherits
the slope bound of the profiles. -/
theorem Shells.selected (P : Profiles) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) : Selected P (S.domain B n) b := by
  intro l hl p q _ _
  let E (j : ℕ) := S.exterior B (j + 1) hB (by positivity)
  have H (j : ℕ) : ∃ u, P.Good u ∧ Aligned b p q u ∧
      ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
        cost P (S.domain B n).w l p q u ≤ cost P (E j).weight l p q v := by
    have hpos : 0 < (E j).a none := by change 0 < (j : ℝ) + 1; positivity
    obtain ⟨hi,hj⟩ := (E j).moments (n := n) none hpos
    refine Shells.confined hi hj (S.weight_le hB (m := j + 1) (by positivity)) ?_ P p q hl.le
    rintro (_ | i)
    · exact hb
    · exact hR i
  choose f hf ho hc using H
  obtain ⟨u, hu, φ, hφ, ht⟩ := good_subseq hf
  refine ⟨u, hu, aligned_limit (f := f ∘ φ) (fun j => ho (φ j)) ht, ?_⟩
  intro J v hv bv
  apply cost_lsc _ p q hu (g := f ∘ φ) (f := f ∘ φ)
    (fun j => hf (φ j)) (fun j => hf (φ j)) ht ht
  intro ε hε
  have ht' := (S.cost_limit hB (P := P) hv bv l p q).comp hφ.tendsto_atTop
  filter_upwards [ht'.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with j hj
  exact (hc (φ j) J v hv bv).trans (le_of_lt hj)

end Weighted
