-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedMinimum
public import WeightedSobolev

@[expose] public section

/-! # The extended-real infimum and independent outward motions -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ENNReal

variable {P : Profiles} {D : Domain n} {p q e : Space n} {b r t : ℝ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {B : ℝ}

/-- The hard obstacle minimum, with an empty admissible set assigned infinity. -/
def M (P : Profiles) (D : Domain n) (p q : Space n) : ℝ≥0∞ :=
  ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (_ : H1 D u G)
    (_ : Feasible P D p q u), ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2)

/-- Admissibility and attainment by a Sobolev pair. -/
def Minimizes (P : Profiles) (D : Domain n) (p q : Space n) (u : Space n → ℝ)
    (G : Space n → Space n →L[ℝ] ℝ) : Prop :=
  H1 D u G ∧ Feasible P D p q u ∧ ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2) = M P D p q

theorem Shells.le_one (B : ℝ) (x : Space n) : (S.domain B n).w x ≤ 1 := by
  rcases lt_or_ge ‖x‖ B with hx|hx
  · change (ball 0 B).indicator S.weight x ≤ 1
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hx), weight, Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (S.ha i) (by norm_num)) (sq_nonneg _)
  · rw [(S.domain B n).off x hx]
    norm_num

variable {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}

theorem le_trial (h : H1 D u G) (hf : Feasible P D p q u) :
    M P D p q ≤ ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2) :=
  iInf_le_of_le u (iInf_le_of_le G (iInf_le_of_le h (iInf_le_of_le hf le_rfl)))

theorem finite_iff :
    M P D p q ≠ ⊤ ↔ ∃ u G, H1 D u G ∧ Feasible P D p q u := by
  constructor
  · contrapose!
    intro h
    apply iInf_eq_top.mpr
    intro v
    apply iInf_eq_top.mpr
    intro F
    apply iInf_eq_top.mpr
    intro hv
    apply iInf_eq_top.mpr
    exact fun hf => (h v F hv hf).elim
  · rintro ⟨v,F,hv,hf⟩
    exact ne_of_lt ((le_trial hv hf).trans_lt ENNReal.ofReal_lt_top)

theorem Selected.move (hs : Selected P D b) (hw : ∀ x, D.w x ≤ 1) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    M P D (r • e) ((-t) • e) ≤ M P D p q := by
  refine le_iInf fun v => le_iInf fun F => le_iInf fun hv => le_iInf fun hf => ?_
  obtain ⟨g,hg,_,hfg,hE⟩ := hs.compare_upper he hp hq hr ht hf (hv.upper hw)
  exact (le_trial (h1_lipschitz D hg.1) hfg).trans (ENNReal.ofReal_le_ofReal hE)

end Weighted
