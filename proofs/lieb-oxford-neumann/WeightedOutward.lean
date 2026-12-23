-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedShellGreen
public import WeightedProxyStrict
public import WeightedBoth

@[expose] public section

/-! # Strict decrease for plates in all positive dimensions -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}
  (hn : 1 ≤ n) (hb : b < B) (hR : ∀ i, b ≤ S.R i)

include hn hb hR

private theorem Shells.strict_high {α β s t a d : ℝ} {e : Space n}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b)
    (ha : 0 ≤ a) (had : a < d) (hd : d < b) (hg : α + β + s < a + t) :
    plateValue (S.domain B n) α β s (d • e) ((-t) • e) <
      plateValue (S.domain B n) α β s (a • e) ((-t) • e) := by
  rcases hα.eq_or_lt with h | h
  · subst α
    rw [zero_add] at hg
    exact S.point_strict_first (S.uniform_dipole hn ((ha.trans_lt had).trans hd) hb hR)
      hb hR hβ hs he ht ha had hd hg.le
  exact S.plate_strict_positive hn hb hR h hβ hs he ht ha had hd hg.le

variable {α β s r t r' t' : ℝ} {e p q : Space n}

/-- Section 7. On opposite rays, a feasible pair of plates strictly decreases
in energy when the centers move outward and at least one moves strictly.
Either radius can be zero. -/
theorem Shells.plates_strict (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (hm : r ≤ r') (hk : t ≤ t')
    (hr' : r' ≤ b) (ht' : t' ≤ b) (hg : α + β + s ≤ r + t) (hd : r + t < r' + t') :
    plateValue (S.domain B n) α β s (r' • e) ((-t') • e) <
      plateValue (S.domain B n) α β s (r • e) ((-t) • e) := by
  have hB := (hr.trans (hm.trans hr')).trans_lt hb
  exact S.strict_both hB hb hR (S.strict_high hn hb hR) hα hβ hs he hr ht hm hk hr' ht' hg hd

/-- Finite equality with the diameter minimum forces both center norms to
be maximal. The conclusion does not specify an angle. -/
theorem Shells.plate_minimizer_radii (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤)
    (hm : plateValue (S.domain B n) α β s p q ≤
      plateValue (S.domain B n) α β s (b • e) ((-b) • e)) :
    ‖p‖ = b ∧ ‖q‖ = b := by
  have hB := ((norm_nonneg p).trans hp).trans_lt hb
  exact S.minimizing_radii hB hb hR (S.strict_high hn hb hR) hα hβ hs he hp hq hf hm

end Weighted
