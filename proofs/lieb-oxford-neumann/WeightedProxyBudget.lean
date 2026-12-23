-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedProxyEnergy
public import WeightedEndpoint

@[expose] public section

/-! # A derivative budget of the order of the proxy volume -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {D : Domain n} {P : Profiles} {e : Space n}
variable {x s β ε B b a d t : ℝ}

private theorem strict_cost_floor {V M : ℝ≥0∞} {A y : ℝ} (hA : 0 ≤ A) (hy : 0 < y)
    (hl : 0 ≤ V.toReal - (A + 1) * y) (h : V ≤ M + ENNReal.ofReal (A * y)) :
    ENNReal.ofReal (V.toReal - (A + 1) * y) < M := by
  by_cases hm : M = ⊤
  · exact hm.symm ▸ ENNReal.ofReal_lt_top
  rw [ENNReal.ofReal_lt_iff_lt_toReal hl hm]
  have hfin : M + ENNReal.ofReal (A * y) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hm, ENNReal.ofReal_ne_top⟩
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add hm ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hA hy.le)] at ht
  linarith only [ht, hy]

variable {ι : Type} [Fintype ι] (S : Shells ι)

private theorem proxy_budget (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hβ : 0 ≤ β) (hx : 0 < x) (hxs : x < s) (hε : ε ∈ Icc (0 : ℝ) 1)
    {p y q : Space n} (hp : ‖p‖ ≤ b) (hy : ‖y‖ ≤ b) (hq : ‖q‖ ≤ b)
    (heq : plateValue (S.domain B n) 0 β s p q = plateValue (S.domain B n) 0 β s y q)
    (hf : plateValue (S.domain B n) 0 β s p q ≠ ⊤)
    (hl : 0 ≤ (plateValue (S.domain B n) 0 β s p q).toReal -
      (volume.real (ball (0 : Space n) 1) + 1) * x ^ n) :
    let D := S.domain B n
    let P := tiltProfiles x β ε hx.le (sub_pos.mpr hxs).le hε
    let V := (plateValue D 0 β s p q).toReal
    ∀ᶠ l : ℝ in atTop, softValue D P l p q ≤ V ∧
      V - (volume.real (ball (0 : Space n) 1) + 1) * x ^ n ≤ softValue D P l y q := by
  intro D P V
  have hsel := S.selected (n := n) P hB hb hR
  have hu := S.proxy_upper hB hb hR hβ hx.le hxs.le hε hp hq
  have hv := heq.le.trans (S.proxy_lower hB hb hR hβ hx hxs hε hy hq)
  have hlo := strict_cost_floor measureReal_nonneg (pow_pos hx n) hl hv
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsel.eventually_soft_lower hy hq hlo]
    with l hl' hright
  exact ⟨(hsel.soft_le_hard (S.le_one B) hp hq hl' (ne_top_of_le_ne_top hf hu)).trans
    (ENNReal.toReal_mono hf hu), hright⟩

/-- Equal endpoint values for a point imply an arbitrarily small soft slope
on the scale of the proxy volume, at a uniformly positive soft cost. -/
theorem Shells.proxy_witness (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hβ : 0 ≤ β) (hx : 0 < x) (hxs : x < s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d ≤ b)
    (heq : plateValue (S.domain B n) 0 β s (a • e) ((-t) • e) =
      plateValue (S.domain B n) 0 β s (d • e) ((-t) • e))
    (hf : plateValue (S.domain B n) 0 β s (a • e) ((-t) • e) ≠ ⊤)
    (hl : 0 ≤ (plateValue (S.domain B n) 0 β s (a • e) ((-t) • e)).toReal -
      (volume.real (ball (0 : Space n) 1) + 1) * x ^ n) :
    let D := S.domain B n
    let P := tiltProfiles x β ε hx.le (sub_pos.mpr hxs).le hε
    let q := (-t) • e
    let V := (plateValue D 0 β s (a • e) q).toReal
    let A := volume.real (ball (0 : Space n) 1)
    ∀ᶠ l : ℝ in atTop, ∃ r ∈ Icc a d, ∃ u, P.Good u ∧ Ordered r t e u ∧
      NeumannEquation D P l (r • e) q u ∧
      cost P D.w l (r • e) q u ∈ Icc (V - (A + 1) * x ^ n) V ∧
      ∀ z, HasDerivAt (fun y : ℝ => cost P D.w l (y • e) q u) z r →
        -((A + 2) * x ^ n / (d - a)) ≤ z := by
  intro D P q V A
  have hp : ‖a • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg ha] using had.le.trans hd
  have hp' : ‖d • e‖ ≤ b := by simpa [norm_smul, he, abs_of_nonneg (ha.trans had.le)] using hd
  have hq : ‖q‖ ≤ b := by simpa [q, norm_smul, he, abs_of_nonneg ht.1] using ht.2
  have h := proxy_budget S hB hb hR hβ hx hxs hε hp hp' hq heq hf hl
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with l hcost hl'
  have hk : 0 < (A + 2) * x ^ n / (d - a) :=
    div_pos (mul_pos (add_pos_of_nonneg_of_pos measureReal_nonneg two_pos)
      (pow_pos hx n)) (sub_pos.mpr had)
  have hdrop : softValue D P l (a • e) q <
      softValue D P l (d • e) q + (A + 2) * x ^ n / (d - a) * (d - a) := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr had.ne')]
    change softValue D P l (a • e) q ≤ V ∧ V - (A + 1) * x ^ n ≤ softValue D P l (d • e) q
      at hcost
    linarith only [hcost.1, hcost.2, pow_pos hx n]
  obtain ⟨r, hr, u, hu, ho, hn, hc, hz⟩ :=
    S.soft_witness P hB hb hR he ht ha had hd hl' hk hdrop
  refine ⟨r, hr, u, hu, ho, hn, ?_, hz⟩
  rw [hc]
  have hsel := S.selected (n := n) P hB hb hR
  exact ⟨hcost.2.trans (hsel.soft_first hl' he ht (ha.trans hr.1) hr.2 hd),
    (hsel.soft_first hl' he ht ha hr.1 (hr.2.trans hd)).trans hcost.1⟩

end Weighted
