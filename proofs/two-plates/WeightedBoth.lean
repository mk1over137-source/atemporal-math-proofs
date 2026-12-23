-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Strict plate comparisons on both closed parameter intervals -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

variable {n : ℕ} {s α β r t r' t' b B : ℝ} {e p q : Space n}

private theorem reverse_plate_le (D : Domain n) (p q : Space n) (α β s : ℝ) :
    plateValue D β α s q p ≤ plateValue D α β s p q := by
  refine le_iInf fun u => le_iInf fun hu => ?_
  have hv : PlateAdmissible D.B β α s q p (fun x => s - u x) := by
    refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [dist_sub_left]
      exact hu.1.dist_le_mul x hx y hy
    · intro x hx h
      simp only [hu.2.2 x hx h, sub_zero]
    · intro x hx h
      simp only [hu.2.1 x hx h, sub_self]
  have he : energy D.w (fun x => s - u x) = energy D.w u := by
    simp only [energy, fderiv_const_sub, norm_neg]
  exact (plate_le_trial (D := D) hv).trans_eq (congrArg ENNReal.ofReal he)

/-- Exchanging the prescribed values by complementation preserves the
extended plate energy, including the infeasible case. -/
theorem plate_reverse (D : Domain n) (p q : Space n) (α β s : ℝ) :
    plateValue D α β s p q = plateValue D β α s q p :=
  le_antisymm (reverse_plate_le D q p β α s) (reverse_plate_le D p q α β s)

variable {ι : Type} [Fintype ι] (S : Shells ι)
  (hB : 0 < B) (hb : b < B) (hR : ∀ i, b ≤ S.R i)

include hB hb hR

private theorem strict_between (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (hm : r < r') (hn : t ≤ t')
    (hr' : r' ≤ b) (ht' : t' ≤ b) (hg : α + β + s ≤ r + t)
    (h : ∀ {a d : ℝ}, 0 ≤ a → a < d → d < b → α + β + s < a + t →
      plateValue (S.domain B n) α β s (d • e) ((-t) • e) <
      plateValue (S.domain B n) α β s (a • e) ((-t) • e)) :
    plateValue (S.domain B n) α β s (r' • e) ((-t') • e) <
    plateValue (S.domain B n) α β s (r • e) ((-t) • e) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hm
  obtain ⟨d, hd, hd'⟩ := exists_between ha'
  have h₁ := h (hr.trans ha.le) hd (hd'.trans_le hr')
    (hg.trans_lt (add_lt_add_left ha t))
  have ht₀ : ‖(-t) • e‖ = t := by simp [norm_smul, he, abs_of_nonneg ht]
  have hr₀ : ‖r • e‖ = r := by simp [norm_smul, he, abs_of_nonneg hr]
  have hd₀ : ‖d • e‖ = d := by simp [norm_smul, he, abs_of_nonneg ((hr.trans ha.le).trans hd.le)]
  obtain ⟨h₂, h₃, _⟩ := S.plates hB hb.le hR hα hβ hs he (hr₀.le.trans ha.le)
    ht₀.le (ha'.le.trans hr') (hn.trans ht')
  obtain ⟨h₄, h₅, _⟩ := S.plates hB hb.le hR hα hβ hs he (hd₀.le.trans hd'.le)
    (ht₀.le.trans hn) hr' ht'
  exact (h₄.trans h₅).trans_lt (h₁.trans_le (h₂.trans h₃))

variable (hfirst : ∀ {α β s t a d : ℝ} {e : Space n},
    0 ≤ α → 0 ≤ β → 0 < s → ‖e‖ = 1 → t ∈ Icc 0 b →
    0 ≤ a → a < d → d < b → α + β + s < a + t →
    plateValue (S.domain B n) α β s (d • e) ((-t) • e) <
    plateValue (S.domain B n) α β s (a • e) ((-t) • e))

include hfirst

/-- Two intermediate radii remove the strict initial gap and final
interiority conditions. Complementing the solution treats the second plate. -/
theorem Shells.strict_both (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (hm : r ≤ r') (hn : t ≤ t')
    (hr' : r' ≤ b) (ht' : t' ≤ b) (hg : α + β + s ≤ r + t) (hd : r + t < r' + t') :
    plateValue (S.domain B n) α β s (r' • e) ((-t') • e) <
    plateValue (S.domain B n) α β s (r • e) ((-t) • e) := by
  rcases hm.lt_or_eq with h | h
  · exact strict_between S hB hb hR hα hβ hs he hr ht h hn hr' ht' hg
      (fun {_ _} => hfirst hα hβ hs he ⟨ht, hn.trans ht'⟩)
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hx := strict_between S hB hb hR hβ hα hs he' ht hr
    (by linarith only [hd, h] : t < t') hm ht' hr' (by linarith only [hg])
    (fun {_ _} => hfirst hβ hα hs he' ⟨hr, hm.trans hr'⟩)
  rw [plate_reverse _ _ _ α β, plate_reverse _ _ _ α β]
  simpa only [smul_neg, neg_smul, neg_neg] using hx

/-- Any pair matching the finite minimum at a diameter has both radii
maximal. This gives no restriction on the angle in an equality case. -/
theorem Shells.minimizing_radii (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤)
    (hm : plateValue (S.domain B n) α β s p q ≤
      plateValue (S.domain B n) α β s (b • e) ((-b) • e)) :
    ‖p‖ = b ∧ ‖q‖ = b := by
  have hg := (plate_finite_iff hα hβ hs (hp.trans hb.le) (hq.trans hb.le)).mp hf
  have ha := (S.plates hB hb.le hR hα hβ hs he hp hq le_rfl le_rfl).2.1
  have hd : b + b ≤ ‖p‖ + ‖q‖ := by
    by_contra! h
    exact (S.strict_both hB hb hR hfirst hα hβ hs he (norm_nonneg p) (norm_nonneg q)
      hp hq le_rfl le_rfl (hg.trans (norm_sub_le ..)) h).not_ge (ha.trans hm)
  constructor <;> linarith only [hp, hq, hd]

end Weighted
