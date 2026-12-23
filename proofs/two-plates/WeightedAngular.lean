-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedChord
public import WeightedOutward

@[expose] public section

/-! # Reduction of angular rigidity to a switch on the chord -/

noncomputable section
namespace Weighted

open Set
open scoped InnerProductSpace

variable {n : ℕ}

/-- The obstruction needed for strictness. The two ends belong to the original
plates. Along the segment the reflected high center and the new low center
are strictly more distant than their respective plate radii. -/
def AngularSwitch (D : Domain n) (α β : ℝ) {s : ℝ} (hs : 0 < s) : Prop :=
  ∀ {a d p q : Space n} {u : Space n → ℝ},
    ‖p‖ < D.B → LipschitzWith 1 u → PlateAdmissible D.B α β s p q u →
    (let v := polarize (p + q) u
     LipschitzWith 1 v ∧ (∀ z, v z ∈ Icc 0 s) ∧ PlateAdmissible D.B α β s p (-p) v ∧
       Minimizes (plateProfiles α β hs.le) D p (-p) v (fderiv ℝ v)) →
    ‖a - p‖ ≤ α → ‖d - q‖ ≤ β →
    (∀ x ∈ segment ℝ a d, ‖x‖ < D.B ∧ 0 < ⟪x, p + q⟫_ℝ ∧
      ‖x - p‖ < ‖mirror (p + q) x - p‖ ∧
      ‖mirror (p + q) x - (-p)‖ < ‖x - (-p)‖ ∧
      α < ‖mirror (p + q) x - p‖ ∧ β < ‖x - (-p)‖) → False

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b α β s : ℝ} {e p q : Space n}

/-- Ruling out a switch proves a strict improvement on any admissible sphere
when a non-antipodal pair of equal norms is replaced by opposite points. -/
theorem Shells.strict_angular_of_switch (hb : b < B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hswitch : AngularSwitch (S.domain B n) α β hs)
    (hp : ‖p‖ ≤ b) (heq : ‖p‖ = ‖q‖)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤) (hne : q ≠ -p) :
    plateValue (S.domain B n) α β s p (-p) < plateValue (S.domain B n) α β s p q := by
  apply lt_of_not_ge
  intro hm
  have hp' := hp.trans_lt hb
  have hB := (norm_nonneg p).trans_lt hp'
  have hg := (plate_finite_iff hα hβ hs hp'.le (heq.ge.trans hp'.le)).mp hf
  have hn0 : p + q ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
  obtain ⟨a, d, ha, hd, hc⟩ := angular_chord hn0 heq hp' hα hβ
    ((lt_add_of_pos_right _ hs).trans_le hg)
  obtain ⟨u, hu, _, had, hv⟩ := S.fold_minimizer hB hp'.le (fun i => hp.trans (hR i))
    hα hβ hs rfl heq.symm hf hm
  exact hswitch hp' hu had hv ha hd hc

/-- Ruling out switches and using strict radial motion determines both
centers of every finite minimizing pair up to a common rotation. -/
theorem Shells.angular_of_switch (hn : 1 ≤ n) (hb : b < B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hswitch : AngularSwitch (S.domain B n) α β hs)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤)
    (hm : plateValue (S.domain B n) α β s p q ≤
      plateValue (S.domain B n) α β s (b • e) ((-b) • e)) :
    ‖p‖ = b ∧ q = -p := by
  obtain ⟨hp', hq'⟩ := S.plate_minimizer_radii hn hb hR hα hβ hs he hp hq hf hm
  refine ⟨hp', ?_⟩
  by_contra hne
  have hB := ((norm_nonneg p).trans hp).trans_lt hb
  have hnp : ‖-p‖ ≤ b := (norm_neg p).le.trans hp
  obtain ⟨h₁, h₂, _⟩ := S.plates hB hb.le hR hα hβ hs he hp hnp le_rfl le_rfl
  have hlt := S.strict_angular_of_switch hb hR hα hβ hs hswitch hp (hp'.trans hq'.symm) hf hne
  exact hlt.not_ge (hm.trans (h₁.trans h₂))

end Weighted
