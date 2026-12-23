-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSwitch

@[expose] public section

/-! # Angular rigidity for two plates -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b α β s : ℝ} {e p q : Space n}

/-- Strict improvement at fixed common center norm. Neither plate needs
positive radius, and either plate can be truncated by the outer sphere. -/
theorem Shells.plate_strict_angular (hb : b < B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hp : ‖p‖ ≤ b) (heq : ‖p‖ = ‖q‖)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤) (hne : q ≠ -p) :
    plateValue (S.domain B n) α β s p (-p) < plateValue (S.domain B n) α β s p q :=
  S.strict_angular_of_switch hb hR hα hβ hs (S.no_switch hα hβ hs) hp heq hf hne

/-- Any pair matching the finite minimum on a diameter must itself form
a diameter of the closed inner ball. -/
theorem Shells.plate_minimizer_antipodal (hn : 1 ≤ n) (hb : b < B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤)
    (hm : plateValue (S.domain B n) α β s p q ≤
      plateValue (S.domain B n) α β s (b • e) ((-b) • e)) :
    ‖p‖ = b ∧ q = -p :=
  S.angular_of_switch hn hb hR hα hβ hs (S.no_switch hα hβ hs) he hp hq hf hm

/-- When a feasible placement exists, the optimal ordered pairs are
exactly the ordered diameters. The competing pair need not be feasible. -/
theorem Shells.plate_minimum_iff (hn : 1 ≤ n) (hb : b < B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hg : α + β + s ≤ b + b) :
    plateValue (S.domain B n) α β s p q =
      plateValue (S.domain B n) α β s (b • e) ((-b) • e) ↔
      ‖p‖ = b ∧ q = -p := by
  have h0 : 0 < b := by linarith only [hα, hβ, hs, hg]
  have ha : ‖b • e‖ ≤ b := by simp [norm_smul, he, abs_of_pos h0]
  have hd : ‖(-b) • e‖ ≤ b := by simp [norm_smul, he, abs_of_pos h0]
  constructor
  · intro hm
    refine S.plate_minimizer_antipodal hn hb hR hα hβ hs he hp hq ?_ hm.le
    rw [hm, plate_finite_iff hα hβ hs (ha.trans hb.le) (hd.trans hb.le)]
    rwa [← sub_smul, sub_neg_eq_add, norm_smul_of_nonneg (add_pos h0 h0).le, he, mul_one]
  rintro ⟨hnp, rfl⟩
  let f := b⁻¹ • p
  have hf : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul_of_nonneg (inv_pos.mpr h0).le, hnp, inv_mul_cancel₀ h0.ne']
  have hp' : b • f = p := smul_inv_smul₀ h0.ne' p
  obtain ⟨h₁, h₂, _⟩ := S.plates (h0.trans hb) hb.le hR hα hβ hs hf ha hd le_rfl le_rfl
  obtain ⟨h₃, h₄, _⟩ := S.plates (h0.trans hb) hb.le hR hα hβ hs he hp hq le_rfl le_rfl
  have ht := h₁.trans h₂
  rw [neg_smul, hp'] at ht
  exact le_antisymm ht (h₃.trans h₄)

end Weighted
