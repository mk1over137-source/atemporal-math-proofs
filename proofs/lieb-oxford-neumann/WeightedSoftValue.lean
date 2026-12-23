-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedNeumann
public import WeightedPlate

@[expose] public section

/-! # Penalized minimum over the common Lipschitz class -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {u : Space n → ℝ} {P : Profiles} {l : ℝ}

/-- The common Lipschitz class does not depend on the centers. -/
def softValue (D : Domain n) (P : Profiles) (l : ℝ) (p q : Space n) : ℝ :=
  sInf {c | ∃ u, P.Good u ∧ cost P D.w l p q u = c}

/-- Every bounded Lipschitz trial of the given slope bounds the soft value. -/
theorem softValue_le (hl : 0 < l) (hu : P.Good u) (D : Domain n) (p q : Space n) :
    softValue D P l p q ≤ cost P D.w l p q u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  have hnn (L : ℝ → ℝ) (y : Space n) (w : Space n → ℝ) : 0 ≤ loss D.w L y w :=
    integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  exact add_nonneg (integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _))
    (mul_nonneg hl.le (add_nonneg (hnn _ _ _) (hnn _ _ _)))

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}

/-- The ordered weak solution attains the common-class infimum at any centers. -/
theorem Shells.soft_eq (P : Profiles) (p q : Space n) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (hl : 0 < l) :
    let D := S.domain B n
    ∃ u, P.Good u ∧ Aligned b p q u ∧ NeumannEquation D P l p q u ∧
      cost P D.w l p q u = softValue D P l p q := by
  let D := S.domain B n
  obtain ⟨u, hu, ho, _, he, hm⟩ := S.neumann P p q hB hb hR hl.le
  refine ⟨u, hu, ho, he, le_antisymm ?_ (softValue_le hl hu D p q)⟩
  refine le_csInf ⟨_, u, hu, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  refine le_trans ?_ (hm v _ (h1_lipschitz D hv.1).weak.2)
  exact le_add_of_nonneg_right (integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _))

end Weighted
