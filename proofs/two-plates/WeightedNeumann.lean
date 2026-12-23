-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedFirst
public import WeightedRemoval
public import WeightedConvex

@[expose] public section

/-! # Ordered Neumann selection by two weak limits -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

/-- For any centers, construct an ordered solution with all Sobolev tests and
the strong energy bound. The two compactness steps retain the same order. -/
theorem Shells.neumann {ι : Type} [Fintype ι] (S : Shells ι) {B b l : ℝ}
    (P : Profiles) (p q : Space n) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (hl : 0 ≤ l) :
    let D := S.domain B n
    ∃ u, P.Good u ∧ Aligned b p q u ∧ BallWeak B u (fderiv ℝ u) ∧
      NeumannEquation D P l p q u ∧
      ∀ (v : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ), BallWeak B v G →
        cost P D.w l p q u + (∫ x, D.w x * ‖G x - fderiv ℝ u x‖ ^ 2) ≤
          (∫ x, D.w x * ‖G x‖ ^ 2) + l * penalty P D.w p q v := by
  let E (j : ℕ) := S.exterior B ((j : ℝ) + 1) hB (by positivity)
  have hR' (j : ℕ) : ∀ i, b ≤ (E j).R i := by
    rintro (_ | i)
    · exact hb
    · exact hR i
  choose f hf ho _hd he using fun j => (E j).confined_equation P p q hl (hR' j)
  obtain ⟨u, hu, σ, hσ, ht⟩ := good_subseq hf
  have hw := S.remove_exterior (f := f ∘ σ) hB hσ (fun j => hf (σ j)) hu ht
    (l := l) (p := p) (q := q) (fun j => he (σ j))
  have hn := hw.neumann hB (S.le_one B) hu
  exact ⟨u, hu, aligned_limit (f := f ∘ σ) (fun j => ho (σ j)) ht,
    (h1_lipschitz (S.domain B n) hu.1).weak.2, hn,
    fun _ _ hv => hn.strong (S.le_one B) hu hl hv⟩

end Weighted
