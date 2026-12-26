-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import CameraClear
public import RunHeadline

/-! # One simultaneous choice of projection for a straight embedding -/

@[expose] public section

open PlaneNull TourObservable LatticeLimit
namespace StraightTour

/-- Choose a common regular projection before drawing the uniform tour.
The same positive constants work for all sizes and vertex configurations. -/
theorem projected_headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ x : Fin n → Point, GeneralPosition x →
      ∃ a b t, let y := view t (depth a b ∘ x)
               Regular y ∧ Bounds c C n (tourLaw arrows y) := by
  obtain ⟨c,C,hc,hC,h⟩ := headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn x hg
  obtain ⟨a,b,t,hr⟩ := clear_exists hg
  exact ⟨a,b,t,hr,(h n hn).1 _ hr.space hr.projected⟩

end StraightTour
