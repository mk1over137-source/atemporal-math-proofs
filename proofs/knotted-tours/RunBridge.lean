-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import SharpObservable
public import RunSecond

/-! # Connecting the one- and two-sided estimates for a projected straight tour -/

@[expose] public section

open Equiv PlaneNull TourObservable LatticeLimit MeasureTheory GaussFormula EightTrials
namespace StraightTour
noncomputable section

variable {n : ℕ} {x : Fin n → Point}

theorem largest_upper {E : ℝ} (h : SharpTour.Upper E) (hn : 0 < n)
    (hg : GeneralPosition x) (hp : Projected x) :
    largest (tourLaw arrows x) ≤ E / (n:ℝ)^2 := by
  have ha := SharpTour.straight_upper h hn hp.distinct hp.noncollinear hg
  apply ciSup_le
  intro k
  rw [tourLaw, finiteLaw.atom_count]
  simpa only [reorder hp,FiniteAtoms.mass,FiniteAtoms.hits,Int.cast_inj] using ha.atoms k

theorem coefficient_law (hp : Projected x)
    {S : List (Arrow (TourTime n)) → Prop}
    {K : List (Arrow (TourTime n)) → Polynomial ℤ}
    {L : Arrow (TourTime n) → List (Arrow (TourTime n)) → Polynomial ℤ}
    (hc : Conway S K L) (hs : ∀ ω, S (diagram (straight x) ω)) :
    finiteLaw (fun ω => (K (diagram (straight x) ω)).coeff 2) = tourLaw arrows x := by
  unfold tourLaw
  apply congrArg finiteLaw
  funext ω
  rw [tour_coeff hc _ _ (hs ω),reorder hp]

end
end StraightTour
