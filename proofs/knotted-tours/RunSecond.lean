-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import RunMass
public import RunCount
public import RunCancel

/-! # Uniform second moment over permutations of any straight configuration -/

@[expose] public section

namespace StraightTour

theorem second_moment : ∃ B : ℝ, 0 < B ∧ Second B := by
  obtain ⟨C,hC,h⟩ := count
  exact ⟨C,hC,fun hn x => (second_le x).trans (h hn)⟩

end StraightTour
