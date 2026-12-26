-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import CassonGaussLocal

/-! # Isolated occurrences in a pair of four-edge terms -/

@[expose] public section

namespace StraightTour
open CassonGauss

/-- One occurrence on a cyclic tour whose edge is neither repeated
nor adjacent to an edge at any of the other seven occurrences. -/
def Isolated {n : ℕ} (p : Bool × Fin 4 → Fin n) (i : Bool × Fin 4) : Prop :=
  ∀ j, i ≠ j → p i ≠ p j ∧ successor (p i) ≠ p j ∧ p i ≠ successor (p j)

end StraightTour
