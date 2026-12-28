module

-- FCC build scheduling only. Private dependency to bound concurrency.
import FccShellReduction
public import FccCapBudget
public import FccCapLift

public section

namespace Kissing3D

theorem kissingBound3 : KissingBound3 :=
  kissingBound3_of (capThree capBudgetProof) (capFour capBudgetProof)

end Kissing3D
