-- The individual spherical estimate is due to @bigdog69-lab, under Apache 2.0.
-- This is the application to the fixed FCC statement. See third-party/four-neighbours/NOTICE and LICENSE.
-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import FccRingEdges
public import FccShellReduction
public import ContactCount

@[expose] public section

namespace Fcc.Goel

/-- The four-neighbour count from the verified radial and angular exclusions. -/
theorem countNearProof : shellCountNear := PairCertificate.step1

end Fcc.Goel
