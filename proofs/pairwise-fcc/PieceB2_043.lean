-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See third-party/four-neighbours/LICENSE and third-party/four-neighbours/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import PieceB2_042
public import RootB2

@[expose] public section

namespace RingsCheck.GroupB2

theorem p43_0 : safe 12 sphereTable cfg 0x24d4d02 :=
  checked (by decide) validData 1 0x2012 (by decide +kernel)


end RingsCheck.GroupB2
