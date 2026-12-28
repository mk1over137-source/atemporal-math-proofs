-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See third-party/four-neighbours/LICENSE and third-party/four-neighbours/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import PieceB3_046
public import RootB3

@[expose] public section

namespace RingsCheck.GroupB3

theorem p47_0 : safe 12 sphereTable cfg 0x28a4d8a1d4d8a4d02 :=
  checked (by decide) validData 1 0x2202 (by decide +kernel)


end RingsCheck.GroupB3
