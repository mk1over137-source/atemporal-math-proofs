-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See third-party/four-neighbours/LICENSE and third-party/four-neighbours/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's generator output.
-- Default resources and small table batches. Same data and conclusions.
-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import TableSmall
public import Tree
public import TableB

@[expose] public section

namespace RingsCheck.GroupB4

/-- Cutoffs and score range for this branch. -/
def cfg : Config := ⟨2269, 12, 1359, 64, 256⟩

end RingsCheck.GroupB4
