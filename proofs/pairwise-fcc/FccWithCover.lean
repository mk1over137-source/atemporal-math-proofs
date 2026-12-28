-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

public import FccAllStars
public import FccWithRigidity

@[expose] public section

/-! A reduction of the energy theorem to one covering estimate. -/
namespace Fcc

theorem mainOfCover (h : Goel.shellCoverNear) : mainClaim :=
  mainOfHales (Goel.halesOfCover h)

end Fcc

