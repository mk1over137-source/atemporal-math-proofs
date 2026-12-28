-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import Rigidity.KornHarmonicCube
public import Sobolev.DeGiorgi.UnitBallApproximationCore.Profiles
public import Sobolev.DeGiorgi.UnitBallApproximationCore.Rescaling
public import Sobolev.DeGiorgi.UnitBallApproximationCore.Dilation
public import Sobolev.DeGiorgi.UnitBallApproximationCore.Approximation

@[expose] public section

/- This file is derived from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE` and `LICENSE`).
Modified for the rigidity project:
* 2026-10-02 (port to Mathlib v4.34.1): module names `DeGiorgi.*` -> `Sobolev.DeGiorgi.*`.
-/

/-!
# Chapter 02: Unit-Ball Approximation

Public facade for the unit-ball approximation infrastructure.
-/
