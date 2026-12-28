-- FCC registry port, 28 December 2026. Added module visibility and public imports.
module

-- FCC build scheduling only. Private dependency to bound concurrency.
import Rigidity.PiolaWeak
public import Sobolev.DeGiorgi.Common

@[expose] public section

/- This file is derived from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE` and `LICENSE`).
Modified for the rigidity project:
* 2026-10-02 (port to Mathlib v4.34.1): module names `DeGiorgi.*` -> `Sobolev.DeGiorgi.*`.
-/

/-!
# Chapter 01: Foundations

This chapter collects foundational geometric and localization infrastructure
for the De Giorgi development.

It remains intentionally light: the main theorem chain uses only a small amount
of foundational setup, and additional lemmas can be added here as needed.
-/

namespace DeGiorgi

end DeGiorgi
