-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PetalDefinitions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Test functions for the exact constant of the stretched exponential

After the rescaling `x = v / (4 s)^{1/3}` the queue width `v` of the stage walk after `s` steps
sees the operator `f ↦ f'' - x f` on the half line `x ≥ 0` with an absorbing end at `0`.
`Super lam f` says that `f` is a strict positive supersolution for the growth rate `lam`, and
`Sub lam g` that `g` is a strict subsolution where it is positive, which happens only on a bounded
part of the half line.
-/

@[expose] public section

namespace Stretched

/-- A strict positive supersolution: a rapidly decaying smooth function plus a constant. -/
structure Super (lam : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  tail : ∃ η : ℝ, 0 < η ∧ ∀ k i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
    (1 + x)^k * |iteratedDeriv i (fun y => f y - η) x| ≤ C
  pos : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → c ≤ f x
  ineq : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → deriv (deriv f) x + c * (1 + x) ≤ (x - lam) * f x

/-- A strict subsolution where it is positive, which happens only on a bounded part of `x ≥ 0`. -/
structure Sub (lam : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 g
  zero : g 0 = 0
  bounded : ∃ X : ℝ, 0 < X ∧ (∀ x : ℝ, X ≤ x → g x ≤ 0) ∧ ∃ x : ℝ, 0 < x ∧ x < X ∧ 0 < g x
  ineq : ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x → 0 < g x →
    (x - lam) * g x + κ ≤ deriv (deriv g) x

end Stretched
