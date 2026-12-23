module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Tactic

@[expose] public section

/-!
Asymptotic necessity of both constants, given the exact center gap, energy
and Lipschitz majorant for the antipodal comparison family.
-/
open Filter Topology

namespace Neumann

/-- Center-value difference of the antipodal trial family at smearing scale `h`. -/
def gap (Q h : ℝ) := 4 * h + Q * h ^ 2

/-- Polynomial Dirichlet energy of the antipodal trial family at scale `h`. -/
def cost (Q h : ℝ) := 8 * h ^ 3 + 3 * Q * h ^ 4

/-- Continuous polynomial factors can be evaluated at 0 after cancellation. -/
private theorem limit_nonneg (p : ℝ → ℝ) (hp : Continuous p)
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 ≤ p x) : 0 ≤ p 0 :=
  ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (hp.tendsto 0)) h

theorem leading_necessary (Q M A K : ℝ)
    (bound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      gap Q h ^ 3 ≤ (A * (1 + M * h ^ 2) + K * gap Q h) * cost Q h) : 8 ≤ A := by
  let p := fun h : ℝ => (A * (1 + M * h ^ 2) + K * (4 * h + Q * h ^ 2)) *
    (8 + 3 * Q * h) - (4 + Q * h) ^ 3
  have hn : 0 ≤ p 0 := by
    apply limit_nonneg _ (by unfold p; fun_prop)
    filter_upwards [bound, self_mem_nhdsWithin] with h he hh
    change 0 < h at hh
    apply nonneg_of_mul_nonneg_left _ (show 0 < h ^ 3 by positivity)
    unfold gap cost at he
    unfold p
    linarith only [he]
  unfold p at hn
  linarith only [hn]

theorem correction_necessary (Q M K : ℝ)
    (bound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      gap Q h ^ 3 ≤ (8 * (1 + M * h ^ 2) + K * gap Q h) * cost Q h) :
    (3 / 4) * Q ≤ K := by
  let p := fun h : ℝ => 32 * K - 24 * Q +
    (64 * M + 20 * K * Q - 12 * Q ^ 2) * h +
    (24 * M * Q + 3 * K * Q ^ 2 - Q ^ 3) * h ^ 2
  have hn : 0 ≤ p 0 := by
    apply limit_nonneg _ (by unfold p; fun_prop)
    filter_upwards [bound, self_mem_nhdsWithin] with h he hh
    change 0 < h at hh
    apply nonneg_of_mul_nonneg_left _ (show 0 < h ^ 4 by positivity)
    unfold gap cost at he
    unfold p
    linarith only [he]
  unfold p at hn
  linarith only [hn]

end Neumann
