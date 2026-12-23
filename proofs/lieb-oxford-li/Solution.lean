-- Credit: Mohan Kolli, https://orcid.org/0009-0008-0270-2045
-- After Yong Li and Gunnar K. Pálsson. See NOTICE.
module

public import LiUnconditional

/-!
# The law inequality in physical units

The exact law is the named version of the original release's CheckEndpoint test.
The strict comparison comes from LiReduction. The imported LiUnconditional module
already proves the rounded version as YongLi.lieb_oxford.
-/

public section
open MeasureTheory LiebOxford
open scoped ENNReal
namespace YongLi

/-- The law inequality with the exact coefficient from Corollary 2. -/
theorem lieb_oxford_exact {N : ℕ}
    (law : Measure (Fin N → R3)) [IsProbabilityMeasure law] (ρ : R3 → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → R3, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal ((9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ))) *
        ∫⁻ x : R3, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) := by
  convert YongLi.classical_of_estimates YongLi.estimates law ρ hρ h1 hm using 1
  norm_num [YongLi.coeff,YongLi.gain,Neumann.Endpoint.conversion]

/-- The exact coefficient improves on the rounded endpoint and Li's stated coefficient. -/
theorem coefficient_comparison :
    (9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ)) < 1.450791776106 ∧
    (9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ)) < (9/10 - 6/10^7)*((4*Real.pi/3)^(1/3:ℝ)) := by
  have h : coeff gain < 1.450791776106 ∧ coeff gain < coeff quoted :=
    ⟨decimals.1, decimals.2.2.1⟩
  norm_num [coeff, gain, quoted, Neumann.Endpoint.conversion] at h ⊢
  exact h

end YongLi
