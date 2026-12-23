module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerRegular

@[expose] public section

/-!
# Integration of layer tails

Changing the order of integration converts a moving upper limit into the mass of a closed
upper tail.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Fubini for a bounded integration window against a finite layer measure.
The right-closed interval retains singleton atoms of the layer measure. -/
theorem layer_fubini {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 u)) :
    Integrable (fun x => ∫ r in Ioc 0 (min u x), f r) μ ∧
    IntegrableOn (fun r => μ.real (Ici r) * f r) (Ioc 0 u) ∧
    (∫ x, ∫ r in Ioc 0 (min u x), f r ∂volume ∂μ) =
      ∫ r in Ioc 0 u, μ.real (Ici r) * f r := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let G : ℝ × ℝ → ℝ := S.indicator (fun p => f p.2)
  have hs : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hg : Integrable G (μ.prod (volume.restrict (Ioc 0 u))) :=
    (hi.comp_snd μ).indicator hs
  have hx (x : ℝ) : (∫ r in Ioc 0 u, G (x,r)) = ∫ r in Ioc 0 (min u x), f r := by
    have he : (fun r => G (x,r)) = (Iic x).indicator f := by
      funext r
      simp only [G,S,indicator,mem_ofPred_eq,mem_Iic]
    rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic]
  have hr (r : ℝ) : (∫ x, G (x,r) ∂μ) = μ.real (Ici r) * f r := by
    have he : (fun x => G (x,r)) = (Ici r).indicator (fun _ => f r) := by
      funext x
      simp only [G,S,indicator,mem_ofPred_eq,mem_Ici]
    rw [he, integral_indicator_const _ measurableSet_Ici,smul_eq_mul]
  have hfub := integral_integral_swap (f := fun x r => G (x,r)) hg
  simp only [hx,hr] at hfub
  refine ⟨?_,?_,hfub⟩
  · simpa only [hx] using hg.integral_prod_left
  · simpa only [hr,IntegrableOn] using hg.integral_prod_right

end LiVariance
