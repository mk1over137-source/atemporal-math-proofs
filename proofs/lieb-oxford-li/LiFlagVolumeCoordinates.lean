module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiFlagVolumeBase

@[expose] public section

/-!
Disintegrate the volume on triples into iterated integrals with radius as the innermost
variable.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- Product integration order t,u,r for a function of the ordered
barycentric parameters r,t,u. -/
theorem flag_coordinates (f : Coord → ℝ) (hf : Integrable f) :
    (∫ v, f v) = ∫ t : ℝ, ∫ u : ℝ, ∫ r : ℝ, f ![r,t,u] := by
  let e : Coord ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (n:=2) (fun _ => ℝ) 0).symm
  have hf' : Integrable (f ∘ e.symm) (volume.prod volume) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  rw [← he.integral_comp e.symm.measurableEmbedding f]
  change (∫ v, (f ∘ e.symm) v ∂volume.prod volume) = _
  rw [integral_prod_symm _ hf']
  let g := fun p : Fin 2 → ℝ => ∫ r : ℝ, (f ∘ e.symm) (r,p)
  let d : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hd : MeasurePreserving d.symm := (volume_preserving_finTwoArrow ℝ).symm
  have hg : Integrable (g ∘ d.symm) (volume.prod volume) :=
    (hd.integrable_comp_emb d.symm.measurableEmbedding).mpr hf'.integral_prod_right
  change (∫ p, g p) = _
  rw [← hd.integral_comp d.symm.measurableEmbedding g]
  change (∫ v, (g ∘ d.symm) v ∂volume.prod volume) = _
  rw [integral_prod _ hg]
  have hx (r t u : ℝ) : e.symm (r, d.symm (t,u)) = ![r,t,u] := by
    ext i
    fin_cases i <;> rfl
  simp only [Function.comp_apply,g,hx]

end YongLi
