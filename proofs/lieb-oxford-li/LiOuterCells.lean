module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiOuterVolume
public import LiOuterNormalize

@[expose] public section

/-!
Return to physical coordinates after estimating a normalized cell. The volume multiplier
restores the cube of the site radius.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space


/-- Transfer the finite polytope estimate to unequal radii. The strict comparisons
give genuinely disjoint sets without breaking ties or estimating their measure. -/
theorem cells_of_poly (hv : PolyVolume) : GeometricCells := by
  intro n X r hr hs
  refine ⟨outerCell X r,outerCell_measurable X r,outerCell_disjoint X r,
    fun _ => inter_subset_left,?_⟩
  intro i
  let D := (fun y => X i + r i • y) ⁻¹' outerCell X r i
  have hm : MeasurableSet D := (outerCell_measurable X r i).preimage (by fun_prop)
  have hd : D ⊆ closedBall 0 outerR := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact (outerCell_norm hr i y).mp hy.1
  have h := outer_volume (outerFamily hr hs i) hv hm hd (outerCell_strict hr hs i)
  rw [volume_scale (X i) (hr i) _ (outerCell_measurable X r i),
    le_inv_mul_iff₀ (pow_pos (hr i) 3)] at h
  simpa only [← mul_div_assoc,mul_one] using h

end YongLi
