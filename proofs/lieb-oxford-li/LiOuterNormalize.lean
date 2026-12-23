module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiOuterPoly

@[expose] public section

/-!
Normalize the other sites relative to each chosen center. Strict weighted comparisons in these
coordinates yield measurable disjoint cells after rescaling.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space


variable {n : ℕ} {X : Config n} {r : Fin n → ℝ}

/-- Positions and radius ratios of competing sites after the selected ball is scaled to the
unit ball at the origin. -/
def outerFamily (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i ≠ j → 2*r i ≤ ‖X i - X j‖) (i : Fin n) :
    Obstacles {j : Fin n // j ≠ i} where
  p j := (r i)⁻¹ • (X j.val - X i)
  r j := r j.val / r i
  pos j := div_pos (hr _) (hr _)
  unit j := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,← div_eq_inv_mul,
      le_div_iff₀ (hr i),norm_sub_rev]
    exact hsep _ _ j.property.symm
  sep j := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,← div_eq_inv_mul,
      ← mul_div_assoc,div_le_div_iff_of_pos_right (hr i)]
    exact hsep _ _ j.property
  pair j k hjk := by
    have hne : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,← div_eq_inv_mul,
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),← mul_div_assoc,← mul_div_assoc,
      max_le_iff,div_le_div_iff_of_pos_right (hr i),div_le_div_iff_of_pos_right (hr i)]
    exact ⟨hsep _ _ hne,by rw [norm_sub_rev]; exact hsep _ _ hne.symm⟩

/-- Points inside the outer cutoff that strictly minimize distance divided by the site radius
at this site. -/
def outerCell (X : Config n) (r : Fin n → ℝ) (i : Fin n) :=
  closedBall (X i) (outerR * r i) ∩
    {z : R3 | ∀ j : {j : Fin n // j ≠ i}, ‖z-X i‖ / r i < ‖z-X j.val‖ / r j.val}

/-- The truncated cell is measurable as a finite intersection of measurable comparison sets. -/
theorem outerCell_measurable (X : Config n) (r : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (outerCell X r i) := by
  refine measurableSet_closedBall.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)

/-- A strict weighted winner at one site cannot also win at another. -/
theorem outerCell_disjoint (X : Config n) (r : Fin n → ℝ) (i j : Fin n) (hne : i ≠ j) :
    Disjoint (outerCell X r i) (outerCell X r j) := by
  rw [disjoint_left]
  intro z hz hz'
  exact (hz.2 ⟨j,hne.symm⟩).not_ge (hz'.2 ⟨i,hne⟩).le

/-- Pulling back the truncation ball by the site dilation gives the fixed normalized cutoff. -/
theorem outerCell_norm (hr : ∀ i, 0 < r i) (i : Fin n) (y : R3) :
    X i + r i • y ∈ closedBall (X i) (outerR * r i) ↔ ‖y‖ ≤ outerR := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hr i).le,
    mul_comm outerR,mul_le_mul_iff_right₀ (hr i)]

/-- Convert a strict win in normalized coordinates to membership in the physical cell. -/
theorem outerCell_strict (hr : ∀ i, 0 < r i) (hsep : ∀ i j, i ≠ j → 2*r i ≤ ‖X i-X j‖)
    (i : Fin n) (y : R3) (hu : ‖y‖ ≤ outerR)
    (hd : ∀ j, ‖y‖ < ‖y - (outerFamily hr hsep i).p j‖ / (outerFamily hr hsep i).r j) :
    X i + r i • y ∈ outerCell X r i := by
  refine ⟨(outerCell_norm hr i y).mpr hu,?_⟩
  intro j
  have h1 : X i + r i • y - X j.val = r i • (y - (r i)⁻¹ • (X j.val-X i)) := by
    rw [smul_sub, smul_inv_smul₀ (hr i).ne']
    abel
  rw [add_sub_cancel_left,h1,norm_smul,norm_smul,Real.norm_of_nonneg (hr i).le,
    mul_div_cancel_left₀ _ (hr i).ne']
  convert hd j using 1
  dsimp only [outerFamily]
  have hi := hr i
  field_simp

end YongLi
