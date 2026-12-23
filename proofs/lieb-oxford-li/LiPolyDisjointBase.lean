module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiPolyFlag

@[expose] public section

/-!
The exceptional spans in the flag construction have zero three-dimensional volume. Away from
them, a point in a simplex has all three non-origin coefficients positive.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space

/-- The span of two vectors is a null set in three dimensions. -/
theorem span_pair_zero (p q : R3) :
    raw.space (Submodule.span ℝ ({p,q} : Set R3) : Set R3) = 0 := by
  classical
  have h : Submodule.span ℝ ({p,q} : Set R3) ≠ ⊤ := by
    intro htop
    have hs := finrank_span_le_card (R:=ℝ) ({p,q} : Set R3)
    have hn : ({p,q} : Set R3).toFinset.card ≤ 2 := by
      simp only [Set.toFinset_insert,Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    rw [htop] at hs
    have he := hs.trans hn
    simp [LiebOxford.R3] at he
  rw [Y.raw_space_eq,smul_apply,Measure.addHaar_submodule volume _ h,smul_zero]

/-- Almost every point of a flag simplex admits a representation with three positive
coefficients. -/
theorem flag_positive (p q r : R3) :
    ∀ᵐ x ∂ν, x ∈ flagSimplex p q r →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • p + b • q + c • r := by
  have hz (s t : R3) : ∀ᵐ x ∂ν, x ∉ Submodule.span ℝ ({s,t} : Set R3) := by
    rw [ae_iff]
    simp only [not_not]
    exact span_pair_zero _ _
  filter_upwards [hz q r,hz p r,hz p q] with x ha hb hc
  rintro ⟨a,b,c,h1,h2,h3,_,he⟩
  refine ⟨a,b,c,h1.lt_of_ne ?_,h2.lt_of_ne ?_,h3.lt_of_ne ?_,he⟩
  · rintro rfl
    exact ha (Submodule.mem_span_pair.mpr ⟨b,c,by simpa using he.symm⟩)
  · rintro rfl
    exact hb (Submodule.mem_span_pair.mpr ⟨a,c,by simpa using he.symm⟩)
  · rintro rfl
    exact hc (Submodule.mem_span_pair.mpr ⟨a,b,by simpa using he.symm⟩)

/-- Two vectors satisfying the reciprocal closest-point inequalities coincide. -/
theorem projection_unique {p q : R3} (hp : ‖p‖^2 ≤ ⟪p,q⟫) (hq : ‖q‖^2 ≤ ⟪q,p⟫) :
    p = q := by
  have he : ‖p-q‖^2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real]
    rw [real_inner_comm] at hq
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

end YongLi
