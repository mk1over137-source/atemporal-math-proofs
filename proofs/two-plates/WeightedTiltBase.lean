-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Giving the high plate a small inward slope -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {s ε : ℝ}

/-- The extra height is ε-Lipschitz and vanishes outside the high plate. -/
theorem tilt_extra_lipschitz (α : ℝ) (hε : 0 ≤ ε) :
    LipschitzWith ⟨ε, hε⟩ (fun a : ℝ => ε * max 0 (α - max 0 a)) := by
  have h : LipschitzWith 1 (fun a : ℝ => max 0 (α - max 0 a)) := by
    apply LipschitzWith.const_max
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left]
    exact (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul x y
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hε]
  apply mul_le_mul_of_nonneg_left _ hε
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

/-- Tilt the high plate and raise the ceiling, preserving the two collars. -/
def tiltProfiles (α β ε : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1) :
    Profiles where
  s := s + ε * α
  K := 2
  L a := max 0 (s - max 0 (a - α)) + ε * max 0 (α - max 0 a)
  U a := min (s + ε * α) (max 0 (a - β))
  hL := by
    have h : (⟨ε, hε.1⟩ : ℝ≥0) ≤ 1 := hε.2
    exact ((plateProfiles α β hs).hL.add (tilt_extra_lipschitz α hε.1)).weaken
      (by rw [← one_add_one_eq_two]; exact add_le_add le_rfl h)
  hU := ((collar_lipschitz β).const_min _).weaken (by norm_num)
  down := fun _ _ h => add_le_add ((plateProfiles α β hs).down h)
    (mul_le_mul_of_nonneg_left (max_le_max_left _ (sub_le_sub_left
      (max_le_max_left _ h) _)) hε.1)
  up := fun _ _ h => min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _))
  bL a := ⟨add_nonneg (le_max_left ..) (mul_nonneg hε.1 (le_max_left ..)),
    add_le_add ((plateProfiles α β hs).bL a).2
      (mul_le_mul_of_nonneg_left (max_le hα (sub_le_self _ (le_max_left ..))) hε.1)⟩
  bU _ := ⟨le_min (add_nonneg hs (mul_nonneg hε.1 hα)) (le_max_left ..), min_le_left ..⟩

end Weighted
