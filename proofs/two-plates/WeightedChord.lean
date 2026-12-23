-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedFold

@[expose] public section

/-! # The chord between the facing edges of the original plates

The chord lies strictly to one side of the folding mirror. It stays away
from the two reflected plates even at the ends, including point plates.
-/

noncomputable section
namespace Weighted

open Set Metric
open scoped InnerProductSpace

variable {n : ℕ} {p q x : Space n} {α β B : ℝ}

private theorem chord_cut (hα : 0 ≤ α) (h : α ≤ dist p q) :
    ∃ a ∈ segment ℝ p q, dist a p = α := by
  have ha : α ∈ Icc (dist p p) (dist q p) := by
    rwa [dist_self, dist_comm q p, mem_Icc, and_iff_right hα]
  exact (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value
    (left_mem_segment ..) (right_mem_segment ..)
    (continuous_id.dist continuous_const).continuousOn ha

private theorem trimmed_segment (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ dist p q) :
    ∃ a ∈ segment ℝ p q, ∃ d ∈ segment ℝ p q, dist a p = α ∧ dist d q = β ∧
      ∀ x ∈ segment ℝ a d, α ≤ dist x p ∧ β ≤ dist x q := by
  obtain ⟨a, ha, hap⟩ := chord_cut hα ((le_add_of_nonneg_right hβ).trans h)
  obtain ⟨d, hd, hdq⟩ := chord_cut hβ
    (((le_add_of_nonneg_left hα).trans h).trans_eq (dist_comm p q))
  rw [segment_symm] at hd
  have ha' := dist_add_dist_of_mem_segment ha
  have hd' := dist_add_dist_of_mem_segment hd
  rw [dist_comm p a, hap] at ha'
  rw [dist_comm p d, hdq] at hd'
  refine ⟨a, ha, d, hd, hap, hdq, ?_⟩
  intro y hy
  have hq : dist y q ≤ dist p q - α :=
    (convex_closedBall q _).segment_subset
      (mem_closedBall.mpr (by linarith only [ha']))
      (mem_closedBall.mpr (by linarith only [hdq, h])) hy
  have hp : dist y p ≤ dist p q - β :=
    (convex_closedBall p _).segment_subset
      (mem_closedBall.mpr (by linarith only [hap, h]))
      (mem_closedBall.mpr (by linarith only [hd'])) hy
  have ht := dist_triangle p y q
  rw [dist_comm p y] at ht
  constructor <;> linarith only [ht, hp, hq]

private theorem chord_side (hn0 : p + q ≠ 0) (heq : ‖p‖ = ‖q‖)
    (hx : x ∈ segment ℝ p q) : 0 < ⟪x, p + q⟫_ℝ := by
  have he : ⟪p, p + q⟫_ℝ = ⟪q, p + q⟫_ℝ := by
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, heq, real_inner_comm q p, add_comm]
  have h : 0 < ⟪p + q, p + q⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hn0) _
  rw [inner_add_left, he] at h
  obtain ⟨a, b, _, _, hab, rfl⟩ := hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he, ← add_mul, hab, one_mul]
  linarith only [h]

private theorem chord_strict (heq : ‖p‖ = ‖q‖) (hx : 0 < ⟪x, p + q⟫_ℝ) :
    ‖x - p‖ < ‖mirror (p + q) x - p‖ ∧
      ‖mirror (p + q) x - (-p)‖ < ‖x - (-p)‖ := by
  have hm : mirror (p + q) p = -q := by rw [add_comm]; exact mirror_add_eq_neg heq.symm
  rw [← (mirror (p + q)).norm_map (mirror (p + q) x - p), map_sub, mirror_square, hm,
    ← mirror_add_eq_neg heq, ← map_sub, (mirror _).norm_map, mirror_add_eq_neg heq]
  rw [inner_add_right] at hx
  constructor <;> apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_right, heq] <;> linarith only [hx]

/-- Trim both ends of a non-diametral chord by the prescribed radii.
The resulting interval has strict clearance from the reflected plates. -/
theorem angular_chord (hn0 : p + q ≠ 0) (heq : ‖p‖ = ‖q‖)
    (hp : ‖p‖ < B) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hg : α + β < ‖p - q‖) :
    ∃ a d : Space n, ‖a - p‖ ≤ α ∧ ‖d - q‖ ≤ β ∧
      ∀ x ∈ segment ℝ a d, ‖x‖ < B ∧ 0 < ⟪x, p + q⟫_ℝ ∧
        ‖x - p‖ < ‖mirror (p + q) x - p‖ ∧
        ‖mirror (p + q) x - (-p)‖ < ‖x - (-p)‖ ∧
        α < ‖mirror (p + q) x - p‖ ∧ β < ‖x - (-p)‖ := by
  rw [← dist_eq_norm] at hg
  obtain ⟨a, ha, d, hd, hap, hdq, hseg⟩ := trimmed_segment hα hβ hg.le
  rw [dist_eq_norm] at hap hdq
  refine ⟨a, d, hap.le, hdq.le, ?_⟩
  intro y hy
  have hmem := (convex_segment _ _).segment_subset ha hd hy
  have hy' := chord_side hn0 heq hmem
  obtain ⟨h₁, h₂⟩ := chord_strict heq hy'
  obtain ⟨ha', hd'⟩ := hseg y hy
  rw [dist_eq_norm] at ha' hd'
  have hq : ‖mirror (p + q) y - (-p)‖ = ‖y - q‖ := by
    rw [← mirror_add_eq_neg heq, ← map_sub, (mirror _).norm_map]
  refine ⟨?_, hy', h₁, h₂, ha'.trans_lt h₁, hd'.trans_lt (hq.symm.trans_lt h₂)⟩
  exact mem_ball_zero_iff.mp ((convex_ball 0 B).segment_subset (mem_ball_zero_iff.mpr hp)
    (mem_ball_zero_iff.mpr (heq.symm.trans_lt hp)) hmem)

end Weighted
