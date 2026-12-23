-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel

@[expose] public section

/-! # Closed plates and the feasibility threshold

Values outside the closed ball are unrestricted. The density vanishes on and
beyond its boundary, so ambient extensions all give the same energy.
-/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ} {D : Domain n} {B α β s : ℝ} {p q x : Space n} {u v : Space n → ℝ}

/-- Unit Lipschitz bound on the closed ball and prescribed values on its two
intersections with closed balls about the centers. -/
def PlateAdmissible (B α β s : ℝ) (p q : Space n) (u : Space n → ℝ) : Prop :=
  LipschitzOnWith 1 u (closedBall 0 B) ∧
    (∀ x ∈ closedBall (0 : Space n) B, ‖x - p‖ ≤ α → u x = s) ∧
    (∀ x ∈ closedBall (0 : Space n) B, ‖x - q‖ ≤ β → u x = 0)

/-- The extended energy infimum for the two plates. -/
def plateValue (D : Domain n) (α β s : ℝ) (p q : Space n) : ℝ≥0∞ :=
  ⨅ (u : Space n → ℝ) (_ : PlateAdmissible D.B α β s p q u), ENNReal.ofReal (energy D.w u)

/-- Every admissible test supplies a finite upper bound. -/
theorem plate_le_trial (hu : PlateAdmissible D.B α β s p q u) :
    plateValue D α β s p q ≤ ENNReal.ofReal (energy D.w u) :=
  iInf_le_of_le u (iInf_le_of_le hu le_rfl)

/-- The energy depends only on the restriction to the closed ball. -/
theorem Domain.energy_eq_of_eqOn (D : Domain n) (h : EqOn u v (closedBall 0 D.B)) :
    energy D.w u = energy D.w v := by
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_or_ge ‖x‖ D.B with hx | hx
  · have he : u =ᶠ[𝓝 x] v := h.eventuallyEq.filter_mono
      (le_principal_iff.mpr (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hx)))
    rw [he.fderiv_eq]
  · simp [D.off x hx]

/-- An admissible test extends to the whole ambient space with the same Lipschitz bound. -/
theorem PlateAdmissible.extend (hu : PlateAdmissible B α β s p q u) :
    ∃ v, LipschitzWith 1 v ∧ PlateAdmissible B α β s p q v ∧ EqOn u v (closedBall 0 B) := by
  obtain ⟨v, hv, he⟩ := hu.1.extend_real
  exact ⟨v, hv, ⟨hv.lipschitzOnWith, fun x hx h => (he hx).symm.trans (hu.2.1 x hx h),
    fun x hx h => (he hx).symm.trans (hu.2.2 x hx h)⟩, he⟩

/-- Truncation at the outer boundary leaves a nearest point on the radial segment. -/
theorem nearest_plate (hα : 0 ≤ α) (hp : ‖p‖ ≤ B) (hx : x ∈ closedBall 0 B) :
    ∃ y ∈ closedBall (0 : Space n) B, ‖y - p‖ ≤ α ∧
      dist x y = max 0 (‖x - p‖ - α) := by
  rcases le_total ‖x - p‖ α with h | h
  · exact ⟨x, hx, h, by rw [dist_self, max_eq_left (sub_nonpos.mpr h)]⟩
  have ha : α ∈ Icc (dist p p) (dist x p) := by simpa [dist_eq_norm] using And.intro hα h
  obtain ⟨y, hy, he⟩ := (convex_segment (𝕜 := ℝ) p x).isPreconnected.intermediate_value
    (left_mem_segment ..) (right_mem_segment ..)
    (continuous_id.dist continuous_const).continuousOn ha
  change dist y p = α at he
  have hd := dist_add_dist_of_mem_segment hy
  rw [dist_comm p y, he, dist_comm y x, dist_comm p x, dist_eq_norm x p] at hd
  refine ⟨y, (convex_closedBall _ _).segment_subset (mem_closedBall_zero_iff.mpr hp) hx hy,
    (dist_eq_norm y p).symm.le.trans he.le, ?_⟩
  rw [max_eq_right (sub_nonneg.mpr h), ← hd, add_sub_cancel_left]

/-- A fixed value on a plate controls both signs of the deviation at every point. -/
theorem plate_deviation {c : ℝ} (hα : 0 ≤ α) (hp : ‖p‖ ≤ B)
    (hu : LipschitzOnWith 1 u (closedBall 0 B))
    (h : ∀ y ∈ closedBall (0 : Space n) B, ‖y - p‖ ≤ α → u y = c) (hx : x ∈ closedBall 0 B) :
    |u x - c| ≤ max 0 (‖x - p‖ - α) := by
  obtain ⟨y, hy, hy', hd⟩ := nearest_plate hα hp hx
  simpa only [Real.dist_eq, h y hy hy', NNReal.coe_one, one_mul, hd] using hu.dist_le_mul x hx y hy

/-- The Lipschitz constraint across both plates forces separation of the centers. -/
theorem PlateAdmissible.separation (hu : PlateAdmissible B α β s p q u)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) :
    α + β + s ≤ ‖p - q‖ := by
  obtain ⟨x, hx, hx', hd⟩ := nearest_plate hβ hq (mem_closedBall_zero_iff.mpr hp)
  have h := plate_deviation hα hp hu.1 hu.2.1 hx
  rw [hu.2.2 x hx hx', zero_sub, abs_neg, abs_of_pos hs, norm_sub_rev x p,
    ← dist_eq_norm, hd] at h
  have h' := (le_max_iff.mp h).resolve_left hs.not_ge
  have h'' := (le_max_iff.mp (le_sub_iff_add_le.mp h')).resolve_left (by linarith)
  linarith only [h'']

/-- Positive part of the distance minus a radius, as a function of distance. -/
theorem collar_lipschitz (α : ℝ) : LipschitzWith 1 fun a : ℝ => max 0 (a - α) := by
  apply LipschitzWith.const_max
  exact LipschitzWith.of_dist_le_mul fun a b => by simp

/-- The clipped distance to the zero plate is a feasible test precisely when
the center separation permits the prescribed positive difference. -/
theorem plate_feasible_iff (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) :
    (∃ u, PlateAdmissible B α β s p q u) ↔ α + β + s ≤ ‖p - q‖ := by
  refine ⟨fun ⟨_, hu⟩ => hu.separation hα hβ hs hp hq, fun h => ?_⟩
  have hl : LipschitzWith 1 (fun x => min s (max 0 (‖x - q‖ - β))) := by
    simpa only [Function.comp_def, dist_eq_norm, one_mul] using
      ((collar_lipschitz β).const_min s).comp (LipschitzWith.dist_left q)
  refine ⟨_, hl.lipschitzOnWith, ?_, ?_⟩
  · intro x _ hx
    apply min_eq_left
    apply le_max_of_le_right
    rw [norm_sub_rev x p] at hx
    linarith only [h, hx, norm_sub_le_norm_sub_add_norm_sub p x q]
  · intro x _ hx
    exact (congrArg (min s) (max_eq_left (sub_nonpos.mpr hx))).trans (min_eq_right hs.le)

/-- Finiteness includes the exact threshold and the two radius-zero plates. -/
theorem plate_finite_iff (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hp : ‖p‖ ≤ D.B) (hq : ‖q‖ ≤ D.B) :
    plateValue D α β s p q ≠ ⊤ ↔ α + β + s ≤ ‖p - q‖ := by
  rw [← plate_feasible_iff hα hβ hs hp hq]
  constructor
  · contrapose!
    exact fun h => iInf_eq_top.mpr fun u => iInf_eq_top.mpr fun hu => (h u hu).elim
  · rintro ⟨u, hu⟩
    exact ne_of_lt ((plate_le_trial (D := D) hu).trans_lt ENNReal.ofReal_lt_top)

end Weighted
