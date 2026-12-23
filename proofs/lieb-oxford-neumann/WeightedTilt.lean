-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTiltBase

@[expose] public section

/-! # Quadratic cost of tilting the high plate -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {D : Domain n} {u : Space n → ℝ} {p q : Space n} {α β ε s : ℝ}

/-- Cutting a tilted solution at the old height restores the two collars. -/
private theorem trim_tilt {hα : 0 ≤ α} {hs : 0 ≤ s} {hε : ε ∈ Icc (0 : ℝ) 1}
    (hf : Feasible (tiltProfiles α β ε hα hs hε) D p q u) :
    Feasible (plateProfiles α β hs) D p q (fun x => min s (u x)) := by
  filter_upwards [hf] with x hx
  intro h
  have hlo := le_trans (le_add_of_nonneg_right
    (mul_nonneg hε.1 (le_max_left (0 : ℝ) (α - max 0 ‖x - p‖)))) (hx h).1
  exact ⟨le_min ((plateProfiles α β hs).bL _).2 hlo,
    le_min (min_le_left ..) ((min_le_right ..).trans ((hx h).2.trans (min_le_right ..)))⟩

private theorem tilt_feasible {hα : 0 ≤ α} {hs : 0 ≤ s} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hgap : α + β + s ≤ ‖p - q‖) (hf : Feasible (plateProfiles α β hs) D p q u) :
    Feasible (tiltProfiles α β ε hα hs hε) D p q
      (fun x => u x + ε * max 0 (α - ‖x - p‖)) := by
  filter_upwards [hf] with x hx
  intro h
  have hu : u x ≤ min s (max 0 (‖x - q‖ - β)) := (hx h).2
  have hb := hu.trans (min_le_left ..)
  constructor
  · simp only [tiltProfiles, max_eq_right (norm_nonneg _)]
    exact add_le_add (hx h).1 le_rfl
  refine le_min (add_le_add hb (mul_le_mul_of_nonneg_left
    (max_le hα (sub_le_self _ (norm_nonneg _))) hε.1)) ?_
  rcases le_total α ‖x - p‖ with ha|ha
  · rw [max_eq_left (sub_nonpos.mpr ha), mul_zero, add_zero]
    exact hu.trans (min_le_right ..)
  rw [max_eq_right (sub_nonneg.mpr ha)]
  refine le_trans ?_ (le_max_right ..)
  have ht := norm_sub_le_norm_sub_add_norm_sub p x q
  rw [norm_sub_rev p x] at ht
  linarith only [ht, hgap, hb, mul_le_of_le_one_left (sub_nonneg.mpr ha) hε.2]

/-- Either the correction vanishes, or the original test is at its maximum.
In both cases the mixed term vanishes, even for a plate cut by the boundary. -/
private theorem tilt_energy {v : Space n → ℝ} {hε : 0 ≤ ε} {J : ℝ≥0}
    (hu : LipschitzWith J u) (hb : ∀ x, u x ≤ s) (hv : LipschitzWith ⟨ε, hε⟩ v)
    (hn : ∀ x, 0 ≤ v x) (hz : ∀ᵐ x, ‖x‖ < D.B → 0 < v x → s ≤ u x) :
    energy D.w (fun x => u x + v x) ≤ energy D.w u + ε ^ 2 * ∫ x, D.w x := by
  unfold energy
  rw [← integral_const_mul, ← integral_add (energy_int D.int hu) (D.int.const_mul _)]
  apply integral_mono_ae (energy_int D.int (hu.add hv))
    ((energy_int D.int hu).add (D.int.const_mul _))
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt, hz] with x h₁ h₂ hx
  have hf : fderiv ℝ (fun x => u x + v x) x = _ := fderiv_add h₁ h₂
  rw [hf, Pi.add_apply]
  rcases le_or_gt D.B ‖x‖ with he|he
  · simp [D.off x he]
  rcases (hn x).eq_or_lt with he'|he'
  · have hmin : IsLocalMin v x := .of_forall fun y => he'.ge.trans (hn y)
    rw [hmin.fderiv_eq_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (D.nn _))
  have hmax : IsLocalMax u x := .of_forall fun y => (hb y).trans (hx he he')
  rw [hmax.fderiv_eq_zero, zero_add, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add, mul_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_le_of_lipschitz ℝ hv) 2) (D.nn x)

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}

/-- Clipping gives the lower estimate with no separation hypothesis. -/
theorem Shells.plate_le_tilt (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) :
    plateValue (S.domain B n) α β s p q ≤ M (tiltProfiles α β ε hα hs hε) (S.domain B n) p q := by
  rw [S.plate_eq_obstacle hB hb hR hα hβ hs hp hq]
  let D := S.domain B n
  let P := tiltProfiles α β ε hα hs hε
  by_cases h : M P D p q = ⊤
  · exact h.symm ▸ le_top
  obtain ⟨u, hu, _, _, hf, he⟩ :=
    (S.selected P hB hb hR).realize (S.le_one B) hp hq h
  have hφ : LipschitzWith 1 (fun a : ℝ => min s a) := LipschitzWith.id.const_min s
  exact (le_trial (h1_lipschitz D (hu.1.const_min s)) (trim_tilt hf)).trans
    ((ENNReal.ofReal_le_ofReal (energy_contract D.int D.nn hu.1 hφ)).trans he.le)

/-- Tilting the high plate costs at most the squared tilt times the total weight.
The original feasibility threshold suffices, even at equality. -/
theorem Shells.tilt_bounds (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hgap : α + β + s ≤ ‖p - q‖) :
    let D := S.domain B n
    let F := M (tiltProfiles α β ε hα hs hε) D p q
    plateValue D α β s p q ≤ F ∧
      F ≤ plateValue D α β s p q + ENNReal.ofReal (ε ^ 2 * ∫ x, D.w x) := by
  refine ⟨S.plate_le_tilt hB hb hR hα hβ hs hε hp hq, ?_⟩
  rw [S.plate_eq_obstacle hB hb hR hα hβ hs hp hq]
  let D := S.domain B n
  let P := plateProfiles α β hs
  by_cases h : M P D p q = ⊤
  · rw [h, top_add]
    exact le_top
  obtain ⟨u, hu, _, _, hf, he⟩ :=
    (S.selected P hB hb hR).realize (S.le_one B) hp hq h
  let v := fun x => ε * max 0 (α - ‖x - p‖)
  have hv : LipschitzWith ⟨ε, hε.1⟩ v := by
    have h := (tilt_extra_lipschitz α hε.1).comp (LipschitzWith.dist_left p)
    have h' := h.weaken (mul_one (⟨ε, hε.1⟩ : ℝ≥0)).le
    simpa only [Function.comp_def, dist_eq_norm, max_eq_right (norm_nonneg _), v] using h'
  have hz : ∀ᵐ x, ‖x‖ < D.B → 0 < v x → s ≤ u x := by
    filter_upwards [hf] with x hx
    intro hx' hxv
    have ha : ‖x - p‖ < α := by
      by_contra! h'
      simp [v, max_eq_left (sub_nonpos.mpr h')] at hxv
    simpa only [P, plateProfiles, max_eq_left (sub_nonpos.mpr ha.le), sub_zero,
      max_eq_right hs] using (hx hx').1
  refine (le_trial (h1_lipschitz D (hu.1.add hv)) (tilt_feasible hε hgap hf)).trans ?_
  have e := tilt_energy hu.1 (s := s) (fun x => (hu.2 x).2) hv
    (fun _ => mul_nonneg hε.1 (le_max_left ..)) hz
  exact (ENNReal.ofReal_le_ofReal e).trans (ENNReal.ofReal_add_le.trans
    (add_le_add he.le le_rfl))

/-- Every feasible pair at positive height has finite, strictly positive cost. -/
theorem Shells.plate_pos_finite (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hgap : α + β + s ≤ ‖p - q‖) :
    0 < plateValue (S.domain B n) α β s p q ∧ plateValue (S.domain B n) α β s p q ≠ ⊤ := by
  let D := S.domain B n
  obtain ⟨v, hv⟩ := (plate_feasible_iff hα hβ hs (hp.trans hb) (hq.trans hb)).mpr hgap
  have hfin := ne_of_lt ((plate_le_trial (D := D) hv).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨?_, hfin⟩
  obtain ⟨u, hu, _, _, ha, he, _⟩ := S.plate_realize hB hb hR hα hβ hs hp hq hfin
  rw [← he, ENNReal.ofReal_pos]
  by_contra! h
  have hc := D.energy_rigid hB hu h
  have hp' := mem_closedBall_zero_iff.mpr (hp.trans hb)
  have hq' := mem_closedBall_zero_iff.mpr (hq.trans hb)
  have h₁ := ha.2.1 p hp' (by simpa using hα)
  have h₂ := ha.2.2 q hq' (by simpa using hβ)
  exact hs.ne (h₂.symm.trans (((hc hq').trans (hc hp').symm).trans h₁))

end Weighted
