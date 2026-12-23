-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlateBase
public import WeightedTheorem

@[expose] public section

/-! # Comparison for two prescribed plates

Corollary 6 uses the full distance profiles in the Sobolev problem. Clipping
gives the lower bound on the plate cost. Continuity of the selected minimizer
recovers pointwise values even on radius-zero plates at the boundary.
-/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {D : Domain n} {B b r t α β s : ℝ}
variable {p q e : Space n} {u v : Space n → ℝ}

/-- The two collar profiles have common Lipschitz constant one. -/
def plateProfiles (α β : ℝ) (hs : 0 ≤ s) : Profiles where
  s := s
  K := 1
  L a := max 0 (s - max 0 (a - α))
  U a := min s (max 0 (a - β))
  hL := by
    apply LipschitzWith.const_max
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_sub_left]
      exact (collar_lipschitz α).dist_le_mul x y
  hU := (collar_lipschitz β).const_min s
  down := fun _ _ h => max_le_max_left _ (sub_le_sub_left
    (max_le_max_left _ (sub_le_sub_right h _)) _)
  up := fun _ _ h => min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _))
  bL := fun _ => ⟨le_max_left .., max_le hs (sub_le_self _ (le_max_left ..))⟩
  bU := fun _ => ⟨le_min hs (le_max_left ..), min_le_left ..⟩

/-- Clipping a plate test enforces both obstacles without raising the energy. -/
theorem obstacle_le_plate (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hp : ‖p‖ ≤ D.B) (hq : ‖q‖ ≤ D.B) :
    M (plateProfiles α β hs) D p q ≤ plateValue D α β s p q := by
  refine le_iInf fun u => le_iInf fun hu => ?_
  obtain ⟨v, hv, hv', he⟩ := hu.extend
  let φ : ℝ → ℝ := fun z => max 0 (min s z)
  have hφ : LipschitzWith 1 φ := (LipschitzWith.id.const_min s).const_max 0
  have hl : LipschitzWith 1 (φ ∘ v) := by simpa using hφ.comp hv
  have hf : Feasible (plateProfiles α β hs) D p q (φ ∘ v) := by
    refine .of_forall fun x hx => ?_
    have hx' := mem_closedBall_zero_iff.mpr hx.le
    have ha := (abs_sub_le_iff.mp (plate_deviation hα hp hv'.1 hv'.2.1 hx')).2
    have hb := (abs_sub_le_iff.mp (plate_deviation hβ hq hv'.1 hv'.2.2 hx')).1
    rw [sub_zero] at hb
    exact ⟨max_le_max_left _ (le_min (sub_le_self _ (le_max_left ..)) (sub_le_comm.mp ha)),
      max_le (le_min hs (le_max_left ..)) (min_le_min_left _ hb)⟩
  rw [D.energy_eq_of_eqOn he]
  exact (le_trial (h1_lipschitz D hl) hf).trans
    (ENNReal.ofReal_le_ofReal (energy_contract D.int D.nn hv hφ))

/-- Transfer an almost everywhere inequality to the closure of the open ball. -/
private theorem le_closed_ball (hB : 0 < B)
    (hu : ContinuousOn u (closedBall 0 B)) (hv : ContinuousOn v (closedBall 0 B))
    (h : ∀ᵐ x, ‖x‖ < B → u x ≤ v x) :
    ∀ x ∈ closedBall (0 : Space n) B, u x ≤ v x := by
  have ha : (fun x => max (u x) (v x)) =ᵐ[volume.restrict (ball 0 B)] v := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [h] with x hx hx' using max_eq_right (hx (mem_ball_zero_iff.mp hx'))
  have hm : ContinuousOn (fun x => max (u x) (v x)) (closedBall 0 B) := by fun_prop
  have he := Measure.eqOn_open_of_ae_eq ha isOpen_ball
    (hm.mono ball_subset_closedBall) (hv.mono ball_subset_closedBall)
  have hc := he.of_subset_closure hm hv ball_subset_closedBall
    (closure_ball (0 : Space n) hB.ne').ge
  exact fun _ hx => max_eq_right_iff.mp (hc hx)

/-- The obstacles pin the selected representative on both closed plates. -/
private theorem admissible_of_collars {hs : 0 ≤ s} (hB : 0 < D.B)
    (hu : LipschitzOnWith 1 u (closedBall 0 D.B))
    (hf : Feasible (plateProfiles α β hs) D p q u) :
    PlateAdmissible D.B α β s p q u := by
  let P := plateProfiles α β hs
  have hL : Continuous (fun x => P.L ‖x - p‖) :=
    P.hL.continuous.comp (continuous_id.sub continuous_const).norm
  have hU : Continuous (fun x => P.U ‖x - q‖) :=
    P.hU.continuous.comp (continuous_id.sub continuous_const).norm
  have hlo := le_closed_ball hB hL.continuousOn hu.continuousOn
    (hf.mono fun _ h h' => (h h').1)
  have hhi := le_closed_ball hB hu.continuousOn hU.continuousOn
    (hf.mono fun _ h h' => (h h').2)
  refine ⟨hu, ?_, ?_⟩
  · intro x hx ha
    apply le_antisymm ((hhi x hx).trans (P.bU _).2)
    simpa only [P, plateProfiles, max_eq_left (sub_nonpos.mpr ha), sub_zero,
      max_eq_right hs] using hlo x hx
  · intro x hx hb
    apply le_antisymm _ ((P.bL _).1.trans (hlo x hx))
    simpa only [P, plateProfiles, max_eq_left (sub_nonpos.mpr hb), min_eq_right hs] using hhi x hx

/-- Averaging preserves the sharp Lipschitz constant and both prescribed values. -/
private theorem plate_midpoint (hu : PlateAdmissible B α β s p q u)
    (hv : PlateAdmissible B α β s p q v) :
    PlateAdmissible B α β s p q (fun x => (u x + v x) / 2) := by
  refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro x hx y hy
    have h := (dist_add_add_le (u x) (v x) (u y) (v y)).trans
      (add_le_add (hu.1.dist_le_mul x hx y hy) (hv.1.dist_le_mul x hx y hy))
    rw [Real.dist_eq] at h
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (add_self_div_two _)
  · intro x hx h
    simp only [hu.2.1 x hx h, hv.2.1 x hx h, add_self_div_two]
  · intro x hx h
    simp only [hu.2.2 x hx h, hv.2.2 x hx h, add_self_div_two]

/-- Uniqueness among all plate minimizers, including tests without range bounds. -/
theorem plate_unique (hβ : 0 ≤ β) (hq : ‖q‖ ≤ D.B)
    (hu : PlateAdmissible D.B α β s p q u) (hv : PlateAdmissible D.B α β s p q v)
    (heu : ENNReal.ofReal (energy D.w u) = plateValue D α β s p q)
    (hev : ENNReal.ofReal (energy D.w v) = plateValue D α β s p q) :
    EqOn u v (closedBall 0 D.B) := by
  rcases le_or_gt D.B 0 with hB | hB
  · intro x hx
    have hx' := norm_le_zero_iff.mp ((mem_closedBall_zero_iff.mp hx).trans hB)
    have hq' := norm_le_zero_iff.mp (hq.trans hB)
    have h : ‖x - q‖ ≤ β := by simpa [hx', hq'] using hβ
    exact (hu.2.2 x hx h).trans (hv.2.2 x hx h).symm
  obtain ⟨f, hf, hf', huf⟩ := hu.extend
  obtain ⟨g, hg, hg', hvg⟩ := hv.extend
  rw [D.energy_eq_of_eqOn huf] at heu
  rw [D.energy_eq_of_eqOn hvg] at hev
  have hm := plate_le_trial (D := D) (plate_midpoint hf' hg')
  have hn : 0 ≤ energy D.w (fun x => (f x + g x) / 2) :=
    integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  have hd := D.midpoint_rigid hB hf hg (by
    have h₁ := (ENNReal.ofReal_le_ofReal_iff hn).mp (heu.le.trans hm)
    have h₂ := (ENNReal.ofReal_le_ofReal_iff hn).mp (hev.le.trans hm)
    exact (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (add_self_div_two _))
  have hq' := mem_closedBall_zero_iff.mpr hq
  have hq0 : ‖q - q‖ ≤ β := by simpa using hβ
  intro x hx
  rw [huf hx, hvg hx]
  apply sub_eq_zero.mp
  exact ((hd hx).trans (hd hq').symm).trans (by
    simp only [hf'.2.2 q hq' hq0, hg'.2.2 q hq' hq0, sub_zero])

variable {ι : Type} [Fintype ι] (S : Shells ι)

/-- The extended plate value agrees with the Sobolev obstacle infimum, even for
an infeasible pair. -/
theorem Shells.plate_eq_obstacle (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) :
    plateValue (S.domain B n) α β s p q = M (plateProfiles α β hs) (S.domain B n) p q := by
  refine le_antisymm ?_ (obstacle_le_plate hα hβ hs (hp.trans hb) (hq.trans hb))
  by_cases h : M (plateProfiles α β hs) (S.domain B n) p q = ⊤
  · exact h.symm ▸ le_top
  obtain ⟨u, hu, _, _, hf, he⟩ :=
    (S.selected _ hB hb hR).realize (S.le_one B) hp hq h
  have ha := admissible_of_collars hB hu.1.lipschitzOnWith hf
  exact (plate_le_trial (D := S.domain B n) ha).trans he.le

/-- An ordered global representative realizes the plate minimum. The unique
restriction to the closed ball is independent of all outside choices. -/
theorem Shells.plate_realize (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hfin : plateValue (S.domain B n) α β s p q ≠ ⊤) :
    ∃ u, LipschitzWith 1 u ∧ (∀ z, u z ∈ Icc 0 s) ∧ Aligned b p q u ∧
      PlateAdmissible B α β s p q u ∧
      ENNReal.ofReal (energy (S.domain B n).w u) = plateValue (S.domain B n) α β s p q ∧
      ∀ v, PlateAdmissible B α β s p q v →
        ENNReal.ofReal (energy (S.domain B n).w v) = plateValue (S.domain B n) α β s p q →
          EqOn v u (closedBall 0 B) := by
  have he := S.plate_eq_obstacle hB hb hR hα hβ hs.le hp hq
  rw [he] at hfin
  obtain ⟨u, hu, ho, _, hf, hE⟩ :=
    (S.selected _ hB hb hR).realize (S.le_one B) hp hq hfin
  have ha := admissible_of_collars hB hu.1.lipschitzOnWith hf
  have hm := hE.trans he.symm
  exact ⟨u, hu.1, hu.2, ho, ha, hm, fun _ hv hv' =>
    plate_unique (D := S.domain B n) hβ (hq.trans hb) hv ha hv' hm⟩

/-- Corollary 6. Both extended-real comparisons hold, feasibility has the sharp
distance threshold, and every feasible pair has a unique bounded minimizer on
the closed ball with the stated order for all aligned presentations. -/
theorem Shells.plates (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    let D := S.domain B n
    let P := plateValue D α β s
    P (r • e) ((-t) • e) ≤ P (‖p‖ • e) ((-‖q‖) • e) ∧
    P (‖p‖ • e) ((-‖q‖) • e) ≤ P p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b →
      ((∃ u, PlateAdmissible B α β s x y u) ↔ α + β + s ≤ ‖x - y‖)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → P x y ≠ ⊤ →
      ∃ u, LipschitzWith 1 u ∧ (∀ z, u z ∈ Icc 0 s) ∧ Aligned b x y u ∧
        PlateAdmissible B α β s x y u ∧ ENNReal.ofReal (energy D.w u) = P x y ∧
        ∀ v, PlateAdmissible B α β s x y v → ENNReal.ofReal (energy D.w v) = P x y →
          EqOn v u (closedBall 0 B)) := by
  obtain ⟨h₁, h₂, _⟩ := S.obstacle (plateProfiles α β hs.le) hB hb hR he hp hq hr ht
  have H {p q : Space n} := S.plate_eq_obstacle (p := p) (q := q) hB hb hR hα hβ hs.le
  have hm := H (p := ‖p‖ • e) (q := (-‖q‖) • e)
    (by simpa [norm_smul, he] using hp.trans hr) (by simpa [norm_smul, he] using hq.trans ht)
  have hrt := H (p := r • e) (q := (-t) • e)
    (by simpa [norm_smul, he, abs_of_nonneg ((norm_nonneg _).trans hp)] using hr)
    (by simpa [norm_smul, he, abs_of_nonneg ((norm_nonneg _).trans hq)] using ht)
  refine ⟨hrt.le.trans (h₁.trans hm.ge), hm.le.trans (h₂.trans (H (hp.trans hr) (hq.trans ht)).ge),
    fun _ _ hx hy => plate_feasible_iff hα hβ hs (hx.trans hb) (hy.trans hb), ?_⟩
  exact fun _ _ hx hy => S.plate_realize hB hb hR hα hβ hs hx hy

end Weighted
