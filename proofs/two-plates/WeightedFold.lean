-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Equality in the polarization of two plates

For centers of equal norm, a single mirror sends the low center to the antipode
of the high center. Keeping the actual pair of function values on each orbit
allows one to study the equality case.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {p q x j : Space n} {u : Space n → ℝ} {α β s b B : ℝ}

/-- The mirror exchanges the low center with the antipode of the high one. -/
theorem mirror_add_eq_neg (heq : ‖p‖ = ‖q‖) : mirror (p + q) q = -p := by
  rw [show p + q = q - -p by rw [sub_neg_eq_add, add_comm]]
  exact Submodule.reflection_sub (by rw [norm_neg, heq])

/-- The larger value lies on the positive side, including ties on the plane. -/
theorem polarize_order (hx : 0 ≤ ⟪x, j⟫_ℝ) :
    polarize j u (mirror j x) ≤ polarize j u x := by
  rw [polarize_pos hx, polarize_neg (show ⟪mirror j x, j⟫_ℝ ≤ 0 by
    rw [mirror_inner]; exact neg_nonpos.mpr hx), mirror_square]
  exact (min_le_right ..).trans (le_max_left ..)

private theorem mirror_in_ball (j : Space n) (hx : x ∈ closedBall 0 B) :
    mirror j x ∈ closedBall 0 B := by
  rwa [mem_closedBall_zero_iff, (mirror j).norm_map, ← mem_closedBall_zero_iff]

private theorem polarize_bounds (j : Space n) (hs : ∀ z, u z ∈ Icc 0 s) (x : Space n) :
    polarize j u x ∈ Icc 0 s := by
  rcases polarize_pair j u x with h | h <;> rw [h.1] <;> exact hs _

private theorem polarize_high (hu : PlateAdmissible B α β s p q u)
    (hs : ∀ z, u z ∈ Icc 0 s) (hp : 0 ≤ ⟪p, j⟫_ℝ) (hx : x ∈ closedBall 0 B)
    (ha : ‖x - p‖ ≤ α) : polarize j u x = s := by
  have he := hu.2.1 x hx ha
  rcases le_total 0 ⟪x, j⟫_ℝ with h | h
  · rw [polarize_pos h, he, max_eq_left (hs _).2]
  have hm : 0 ≤ ⟪mirror j x, j⟫_ℝ := by rw [mirror_inner]; exact neg_nonneg.mpr h
  have hd := mirror_dist hp hm
  rw [mirror_square] at hd
  rw [polarize_neg h, he, hu.2.1 _ (mirror_in_ball j hx) (hd.trans ha), min_self]

private theorem polarize_low (hu : PlateAdmissible B α β s p q u)
    (hs : ∀ z, u z ∈ Icc 0 s) (hq : 0 ≤ ⟪q, j⟫_ℝ) (hx : x ∈ closedBall 0 B)
    (ha : ‖x - mirror j q‖ ≤ β) : polarize j u x = 0 := by
  have hd : ‖mirror j x - q‖ ≤ β := by
    rw [← (mirror j).norm_map (mirror j x - q), map_sub, mirror_square]
    exact ha
  have he := hu.2.2 _ (mirror_in_ball j hx) hd
  rcases le_total 0 ⟪x, j⟫_ℝ with h | h
  · rw [polarize_pos h, he, hu.2.2 x hx ((mirror_dist hq h).trans hd), max_self]
  rw [polarize_neg h, he, min_eq_right (hs _).1]

private theorem polarize_plate (hu : LipschitzWith 1 u) (hs : ∀ z, u z ∈ Icc 0 s)
    (ha : PlateAdmissible B α β s p q u) (heq : ‖p‖ = ‖q‖) :
    PlateAdmissible B α β s p (-p) (polarize (p + q) u) := by
  have h := (abs_le.mp (abs_real_inner_le_norm p q)).1
  have hp : 0 ≤ ⟪p, p + q⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, heq, sq]
    rw [heq] at h
    exact neg_le_iff_add_nonneg'.mp h
  have hq : 0 ≤ ⟪q, p + q⟫_ℝ := by
    apply neg_nonpos.mp
    rw [← mirror_inner, mirror_add_eq_neg heq, inner_neg_left]
    exact neg_nonpos.mpr hp
  refine ⟨(polarize_lip hu _).lipschitzOnWith,
    fun _ hx hd => polarize_high ha hs hp hx hd, ?_⟩
  intro y hy hd
  exact polarize_low ha hs hq hy (by rw [mirror_add_eq_neg heq]; exact hd)

private theorem plate_collars {D : Domain n} {hs : 0 ≤ s}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : ‖p‖ ≤ D.B) (hq : ‖q‖ ≤ D.B)
    (hr : ∀ z, u z ∈ Icc 0 s) (hu : PlateAdmissible D.B α β s p q u) :
    Feasible (plateProfiles α β hs) D p q u := by
  refine .of_forall fun x hx => ?_
  have hx' := mem_closedBall_zero_iff.mpr hx.le
  have ha := (abs_sub_le_iff.mp (plate_deviation hα hp hu.1 hu.2.1 hx')).2
  have hb := (abs_sub_le_iff.mp (plate_deviation hβ hq hu.1 hu.2.2 hx')).1
  rw [sub_zero] at hb
  exact ⟨max_le (hr x).1 (sub_le_comm.mp ha), le_min (hr x).2 hb⟩

variable {ι : Type} [Fintype ι] (S : Shells ι)

/-- If folding cannot reduce the finite plate value, the polarized trial
attains the full Sobolev minimum at the aligned centers. -/
theorem Shells.fold_minimizer (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s) (hp : ‖p‖ = b) (hq : ‖q‖ = b)
    (hf : plateValue (S.domain B n) α β s p q ≠ ⊤)
    (hm : plateValue (S.domain B n) α β s p q ≤ plateValue (S.domain B n) α β s p (-p)) :
    ∃ u, LipschitzWith 1 u ∧ (∀ z, u z ∈ Icc 0 s) ∧ PlateAdmissible B α β s p q u ∧
      let v := polarize (p + q) u
      LipschitzWith 1 v ∧ (∀ z, v z ∈ Icc 0 s) ∧ PlateAdmissible B α β s p (-p) v ∧
      Minimizes (plateProfiles α β hs.le) (S.domain B n) p (-p) v (fderiv ℝ v) := by
  obtain ⟨u, hu, hr, _, ha, he, _⟩ := S.plate_realize hB hb hR hα hβ hs hp.le hq.le hf
  let D := S.domain B n
  let v := polarize (p + q) u
  have hv : LipschitzWith 1 v := polarize_lip hu _
  have hv' := polarize_plate hu hr ha (hp.trans hq.symm)
  have hvr := polarize_bounds (p + q) hr
  have hp' : ‖-p‖ ≤ b := (norm_neg p).le.trans hp.le
  have hw (x y : Space n) (h : ‖x‖ = ‖y‖) : D.w x = D.w y :=
    le_antisymm (D.anti y x h.ge) (D.anti x y h.le)
  refine ⟨u, hu, hr, ha, hv, hvr, hv', h1_lipschitz D hv,
    plate_collars hα hβ (hp.le.trans hb) (hp'.trans hb) hvr hv', ?_⟩
  change ENNReal.ofReal (energy D.w v) = _
  rw [← S.plate_eq_obstacle hB hb hR hα hβ hs.le hp.le hp']
  refine le_antisymm ?_ (plate_le_trial hv')
  exact (congrArg ENNReal.ofReal (polarize_energy D.int hw hu _)).le.trans (he.le.trans hm)

end Weighted
