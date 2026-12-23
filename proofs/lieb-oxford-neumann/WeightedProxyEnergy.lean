-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTilt

@[expose] public section

/-! # A shrinking plate for the point constraint -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {n : ℕ} {p q : Space n} {D : Domain n} {u v : Space n → ℝ}
variable {s β ε x : ℝ}

/-- At every radius the tilted lower profile is at most the point cone. -/
private theorem proxy_cone (hx : 0 ≤ x) (hxs : x ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (a : ℝ) (ha : 0 ≤ a) :
    (tiltProfiles x β ε hx (sub_nonneg.mpr hxs) hε).L a ≤
      (plateProfiles 0 β ((hx.trans hxs))).L a := by
  simp only [tiltProfiles, plateProfiles, sub_zero, max_eq_right ha]
  rcases le_total x a with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero,
      max_eq_right (sub_nonneg.mpr h), sub_sub_sub_cancel_right]
  rw [max_eq_left (sub_nonpos.mpr h), sub_zero, max_eq_right (sub_nonneg.mpr hxs),
    max_eq_right (sub_nonneg.mpr h)]
  refine le_trans ?_ (le_max_right ..)
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) hε.2]

/-- The clipped point competitor obeys both tilted obstacles. -/
private theorem proxy_clip (hx : 0 ≤ x) (hxs : x ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hf : Feasible (plateProfiles 0 β (hx.trans hxs)) D p q u) :
    Feasible (tiltProfiles x β ε hx (sub_nonneg.mpr hxs) hε) D p q
      (fun y => min (s - x + ε * x) (u y)) := by
  filter_upwards [hf] with y hy
  intro h
  exact ⟨le_min ((tiltProfiles x β ε hx (sub_nonneg.mpr hxs) hε).bL _).2
      ((proxy_cone hx hxs hε β _ (norm_nonneg _)).trans (hy h).1),
    le_min (min_le_left ..) ((min_le_right ..).trans ((hy h).2.trans (min_le_right ..)))⟩

/-- The additional cost of raising a unit Lipschitz function inside a ball is
at most the volume of that ball when the raised function still has slope one. -/
private theorem raise_energy (hw : ∀ y, D.w y ≤ 1) (hx : 0 < x)
    (hu : LipschitzWith 1 u) (hv : LipschitzWith 1 v) (hl : ∀ y, u y ≤ v y)
    (he : ∀ y, ‖y‖ < D.B → x ≤ ‖y - p‖ → v y = u y) :
    energy D.w v ≤ energy D.w u + volume.real (ball (0 : Space n) 1) * x ^ n := by
  have hvol : ∫ y, (ball p x).indicator (fun _ => (1 : ℝ)) y =
      volume.real (ball (0 : Space n) 1) * x ^ n := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.addHaar_ball_of_pos volume p hx, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
    rfl
  have hi : Integrable ((ball p x).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  unfold energy
  rw [← hvol, ← integral_add (energy_int D.int hu) hi]
  apply integral_mono_ae (energy_int D.int hv) ((energy_int D.int hu).add hi)
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt] with y h₁ h₂
  rw [Pi.add_apply]
  by_cases h : y ∈ ball p x
  · rw [indicator_of_mem h]
    have hg : ‖fderiv ℝ v y‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hv
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (D.nn y) (sq_nonneg _)))
    simpa using mul_le_mul (hw y) (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      (sq_nonneg _) zero_le_one
  rw [indicator_of_notMem h, add_zero]
  rcases le_or_gt D.B ‖y‖ with hy|hy
  · simp [D.off y hy]
  have hy' := he y hy (by simpa [mem_ball, dist_eq_norm] using h)
  have hmin : IsLocalMin (v - u) y := .of_forall fun z => by
    simpa only [Pi.sub_apply, hy', sub_self, sub_nonneg] using hl z
  have hzero := hmin.fderiv_eq_zero
  rw [fderiv_sub h₂ h₁, sub_eq_zero] at hzero
  rw [hzero]

private theorem restore_point (hw : ∀ y, D.w y ≤ 1) (hx : 0 < x) (hxs : x < s)
    (hβ : 0 ≤ β) (hp : ‖p‖ ≤ D.B) (hq : ‖q‖ ≤ D.B)
    (hu : LipschitzWith 1 u) (hf : PlateAdmissible D.B x β (s - x) p q u) :
    plateValue D 0 β s p q ≤
      ENNReal.ofReal (energy D.w u + volume.real (ball (0 : Space n) 1) * x ^ n) := by
  let v := fun y => max (u y) (s - ‖y - p‖)
  have hg : LipschitzWith 1 (fun y => s - ‖y - p‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_sub_left]
    simpa only [dist_eq_norm] using (LipschitzWith.dist_left p).dist_le_mul y z
  have hv : LipschitzWith 1 v := by simpa only [max_self] using hu.max hg
  have hfar (y : Space n) (hy : y ∈ closedBall 0 D.B) (hy' : x ≤ ‖y - p‖) : v y = u y := by
    apply max_eq_left
    have hdev := plate_deviation hx.le hp hf.1 hf.2.1 hy
    rw [max_eq_right (sub_nonneg.mpr hy')] at hdev
    linarith only [(abs_le.mp hdev).1]
  have ha : PlateAdmissible D.B 0 β s p q v := by
    refine ⟨hv.lipschitzOnWith, ?_, ?_⟩
    · intro y hy hy'
      have h₁ := hf.2.1 y hy (hy'.trans hx.le)
      simp only [v, h₁, le_antisymm hy' (norm_nonneg _), sub_zero,
        max_eq_right (sub_le_self _ hx.le)]
    intro y hy hy'
    have hsep := hf.separation hx.le hβ (sub_pos.mpr hxs) hp hq
    have ht := norm_sub_le_norm_sub_add_norm_sub p y q
    rw [norm_sub_rev p y] at ht
    exact (hfar y hy (by linarith only [hsep, ht, hy', hxs])).trans (hf.2.2 y hy hy')
  have hcost := raise_energy (D := D) (p := p) hw hx hu hv (fun _ => le_max_left ..)
    (fun y hy => hfar y (mem_closedBall_zero_iff.mpr hy.le))
  exact (plate_le_trial ha).trans (ENNReal.ofReal_le_ofReal hcost)

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ}

/-- The proxy costs no more than the point problem. -/
theorem Shells.proxy_upper (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hβ : 0 ≤ β) (hx : 0 ≤ x) (hxs : x ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) :
    M (tiltProfiles x β ε hx (sub_nonneg.mpr hxs) hε) (S.domain B n) p q ≤
      plateValue (S.domain B n) 0 β s p q := by
  rw [S.plate_eq_obstacle hB hb hR le_rfl hβ (hx.trans hxs) hp hq]
  let P := plateProfiles 0 β (hx.trans hxs)
  let D := S.domain B n
  by_cases h : M P D p q = ⊤
  · exact h.symm ▸ le_top
  obtain ⟨u, hu, _, _, hf, he⟩ :=
    (S.selected P hB hb hR).realize (S.le_one B) hp hq h
  have hφ : LipschitzWith 1 (fun a : ℝ => min (s - x + ε * x) a) :=
    LipschitzWith.id.const_min _
  exact (le_trial (h1_lipschitz D (hu.1.const_min _)) (proxy_clip hx hxs hε hf)).trans
    ((ENNReal.ofReal_le_ofReal (energy_contract D.int D.nn hu.1 hφ)).trans he.le)

/-- Restoring the point value from a plate of radius x and height s − x
changes the trial only on the ball of radius x. -/
theorem Shells.proxy_lower (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hβ : 0 ≤ β) (hx : 0 < x) (hxs : x < s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) :
    plateValue (S.domain B n) 0 β s p q ≤
      M (tiltProfiles x β ε hx.le (sub_pos.mpr hxs).le hε) (S.domain B n) p q +
        ENNReal.ofReal (volume.real (ball (0 : Space n) 1) * x ^ n) := by
  let D := S.domain B n
  have htilt := S.plate_le_tilt hB hb hR hx.le hβ (sub_pos.mpr hxs).le hε hp hq
  refine le_trans ?_ (add_le_add htilt le_rfl)
  by_cases h : plateValue D x β (s - x) p q = ⊤
  · rw [h, top_add]
    exact le_top
  obtain ⟨u, hu, _, _, hf, he, _⟩ :=
    S.plate_realize hB hb hR hx.le hβ (sub_pos.mpr hxs) hp hq h
  have hcost := restore_point (D := D) (S.le_one B) hx hxs hβ (hp.trans hb) (hq.trans hb) hu hf
  exact hcost.trans (ENNReal.ofReal_add_le.trans (add_le_add he.le le_rfl))

end Weighted
