-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedExterior
public import WeightedPlateBase

@[expose] public section

/-! # Two plates on the unweighted interval

The singleton orthonormal basis transports the ambient Dirichlet integral
to the real line. Jensen's inequality for the square on the gap gives the
lower bound, with equality for the linear ramp continued by constants.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

variable {B l u s r t α β : ℝ}

/-- The canonical coordinate on the one-dimensional Euclidean space. -/
def intervalAxis : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- With no confinement terms the weight is one inside the interval. -/
def intervalDomain (B : ℝ) : Domain 1 :=
  let S : Shells Empty := ⟨fun _ => 0, fun _ => 1, by simp, by simp⟩
  S.domain B 1

/-- Reparametrization by the unit axis preserves the derivative norm,
including at points of nondifferentiability. -/
private theorem interval_norm_deriv (v : Space 1 → ℝ) (x : ℝ) :
    ‖deriv (v ∘ intervalAxis) x‖ = ‖fderiv ℝ v (intervalAxis x)‖ := by
  rw [norm_deriv_eq_norm_fderiv]
  change ‖fderiv ℝ (v ∘ intervalAxis.toContinuousLinearEquiv) x‖ = _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ intervalAxis

/-- The ambient energy equals the usual integral on the open interval. -/
theorem interval_energy (B : ℝ) (v : Space 1 → ℝ) :
    energy (intervalDomain B).w v = ∫ x in Ioo (-B) B, deriv (v ∘ intervalAxis) x ^ 2 := by
  rw [energy, ← intervalAxis.measurePreserving.integral_comp
    intervalAxis.toHomeomorph.measurableEmbedding, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have h : intervalAxis x ∈ ball (0 : Space 1) B ↔ x ∈ Ioo (-B) B := by
    rw [mem_ball_zero_iff, intervalAxis.norm_map, Real.norm_eq_abs, abs_lt, mem_Ioo]
  by_cases hx : x ∈ Ioo (-B) B
  · rw [indicator_of_mem hx, ← interval_norm_deriv, Real.norm_eq_abs, sq_abs]
    simp [intervalDomain, Shells.domain, indicator_of_mem (h.mpr hx), Shells.weight, Shells.V]
  · rw [indicator_of_notMem hx]
    simp [intervalDomain, Shells.domain, indicator_of_notMem (mt h.mp hx)]

/-- An absolutely continuous rise costs at least its squared height divided
by the length of the gap. -/
private theorem gap_energy_lower {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f l u)
    (hi : IntegrableOn (fun x => deriv f x ^ 2) (Ioo l u)) :
    (f u - f l) ^ 2 / (u - l) ≤ ∫ x in Ioo l u, deriv f x ^ 2 := by
  rcases le_or_gt u l with h | h
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)).trans
      (integral_nonneg fun _ => sq_nonneg _)
  have hp : 0 < u - l := sub_pos.mpr h
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mp hf.intervalIntegrable_deriv
  have hft := hf.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo] at hft
  have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  have hj := hc.map_set_average_le (by fun_prop) isClosed_univ
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr hp).ne')
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (by simp) (hd.mono_set Ioo_subset_Ioc_self) hi
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioo, max_eq_left hp.le, hft,
    smul_eq_mul, smul_eq_mul] at hj
  field_simp at hj ⊢
  exact hj

/-- Restricting to the gap can only lower the Dirichlet integral. -/
private theorem interval_energy_lower {K : ℝ≥0} {v : Space 1 → ℝ} (hv : LipschitzWith K v)
    (hl : -B ≤ l) (hu : u ≤ B) :
    (v (intervalAxis u) - v (intervalAxis l)) ^ 2 / (u - l) ≤ energy (intervalDomain B).w v := by
  rw [interval_energy]
  have hf : LipschitzWith K (v ∘ intervalAxis) := by simpa using hv.comp intervalAxis.lipschitzWith
  have hi : IntegrableOn (fun x => deriv (v ∘ intervalAxis) x ^ 2) (Ioo (-B) B) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((measurable_deriv _).pow_const (2 : ℕ)).aestronglyMeasurable ((K : ℝ) ^ 2) ?_
    filter_upwards with x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_deriv_le_of_lipschitz (x₀ := x) hf) 2
  have hsub := Ioo_subset_Ioo hl hu
  refine (gap_energy_lower hf.lipschitzOnWith.absolutelyContinuousOnInterval
    (hi.mono_set hsub)).trans ?_
  exact setIntegral_mono_set hi (.of_forall fun x => sq_nonneg _) (.of_forall hsub)

/-- Rise linearly from zero to height `s` across the gap `(l,u)`, with
constant continuation on the two exterior rays. -/
def intervalRamp (l u s x : ℝ) : ℝ :=
  s / (u - l) * max 0 (min u x - l)

/-- The left ray lies at height zero. -/
theorem intervalRamp_left {x : ℝ} (hx : x ≤ l) :
    intervalRamp l u s x = 0 := by
  rw [intervalRamp, max_eq_left (sub_nonpos.mpr ((min_le_right u x).trans hx)), mul_zero]

/-- The right ray lies at height `s`. -/
theorem intervalRamp_right {x : ℝ} (h : l < u) (hx : u ≤ x) :
    intervalRamp l u s x = s := by
  rw [intervalRamp, min_eq_left hx, max_eq_right (sub_nonneg.mpr h.le),
    div_mul_cancel₀ _ (sub_pos.mpr h).ne']

/-- The ramp has slope `s / (u - l)` throughout the open gap. -/
theorem intervalRamp_slope {x : ℝ} (hx : x ∈ Ioo l u) :
    HasDerivAt (intervalRamp l u s) (s / (u - l)) x := by
  have hd := ((hasDerivAt_id' x).sub_const l).const_mul (s / (u - l))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalRamp, min_eq_right hy.2.le, max_eq_right (sub_nonneg.mpr hy.1.le)]

/-- The slope bound gives a global Lipschitz estimate, including across both corners. -/
theorem intervalRamp_lipschitz (hs : 0 ≤ s) (ha : s ≤ u - l) :
    LipschitzWith 1 (intervalRamp l u s) := by
  have h : s / (u - l) ≤ 1 := div_le_one_of_le₀ ha (hs.trans ha)
  have hm : LipschitzWith 1 (fun x => max 0 (min u x - l)) := by
    simpa [Function.comp_def] using (collar_lipschitz l).comp (LipschitzWith.id.const_min u)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [intervalRamp, intervalRamp, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg hs (hs.trans ha)), ← Real.dist_eq]
  exact (mul_le_of_le_one_left dist_nonneg h).trans (hm.dist_le_mul x y)

/-- Away from the two corners the derivative is supported on the gap. -/
private theorem intervalRamp_deriv_sq :
    (fun x => deriv (intervalRamp l u s) x ^ 2) =ᵐ[volume]
      (Ioo l u).indicator (fun _ => (s / (u - l)) ^ 2) := by
  have hn (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
  filter_upwards [hn l, hn u] with x hxl hxu
  rcases lt_or_gt_of_ne hxl with hl | hl
  · have hd : HasDerivAt (intervalRamp l u s) 0 x := by
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hl] with y hy using intervalRamp_left (le_of_lt hy)
    rw [hd.deriv, indicator_of_notMem (fun hy : x ∈ Ioo l u => hl.not_gt hy.1),
      zero_pow two_ne_zero]
  rcases lt_or_gt_of_ne hxu with hu | hu
  · have hx : x ∈ Ioo l u := ⟨hl, hu⟩
    rw [(intervalRamp_slope hx).deriv, indicator_of_mem hx]
  · have hd : HasDerivAt (intervalRamp l u s) 0 x := by
      apply (hasDerivAt_const x (intervalRamp l u s u)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hu] with y hy
      rw [intervalRamp, intervalRamp, min_eq_left (le_of_lt hy), min_self]
    rw [hd.deriv, indicator_of_notMem (fun hy : x ∈ Ioo l u => hu.not_gt hy.2),
      zero_pow two_ne_zero]

/-- The linear rise gives the matching upper bound, including when a corner
is an endpoint of the ambient interval. -/
theorem intervalRamp_energy (hl : -B ≤ l) (hu : u ≤ B) (h : l ≤ u) :
    energy (intervalDomain B).w (intervalRamp l u s ∘ intervalAxis.symm) = s ^ 2 / (u - l) := by
  rw [interval_energy, Function.comp_assoc, intervalAxis.symm_comp_self, Function.comp_id,
    integral_congr_ae (ae_restrict_of_ae intervalRamp_deriv_sq),
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo hl hu),
    setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr h), smul_eq_mul]
  rcases h.eq_or_lt with rfl | h
  · simp
  have hp := sub_pos.mpr h
  field_simp

/-- Distance from a center expressed as a multiple of the positive unit vector. -/
private theorem interval_axis_dist (x : Space 1) (y : ℝ) :
    ‖x - y • intervalAxis 1‖ = |intervalAxis.symm x - y| := by
  rw [← intervalAxis.symm.norm_map, map_sub, map_smul, intervalAxis.symm_apply_apply,
    smul_eq_mul, mul_one, Real.norm_eq_abs]

/-- The ramp between the two facing plate endpoints is admissible even
at the sharp feasibility threshold. -/
theorem intervalRamp_admissible (hs : 0 ≤ s) (ha : s ≤ r + t - α - β) :
    PlateAdmissible B α β s (r • intervalAxis 1) ((-t) • intervalAxis 1)
      (intervalRamp (-t + β) (r - α) s ∘ intervalAxis.symm) := by
  have ha' : s ≤ r - α - (-t + β) := by linarith only [ha]
  have hl : LipschitzWith 1 (intervalRamp (-t + β) (r - α) s ∘ intervalAxis.symm) := by
    simpa using (intervalRamp_lipschitz hs ha').comp intervalAxis.symm.lipschitzWith
  refine ⟨hl.lipschitzOnWith, ?_, ?_⟩
  · intro x _ hx
    rw [interval_axis_dist, abs_le] at hx
    rcases hs.eq_or_lt with rfl | hs
    · simp [intervalRamp]
    exact intervalRamp_right (sub_pos.mp (hs.trans_le ha')) (by linarith only [hx.1])
  · intro x _ hx
    rw [interval_axis_dist, abs_le] at hx
    exact intervalRamp_left (by linarith only [hx.2])

/-- Exact cost for centers `r` and `-t` on the canonical unit axis.
The facing endpoints may be on the boundary or belong to radius-zero plates.
A zero-length gap forces zero height, and Lean evaluates `0 / 0` as zero. -/
theorem interval_plate_value (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hr : r ≤ B) (ht : t ≤ B) (ha : s ≤ r + t - α - β) :
    plateValue (intervalDomain B) α β s (r • intervalAxis 1) ((-t) • intervalAxis 1) =
      ENNReal.ofReal (s ^ 2 / (r + t - α - β)) := by
  have hl : -B ≤ -t + β := by linarith only [ht, hβ]
  have hu : r - α ≤ B := by linarith only [hr, hα]
  have he : r + t - α - β = r - α - (-t + β) := by ring
  have h := sub_nonneg.mp ((hs.trans ha).trans_eq he)
  rw [he]
  refine le_antisymm ?_ (le_iInf fun v => le_iInf fun hv => ?_)
  · rw [← intervalRamp_energy hl hu h]
    exact plate_le_trial (intervalRamp_admissible hs ha)
  obtain ⟨w, hw, hw', hvw⟩ := hv.extend
  have hb (x : ℝ) (hx : -B ≤ x) (hx' : x ≤ B) : intervalAxis x ∈ closedBall (0 : Space 1) B := by
    rw [mem_closedBall_zero_iff, intervalAxis.norm_map, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hx, hx'⟩
  have hright := hw'.2.1 _ (hb _ (hl.trans h) hu) (by
    rw [interval_axis_dist, intervalAxis.symm_apply_apply, abs_le]
    constructor <;> linarith only [hα])
  have hleft := hw'.2.2 _ (hb _ hl (h.trans hu)) (by
    rw [interval_axis_dist, intervalAxis.symm_apply_apply, abs_le]
    constructor <;> linarith only [hβ])
  rw [(intervalDomain B).energy_eq_of_eqOn hvw]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hright, hleft, sub_zero] using interval_energy_lower hw hl hu

/-- Increasing the gap strictly decreases the cost at positive height.
A strict outward displacement of either center within the closed ball suffices. -/
theorem interval_plate_strict {r' t' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (hr : r ≤ B) (ht : t ≤ B) (hr' : r' ≤ B) (ht' : t' ≤ B)
    (ha : s ≤ r + t - α - β) (h : r + t < r' + t') :
    plateValue (intervalDomain B) α β s (r' • intervalAxis 1) ((-t') • intervalAxis 1) <
      plateValue (intervalDomain B) α β s (r • intervalAxis 1) ((-t) • intervalAxis 1) := by
  have hg := sub_lt_sub_right (sub_lt_sub_right h α) β
  have hp := hs.trans_le ha
  rw [interval_plate_value hα hβ hs.le hr ht ha,
    interval_plate_value hα hβ hs.le hr' ht' (ha.trans hg.le),
    ENNReal.ofReal_lt_ofReal_iff (div_pos (sq_pos_of_pos hs) hp)]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hs) hp hg

end Weighted
