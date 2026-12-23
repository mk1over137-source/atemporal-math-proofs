-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedModel
public import WeightedLsc

@[expose] public section

/-! # Rigidity of weighted Dirichlet minimizers

The strict convexity argument follows Mohan Kolli's Neumann companion
`antipodal/PoleRigid.lean`. Here the parallelogram law is applied to the
derivatives. The subdivision estimate in `WeightedLsc` works in every direction
and gives a translation estimate controlled by the weighted energy.
-/

noncomputable section

namespace Weighted

open Filter Set MeasureTheory Metric
open scoped Topology NNReal InnerProductSpace

variable {n : ℕ} {J K : ℝ≥0} {u v w : Space n → ℝ} {D : Domain n}

private theorem dual_parallelogram (f g : Space n →L[ℝ] ℝ) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 = 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  let e := (InnerProductSpace.toDual ℝ (Space n)).symm
  simpa only [← map_add, ← map_sub, e.norm_map] using parallelogram_law_with_norm ℝ (e f) (e g)

/-- Weighted midpoint identity with the full difference on the left. -/
theorem energy_midpoint (hi : Integrable w) (hu : LipschitzWith J u) (hv : LipschitzWith K v) :
    4 * energy w (fun x => (u x + v x) / 2) + energy w (u - v) =
      2 * (energy w u + energy w v) := by
  have hm : energy w (fun x => (u x + v x) / 2) = energy w (u + v) / 4 := by
    unfold energy
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [show (fun y => (u y + v y) / 2) = (2 : ℝ)⁻¹ • (u + v) by
      ext y
      simp [div_eq_inv_mul], fderiv_const_smul_field, Pi.smul_apply, norm_smul]
    norm_num
    ring
  rw [hm, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  unfold energy
  rw [← integral_add (energy_int (f := u + v) hi (hu.add hv))
    (energy_int (f := u - v) hi (hu.sub hv)),
    ← integral_add (energy_int hi hu) (energy_int hi hv), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu.ae_differentiableAt, hv.ae_differentiableAt] with x hu' hv'
  rw [fderiv_add hu' hv', fderiv_sub hu' hv', ← mul_add, dual_parallelogram]
  ring

private def direction (D : Domain n) (u : Space n → ℝ) (a : Space n) (t : ℝ) (x : Space n) :=
  min (D.w x) (D.w (x + t • a)) * ((u (x + t • a) - u x) / t) ^ 2

private theorem direction_nn (D : Domain n) (u : Space n → ℝ) (a : Space n) (t : ℝ)
    (x : Space n) : 0 ≤ direction D u a t x :=
  mul_nonneg (le_min (D.nn _) (D.nn _)) (sq_nonneg _)

private theorem direction_bound (D : Domain n) (hu : LipschitzWith K u)
    (a : Space n) {t : ℝ} (ht : 0 < t) (x : Space n) :
    ‖direction D u a t x‖ ≤ D.w x * ((K : ℝ) * ‖a‖) ^ 2 := by
  have h := hu.dist_le_mul (x + t • a) x
  rw [Real.dist_eq, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le] at h
  have hd : |(u (x + t • a) - u x) / t| ≤ K * ‖a‖ := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_right_comm, mul_assoc]
    exact h
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  rw [Real.norm_of_nonneg (direction_nn ..)]
  exact mul_le_mul (min_le_left ..) hs (sq_nonneg _) (D.nn x)

private theorem direction_int (D : Domain n) (hu : LipschitzWith K u)
    (a : Space n) {t : ℝ} (ht : 0 < t) : Integrable (direction D u a t) := by
  have hc : Continuous (fun x => ((u (x + t • a) - u x) / t) ^ 2) := by
    have := hu.continuous
    fun_prop
  refine (D.int.mul_const _).mono' ?_ (.of_forall (direction_bound D hu a ht))
  exact (D.int.inf (D.int.comp_add_right (t • a))).1.mul hc.aestronglyMeasurable

private theorem direction_step (D : Domain n) (hu : LipschitzWith K u)
    (a : Space n) {t : ℝ} (ht : 0 < t) :
    (∫ x, direction D u a (t + t) x) ≤ ∫ x, direction D u a t x := by
  let v := t • a
  have hi := direction_int D hu a ht
  have hj := hi.comp_add_right v
  have he (x : Space n) : direction D u a (t + t) x ≤
      (direction D u a t x + direction D u a t (x + v)) / 2 := by
    have hm := midpoint_weight D.anti x v
    unfold direction v
    rw [add_smul, add_assoc x]
    exact split_square (le_min (D.nn _) (D.nn _)) (le_min (min_le_left ..) hm)
      (le_min hm (min_le_right ..)) _ _ _ _
  have h := integral_mono (direction_int D hu a (add_pos ht ht)) ((hi.add hj).div_const 2) he
  rw [integral_div, integral_add' hi hj, integral_add_right_eq_self, add_self_div_two] at h
  exact h

private theorem direction_tendsto (D : Domain n) (a : Space n) {x : Space n}
    (hd : DifferentiableAt ℝ u x) :
    Tendsto (fun k : ℕ => direction D u a ((2 : ℝ)⁻¹ ^ k) x) atTop
      (𝓝 (D.w x * (fderiv ℝ u x a) ^ 2)) := by
  let t := fun k : ℕ => (2 : ℝ)⁻¹ ^ k
  have hs : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm : Tendsto (fun k => min (D.w x) (D.w (x + t k • a))) atTop (𝓝 (D.w x)) := by
    rcases lt_or_ge ‖x‖ D.B with hx | hx
    · have hv : Tendsto (fun k => x + t k • a) atTop (𝓝 x) := by
        simpa using (hs.smul_const a).const_add x
      simpa only [min_self, Function.comp_def] using
        (tendsto_const_nhds (x := D.w x)).min ((D.cont x hx).tendsto.comp hv)
    · simp only [D.off x hx, min_eq_left (D.nn _)]
      exact tendsto_const_nhds
  have hs' : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, .of_forall fun k => ?_⟩
    exact (show 0 < t k by unfold t; positivity).ne'
  have h := (hd.hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero.comp hs'
  simpa only [direction, t, Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hm.mul (h.pow 2)

/-- Any displacement is allowed. The smaller endpoint weight removes edges
that leave the ball, and controls the entire segment between interior endpoints. -/
theorem Domain.translation_energy (D : Domain n) (hu : LipschitzWith K u) (a : Space n) :
    (∫ x, min (D.w x) (D.w (x + a)) * (u (x + a) - u x) ^ 2) ≤
      energy D.w u * ‖a‖ ^ 2 := by
  let t := fun k : ℕ => (2 : ℝ)⁻¹ ^ k
  have ht (k) : 0 < t k := by unfold t; positivity
  let F := fun k => ∫ x, direction D u a (t k) x
  have hm : Monotone F := by
    apply monotone_nat_of_le_succ
    intro k
    have hk : t k = t (k + 1) + t (k + 1) := by unfold t; rw [pow_succ]; ring
    unfold F
    rw [hk]
    exact direction_step D hu a (ht _)
  let f := fun x => D.w x * (fderiv ℝ u x a) ^ 2
  have hl : Tendsto F atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => D.w x * ((K : ℝ) * ‖a‖) ^ 2)
      (fun k => (direction_int D hu a (ht k)).1) (D.int.mul_const _)
      (fun k => .of_forall (direction_bound D hu a (ht k)))
    filter_upwards [hu.ae_differentiableAt] with x hd
    exact direction_tendsto D a hd
  have h₀ := hm.ge_of_tendsto hl 0
  simp only [F, t, pow_zero, direction, one_smul, div_one] at h₀
  refine h₀.trans ?_
  unfold energy
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (D.nn x) (sq_nonneg _))
    ((energy_int D.int hu).mul_const _)
  filter_upwards with x
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (D.nn x)
  rw [sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (fderiv ℝ u x).le_opNorm a

private theorem translation_zero (hu : LipschitzWith K u) (he : energy D.w u ≤ 0)
    (a : Space n) : ∀ᵐ x, ‖x‖ < D.B → ‖x + a‖ < D.B → u (x + a) = u x := by
  have hi := direction_int D hu a (show (0 : ℝ) < 1 by norm_num)
  have hn := direction_nn D u a 1
  have h := D.translation_energy hu a
  have h₀ : (∫ x, direction D u a 1 x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    simpa only [direction, one_smul, div_one] using
      (h.trans (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h₀] with x hx ha hb
  simp only [direction, one_smul, div_one, Pi.zero_apply] at hx
  have hpos := lt_min (D.pos x ha) (D.pos _ hb)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hpos.ne'))

/-- Zero weighted energy forces constancy up to the boundary. -/
theorem Domain.energy_rigid (hB : 0 < D.B) (hu : LipschitzWith K u)
    (he : energy D.w u ≤ 0) : EqOn u (fun _ => u 0) (closedBall 0 D.B) := by
  rw [← closure_ball (0 : Space n) hB.ne']
  refine EqOn.closure ?_ hu.continuous continuous_const
  intro a ha
  let S := {x : Space n | ‖x‖ < D.B ∧ ‖x + a‖ < D.B}
  have hs : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
  have hx : (fun x => u (x + a)) =ᵐ[volume.restrict S] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hs.measurableSet]
    filter_upwards [translation_zero hu he a] with x h hx
    exact h hx.1 hx.2
  have h0 : (0 : Space n) ∈ S := by
    simp only [S, mem_ofPred_eq, norm_zero, zero_add]
    exact ⟨hB, mem_ball_zero_iff.mp ha⟩
  simpa only [zero_add] using Measure.eqOn_open_of_ae_eq hx hs
    (hu.continuous.comp (continuous_id.add continuous_const)).continuousOn
    hu.continuous.continuousOn h0

/-- If the midpoint cannot improve the mean energy, the difference is constant
on the closed ball. The two Lipschitz bounds can be arbitrary and independent. -/
theorem Domain.midpoint_rigid (hB : 0 < D.B) (hu : LipschitzWith J u)
    (hv : LipschitzWith K v)
    (he : (energy D.w u + energy D.w v) / 2 ≤ energy D.w (fun x => (u x + v x) / 2)) :
    EqOn (fun x => u x - v x) (fun _ => u 0 - v 0) (closedBall 0 D.B) := by
  apply D.energy_rigid hB (u := u - v) (hu.sub hv)
  linarith only [energy_midpoint D.int hu hv, he]

/-- The midpoint of two Lipschitz trials remains Lipschitz. -/
theorem midpoint_lipschitz (hu : LipschitzWith J u) (hv : LipschitzWith K v) :
    LipschitzWith (J + K) (fun x => (u x + v x) / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (hu.add hv).dist_le_mul x y
  rw [Real.dist_eq] at h
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans h

/-- At fixed obstacles, equality of minimal costs forces identical gradients
in the sense that the two functions differ by one constant on the whole closed ball. -/
theorem Domain.minimizers_rigid (hB : 0 < D.B) {L U : Space n → ℝ}
    (hu : LipschitzWith J u) (hv : LipschitzWith K v)
    (bu : ∀ x, ‖x‖ < D.B → L x ≤ u x ∧ u x ≤ U x)
    (bv : ∀ x, ‖x‖ < D.B → L x ≤ v x ∧ v x ≤ U x)
    (hmin : ∀ (A : ℝ≥0) (f : Space n → ℝ), LipschitzWith A f →
      (∀ x, ‖x‖ < D.B → L x ≤ f x ∧ f x ≤ U x) → energy D.w u ≤ energy D.w f)
    (he : energy D.w v ≤ energy D.w u) :
    EqOn (fun x => u x - v x) (fun _ => u 0 - v 0) (closedBall 0 D.B) := by
  apply D.midpoint_rigid hB hu hv
  let m := fun x => (u x + v x) / 2
  have hm : LipschitzWith (J + K) m := midpoint_lipschitz hu hv
  have bm (x) (hx : ‖x‖ < D.B) : L x ≤ m x ∧ m x ≤ U x := by
    unfold m
    constructor <;> linarith only [(bu x hx).1, (bu x hx).2, (bv x hx).1, (bv x hx).2]
  exact (show (energy D.w u + energy D.w v) / 2 ≤ energy D.w u by linarith only [he]).trans
    (hmin _ _ hm bm)

variable {f : ℕ → Space n → ℝ}

private theorem direction_ae (a : Space n)
    (ht : ∀ᵐ x ∂volume.restrict (ball 0 D.B), Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    ∀ᵐ x, Tendsto (fun j => direction D (f j) a 1 x) atTop (𝓝 (direction D u a 1 x)) := by
  rw [ae_restrict_iff' measurableSet_ball] at ht
  filter_upwards [ht, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae ht]
    with x hx hy
  simp only [direction, one_smul, div_one]
  rcases lt_or_ge ‖x‖ D.B with h | h
  · rcases lt_or_ge ‖x + a‖ D.B with h' | h'
    · exact Tendsto.const_mul _ (((hy (mem_ball_zero_iff.mpr h')).sub
        (hx (mem_ball_zero_iff.mpr h))).pow 2)
    · simp [D.off _ h', min_eq_right (D.nn x)]
  · simp [D.off _ h, min_eq_left (D.nn _)]

private theorem translation_zero_limit (a : Space n) (hf : ∀ j, ∃ K, LipschitzWith K (f j))
    (ht : ∀ᵐ x ∂volume.restrict (ball 0 D.B), Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (he : Tendsto (fun j => energy D.w (f j)) atTop (𝓝 0)) :
    ∀ᵐ x, ‖x‖ < D.B → ‖x + a‖ < D.B → u (x + a) = u x := by
  choose K hK using hf
  let F := fun (v : Space n → ℝ) x => min (direction D v a 1 x) (D.w x)
  have hn (v x) : 0 ≤ F v x := le_min (direction_nn ..) (D.nn x)
  have hb (v) : ∀ᵐ x, ‖F v x‖ ≤ D.w x := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (hn v x)]
    exact min_le_right ..
  have hi (j) : Integrable (direction D (f j) a 1) :=
    direction_int D (hK j) a (by norm_num)
  have hj (j) : Integrable (F (f j)) := (hi j).inf D.int
  have ha : ∀ᵐ x, Tendsto (fun j => F (f j) x) atTop (𝓝 (F u x)) := by
    filter_upwards [direction_ae a ht] with x hx
    exact hx.min tendsto_const_nhds
  have hm (j) := (hj j).aestronglyMeasurable
  have hl := tendsto_integral_of_dominated_convergence D.w hm D.int (fun j => hb (f j)) ha
  have hz : (∫ x, F u x) = 0 := by
    apply le_antisymm _ (integral_nonneg (hn u))
    have he' := he.mul_const (‖a‖ ^ 2)
    rw [zero_mul] at he'
    apply le_of_tendsto_of_tendsto' hl he'
    intro j
    refine (integral_mono (hj j) (hi j) fun _ => min_le_left ..).trans ?_
    simpa only [direction, one_smul, div_one] using D.translation_energy (hK j) a
  have hu := D.int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ha) (hb u)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (hn u) hu).mp hz] with x hx h₁ h₂
  by_contra h
  have hpos : 0 < F u x := by
    refine lt_min ?_ (D.pos x h₁)
    simp only [direction, one_smul, div_one]
    exact mul_pos (lt_min (D.pos _ h₁) (D.pos _ h₂)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  exact hpos.ne' hx

private theorem ae_const_of_translation (hu : Measurable u)
    (ht : ∀ a, ∀ᵐ x, ‖x‖ < D.B → ‖x + a‖ < D.B → u (x + a) = u x) :
    ∃ c : ℝ, ∀ᵐ x, ‖x‖ < D.B → u x = c := by
  rcases lt_or_ge 0 D.B with hB | hB
  · have h : ∀ᵐ x, ∀ᵐ a, ‖x‖ < D.B → ‖x + a‖ < D.B → u (x + a) = u x := by
      refine (Measure.ae_ae_comm ?_).mp (.of_forall ht)
      exact (measurableSet_lt measurable_snd.norm measurable_const).imp
        ((measurableSet_lt (measurable_snd.add measurable_fst).norm measurable_const).imp
          (measurableSet_eq_fun (hu.comp (measurable_snd.add measurable_fst))
            (hu.comp measurable_snd)))
    have : (ae (volume.restrict (ball (0 : Space n) D.B))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 hB).ne')
    obtain ⟨x, hx, hx'⟩ := ((ae_restrict_of_ae h).and
      (ae_restrict_mem (measurableSet_ball (x := (0 : Space n)) (ε := D.B)))).exists
    refine ⟨u x, ?_⟩
    filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hx]
      with y hy
    simpa only [add_sub_cancel] using hy (mem_ball_zero_iff.mp hx')
  · exact ⟨0, .of_forall fun x hx => ((hB.trans (norm_nonneg x)).not_gt hx).elim⟩

/-- Weighted L² convergence gives almost everywhere convergence on the open ball
along a subsequence, even if there is no given uniform lower bound on the weight. -/
theorem Domain.weighted_subseq (hi : ∀ j, Integrable (fun x => D.w x * (f j x - u x) ^ 2))
    (ht : Tendsto (fun j => ∫ x, D.w x * (f j x - u x) ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (ball 0 D.B), Tendsto (fun j => f (φ j) x) atTop (𝓝 (u x)) := by
  let d := fun j x => D.w x * (f j x - u x) ^ 2
  have hn (j x) : 0 ≤ d j x := mul_nonneg (D.nn x) (sq_nonneg _)
  have h₁ (j) : eLpNorm (d j) 1 volume = ENNReal.ofReal (∫ x, d j x) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable (d j) volume from (hi j).1),
      ofReal_integral_eq_lintegral_ofReal (μ := volume)
        (show Integrable (d j) from hi j) (.of_forall (hn j))]
    simp_rw [Real.eNorm_of_nonneg (hn j _)]
  have hm : TendstoInMeasure volume d atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simp only [sub_zero]
    change Tendsto (fun j => eLpNorm (d j) 1 volume) atTop (𝓝 0)
    simp_rw [h₁]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨φ, hφ, ha⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ, hφ, (ae_restrict_iff' measurableSet_ball).mpr ?_⟩
  filter_upwards [ha] with x hx hx'
  have hp := (D.pos x (mem_ball_zero_iff.mp hx')).ne'
  have h : Tendsto (fun j => (f (φ j) x - u x) ^ 2) atTop (𝓝 0) := by
    simpa only [d, Pi.zero_apply, mul_div_cancel_left₀ _ hp, zero_div] using hx.div_const (D.w x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using h.sqrt

/-- Rigidity for the L² relaxation. The Lipschitz bounds of the approximants
can diverge and the limit is not assumed continuous. -/
theorem Domain.relaxed_rigid (hf : ∀ j, ∃ K, LipschitzWith K (f j))
    (hi : ∀ j, Integrable (fun x => D.w x * (f j x - u x) ^ 2))
    (ht : Tendsto (fun j => ∫ x, D.w x * (f j x - u x) ^ 2) atTop (𝓝 0))
    (he : Tendsto (fun j => energy D.w (f j)) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x, ‖x‖ < D.B → u x = c := by
  obtain ⟨φ, hφ, ha⟩ := D.weighted_subseq hi ht
  have hm : AEStronglyMeasurable u (volume.restrict (ball 0 D.B)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop _ ha
    intro j
    obtain ⟨K, hK⟩ := hf (φ j)
    exact hK.continuous.aestronglyMeasurable
  have ha' : ∀ᵐ x ∂volume.restrict (ball 0 D.B),
      Tendsto (fun j => f (φ j) x) atTop (𝓝 (hm.mk u x)) := by
    filter_upwards [ha, hm.ae_eq_mk] with x hx hx' using hx' ▸ hx
  obtain ⟨c, hc⟩ := ae_const_of_translation hm.stronglyMeasurable_mk.measurable
    (fun a => translation_zero_limit a (f := f ∘ φ) (fun j => hf _) ha'
      (he.comp hφ.tendsto_atTop))
  refine ⟨c, ?_⟩
  filter_upwards [hc, (ae_restrict_iff' measurableSet_ball).mp hm.ae_eq_mk] with x hx hx' h
  exact (hx' (mem_ball_zero_iff.mpr h)).trans (hx h)

end Weighted
