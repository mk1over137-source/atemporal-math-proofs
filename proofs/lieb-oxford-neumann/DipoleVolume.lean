module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Dipole
public import DipolePatch

@[expose] public section

/-!
# Volume energy of the linear dipole patch

We use the product decomposition of Lebesgue measure to pass from the
angular and radial energy to the Euclidean Dirichlet integral. The two
interfaces of the compactly supported profile are null sets.
-/

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)

private theorem surface_mass : Measure.real σ univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 by norm_num)]
  ring

/-- Normalized volume in polar coordinates, with the angular measure averaged. -/
theorem packVolume_polar {f : V → ℝ} (hf : Integrable f) :
    (∫ x, f x ∂packVolume) =
      ∫ t in Ioi (0 : ℝ), 3*t^2 * (⨍ ω : Ω, f (t • ω.val) ∂σ) := by
  let g := fun p : Ω × Ioi (0:ℝ) => f (p.2.val • p.1.val)
  have hm := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have hc : g ∘ homeomorphUnitSphereProd V =
      f ∘ (Subtype.val : ({(0:V)}ᶜ : Set V) → V) := by
    ext x
    change f (((homeomorphUnitSphereProd V).symm ((homeomorphUnitSphereProd V) x)).val) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hi : Integrable g (Measure.prod σ (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) := by
    rw [← hm.integrable_comp_emb (Homeomorph.measurableEmbedding _), hc,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  have hvol : (∫ x, f x) =
      ∫ t : Ioi (0:ℝ), (∫ ω : Ω, f (t.val • ω.val) ∂σ) ∂Measure.volumeIoiPow 2 := by
    have he := hm.integral_comp (Homeomorph.measurableEmbedding _) g
    simp only [show ∀ x, g ((homeomorphUnitSphereProd V) x) = f x.val from fun x => congrFun hc x] at he
    rw [integral_subtype_comap (measurableSet_singleton _).compl f,
      restrict_compl_singleton, integral_prod_symm g hi] at he
    simpa only [g,finrank_euclideanSpace_fin, show (3:ℕ)-1 = 2 by norm_num] using he
  unfold packVolume
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity), hvol]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun t : ℝ =>
      Real.toNNReal (t^2) • (∫ ω : Ω, f (t • ω.val) ∂σ), ← integral_const_mul]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), average_eq, surface_mass,
      smul_eq_mul]
    ring
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

variable {R L K c r h B : ℝ}

private def ann (R L : ℝ) := (fun x : V => ‖x‖) ⁻¹' Ioc R L
private theorem ann_meas (R L : ℝ) : MeasurableSet (ann R L) :=
  measurableSet_Ioc.preimage continuous_norm.measurable

private theorem exterior_smooth (a : V) {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (outerDipole a K c) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hnorm : ContDiffAt ℝ 1 (fun y : V => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hinner : ContDiffAt ℝ 1 (fun y : V => ⟪a,y⟫) x :=
    (InnerProductSpace.toDual ℝ V a).contDiff.contDiffAt
  unfold outerDipole
  fun_prop (disch := positivity)

private theorem ann_integrable (a : V) (hR : 0 < R) :
    Integrable ((ann R L).indicator (fun x => ‖gradient (outerDipole a K c) x‖^2)) := by
  let S : Set V := closedBall 0 L ∩ {x | R ≤ ‖x‖}
  have hc : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  rw [integrable_indicator_iff (ann_meas R L)]
  apply IntegrableOn.mono_set (t := S)
  · apply ContinuousOn.integrableOn_compact hc
    intro x hx
    have hn := norm_pos_iff.mp (hR.trans_le hx.2)
    have hd := (exterior_smooth (K := K) (c := c) a hn).continuousAt_fderiv (by norm_num)
    simp only [gradient, LinearIsometryEquiv.norm_map]
    exact (hd.norm.pow 2).continuousWithinAt
  · intro x hx
    exact ⟨mem_closedBall_zero_iff.mpr hx.2,hx.1.le⟩

/-- The exterior term in the radial formula is the Euclidean annular energy. -/
theorem dipoleCost_volume (a : V) (hR : 0 < R) (hRL : R < L) (K c : ℝ) :
    R^3*‖a‖^2 + (∫ x in (fun x : V => ‖x‖) ⁻¹' Ioc R L,
      ‖gradient (outerDipole a K c) x‖^2 ∂packVolume) = dipoleCost a R L K c := by
  let F := fun x => ‖gradient (outerDipole a K c) x‖^2
  have hf := ann_integrable (L := L) (K := K) (c := c) a hR
  have hs : Ioi 0 ∩ Ioc R L = Ioc R L := inter_eq_right.mpr (fun _ ht => hR.trans ht.1)
  unfold dipoleCost
  congr 1
  change (∫ x in ann R L, F x ∂packVolume) = _
  rw [← integral_indicator (ann_meas R L), packVolume_polar hf, intervalIntegral.integral_of_le hRL.le]
  let G := fun t : ℝ => 3*t^2 * (⨍ ω : Ω, F (t • ω.val) ∂σ)
  refine Eq.trans ?_ (show (∫ t in Ioi (0:ℝ), (Ioc R L).indicator G t) = _ from ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hmem (ω : Ω) : t • ω.val ∈ ann R L ↔ t ∈ Ioc R L := by
      simp only [ann, mem_preimage, norm_smul, Real.norm_of_nonneg (le_of_lt ht),
        mem_sphere_zero_iff_norm.mp ω.2, mul_one]
    by_cases ht' : t ∈ Ioc R L
    · simp [indicator, hmem, ht', G, F]
    · simp [indicator, hmem, ht']
  · rw [setIntegral_indicator measurableSet_Ioc, hs]

private def core (r h : ℝ) (a : V) (x : V) :=
  (ball (0 : V) (r*h)).indicator (fun _ => ‖a‖^2) x

private def fieldNorm (r L h : ℝ) (a : V) (x : V) :=
  let R := r*h
  let D := L*h
  let K := R^3*D^3/(D^3-R^3)
  core r h a x +
    (ann R D).indicator (fun y => ‖gradient (outerDipole a K (-1/D^3)) y‖^2) x

private theorem fieldNorm_energy (a : V) (hr : 1 < r) (hrL : r < L) (hh : 0 < h) :
    (∫ x, fieldNorm r L h a x ∂packVolume) =
      3*((r*h)^3*(L*h)^3/((L*h)^3-(r*h)^3))*‖a‖^2 := by
  have hr0 : 0 < r := by linarith
  have hR := mul_pos hr0 hh
  have hD := mul_lt_mul_of_pos_right hrL hh
  let K := (r*h)^3*(L*h)^3/((L*h)^3-(r*h)^3)
  let c := -1/(L*h)^3
  have hi : Integrable (core r h a) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hj := ann_integrable (L := L*h) (K := K) (c := c) a hR
  have hcore : (∫ x, core r h a x ∂packVolume) = (r*h)^3*‖a‖^2 := by
    rw [packVolume, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    unfold core
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    field_simp
  unfold fieldNorm
  dsimp only
  rw [integral_add (μ := packVolume) (hi.smul_measure ENNReal.ofReal_ne_top) (hj.smul_measure ENNReal.ofReal_ne_top),
    hcore, integral_indicator (ann_meas _ _)]
  exact (dipoleCost_volume a hR hD K c).trans (dipole_dirichlet a hR hD).2.2

private theorem middle_gate (hr : 1 < r) (hrL : r < L) (hh : 0 < h) {t : ℝ}
    (ht : r*h < t) (hu : t < L*h) :
    dipoleGate r L (t/h) = ((r*h)^3*(L*h)^3/((L*h)^3-(r*h)^3)) *
      (1/t^3 + -1/(L*h)^3) := by
  have hr0 : 0 < r := by linarith
  have hL := hr0.trans hrL
  have ht0 := (mul_pos hr0 hh).trans ht
  have hp : 0 ≤ 1/(t/h)^3 - 1/L^3 := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ (by positivity) ((div_lt_iff₀ hh).mpr hu).le _))
  rw [dipoleGate, max_eq_right ((lt_div_iff₀ hh).mpr ht).le,
    max_eq_right (div_nonneg hp (dipoleGate_denom hr hrL).le)]
  have hpos : 0 < L^3-r^3 := sub_pos.mpr (pow_lt_pow_left₀ hrL hr0.le (by norm_num))
  have hpos' : 0 < (L*h)^3-(r*h)^3 :=
    sub_pos.mpr (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hrL hh)
      (mul_pos hr0 hh).le (by norm_num))
  have hd := dipoleGate_denom hr hrL
  field_simp
  ring

private def linearCut (r L h : ℝ) (a : V) (x : V) := dipoleGate r L (‖x‖/h) * ⟪a,x⟫

private theorem cut_zero (a : V) (hr : 1 < r) (hrL : r < L) (hh : 0 < h) {x : V}
    (hx : L*h < ‖x‖) : fderiv ℝ (linearCut r L h a) x = 0 := by
  have he : linearCut r L h a =ᶠ[𝓝 x] Function.const V (0:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
    rw [linearCut, dipoleGate_zero hr hrL ((le_div_iff₀ hh).mpr (le_of_lt hy)), zero_mul]
    rfl
  rw [he.fderiv_eq, fderiv_const]
  rfl

private theorem cut_norm (a : V) (hr : 1 < r) (hrL : r < L) (hh : 0 < h) :
    (fun x => ‖fderiv ℝ (linearCut r L h a) x‖^2) =ᵐ[volume] fieldNorm r L h a := by
  filter_upwards [off_sphere 0 (r*h), off_sphere 0 (L*h)] with x hx hy
  rw [sub_zero] at hx hy
  rcases hx.lt_or_gt with h₁ | h₁
  · have he : linearCut r L h a =ᶠ[𝓝 x] (InnerProductSpace.toDual ℝ V a) := by
      filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds h₁)] with y ht
      rw [linearCut, dipoleGate_one hr hrL ((div_le_iff₀ hh).mpr (le_of_lt ht)), one_mul]
      rfl
    simp only [he.fderiv_eq, ContinuousLinearMap.fderiv, LinearIsometryEquiv.norm_map,
      fieldNorm, core, indicator_of_mem (mem_ball_zero_iff.mpr h₁),
      indicator_of_notMem (show x ∉ ann (r*h) (L*h) from fun hx => h₁.not_ge hx.1.le), add_zero]
  rcases hy.lt_or_gt with hu | hu
  · let R := r * h
    let D := L * h
    let K := R^3*D^3/(D^3-R^3)
    have he : linearCut r L h a =ᶠ[𝓝 x] outerDipole a K (-1/D^3) := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds h₁ hu)] with y ht
      rw [linearCut, middle_gate hr hrL hh ht.1 ht.2]
      rfl
    simp only [he.fderiv_eq, fieldNorm, core,
      indicator_of_notMem (show x ∉ ball (0:V) R from fun hx => h₁.not_ge (mem_ball_zero_iff.mp hx).le),
      indicator_of_mem (show x ∈ ann R D from ⟨h₁,hu.le⟩), zero_add, gradient,
      LinearIsometryEquiv.norm_map, K, R, D]
  · simp only [cut_zero a hr hrL hh hu, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, fieldNorm, core,
      indicator_of_notMem (show x ∉ ball (0:V) (r*h) from fun hx => h₁.not_ge (mem_ball_zero_iff.mp hx).le),
      indicator_of_notMem (show x ∉ ann (r*h) (L*h) from fun hx => hu.not_ge hx.2), add_zero]

private theorem patch_eq_cut (v : V) (A : V →L[ℝ] ℝ) :
    dipolePatchCore h r L v A =
      fun x => linearCut r L h ((-h^2) • (InnerProductSpace.toDual ℝ V).symm A) (x-v) := by
  ext x
  rw [dipolePatchCore, linearCut, dist_eq_norm, real_inner_smul_left,
    ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply, map_sub]
  ring

/-- Exact full-volume energy for the patch of a linear background. -/
theorem dipolePatchCore_volume (v : V) (A : V →L[ℝ] ℝ) (hr : 1 < r) (hrL : r < L)
    (hh : 0 < h) :
    (∫ x, ‖fderiv ℝ (dipolePatchCore h r L v A) x‖^2 ∂packVolume) =
      3*(r^3*L^3/(L^3-r^3))*‖A‖^2*h^7 := by
  let a := (-h^2) • (InnerProductSpace.toDual ℝ V).symm A
  have he : (∫ x, ‖fderiv ℝ (dipolePatchCore h r L v A) x‖^2 ∂packVolume) =
      ∫ x, fieldNorm r L h a x ∂packVolume := by
    rw [patch_eq_cut v A]
    simp only [fderiv_comp_sub]
    unfold packVolume
    rw [integral_smul_measure, integral_smul_measure,
      integral_sub_right_eq_self (fun x => ‖fderiv ℝ (linearCut r L h a) x‖^2) v,
      integral_congr_ae (cut_norm a hr hrL hh)]
  rw [he, fieldNorm_energy a hr hrL hh]
  have han : ‖a‖ = h^2 * ‖A‖ := by
    unfold a
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
      LinearIsometryEquiv.norm_map]
  rw [han, mul_pow r, mul_pow L, ← sub_mul, mul_assoc (r^3)]
  have hr0 : 0 < r := by linarith
  have hpos : 0 < L^3-r^3 := sub_pos.mpr (pow_lt_pow_left₀ hrL hr0.le (by norm_num))
  field_simp

/-- Equivalent formula in the ball when it contains the entire patch. -/
theorem dipolePatchCore_dirichlet (v : V) (A : V →L[ℝ] ℝ) (hr : 1 < r)
    (hrL : r < L) (hh : 0 < h) (hb : ‖v‖ + L*h < B) :
    dirichlet B (dipolePatchCore h r L v A) =
      3*(r^3*L^3/(L^3-r^3))*‖A‖^2*h^7 := by
  have hs : Function.support (fun x => ‖fderiv ℝ (dipolePatchCore h r L v A) x‖^2) ⊆
      ball 0 B := by
    intro x hx
    by_contra hbad
    have hfar : L*h < ‖x-v‖ := by
      have hn := norm_sub_norm_le x v
      rw [mem_ball_zero_iff, not_lt] at hbad
      linarith
    apply hx
    simp [patch_eq_cut, fderiv_comp_sub, cut_zero _ hr hrL hh hfar]
  rw [dirichlet, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => not_not.mp (fun hn => hx (hs hn))),
    ← dipolePatchCore_volume v A hr hrL hh, packVolume,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

end Neumann
