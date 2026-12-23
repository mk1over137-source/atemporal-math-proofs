module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Calibration
public import MeanBase

@[expose] public section

/-!
# A matched radial test for the dipole estimate

Inside the core we use a power profile. The exterior formula has the same
value and first derivative at the joining radius. The divergence identity
is used away from the origin and the joining sphere.
-/

open Metric Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {h L : ℝ} {x a : V} {n : ℕ}

/-- Radial coefficient of the potential with matching at the core radius. -/
def fluxP (n : ℕ) (h L t : ℝ) :=
  h^3 / (max h t)^3 + 2*h^3/L^3 +
    3/((n:ℝ)+2) * (1 - (min h t / h)^(n+2))

/-- Radial factor in the gradient correction. -/
def fluxS (n : ℕ) (h t : ℝ) :=
  3*h^3/(max h t)^5 * (min h t / h)^n

/-- Potential obtained by multiplying the radial profile by a linear function. -/
def testPotential (n : ℕ) (h L : ℝ) (a y : V) := fluxP n h L ‖y‖ * ⟪a,y⟫
/-- Gradient field of the matched potential away from the exceptional sets. -/
def testVector (n : ℕ) (h L : ℝ) (a y : V) :=
  fluxP n h L ‖y‖ • a - (fluxS n h ‖y‖ * ⟪a,y⟫) • y
/-- Volume source inside the core, extended by zero outside. -/
def testDensity (n : ℕ) (h : ℝ) (a y : V) :=
  if ‖y‖ < h then ((n:ℝ)+5)*fluxS n h ‖y‖ * ⟪a,y⟫ else 0

private theorem radial_jet {t : ℝ} (hh : 0 < h) (ht : 0 < t) (ht' : t ≠ h) :
    HasDerivAt (fluxP n h L) (-t*fluxS n h t) t ∧
    HasDerivAt (fluxS n h) ((if t < h then (n:ℝ) else -5)*fluxS n h t/t) t := by
  have d := hasDerivAt_id' t
  rcases ht'.lt_or_gt with hl|hl
  · have dp := (((((d.div_const h).pow (n+2)).const_sub 1).const_mul
      (3/((n:ℝ)+2))).const_add (h^3/h^3 + 2*h^3/L^3))
    have ds := ((d.div_const h).pow n).const_mul (3*h^3/h^5)
    constructor
    · convert! dp.congr_of_eventuallyEq (f₁ := fluxP n h L) ?_ using 1
      · simp only [fluxS, max_eq_left hl.le, min_eq_right hl.le, Nat.cast_add,
          Nat.cast_ofNat, show n+2-1 = n+1 by omega, pow_succ]
        field_simp
      · filter_upwards [gt_mem_nhds hl] with z hz
        simp [fluxP, max_eq_left (le_of_lt hz), min_eq_right (le_of_lt hz)]
    · convert! ds.congr_of_eventuallyEq (f₁ := fluxS n h) ?_ using 1
      · simp only [ite_eq_left hl, fluxS, max_eq_left hl.le, min_eq_right hl.le]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_sub_one, pow_succ]
          field_simp
      · filter_upwards [gt_mem_nhds hl] with z hz
        simp [fluxS, max_eq_left (le_of_lt hz), min_eq_right (le_of_lt hz)]
  · have dp := ((hasDerivAt_const t (h^3)).div (d.pow 3) (by simp [ht.ne'])).add_const (2*h^3/L^3)
    have ds := (hasDerivAt_const t (3*h^3)).div (d.pow 5) (by simp [ht.ne'])
    constructor
    · convert! dp.congr_of_eventuallyEq (f₁ := fluxP n h L) ?_ using 1
      · simp [fluxS,max_eq_right hl.le,min_eq_left hl.le,hh.ne']
        field_simp
      · filter_upwards [lt_mem_nhds hl] with z hz
        simp [fluxP, max_eq_right (le_of_lt hz), min_eq_left (le_of_lt hz),hh.ne']
    · convert! ds.congr_of_eventuallyEq (f₁ := fluxS n h) ?_ using 1
      · simp [fluxS,max_eq_right hl.le,min_eq_left hl.le,hl.not_gt,hh.ne']
        field_simp
      · filter_upwards [lt_mem_nhds hl] with z hz
        simp [fluxS, max_eq_right (le_of_lt hz), min_eq_left (le_of_lt hz),hh.ne']

private theorem flux_identity (x : V) : fluxDiv (fun y => y) x = 3 := by
  unfold fluxDiv
  rw [fderiv_fun_id]
  simp

/-- Gradient and negative divergence identities off the origin and joining sphere. -/
theorem test_jet (hh : 0 < h) (hx : x ≠ 0) (he : ‖x‖ ≠ h) :
    HasGradientAt (testPotential n h L a) (testVector n h L a x) x ∧
    DifferentiableAt ℝ (testVector n h L a) x ∧
    fluxDiv (testVector n h L a) x = -testDensity n h a x := by
  have hp := norm_pos_iff.mpr hx
  have hn := (dist_gradient hx).hasFDerivAt
  simp only [sub_zero] at hn
  obtain ⟨hd,hs⟩ := radial_jet (L := L) (n := n) hh hp he
  have hf := hd.comp_hasFDerivAt x hn
  have hg := hs.comp_hasFDerivAt x hn
  have ha : HasFDerivAt (fun y => ⟪a,y⟫) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
  have hu := hg.mul ha
  have hc : DifferentiableAt ℝ (fun _ : V => a) x := differentiableAt_const a
  have hj := hf.differentiableAt.smul hc
  have hk := hu.differentiableAt.smul (differentiableAt_id (𝕜 := ℝ) (x := x))
  refine ⟨?_, hj.sub hk, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    convert! hf.mul ha using 1
    ext z
    simp [testVector]
    field_simp
    ring
  · unfold testVector
    erw [Neumann.Mean.sub_div hj hk, fluxDiv_smul hf.differentiableAt hc,
      fluxDiv_smul hu.differentiableAt differentiableAt_id, hf.fderiv, hu.fderiv]
    have hz : fluxDiv (fun _ : V => a) x = 0 := by simp [fluxDiv]
    erw [hz, flux_identity]
    simp only [Function.comp_apply, smul_apply, add_apply, Pi.mul_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm x a, id_eq]
    unfold testDensity
    split <;> field_simp <;> (try simp only [real_inner_comm x a]) <;> ring


/-- The field is tangent to the outer sphere, where the potential is linear. -/
theorem test_tangent (n : ℕ) (hh : 0 < h) (hl : h < L) (a : V)
    (hx : ‖x‖ = L) : ⟪x,testVector n h L a x⟫ = 0 ∧
    testPotential n h L a x = (3*h^3/L^3)*⟪a,x⟫ := by
  have hp := hh.trans hl
  simp only [testVector,testPotential,fluxP,fluxS,inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,real_inner_comm x a,hx,
    min_eq_left hl.le,max_eq_right hl.le,div_self hh.ne',one_pow]
  constructor <;> field_simp <;> ring

/-- Both test functions are Lipschitz on the closed outer ball. -/
theorem test_lipschitz (n : ℕ) (a : V) (hh : 0 < h) (hl : h < L) :
    (∃ K : ℝ≥0, LipschitzOnWith K (testVector n h L a) (closedBall 0 L)) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K (testPotential n h L a) (closedBall 0 L)) := by
  let T := closedBall (0:V) L ×ˢ (Icc (0:ℝ) h ×ˢ Icc h L)
  let P := fun z : V × ℝ × ℝ => h^3/z.2.2^3+2*h^3/L^3+
    3/((n:ℝ)+2)*(1-(z.2.1/h)^(n+2))
  let S := fun z : V × ℝ × ℝ => 3*h^3/z.2.2^5*(z.2.1/h)^n
  let Φ := fun z : V × ℝ × ℝ =>
    (P z • a - (S z*innerSL ℝ a z.1) • z.1, P z * innerSL ℝ a z.1)
  have hd : ContDiffOn ℝ 1 Φ T := by
    intro z hz
    have hn : z.2.2 ≠ 0 := (hh.trans_le hz.2.2.1).ne'
    have hP : ContDiffAt ℝ 1 P z := by unfold P; fun_prop (disch := positivity)
    have hS : ContDiffAt ℝ 1 S z := by unfold S; fun_prop (disch := positivity)
    have hΦ : ContDiffAt ℝ 1 Φ z := by unfold Φ; fun_prop
    exact hΦ.contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall ..).prod ((convex_Icc ..).prod (convex_Icc ..)))
    ((isCompact_closedBall ..).prod (isCompact_Icc.prod isCompact_Icc))
  have hmap : MapsTo (fun y : V => (y,min h ‖y‖,max h ‖y‖)) (closedBall 0 L) T := by
    intro y hy
    exact ⟨hy, ⟨le_min hh.le (norm_nonneg _),min_le_left ..⟩, le_max_left ..,
      max_le hl.le (mem_closedBall_zero_iff.mp hy)⟩
  have hj := hK.comp (LipschitzWith.id.prodMk
    ((lipschitzWith_one_norm.const_min h).prodMk
      (lipschitzWith_one_norm.const_max h))).lipschitzOnWith hmap
  exact ⟨⟨_, LipschitzWith.prod_fst.comp_lipschitzOnWith hj⟩,
    ⟨_,LipschitzWith.prod_snd.comp_lipschitzOnWith hj⟩⟩

/-- The field and potential are continuous across the joining sphere. -/
theorem test_continuous (n : ℕ) (a : V) (hh : 0 < h) (L : ℝ) :
    Continuous (testVector n h L a) ∧ Continuous (testPotential n h L a) := by
  have h0 (x : V) : max h ‖x‖ ≠ 0 := (hh.trans_le (le_max_left _ _)).ne'
  unfold testVector testPotential fluxP fluxS
  constructor <;> fun_prop (disch := intro z; exact pow_ne_zero _ (h0 z))

/-- The source integrates against any function continuous on the closed core. -/
theorem density_integrable {g : V → ℝ} (n : ℕ) (a : V) (hh : 0 < h)
    (hg : ContinuousOn g (closedBall 0 h)) :
    Integrable (fun x => testDensity n h a x * g x) := by
  let j := fun x : V => ((n:ℝ)+5)*fluxS n h ‖x‖ * ⟪a,x⟫ * g x
  have hs : Continuous (fun x : V => fluxS n h ‖x‖) := by
    unfold fluxS
    fun_prop (disch := intro z; exact pow_ne_zero _ (hh.trans_le (le_max_left _ _)).ne')
  have hc : ContinuousOn j (closedBall 0 h) := by unfold j; fun_prop
  have he : (fun x => testDensity n h a x * g x) = (ball 0 h).indicator j := by
    ext x
    simp only [testDensity, indicator, mem_ball_zero_iff, j]
    split <;> simp
  rw [he, integrable_indicator_iff measurableSet_ball]
  exact (hc.integrableOn_compact (isCompact_closedBall ..)).mono_set ball_subset_closedBall

end Neumann
