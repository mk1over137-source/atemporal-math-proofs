module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.MeasureTheory.Function.L2Space
public import RealGreen
public import Packing
public import Optimize
public import Extremal

@[expose] public section

/-!
## From the Neumann identities to the actual ball inequalities

The L² vectors here are the gradients of the given test and the explicit
smeared potential on the three-dimensional ball with normalized volume.
The argument applies to Lipschitz restrictions, independently of values
outside the closed ball.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace NNReal
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {B b t L h : ℝ} {v w : V} {f g : V → ℝ}

theorem ball_gradient_memLp {K : ℝ≥0} (hl : LipschitzOnWith K f (closedBall 0 B)) :
    MemLp (gradient f) 2 (packVolume.restrict (ball 0 B)) := by
  have : IsFiniteMeasure (packVolume.restrict (ball 0 B)) := by
    apply isFiniteMeasure_restrict.mpr
    rw [packVolume, smul_apply, smul_eq_mul]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  have hg : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  apply MemLp.of_bound hg.aestronglyMeasurable (K : ℝ)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hl

theorem ball_gradient_pairing
    (hf : MemLp (gradient f) 2 (packVolume.restrict (ball 0 B)))
    (hg : MemLp (gradient g) 2 (packVolume.restrict (ball 0 B))) :
    ⟪hf.toLp (gradient f), hg.toLp (gradient g)⟫_ℝ = pairing B f g := by
  rw [L2.inner_def]
  calc
    _ = ∫ x in ball (0 : V) B, ⟪gradient f x, gradient g x⟫_ℝ ∂packVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
      change ⟪hf.toLp _ x, hg.toLp _ x⟫_ℝ = _
      rw [hfx, hgx]
    _ = _ := by
      rw [pairing, packVolume, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem ball_gradient_energy
    (hf : MemLp (gradient f) 2 (packVolume.restrict (ball 0 B))) :
    ‖hf.toLp (gradient f)‖^2 = dirichlet B f := by
  rw [← real_inner_self_eq_norm_sq, ball_gradient_pairing hf hf, pairing, dirichlet]
  simp only [real_inner_self_eq_norm_sq, gradient, LinearIsometryEquiv.norm_map]

theorem dirichlet_scaled (B c : ℝ) (f : V → ℝ) :
    dirichlet B (fun x => c * f x) = c^2 * dirichlet B f := by
  change dirichlet B (c • f) = _
  unfold dirichlet
  simp only [fderiv_const_smul_field, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, integral_const_mul]
  ring

/-- The variable-radius estimate used for both the affine and optimized bounds. -/
theorem scaled_comparison_of_green (gr : RealGreen)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w)
    (ht : 0 < t) (ht' : t < 2) (hs : t * ((f v - f w)/(4*L)) < B-b) :
    (f v - f w)^3 ≤ radiusCost L (offset B b) (f v - f w) t * dirichlet B f := by
  let r := t * ((f v - f w)/(4*L))
  have hr : 0 < r := by unfold r; positivity
  have hscale : 4*L*r = t*(f v - f w) := by unfold r; field_simp
  have hd := (le_abs_self _).trans (hl v w (hv.trans hbB.le) (hw.trans hbB.le))
  have hsep : 2*r ≤ dist v w := by
    apply le_of_mul_le_mul_left _ hL
    linarith [mul_lt_mul_of_pos_right ht' hD]
  change r < B-b at hs
  obtain ⟨⟨K, hU⟩, he, hp⟩ := gr hr (by linarith : ‖v‖ + r < B) (by linarith) hsep
  have hf : LipschitzOnWith ⟨L, hL.le⟩ f (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [Real.dist_eq]
    exact hl x y hx hy
  have mu := ball_gradient_memLp hU
  have mg := ball_gradient_memLp hf
  have hu : ‖mu.toLp _‖^2 ≤ 8/r + 3 * offset B b := by
    rw [ball_gradient_energy, he]
    calc
      _ ≤ 3 * (8/(3*r) + offset B b) :=
        mul_le_mul_of_nonneg_left (interaction_le hb hbB hv hw hr hsep) (by norm_num)
      _ = _ := by field_simp
  have ha : f v - f w - 4*L*r/3 ≤ pairing B (dipole B r v w) f / 3 := by
    linarith only [hp f L hL hl]
  rw [← ball_gradient_energy mg]
  exact variable_two_point_energy (mu.toLp _) (mg.toLp _) hD hr ht ht' hscale ha
    (by rw [ball_gradient_pairing]; ring) hu

/-- The inequality in Theorem 1. -/
theorem two_point_of_green (gr : RealGreen)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    (f v - f w)^3 ≤ (8*L + 3/4 * offset B b * (f v - f w)) * dirichlet B f := by
  rw [← radiusCost_at_one]
  apply scaled_comparison_of_green gr hb hbB hv hw hL hl hD (by norm_num) (by norm_num)
  rw [one_mul, div_lt_iff₀ (by positivity), mul_comm (B-b)]
  exact hs

/-- Section 5 uses a globally Lipschitz test restricted to this ball. -/
theorem packBound_of_green (gr : RealGreen) (hb : 0 < b) (hbB : b < B) : PackBound b B := by
  intro f L v w hl hL hv hw hD hs
  exact two_point_of_green gr hb hbB hv hw hL (fun x y _ _ => hl x y) hD hs

/-- The improved finite-gap bound, Corollary 4. -/
theorem optimized_of_green (gr : RealGreen)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    let z := optScale L (offset B b) (f v - f w)
    (f v - f w)^3 ≤ 16*L/(z^2 * (3-z)) * dirichlet B f ∧
    (offset B b ≠ 0 → 16*L/(z^2 * (3-z)) < 8*L + 3/4 * offset B b * (f v - f w)) := by
  have hd := (le_abs_self _).trans (hl v w (hv.trans hbB.le) (hw.trans hbB.le))
  have hd' : dist v w ≤ 2*b := by rw [dist_eq_norm]; linarith [norm_sub_le v w]
  have hbound : f v - f w ≤ 2*b*L := by
    linarith only [hd, mul_le_mul_of_nonneg_left hd' hL.le]
  have hsmall : (f v - f w)/(4*L) < B-b := by
    rw [div_lt_iff₀ (by positivity), mul_comm (B-b)]
    exact hs
  have hk := offset_gap_lower hb hbB hD hbound
  obtain ⟨hz,hz',hstat⟩ := optScale_spec hL hk
  have hs' := optScale_support hb hbB hL hD hbound hsmall
  dsimp only
  rw [← radiusCost_optimized hz hz' hstat]
  exact ⟨scaled_comparison_of_green gr hb hbB hv hw hL hl hD hz hz' hs',
    fun hQ => radiusCost_strict hL hk (mul_ne_zero hQ hD.ne')⟩

end Neumann
