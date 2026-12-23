module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import GreenCompare

@[expose] public section

/-!
## Sharpness, antipodal energy, oscillation and the packing corollary

The sole analytic dependency of the results here is the same common-ball
Green statement used for the two-point comparison.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace NNReal
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B A K L h e t₀ : ℝ} {v w z : V} {f r : V → ℝ}

/-- An affine bound, quantified over all tests and both points. -/
def AffineAdmissible (b B A K : ℝ) : Prop :=
  ∀ (f : V → ℝ) (L : ℝ) (v w : V), ‖v‖ ≤ b → ‖w‖ ≤ b → 0 < L →
    (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) →
    0 < f v - f w → f v - f w < 4*L*(B-b) →
    (f v - f w)^3 ≤ (A*L + K*(f v - f w)) * dirichlet B f

theorem dirichlet_gradient (B : ℝ) (f : V → ℝ) :
    dirichlet B f = ∫ x in ball (0 : V) B, ‖gradient f x‖^2 ∂packVolume := by
  rw [packVolume, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, dirichlet]
  simp only [gradient, LinearIsometryEquiv.norm_map]

/-- Proposition 3 for the actual energy and the antipodal maximizing pair. -/
theorem antipodal_of_green (gr : RealGreen)
    (hh : 0 < h) (hhb : h ≤ b) (hB : b+h < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hz : ‖z‖ = b) (hd : 2*h ≤ dist v w) :
    dirichlet B (dipole B h v w)/3 = 8/(3*h) - 2/dist v w + regularPair B v w ∧
    dirichlet B (dipole B h v w) ≤ dirichlet B (dipole B h z (-z)) ∧
    dirichlet B (dipole B h z (-z))/3 = 8/(3*h) + offset B b := by
  have hsep : 2*h ≤ dist z (-z) := by rw [opposite_dist hz]; linarith
  have hbB : b < B := by linarith
  have huv := (gr hh (by linarith : ‖v‖ + h < B) (by linarith) hd).2.1
  have hzz := (gr hh (by rw [hz]; exact hB : ‖z‖ + h < B)
    (by rw [norm_neg, hz]; exact hB) hsep).2.1
  rw [huv, hzz, interaction_antipodal hbB hz hh hhb]
  refine ⟨?_, mul_le_mul_of_nonneg_left (interaction_le (hh.trans_le hhb) hbB hv hw hh hd)
    (by norm_num), ?_⟩
  · rw [interaction_eq hh hd]; ring
  · ring

/-- No assumed trial-family energy identity remains. -/
theorem trial_dirichlet_of_green (gr : RealGreen) (hv : ‖v‖ = b)
    (hh : 0 < h) (hhb : h ≤ b) (hB : b+h < B) :
    dirichlet B (trial B h v) = 3*h^4 * interaction B h v (-v) := by
  have hsep : 2*h ≤ dist v (-v) := by rw [opposite_dist hv]; linarith
  have hu := (gr hh (by rw [hv]; exact hB : ‖v‖ + h < B)
    (by rw [norm_neg, hv]; exact hB) hsep).2.1
  change dirichlet B (fun x => h^2 * dipole B h v (-v) x) = _
  rw [dirichlet_scaled, hu]
  ring

/-- Necessity in Theorem 1. -/
theorem sharp_of_green (gr : RealGreen) (hb : 0 < b) (hbB : b < B)
    (hu : AffineAdmissible b B A K) : 8 ≤ A ∧ (A = 8 → 3/4 * offset B b ≤ K) := by
  let v := b • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hv : ‖v‖ = b := by
    simp [v, norm_smul, Real.norm_of_nonneg hb.le]
  apply sharp_constants hb hbB hv (dirichlet B)
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hb (sub_pos.mpr hbB))] with s hs
    have hbs := lt_min_iff.mp hs.2
    exact trial_dirichlet_of_green gr hv hs.1 hbs.1.le (by linarith [hbs.2])
  · intro f L hL hl hD hsmall
    rw [hv] at hsmall
    exact hu f L v (-v) hv.le (by rw [norm_neg, hv]) hL hl hD hsmall

/-- The leading coefficient and then the first correction are sharp. -/
theorem sharp_affine_of_green (gr : RealGreen) (hb : 0 < b) (hbB : b < B) :
    AffineAdmissible b B 8 (3/4 * offset B b) ∧
    ∀ A K, AffineAdmissible b B A K → 8 ≤ A ∧ (A = 8 → 3/4 * offset B b ≤ K) :=
  ⟨fun _ _ _ _ hv hw hL hl hD hs => two_point_of_green gr hb hbB hv hw hL hl hD hs,
    fun _ _ => sharp_of_green gr hb hbB⟩

/-- The oscillation specialization on the inner closed ball. -/
theorem oscillation_of_green (gr : RealGreen) (hb : 0 < b) (hbB : b < B)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) :
    let D := sSup (f '' closedBall 0 b) - sInf (f '' closedBall 0 b)
    0 < D → D < 4*L*(B-b) →
      D^3 ≤ (8*L + 3/4 * offset B b * D) * dirichlet B f := by
  have hc : LipschitzOnWith ⟨L,hL.le⟩ f (closedBall 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [Real.dist_eq]
    exact hl x y (hx.trans hbB.le) (hy.trans hbB.le)
  have hk := isCompact_closedBall (0 : V) b
  have hn : (closedBall (0 : V) b).Nonempty := nonempty_of_mem (mem_closedBall_self hb.le)
  obtain ⟨v,hv,hv',_⟩ := hk.exists_sSup_image_eq_and_ge hn hc.continuousOn
  obtain ⟨w,hw,hw',_⟩ := hk.exists_sInf_image_eq_and_le hn hc.continuousOn
  rw [mem_closedBall, dist_zero_right] at hv hw
  dsimp only
  rw [hv', hw']
  exact two_point_of_green gr hb hbB hv hw hL hl

/-- Corollary 5 for a physical 1-Lipschitz radius. -/
theorem packing_of_green (gr : RealGreen) (hb : 0 < b) (hk : 0 ≤ offset B b)
    (ht₀ : 0 < t₀) (hte : t₀ < e) (he : e < 1) (hB : e/4 < B-b)
    (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    (∫ y, ((1-t₀)^3 - packWeight e (relativeOsc r b y)) * ((r y)⁻¹)^4 ∂packVolume) ≤
      packF b B t₀ e * ∫ z, ‖gradient (fun u => (r u)⁻¹) z‖^2 ∂packVolume :=
  packing_of_two_point (packBound_of_green gr hb (by linarith)) hb hk ht₀ hte he hB hr hr0 hi

end Neumann
