module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Antipodal

@[expose] public section

/-!
# A spherical shell around either moving center

The shell lies outside both closed inner balls and strictly inside the
outer ball. Its two axis endpoints remain on the same segments as those
of the corresponding inner sphere. The cosine of the polar angle and
the radius give a fixed rectangle of integration.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ
variable {B r t δ R c z a b σ τ : ℝ} {x : H}
namespace MeridianData
variable (D : MeridianData B r t δ)

/-- A continuously differentiable, autonomous energy law on the two
gradient components. Only its value and gradient on the solution enter
the first variation. -/
structure Mechanics where
  /-- Energy as a function of the radial and axial gradient components. -/
  G : H → ℝ
  smooth : ContDiff ℝ 1 G
  hU : ContinuousOn D.U (meridianSet B r t δ)
  hW : ContinuousOn D.W (meridianSet B r t δ)
  base : ∀ x ∈ meridianSet B r t δ, G (D.U x,D.W x) = D.F x
  slope : ∀ x ∈ meridianSet B r t δ, ∀ y : H,
    fderiv ℝ G (D.U x,D.W x) y = D.A x * (D.U x * y.1 + D.W x * y.2)

theorem traction_integrable (L : D.Mechanics) (hc : c = r ∨ c = -t) : D.integrable c := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith [D.hδ] : c-δ ≤ c+δ)]
  have hm := D.inner_arc hc
  have huv := (L.hU.prodMk L.hW).comp' (meridianArc_continuous c δ).continuousOn hm
  have hf := L.smooth.continuous.comp_continuousOn huv
  have hg := (L.smooth.continuous_fderiv one_ne_zero).comp_continuousOn huv
  refine ((continuousOn_id.sub (continuousOn_const (c := c))).mul ((hg.clm_apply huv).sub hf)).congr ?_
  intro z hz
  simp only [tractionDensity,Function.comp_apply,id,Pi.mul_apply,Pi.sub_apply]
  rw [L.base _ (hm hz),L.slope _ (hm hz)]
  simp [sq]

/-- Width of the transition annulus. -/
def width (_D : MeridianData B r t δ) : ℝ :=
  min (min (B-r-δ) (B-t-δ)) (r+t-2*δ) / 3

theorem width_pos : 0 < D.width := by
  unfold width
  apply div_pos _ (by norm_num)
  simp only [lt_min_iff]
  exact ⟨⟨by linarith [D.hrB],by linarith [D.htB]⟩,by linarith [D.hsep]⟩

/-- Closed interval of radii in the transition shell about either center. -/
def radii : Set ℝ := Icc (δ+D.width) (δ+2*D.width)

/-- Rectangle of radii and polar cosines used to integrate over the shell. -/
def band : Set H := D.radii ×ˢ Icc (-1:ℝ) 1

theorem band_compact : IsCompact D.band := isCompact_Icc.prod isCompact_Icc

theorem radius_bounds (h : R ∈ D.radii) :
    0 < R ∧ δ < R ∧ r+R < B ∧ t+R < B ∧ R+δ < r+t := by
  have hw := D.width_pos
  have h₁ : 3*D.width ≤ B-r-δ := by
    unfold width
    linarith only [(min_le_left (min (B-r-δ) (B-t-δ)) (r+t-2*δ)).trans (min_le_left _ _)]
  have h₂ : 3*D.width ≤ B-t-δ := by
    unfold width
    linarith only [(min_le_left (min (B-r-δ) (B-t-δ)) (r+t-2*δ)).trans (min_le_right _ _)]
  have h₃ : 3*D.width ≤ r+t-2*δ := by
    unfold width
    linarith only [min_le_right (min (B-r-δ) (B-t-δ)) (r+t-2*δ)]
  obtain ⟨hl,hu⟩ := h
  exact ⟨by linarith [D.hδ],by linarith,by linarith,by linarith,by linarith⟩

theorem shell_arc (hc : c = r ∨ c = -t) (hR : R ∈ D.radii) :
    MapsTo (meridianArc c R) (Icc (c-R) (c+R)) (meridianSet B r t δ) := by
  intro z hz
  obtain ⟨hp,hd,hrB,htB,hsep⟩ := D.radius_bounds hR
  have h := meridianArc_sq hz
  set p := meridianArc c R z
  have h₁ : c-R ≤ p.2 := hz.1
  have h₂ : p.2 ≤ c+R := hz.2
  have hsq := pow_le_pow_left₀ D.hδ.le hd.le 2
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  simp only [meridianSq, sub_zero] at h ⊢
  rcases hc with hc | hc <;> subst c
  · refine ⟨?_,hsq.trans_eq h.symm,?_⟩
    · nlinarith only [h, mul_nonneg D.hr (sub_nonneg.mpr h₂),
        pow_le_pow_left₀ (add_nonneg D.hr hp.le) hrB.le 2]
    · exact (pow_le_pow_left₀ D.hδ.le (show δ ≤ p.2 - -t by linarith) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  · refine ⟨?_,?_,hsq.trans_eq h.symm⟩
    · nlinarith only [h, mul_nonneg D.ht (sub_nonneg.mpr h₁),
        pow_le_pow_left₀ (add_nonneg D.ht hp.le) htB.le 2]
    · nlinarith only [sq_nonneg p.1, pow_le_pow_left₀ D.hδ.le
        (show δ ≤ r-p.2 by linarith) 2]

theorem shell_difference (hc : c = r ∨ c = -t) (hR : R ∈ D.radii)
    (hi : D.integrable c) :
    D.P (0,c+R) - D.P (0,c-R) = D.traction c := by
  obtain ⟨_,hd,hrB,htB,hsep⟩ := D.radius_bounds hR
  rw [D.traction_eq hc hi]
  rcases hc with hc | hc <;> subst c
  · rw [D.north_axis (z := r+R) ⟨by linarith,hrB.le⟩,
      D.middle_axis (z := r-R) ⟨by linarith,by linarith⟩]
    rfl
  · rw [D.middle_axis (z := -t+R) ⟨by linarith,by linarith⟩,
      D.south_axis (z := -t-R) ⟨by linarith,by linarith⟩, D.middle_eq]
    rfl

/-- Coordinates are distance to the selected center and cosine of the
polar angle relative to the positive axis, in that order. -/
def sweep (c : ℝ) (p : H) : H := meridianArc c p.1 (c+p.1*p.2)

theorem sweep_continuous (c : ℝ) : Continuous (sweep c) := by
  unfold sweep meridianArc
  fun_prop

theorem sweep_mem (hc : c = r ∨ c = -t) :
    MapsTo (sweep c) D.band (meridianSet B r t δ) := by
  intro p hp
  apply D.shell_arc hc hp.1
  have h := (D.radius_bounds hp.1).1
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hp.2.1 h.le],
    by nlinarith [mul_le_mul_of_nonneg_left hp.2.2 h.le]⟩

theorem sweep_deriv (hR : 0 < R) (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun w => sweep c (R,w))
      (-(R*z) / (sweep c (R,z)).1 * R,R) z := by
  have hz' : c+R*z ∈ Ioo (c-R) (c+R) :=
    ⟨by nlinarith [mul_lt_mul_of_pos_left hz.1 hR],
     by nlinarith [mul_lt_mul_of_pos_left hz.2 hR]⟩
  have h := meridianArc_deriv hz'
  have hf := (((hasDerivAt_id' z).const_mul R).const_add c)
  have hd := h.scomp z hf
  simpa [sweep, Function.comp_def, smul_eq_mul, mul_comm] using hd

end MeridianData
end Neumann
