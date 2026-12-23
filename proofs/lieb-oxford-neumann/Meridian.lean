module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteRate

@[expose] public section

/-!
# The meridian of a ball with two spherical holes

Coordinates are (ρ,z). The hypotheses on the stress potential are given
as a derivative within the closed meridian, including the axis. The
fields U and W denote the radial and axial derivatives of the minimizer,
F its energy density and A the scalar coefficient of its flux.
-/

open Metric Filter Set
open scoped Topology
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

/-- Squared Euclidean distance from the point on the axis at height c. -/
def meridianSq (c : ℝ) (x : H) : ℝ := x.1^2 + (x.2-c)^2

/-- Closed half disk with the interiors of the two inner half disks removed. -/
def meridianSet (B r t δ : ℝ) : Set H :=
  {x | 0 ≤ x.1 ∧ meridianSq 0 x ≤ B^2 ∧ δ^2 ≤ meridianSq r x ∧ δ^2 ≤ meridianSq (-t) x}

/-- Point at height z on the right semicircle of radius R centered at (0, c). -/
def meridianArc (c R z : ℝ) : H := (Real.sqrt (R^2 - (z-c)^2), z)

/-- Differential form of the axial stress weighted by the distance to the axis. -/
def meridianStress (ρ F A U W : ℝ) : H →L[ℝ] ℝ :=
  (ρ * (F - A * W^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (ρ * A * U * W) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem meridianStress_apply (ρ F A U W : ℝ) (y : H) :
    meridianStress ρ F A U W y = ρ * (F - A*W^2) * y.1 + ρ*A*U*W * y.2 := by
  simp [meridianStress]

/-- Geometry, stress potential and boundary conditions on the closed meridian. -/
structure MeridianData (B r t δ : ℝ) where
  hr : 0 ≤ r
  ht : 0 ≤ t
  hδ : 0 < δ
  hrB : r+δ < B
  htB : t+δ < B
  hsep : 2*δ < r+t
  /-- Potential for the weighted axial stress. -/
  P : H → ℝ
  /-- Energy density at the meridian point. -/
  F : H → ℝ
  /-- Scalar coefficient multiplying the gradient in the flux. -/
  A : H → ℝ
  /-- Radial component of the gradient. -/
  U : H → ℝ
  /-- Axial component of the gradient. -/
  W : H → ℝ
  stress : ∀ x ∈ meridianSet B r t δ,
    HasFDerivWithinAt P (meridianStress x.1 (F x) (A x) (U x) (W x))
      (meridianSet B r t δ) x
  energy : ∀ x ∈ meridianSet B r t δ, F x ≤ A x * (U x ^ 2 + W x ^ 2)
  strict : ∀ x ∈ meridianSet B r t δ, 0 < x.1 →
    δ^2 < meridianSq r x → δ^2 < meridianSq (-t) x →
    0 < F x ∧ F x < A x * (U x ^ 2 + W x ^ 2)
  outer : ∀ x ∈ meridianSet B r t δ, meridianSq 0 x = B^2 →
    x.1 * U x + x.2 * W x = 0
  inner : ∀ c, c = r ∨ c = -t → ∀ x ∈ meridianSet B r t δ, meridianSq c x = δ^2 →
    x.1 * W x = (x.2-c) * U x

variable {B r t δ R c z : ℝ} {x : H}

theorem meridianSq_continuous (c : ℝ) : Continuous (meridianSq c) := by
  unfold meridianSq
  fun_prop

theorem meridianArc_continuous (c R : ℝ) : Continuous (meridianArc c R) := by
  unfold meridianArc
  fun_prop

theorem meridianSet_compact (B r t δ : ℝ) (hB : 0 < B) :
    IsCompact (meridianSet B r t δ) := by
  refine ((isCompact_Icc (a := 0) (b := B)).prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (meridianSq_continuous 0) continuous_const).inter
      ((isClosed_le continuous_const (meridianSq_continuous r)).inter
        (isClosed_le continuous_const (meridianSq_continuous (-t)))))
  · rintro ⟨ρ,z⟩ ⟨hρ,h,_,_⟩
    simp only [meridianSq, sub_zero] at h
    exact ⟨⟨hρ,le_of_sq_le_sq (by nlinarith [sq_nonneg z]) hB.le⟩,
      neg_le.mpr (le_of_sq_le_sq (by nlinarith [sq_nonneg ρ]) hB.le),
      le_of_sq_le_sq (by nlinarith [sq_nonneg ρ]) hB.le⟩

theorem meridianArc_sq (hz : z ∈ Icc (c-R) (c+R)) :
    meridianSq c (meridianArc c R z) = R^2 := by
  have h : 0 ≤ R^2 - (z-c)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  simp [meridianSq, meridianArc, Real.sq_sqrt h]

theorem meridianArc_param (hρ : 0 ≤ x.1) (h : meridianSq c x = R^2) :
    meridianArc c R x.2 = x := by
  have h' : R^2 - (x.2-c)^2 = x.1^2 := by unfold meridianSq at h; linarith
  simp [meridianArc,h',Real.sqrt_sq hρ]

theorem meridianArc_bounds (hR : 0 ≤ R) (h : meridianSq c x = R^2) :
    x.2 ∈ Icc (c-R) (c+R) := by
  unfold meridianSq at h
  have h₁ := le_of_sq_le_sq (a := x.2-c) (by nlinarith [sq_nonneg x.1]) hR
  have h₂ := le_of_sq_le_sq (a := c-x.2) (by nlinarith [sq_nonneg x.1]) hR
  exact ⟨by linarith,by linarith⟩

@[simp] theorem meridianArc_left (c R : ℝ) : meridianArc c R (c-R) = (0,c-R) := by
  simp [meridianArc, show c-R-c = -R by ring]

@[simp] theorem meridianArc_right (c R : ℝ) : meridianArc c R (c+R) = (0,c+R) := by
  simp [meridianArc]

namespace MeridianData
variable (D : MeridianData B r t δ)

/-- Stress potential at the upper pole of the sphere centered at height r. -/
def N : ℝ := D.P (0,r+δ)
/-- Stress potential at the lower pole of the sphere centered at height r. -/
def M : ℝ := D.P (0,r-δ)
/-- Stress potential at the lower pole of the sphere centered at height −t. -/
def S : ℝ := D.P (0,-t-δ)

include D

theorem hB : 0 < B := by linarith [D.hr, D.hδ, D.hrB]
theorem continuous : ContinuousOn D.P (meridianSet B r t δ) :=
  fun x hx => (D.stress x hx).continuousWithinAt

theorem outer_clear (h : meridianSq 0 x = B^2) :
    δ^2 < meridianSq r x ∧ δ^2 < meridianSq (-t) x := by
  have hz := meridianArc_bounds D.hB.le h
  simp only [zero_sub, zero_add] at hz
  simp only [meridianSq, sub_zero] at h ⊢
  constructor
  · nlinarith only [h, mul_nonneg D.hr (sub_nonneg.mpr hz.2),
      mul_pos (sub_pos.mpr D.hrB) (show 0 < B-r+δ by linarith [D.hrB,D.hδ])]
  · nlinarith only [h, mul_nonneg D.ht (sub_nonneg.mpr hz.1),
      mul_pos (sub_pos.mpr D.htB) (show 0 < B-t+δ by linarith [D.htB,D.hδ])]

theorem outer_arc :
    MapsTo (meridianArc 0 B) (Icc (0-B) (0+B)) (meridianSet B r t δ) := by
  intro z hz
  have h := meridianArc_sq hz
  have hl := D.outer_clear h
  exact ⟨Real.sqrt_nonneg _,h.le,hl.1.le,hl.2.le⟩

theorem inner_arc (hc : c = r ∨ c = -t) :
    MapsTo (meridianArc c δ) (Icc (c-δ) (c+δ)) (meridianSet B r t δ) := by
  intro z hz
  have h := meridianArc_sq hz
  set p := meridianArc c δ z
  have h₁ : c-δ ≤ p.2 := hz.1
  have h₂ : p.2 ≤ c+δ := hz.2
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  simp only [meridianSq, sub_zero] at h ⊢
  rcases hc with hc | hc <;> subst c
  · refine ⟨?_,h.ge,?_⟩
    · nlinarith only [h, mul_nonneg D.hr (sub_nonneg.mpr h₂),
        pow_le_pow_left₀ (add_nonneg D.hr D.hδ.le) D.hrB.le 2]
    · nlinarith only [h, mul_nonneg (add_nonneg D.hr D.ht)
        (show 0 ≤ 2*p.2+t-r by linarith [D.hsep])]
  · refine ⟨?_,?_,h.ge⟩
    · nlinarith only [h, mul_nonneg D.ht (sub_nonneg.mpr h₁),
        pow_le_pow_left₀ (add_nonneg D.ht D.hδ.le) D.htB.le 2]
    · nlinarith only [h, mul_nonneg (add_nonneg D.hr D.ht)
        (show 0 ≤ r-t-2*p.2 by linarith [D.hsep])]

end MeridianData
end Neumann
