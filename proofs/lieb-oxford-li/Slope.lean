module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Radial

@[expose] public section

/-!
# Lipschitz estimates for the smeared Newton potential

The affine interior formula combines with the exterior Coulomb formula to bound
the slope of the scaled potential and its two-center difference.
-/

namespace Neumann

theorem shellNewton_inside {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hth : t ≤ h) :
    shellNewton h t = (2 * h - t) / h ^ 2 :=
  (shellNewton_eq hh ht).trans (radial_potential ht hth)

private theorem shellNewton_range {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    0 ≤ h^2 * shellNewton h t ∧ h^2 * shellNewton h t ≤ 2*h := by
  rcases le_total t h with hle | hle
  · rw [shellNewton_inside hh ht hle, mul_div_cancel₀ _ (by positivity : h ^ 2 ≠ 0)]
    constructor <;> linarith
  · rw [shellNewton_outside hh hle, mul_one_div]
    have ht' := hh.trans_le hle
    exact ⟨by positivity, (div_le_iff₀ ht').mpr (by nlinarith)⟩

theorem shellNewton_scaled_lipschitz {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |h^2 * shellNewton h a - h^2 * shellNewton h b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  have hh2 : h^2 ≠ 0 := by positivity
  rcases le_total b h with hbh | hbh
  · rw [shellNewton_inside hh hb hbh, shellNewton_inside hh ha (hab.trans hbh),
      mul_div_cancel₀ _ hh2, mul_div_cancel₀ _ hh2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb' := hh.trans_le hbh
  rw [shellNewton_outside hh hbh, mul_one_div]
  rcases le_total a h with hah | hah
  · rw [shellNewton_inside hh ha hah, mul_div_cancel₀ _ hh2]
    apply abs_le.mpr
    constructor <;> field_simp <;> nlinarith [sq_nonneg (b-h)]
  have ha' := hh.trans_le hah
  rw [shellNewton_outside hh hah, mul_one_div]
  have he : h^2 / a - h^2 / b = (b-a) * (h^2 / (a*b)) := by field_simp
  have hn : h^2 / (a*b) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < a*b)]
    nlinarith
  rw [he, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ h^2 / (a*b)))]
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hab)]

private theorem shellNewton_far {h a b d : ℝ} (hh : 0 < h) (hd : 8*h ≤ d)
    (ha : d/4 ≤ a) (hb : d/4 ≤ b) :
    |h^2 * shellNewton h a - h^2 * shellNewton h b| ≤ 16*h^2/d^2 * |a - b| := by
  have hd' : 0 < d := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  rw [shellNewton_outside hh (show h ≤ a by linarith),
    shellNewton_outside hh (show h ≤ b by linarith), mul_one_div, mul_one_div,
    show h^2 / a - h^2 / b = h^2 / (a*b) * (b-a) by field_simp,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 / (a*b)), abs_sub_comm b]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : d^2 ≤ 16 * (a*b) := by
    nlinarith [mul_le_mul ha hb (by positivity) ha'.le]
  linarith only [mul_le_mul_of_nonneg_left hprod (sq_nonneg h)]

variable {X : Type*} [PseudoMetricSpace X]

/-- Newton part of the dipole, scaled to unit slope for each single charge. -/
noncomputable def newtonPair (h : ℝ) (v w x : X) : ℝ :=
  h^2 * shellNewton h (dist x v) - h^2 * shellNewton h (dist x w)

theorem newtonPair_center_gap {h : ℝ} (hh : 0 < h) (v w : X) (hd : h ≤ dist v w) :
    newtonPair h v w v - newtonPair h v w w = 4*h - 2*h^2 / dist v w := by
  unfold newtonPair
  rw [dist_self, dist_self, dist_comm w v, shellNewton_inside hh le_rfl hh.le,
    shellNewton_outside hh hd, mul_div_cancel₀ _ (by positivity : h^2 ≠ 0)]
  ring

private theorem pair_separation (v w x y : X) (hxy : dist x y < dist v w / 2) :
    (dist v w / 4 ≤ dist x v ∧ dist v w / 4 ≤ dist y v) ∨
    (dist v w / 4 ≤ dist x w ∧ dist v w / 4 ≤ dist y w) := by
  have hx := dist_triangle_left v w x
  have hy := dist_triangle_left v w y
  have h₁ := abs_le.mp (abs_dist_sub_le x y v)
  have h₂ := abs_le.mp (abs_dist_sub_le x y w)
  by_cases h : dist v w / 4 ≤ dist x v ∧ dist v w / 4 ≤ dist y v
  · exact Or.inl h
  right
  rw [not_and_or] at h
  rcases h with h | h <;> constructor <;> linarith

/-- Global estimate for the scaled pair. Nearby test points are both far from
at least one center. For distant test points the range bound suffices. -/
theorem newtonPair_lipschitz {h : ℝ} (hh : 0 < h) (v w : X) (hd : 8*h ≤ dist v w)
    (x y : X) :
    |newtonPair h v w x - newtonPair h v w y| ≤
      (1 + 16*h^2 / (dist v w)^2) * dist x y := by
  have hd' : 0 ≤ 16*h^2 / (dist v w)^2 := by positivity
  by_cases hxy : dist x y < dist v w / 2
  · have near (z : X) :
        |h^2 * shellNewton h (dist x z) - h^2 * shellNewton h (dist y z)| ≤ dist x y :=
      (shellNewton_scaled_lipschitz hh dist_nonneg dist_nonneg).trans (abs_dist_sub_le x y z)
    have far (z : X) (hz : dist v w / 4 ≤ dist x z ∧ dist v w / 4 ≤ dist y z) :
        |h^2 * shellNewton h (dist x z) - h^2 * shellNewton h (dist y z)| ≤
        16*h^2 / (dist v w)^2 * dist x y :=
      (shellNewton_far hh hd hz.1 hz.2).trans
        (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y z) hd')
    unfold newtonPair
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    rcases pair_separation v w x y hxy with hv | hw
    · linarith only [far v hv, near w]
    · linarith only [far w hw, near v]
  have hr (z : X) : |newtonPair h v w z| ≤ 2*h := by
    unfold newtonPair
    have hv := shellNewton_range hh (dist_nonneg (x := z) (y := v))
    have hw := shellNewton_range hh (dist_nonneg (x := z) (y := w))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (abs_sub _ _).trans ?_
  linarith only [hr x, hr y, hxy, hd, mul_nonneg hd' (dist_nonneg (x := x) (y := y))]

end Neumann
