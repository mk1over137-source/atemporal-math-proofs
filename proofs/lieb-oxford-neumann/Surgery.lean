module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import Quadratic

@[expose] public section

/-!
# Local correction of the antipodal trial

Subtract the variation of the background near each charge. On each ball of
radius 2h only the single-charge profile varies. Off both balls each such
profile is already 1/4-Lipschitz. A cutoff supported at radius 3h allows
a uniform bound by one without rescaling the center gap.
-/

open Set Metric
noncomputable section
namespace Neumann

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {b B h M : ℝ} {v x y : X}

private def gate (h t : ℝ) : ℝ := max (min (3-t/h) 1) 0

private theorem gate_zero (hh : 0 < h) {t : ℝ} (ht : 3*h ≤ t) : gate h t = 0 := by
  have hle := (le_div_iff₀ hh).mpr ht
  exact max_eq_right ((min_le_left _ _).trans (by linarith))

private theorem gate_one (hh : 0 < h) {t : ℝ} (ht : t ≤ 2*h) : gate h t = 1 := by
  have hle := (div_le_iff₀ hh).mpr ht
  unfold gate
  rw [min_eq_right (by linarith), max_eq_left zero_le_one]

private theorem gate_bound (h t : ℝ) : |gate h t| ≤ 1 := by
  unfold gate
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_right _ _) zero_le_one

private theorem gate_diff (hh : 0 < h) (x y v : X) :
    |gate h (dist x v) - gate h (dist y v)| ≤ dist x y / h := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  simp only [sub_self, abs_zero]
  apply max_le _ (by positivity)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hh, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le x y v) hh.le

private def patch (h : ℝ) (v : X) (g : X → ℝ) (x : X) :=
  gate h (dist x v) * (g v - g x)

private theorem patch_lip (hh : 0 < h) (hM : 0 ≤ M) (hv : ‖v‖ ≤ B)
    (g : X → ℝ) (hg : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |g x - g y| ≤ M * dist x y)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |patch h v g x - patch h v g y| ≤ 4*M*dist x y := by
  wlog ho : dist x v ≤ dist y v generalizing x y
  · rw [abs_sub_comm, dist_comm x y]
    exact this hy hx (le_of_not_ge ho)
  by_cases hfar : 3*h ≤ dist x v
  · simp only [patch, gate_zero hh hfar, gate_zero hh (hfar.trans ho), zero_mul, sub_self,
      abs_zero]
    positivity
  have hn : |g v - g x| ≤ M*(3*h) := by
    rw [abs_sub_comm]
    exact (hg x v hx hv).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hfar) hM)
  have he : patch h v g x - patch h v g y =
      (gate h (dist x v) - gate h (dist y v)) * (g v - g x) +
      gate h (dist y v) * (g y - g x) := by
    unfold patch
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm (g y)]
  refine (add_le_add (mul_le_mul (gate_diff hh x y v) hn (abs_nonneg _) (by positivity))
    (mul_le_mul (gate_bound h (dist y v)) (hg x y hx hy) (abs_nonneg _) zero_le_one)).trans ?_
  exact le_of_eq (by field_simp; ring)

private theorem reciprocal_bound {a c r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hc : r ≤ c) :
    |1 / a - 1 / c| ≤ (1/r^2) * |a - c| := by
  have ha' := hr.trans_le ha
  have hc' := hr.trans_le hc
  rw [show 1/a - 1/c = 1/(a*c)*(c-a) by field_simp, abs_mul,
    abs_of_pos (by positivity : 0 < 1/(a*c)), abs_sub_comm c]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (by rw [sq]; exact mul_le_mul ha hc hr.le ha'.le)) (abs_nonneg _)

private def background (b B h : ℝ) (v x : X) :=
  h^2 * ((regKernel B x v - regKernel B x (-v)) - 1 / max (dist x (-v)) b)

private theorem regular_diff (hpos : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |(regKernel B x v - regKernel B x (-v)) - (regKernel B y v - regKernel B y (-v))| ≤
      2 * regSlope B b * dist x y := by
  have h₁ := regKernel_lipschitz (hpos.trans hbB) hbB hx hy hv.le
  have h₂ := regKernel_lipschitz (hpos.trans hbB) hbB hx hy
    (show ‖-v‖ ≤ b by rw [norm_neg, hv])
  rw [sub_sub_sub_comm, dist_eq_norm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem background_lip (hpos : 0 < b) (hbB : b < B) (hv : ‖v‖ = b) (h : ℝ)
    (x y : X) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |background b B h v x - background b B h v y| ≤ slopeError B b * h^2 * dist x y := by
  have hc := (reciprocal_bound hpos (le_max_right (dist x (-v)) b)
    (le_max_right (dist y (-v)) b)).trans (mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs _ _ _).trans (abs_dist_sub_le x y (-v))) (by positivity))
  unfold background
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (regular_diff hpos hbB hv hx hy) hc)) (sq_nonneg h)).trans
  unfold slopeError
  have hp : 0 ≤ h^2 * (1/b^2) * dist x y := by positivity
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]

private theorem surgery_far (hh : 0 < h) (hb : 4*h ≤ b) (hv : ‖v‖ = b)
    (hx : dist x v ≤ 2*h) : b ≤ dist x (-v) := by
  have ht := dist_triangle_left v (-v) x
  rw [opposite_dist hv] at ht
  linarith

/-- Glue estimates across a sphere. P can further constrain the endpoints
provided that all points on the interface in the closed ball satisfy P. -/
private theorem across_sphere {R : ℝ} {c : X} {f : X → ℝ} {P : X → Prop}
    (hiface : ∀ x, ‖x‖ ≤ B → dist x c = R → P x)
    (hin : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → dist x c ≤ R → dist y c ≤ R →
      |f x - f y| ≤ dist x y)
    (hout : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → P x → P y → R ≤ dist x c → R ≤ dist y c →
      |f x - f y| ≤ dist x y)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (px : P x) (py : P y) :
    |f x - f y| ≤ dist x y := by
  wlog hxy : dist x c ≤ dist y c generalizing x y
  · rw [abs_sub_comm, dist_comm x y]
    exact this hy hx py px (le_of_not_ge hxy)
  rcases le_total R (dist x c) with hr | hr
  · exact hout x y hx hy px py hr (hr.trans hxy)
  rcases le_total (dist y c) R with hle | hle
  · exact hin x y hx hy hr hle
  have hc : ContinuousOn (fun z => dist z c) (segment ℝ x y) := by fun_prop
  obtain ⟨z, hz, he⟩ := (convex_segment x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hc
    (show R ∈ Icc (dist x c) (dist y c) from ⟨hr, hle⟩)
  have hzB : z ∈ closedBall (0 : X) B :=
    (convex_closedBall (0 : X) B).segment_subset (by simpa using hx) (by simpa using hy) hz
  rw [mem_closedBall, dist_zero_right] at hzB
  rw [← dist_add_dist_of_mem_segment hz]
  exact (abs_sub_le (f x) (f z) (f y)).trans (add_le_add
    (hin x z hx hzB hr he.le) (hout z y hzB hy (hiface z hzB he) py he.ge hle))

private theorem single_far (hh : 0 < h) {c : X} (hx : 2*h ≤ dist x c)
    (hy : 2*h ≤ dist y c) :
    |h^2 * shellNewton h (dist x c) - h^2 * shellNewton h (dist y c)| ≤ dist x y / 4 := by
  rw [shellNewton_outside hh (show h ≤ dist x c by linarith),
    shellNewton_outside hh (show h ≤ dist y c by linarith), ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((reciprocal_bound (by positivity) hx hy).trans
    (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y c) (by positivity))) (sq_nonneg h)).trans ?_
  exact le_of_eq (by field_simp; ring)

private def remedy (b B h : ℝ) (v x : X) :=
  patch h v (background b B h v) x - patch h (-v) (background b B h (-v)) x

private def corrected (b B h : ℝ) (v x : X) :=
  trial B h v x + remedy b B h v x

private theorem corrected_flip (b B h : ℝ) (v x : X) :
    corrected b B h (-v) x = -corrected b B h v x := by
  simp only [corrected, trial, remedy, neg_neg]
  ring

private theorem corrected_near (hh : 0 < h) (hb : 4*h ≤ b) (hv : ‖v‖ = b)
    (hx : dist x v ≤ 2*h) :
    corrected b B h v x = h^2 * shellNewton h (dist x v) + background b B h v v := by
  have hd := surgery_far hh hb hv hx
  unfold corrected remedy patch
  rw [gate_one hh hx, gate_zero hh (show 3*h ≤ dist x (-v) by linarith),
    zero_mul, sub_zero, one_mul, trial_eq, newtonPair,
    shellNewton_outside hh (show h ≤ dist x (-v) by linarith)]
  unfold background
  rw [max_eq_left hd]
  ring

private theorem corrected_at (hh : 0 < h) (hb : 4*h ≤ b) (hv : ‖v‖ = b) :
    corrected b B h v v = trial B h v v := by
  unfold corrected remedy patch
  rw [gate_zero hh (show 3*h ≤ dist v (-v) by rw [opposite_dist hv]; linarith)]
  ring

private theorem corrected_cone (hh : 0 < h) (hb : 4*h ≤ b) (hv : ‖v‖ = b)
    (hx : dist x v ≤ h) :
    corrected b B h v x = trial B h v v - dist x v := by
  rw [← corrected_at (B := B) hh hb hv,
    corrected_near hh hb hv (show dist x v ≤ 2*h by linarith),
    corrected_near hh hb hv (show dist v v ≤ 2*h by simp; positivity),
    dist_self, shellNewton_inside hh dist_nonneg hx, shellNewton_inside hh le_rfl hh.le,
    mul_div_cancel₀ _ (by positivity : h^2 ≠ 0), mul_div_cancel₀ _ (by positivity : h^2 ≠ 0)]
  ring

private theorem corrected_lip_near (hh : 0 < h) (hb : 4*h ≤ b) (hv : ‖v‖ = b)
    (hx : dist x v ≤ 2*h) (hy : dist y v ≤ 2*h) :
    |corrected b B h v x - corrected b B h v y| ≤ dist x y := by
  rw [corrected_near hh hb hv hx, corrected_near hh hb hv hy, add_sub_add_right_eq_sub]
  exact (shellNewton_scaled_lipschitz hh dist_nonneg dist_nonneg).trans (abs_dist_sub_le x y v)

private theorem remedy_lip (hbB : b < B) (hv : ‖v‖ = b) (hh : 0 < h)
    (hb : 4*h ≤ b) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |remedy b B h v x - remedy b B h v y| ≤ 8*slopeError B b*h^2*dist x y := by
  have hpos : 0 < b := by linarith
  have hm : 0 ≤ slopeError B b * h^2 := by
    have hn := regSlope_nonneg (hpos.trans hbB) hbB hpos.le
    unfold slopeError
    positivity
  have hneg : ‖-v‖ = b := by rw [norm_neg, hv]
  have h₁ := patch_lip hh hm (hv.le.trans hbB.le) _ (background_lip hpos hbB hv h) hx hy
  have h₂ := patch_lip hh hm (hneg.le.trans hbB.le) _ (background_lip hpos hbB hneg h) hx hy
  unfold remedy
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem corrected_lip_far (hbB : b < B) (hv : ‖v‖ = b) (hh : 0 < h)
    (hb : 4*h ≤ b) (hm : 9*slopeError B b*h^2 ≤ 1/2)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx₁ : 2*h ≤ dist x v) (hy₁ : 2*h ≤ dist y v)
    (hx₂ : 2*h ≤ dist x (-v)) (hy₂ : 2*h ≤ dist y (-v)) :
    |corrected b B h v x - corrected b B h v y| ≤ dist x y := by
  have hpos : 0 < b := by linarith
  have hl : 2 * regSlope B b ≤ slopeError B b := by
    unfold slopeError
    exact le_add_of_nonneg_left (by positivity)
  have hk := mul_le_mul_of_nonneg_left
    ((regular_diff hpos hbB hv hx hy).trans (mul_le_mul_of_nonneg_right hl dist_nonneg))
    (sq_nonneg h)
  have hn : |newtonPair h v (-v) x - newtonPair h v (-v) y| ≤ dist x y / 2 := by
    unfold newtonPair
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans
      ((add_le_add (single_far hh hx₁ hy₁) (single_far hh hx₂ hy₂)).trans_eq (by ring))
  unfold corrected
  rw [trial_eq, trial_eq, add_sub_add_comm, add_sub_add_comm (newtonPair _ _ _ _), ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hn (show _ ≤ h^2 * (slopeError B b * dist x y) from ?_)))
    (remedy_lip hbB hv hh hb hx hy)).trans ?_
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact hk
  · linarith only [mul_le_mul_of_nonneg_right hm (dist_nonneg (x := x) (y := y))]

private theorem corrected_lip (hbB : b < B) (hv : ‖v‖ = b) (hh : 0 < h)
    (hb : 4*h ≤ b) (hm : 9*slopeError B b*h^2 ≤ 1/2)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |corrected b B h v x - corrected b B h v y| ≤ dist x y := by
  refine across_sphere (P := fun _ => True) (c := -v) (R := 2*h)
    (fun _ _ _ => trivial) ?_ ?_ hx hy trivial trivial
  · intro x y _ _ hx₂ hy₂
    have hn := corrected_lip_near (B := B) hh hb (show ‖-v‖ = b by rw [norm_neg, hv]) hx₂ hy₂
    rw [corrected_flip, corrected_flip, neg_sub_neg, abs_sub_comm] at hn
    exact hn
  · intro x y hx hy _ _ hx₂ hy₂
    refine across_sphere (P := fun z => 2*h ≤ dist z (-v)) (c := v) (R := 2*h)
      ?_ (fun _ _ _ _ => corrected_lip_near hh hb hv) ?_ hx hy hx₂ hy₂
    · intro z _ hz
      exact le_trans (by linarith : 2*h ≤ b) (surgery_far hh hb hv hz.le)
    · intro u w hu hw hu₂ hw₂ hu₁ hw₁
      exact corrected_lip_far hbB hv hh hb hm hu hw hu₁ hw₁ hu₂ hw₂

/-- The modified trial is 1-Lipschitz and conical on both source balls.
The additive error has size O(h²) in the Lipschitz seminorm and vanishes
both at the centers and outside the two balls of radius 3h. -/
theorem surgery (hbB : b < B) (hv : ‖v‖ = b) (hh : 0 < h) (hb : 4*h ≤ b)
    (_hB : b+h < B) (hm : 9*slopeError B b*h^2 ≤ 1/2) :
    ∃ e : X → ℝ, (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B →
      |e x - e y| ≤ 8*slopeError B b*h^2 * dist x y) ∧
      (∀ x, 3*h ≤ dist x v → 3*h ≤ dist x (-v) → e x = 0) ∧
      e v = 0 ∧ e (-v) = 0 ∧
      (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B →
        |(trial B h v x + e x) - (trial B h v y + e y)| ≤ dist x y) ∧
      (∀ x, dist x v ≤ h → trial B h v x + e x = trial B h v v - dist x v) ∧
      (∀ x, dist x (-v) ≤ h → trial B h v x + e x = trial B h v (-v) + dist x (-v)) := by
  have hneg : ‖-v‖ = b := by rw [norm_neg, hv]
  refine ⟨remedy b B h v, fun _ _ => remedy_lip hbB hv hh hb, ?_, ?_, ?_,
    fun _ _ => corrected_lip hbB hv hh hb hm, fun _ => corrected_cone hh hb hv, ?_⟩
  · intro x hx hy
    simp only [remedy, patch, gate_zero hh hx, gate_zero hh hy, zero_mul, sub_zero]
  · exact add_eq_left.mp (corrected_at (B := B) hh hb hv)
  · unfold remedy patch
    rw [gate_zero hh (show 3*h ≤ dist (-v) v by rw [dist_comm, opposite_dist hv]; linarith)]
    ring
  · intro x hx
    have hn := corrected_cone (B := B) hh hb hneg hx
    rw [corrected_flip, show trial B h (-v) (-v) = -trial B h v (-v) by
      simp only [trial, neg_neg]; ring] at hn
    change corrected b B h v x = _
    linarith only [hn]

end Neumann
