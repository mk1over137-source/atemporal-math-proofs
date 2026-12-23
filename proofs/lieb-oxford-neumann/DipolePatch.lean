module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import SharpGap

@[expose] public section

/-!
# An admissible trial with an inverse-cube cutoff

Fix 1 < r < L. On the balls of radius r h the patch cancels the smooth
background exactly. It vanishes at and beyond radius L h. The exterior
Newton estimate uses both distances at each endpoint, so it tends to
1 / r² even when the two endpoints are near different poles.

Adapted from the local estimates and segment gluing in Surgery.lean.
-/
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Neumann
local notation "X" => EuclideanSpace ℝ (Fin 3)
variable {B b h r L M : ℝ} {v x y : X}

/-- Inverse-cube cutoff in the dimensionless radius. -/
def dipoleGate (r L t : ℝ) := max 0 ((1/(max r t)^3 - 1/L^3)/(1/r^3 - 1/L^3))

/-- Cutoff correction canceling the scaled variation of g near a single pole. -/
def dipolePatchCore (h r L : ℝ) (v : X) (g : X → ℝ) (x : X) :=
  h^2 * dipoleGate r L (dist x v / h) * (g v - g x)

/-- Subtract the local variation of the signed smooth background at each pole. -/
def dipolePatch (B h r L : ℝ) (v x : X) :=
  dipolePatchCore h r L v (fun z => regKernel B z v - regKernel B z (-v) - 1/‖z-(-v)‖) x -
  dipolePatchCore h r L (-v) (fun z => regKernel B z (-v) - regKernel B z v - 1/‖z-v‖) x

/-- Lipschitz bound for the inverse-cube cutoff when 1 < r < L. -/
def gateSlope (r L : ℝ) := 3 / (1/r^3 - 1/L^3)

theorem dipoleGate_denom (hr : 1 < r) (hrL : r < L) : 0 < 1/r^3 - 1/L^3 := by
  have hr0 : 0 < r := by linarith
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ hrL hr0.le (by norm_num)))

theorem dipoleGate_zero (hr : 1 < r) (hrL : r < L) {t : ℝ} (ht : L ≤ t) :
    dipoleGate r L t = 0 := by
  have hL : 0 < L := by linarith
  apply max_eq_left
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hL.le (ht.trans (le_max_right _ _)) _)))
    (dipoleGate_denom hr hrL).le

theorem dipoleGate_one (hr : 1 < r) (hrL : r < L) {t : ℝ} (ht : t ≤ r) :
    dipoleGate r L t = 1 := by
  rw [dipoleGate, max_eq_left ht, div_self (dipoleGate_denom hr hrL).ne',
    max_eq_right zero_le_one]

theorem dipoleGate_bound (hr : 1 < r) (hrL : r < L) (t : ℝ) :
    |dipoleGate r L t| ≤ 1 := by
  have hr0 : 0 < r := by linarith
  rw [dipoleGate, abs_of_nonneg (le_max_left _ _)]
  apply max_le zero_le_one
  rw [div_le_iff₀ (dipoleGate_denom hr hrL), one_mul]
  exact sub_le_sub_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hr0.le (le_max_left _ _) _)) _

private theorem reciprocal_bound {a c r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hc : r ≤ c) :
    |1 / a - 1 / c| ≤ (1/r^2) * |a - c| := by
  have ha' := hr.trans_le ha
  have hc' := hr.trans_le hc
  rw [show 1/a - 1/c = 1/(a*c)*(c-a) by field_simp, abs_mul,
    abs_of_pos (by positivity : 0 < 1/(a*c)), abs_sub_comm c]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (by rw [sq]; exact mul_le_mul ha hc hr.le ha'.le)) (abs_nonneg _)

private theorem inverse_cube_diff {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    |1/a^3 - 1/c^3| ≤ 3 * |a-c| := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hA : 1/a ≤ 1 := (div_le_one ha0).mpr ha
  have hC : 1/c ≤ 1 := (div_le_one hc0).mpr hc
  have hm : (1/a)^2 + 1/a*(1/c) + (1/c)^2 ≤ 3 := by
    linarith only [pow_le_pow_left₀ (by positivity) hA 2,
      pow_le_pow_left₀ (by positivity) hC 2, mul_le_mul hA hC (by positivity) zero_le_one]
  have hd := reciprocal_bound zero_lt_one ha hc
  simp only [one_pow, div_one, one_mul] at hd
  rw [show 1/a^3 - 1/c^3 = ((1/a)^2 + 1/a*(1/c) + (1/c)^2) * (1/a-1/c) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/a)^2 + 1/a*(1/c) + (1/c)^2)]
  exact mul_le_mul hm hd (abs_nonneg _) (by norm_num)

theorem dipoleGate_diff (hr : 1 < r) (hrL : r < L) (s t : ℝ) :
    |dipoleGate r L s - dipoleGate r L t| ≤ gateSlope r L * |s - t| := by
  unfold dipoleGate
  rw [max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (dipoleGate_denom hr hrL),
    gateSlope, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (dipoleGate_denom hr hrL).le
  apply (inverse_cube_diff (hr.le.trans (le_max_left _ _)) (hr.le.trans (le_max_left _ _))).trans
  rw [max_comm r s, max_comm r t]
  exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (by norm_num)

private theorem gate_dist (hr : 1 < r) (hrL : r < L) (hh : 0 < h) (x y v : X) :
    |dipoleGate r L (dist x v / h) - dipoleGate r L (dist y v / h)| ≤
      gateSlope r L * (dist x y / h) := by
  apply (dipoleGate_diff hr hrL _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_dist_sub_le x y v) hh.le)
    (div_nonneg (by norm_num) (dipoleGate_denom hr hrL).le)

private theorem regular_diff (hpos : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |(regKernel B x v - regKernel B x (-v)) - (regKernel B y v - regKernel B y (-v))| ≤
      2 * regSlope B b * dist x y := by
  have h₁ := regKernel_lipschitz (hpos.trans hbB) hbB hx hy hv.le
  have h₂ := regKernel_lipschitz (hpos.trans hbB) hbB hx hy
    (show ‖-v‖ ≤ b by rw [norm_neg, hv])
  rw [sub_sub_sub_comm, dist_eq_norm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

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


theorem dipolePatchCore_zero (hr : 1 < r) (hrL : r < L) (hh : 0 < h)
    {g : X → ℝ} (hx : L*h ≤ dist x v) : dipolePatchCore h r L v g x = 0 := by
  rw [dipolePatchCore, dipoleGate_zero hr hrL ((le_div_iff₀ hh).mpr hx), mul_zero, zero_mul]

/-- Only the variation of the background on the support matters. -/
theorem dipolePatchCore_lip (hr : 1 < r) (hrL : r < L) (hh : 0 < h) (hM : 0 ≤ M)
    {g : X → ℝ} (hg : ∀ x y, dist x v ≤ L*h → dist y v ≤ L*h →
      |g x - g y| ≤ M*dist x y) (x y : X) :
    |dipolePatchCore h r L v g x - dipolePatchCore h r L v g y| ≤
      (1 + gateSlope r L * L)*M*h^2*dist x y := by
  have hL : 0 < L := by linarith
  have hk : 0 ≤ gateSlope r L := div_nonneg (by norm_num) (dipoleGate_denom hr hrL).le
  wlog ho : dist x v ≤ dist y v generalizing x y
  · rw [abs_sub_comm, dist_comm x y]
    exact this y x (le_of_not_ge ho)
  by_cases hfar : L*h ≤ dist x v
  · rw [dipolePatchCore_zero hr hrL hh hfar, dipolePatchCore_zero hr hrL hh (hfar.trans ho),
      sub_self, abs_zero]
    positivity
  have hx := le_of_not_ge hfar
  have hn : |g v - g x| ≤ M*(L*h) := by
    rw [abs_sub_comm]
    exact (hg x v hx (by rw [dist_self]; positivity)).trans (mul_le_mul_of_nonneg_left hx hM)
  have he : dipolePatchCore h r L v g x - dipolePatchCore h r L v g y =
      h^2 * ((dipoleGate r L (dist x v / h) - dipoleGate r L (dist y v / h)) * (g v - g x) +
      dipoleGate r L (dist y v / h) * (g y - g x)) := by
    unfold dipolePatchCore
    ring
  have hy : |dipoleGate r L (dist y v / h) * (g y - g x)| ≤ M*dist x y := by
    rcases le_total (L*h) (dist y v) with hy | hy
    · rw [dipoleGate_zero hr hrL ((le_div_iff₀ hh).mpr hy), zero_mul, abs_zero]
      positivity
    rw [abs_mul, abs_sub_comm (g y)]
    exact (mul_le_mul (dipoleGate_bound hr hrL _) (hg x y hx hy) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have hp := mul_le_mul (gate_dist hr hrL hh x y v) hn (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp hy)) (sq_nonneg h)).trans_eq
    (by field_simp; ring)

private def part (B : ℝ) (v x : X) :=
  regKernel B x v - regKernel B x (-v) - 1/‖x-(-v)‖

private theorem support_far (hv : ‖v‖ = b) (hb : L*h ≤ b) (hx : dist x v ≤ L*h) :
    b ≤ dist x (-v) := by
  have ht := dist_triangle_left v (-v) x
  rw [opposite_dist hv] at ht
  linarith

private theorem part_lip (hpos : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hb : L*h ≤ b) (hB : b+L*h ≤ B) (x y : X) (hx : dist x v ≤ L*h) (hy : dist y v ≤ L*h) :
    |part B v x - part B v y| ≤ slopeError B b * dist x y := by
  have hxB : ‖x‖ ≤ B := by rw [dist_eq_norm] at hx; linarith [norm_sub_norm_le x v]
  have hyB : ‖y‖ ≤ B := by rw [dist_eq_norm] at hy; linarith [norm_sub_norm_le y v]
  have hc := (reciprocal_bound hpos (support_far hv hb hx) (support_far hv hb hy)).trans
    (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (-v)) (by positivity))
  unfold part
  rw [← dist_eq_norm, ← dist_eq_norm, sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add (regular_diff hpos hbB hv hxB hyB) hc)).trans ?_
  unfold slopeError
  have hp : 0 ≤ (1/b^2) * dist x y := by positivity
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]

private theorem dipolePatch_eq (B h r L : ℝ) (v x : X) :
    dipolePatch B h r L v x = dipolePatchCore h r L v (part B v) x -
      dipolePatchCore h r L (-v) (part B (-v)) x := by
  simp only [dipolePatch, dipolePatchCore, part, neg_neg]

/-- Coefficient of h² in the Lipschitz bound for the two-pole correction. -/
def patchSlope (B b r L : ℝ) := 2 * (1 + gateSlope r L * L) * slopeError B b

theorem dipolePatch_lip (hpos : 0 < b) (hbB : b < B) (hr : 1 < r) (hrL : r < L)
    (hv : ‖v‖ = b) (hh : 0 < h) (hb : L*h ≤ b) (hB : b+L*h ≤ B) (x y : X) :
    |dipolePatch B h r L v x - dipolePatch B h r L v y| ≤
      patchSlope B b r L * h^2 * dist x y := by
  have hm : 0 ≤ slopeError B b := by
    have hn := regSlope_nonneg (hpos.trans hbB) hbB hpos.le
    unfold slopeError
    positivity
  have hneg : ‖-v‖ = b := by rw [norm_neg, hv]
  have h₁ := dipolePatchCore_lip hr hrL hh hm (part_lip hpos hbB hv hb hB) x y
  have h₂ := dipolePatchCore_lip hr hrL hh hm (part_lip hpos hbB hneg hb hB) x y
  rw [dipolePatch_eq, dipolePatch_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold patchSlope; ring))

private def patched (B h r L : ℝ) (v x : X) := trial B h v x + dipolePatch B h r L v x

private theorem patched_flip (B h r L : ℝ) (v x : X) :
    patched B h r L (-v) x = -patched B h r L v x := by
  simp only [patched, trial, dipolePatch, neg_neg]
  ring

private theorem patched_near (hr : 1 < r) (hrL : r < L) (hv : ‖v‖ = b)
    (hh : 0 < h) (hb : L*h ≤ b) (hx : dist x v ≤ r*h) :
    patched B h r L v x = h^2 * shellNewton h (dist x v) + h^2 * part B v v := by
  have hd := support_far hv hb (hx.trans (mul_le_mul_of_nonneg_right hrL.le hh.le))
  have hhb : h ≤ b := by nlinarith
  rw [patched, dipolePatch_eq, dipolePatchCore_zero hr hrL hh (hb.trans hd), sub_zero,
    dipolePatchCore, dipoleGate_one hr hrL ((div_le_iff₀ hh).mpr hx), trial_eq, newtonPair,
    shellNewton_outside hh (hhb.trans hd), part, part, ← dist_eq_norm, ← dist_eq_norm]
  ring

private theorem patched_at (hr : 1 < r) (hrL : r < L) (hv : ‖v‖ = b)
    (hh : 0 < h) (hb : L*h ≤ b) :
    patched B h r L v v = trial B h v v := by
  rw [patched, dipolePatch_eq, dipolePatchCore_zero hr hrL hh
    (show L*h ≤ dist v (-v) by rw [opposite_dist hv]; linarith [norm_nonneg v])]
  simp [dipolePatchCore]

private theorem patched_cone (hr : 1 < r) (hrL : r < L) (hv : ‖v‖ = b)
    (hh : 0 < h) (hb : L*h ≤ b) (hx : dist x v ≤ h) :
    patched B h r L v x = trial B h v v - dist x v := by
  rw [← patched_at (B := B) hr hrL hv hh hb,
    patched_near hr hrL hv hh hb (show dist x v ≤ r*h by nlinarith),
    patched_near hr hrL hv hh hb (show dist v v ≤ r*h by rw [dist_self]; positivity),
    dist_self, shellNewton_inside hh dist_nonneg hx, shellNewton_inside hh le_rfl hh.le,
    mul_div_cancel₀ _ (by positivity : h^2 ≠ 0), mul_div_cancel₀ _ (by positivity : h^2 ≠ 0)]
  ring

private theorem patched_lip_near (hr : 1 < r) (hrL : r < L) (hv : ‖v‖ = b)
    (hh : 0 < h) (hb : L*h ≤ b) (hx : dist x v ≤ r*h) (hy : dist y v ≤ r*h) :
    |patched B h r L v x - patched B h r L v y| ≤ dist x y := by
  rw [patched_near hr hrL hv hh hb hx, patched_near hr hrL hv hh hb hy, add_sub_add_right_eq_sub]
  exact (shellNewton_scaled_lipschitz hh dist_nonneg dist_nonneg).trans (abs_dist_sub_le x y v)

/-- The symmetric estimate avoids having to select the same distant pole at
both endpoints. -/
private theorem single_exterior (hh : 0 < h) {c : X} (hx : h ≤ dist x c)
    (hy : h ≤ dist y c) :
    |h^2 * shellNewton h (dist x c) - h^2 * shellNewton h (dist y c)| ≤
      (h^2 / (dist x c)^2 + h^2 / (dist y c)^2) * dist x y / 2 := by
  have hx' := hh.trans_le hx
  have hy' := hh.trans_le hy
  have hp : 2*(h^2/(dist x c * dist y c)) ≤ h^2/(dist x c)^2 + h^2/(dist y c)^2 := by
    field_simp
    nlinarith [sq_nonneg (dist x c - dist y c)]
  rw [shellNewton_outside hh hx, shellNewton_outside hh hy,
    show h^2*(1/dist x c) - h^2*(1/dist y c) =
      (h^2/(dist x c * dist y c)) * (dist y c - dist x c) by field_simp,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2/(dist x c * dist y c)), abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y c) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hp (dist_nonneg (x := x) (y := y))]

private theorem exterior_sum (hpos : 0 < b) (hr : 1 < r) (hv : ‖v‖ = b) (hh : 0 < h)
    (hx : r*h ≤ dist x v) (hn : r*h ≤ dist x (-v)) :
    h^2/(dist x v)^2 + h^2/(dist x (-v))^2 ≤ 1/r^2 + h^2/b^2 := by
  have hr0 : 0 < r := by linarith
  have hs {d : ℝ} (hd : r*h ≤ d) : h^2/d^2 ≤ 1/r^2 := by
    apply (div_le_div_of_nonneg_left (sq_nonneg h) (by positivity)
      (pow_le_pow_left₀ (by positivity) hd 2)).trans_eq
    field_simp
  have ht {d : ℝ} (hd : b ≤ d) : h^2/d^2 ≤ h^2/b^2 :=
    div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (pow_le_pow_left₀ hpos.le hd 2)
  have htri := dist_triangle_left v (-v) x
  rw [opposite_dist hv] at htri
  by_cases hfar : b ≤ dist x (-v)
  · exact add_le_add (hs hx) (ht hfar)
  rw [add_comm]
  exact add_le_add (hs hn) (ht (by linarith))

theorem newtonPair_exterior (hpos : 0 < b) (hr : 1 < r) (hv : ‖v‖ = b) (hh : 0 < h)
    (hx₁ : r*h ≤ dist x v) (hy₁ : r*h ≤ dist y v)
    (hx₂ : r*h ≤ dist x (-v)) (hy₂ : r*h ≤ dist y (-v)) :
    |newtonPair h v (-v) x - newtonPair h v (-v) y| ≤ (1/r^2 + h^2/b^2) * dist x y := by
  have hh' : h ≤ r*h := by nlinarith
  unfold newtonPair
  rw [sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add (single_exterior hh (hh'.trans hx₁) (hh'.trans hy₁))
    (single_exterior hh (hh'.trans hx₂) (hh'.trans hy₂)))).trans ?_
  have hsum := add_le_add (exterior_sum hpos hr hv hh hx₁ hx₂) (exterior_sum hpos hr hv hh hy₁ hy₂)
  linarith only [mul_le_mul_of_nonneg_right hsum (dist_nonneg (x := x) (y := y))]

open scoped InnerProductSpace NNReal

theorem dipolePatchCore_gradient_zero (hr : 1 < r) (hrL : r < L) (hh : 0 < h)
    {g : X → ℝ} (hx : L*h < dist x v) :
    gradient (dipolePatchCore h r L v g) x = 0 := by
  have he : dipolePatchCore h r L v g =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [(continuousAt_id.dist (continuousAt_const (y := v))).eventually
      (lt_mem_nhds hx)] with y hy
    exact dipolePatchCore_zero hr hrL hh (le_of_lt hy)
  rw [he.gradient_eq, gradient_fun_const]

/-- The two closed support balls are disjoint. Each point has a neighborhood
on which one of the corrections vanishes, including points at either cutoff. -/
theorem dipolePatch_dirichlet_split (hpos : 0 < b) (hbB : b < B) (hv : ‖v‖ = b)
    (hr : 1 < r) (hrL : r < L) (hh : 0 < h) (hb : L*h < b) (hB : b+L*h < B) :
    dirichlet B (dipolePatch B h r L v) =
      dirichlet B (dipolePatchCore h r L v
        (fun z => regKernel B z v - regKernel B z (-v) - 1/‖z-(-v)‖)) +
      dirichlet B (dipolePatchCore h r L (-v)
        (fun z => regKernel B z (-v) - regKernel B z v - 1/‖z-v‖)) := by
  have hm : 0 ≤ slopeError B b := by
    have hn := regSlope_nonneg (hpos.trans hbB) hbB hpos.le
    unfold slopeError
    positivity
  have hL : 0 < L := by linarith
  have hk : 0 ≤ gateSlope r L := div_nonneg (by norm_num) (dipoleGate_denom hr hrL).le
  let K := NNReal.mk ((1 + gateSlope r L * L) * slopeError B b * h^2) (by positivity)
  let g := fun p : X => dipolePatchCore h r L p (part B p)
  have hg (p : X) (hp : ‖p‖ = b) : LipschitzOnWith K (g p) (closedBall 0 B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Real.dist_eq]
    exact dipolePatchCore_lip hr hrL hh hm (part_lip hpos hbB hp hb.le hB.le) x y
  have hz (x : X) : ⟪gradient (g (-v)) x, gradient (g v) x⟫_ℝ = 0 := by
    by_cases hx : L*h < dist x v
    · have he : gradient (g v) x = 0 := dipolePatchCore_gradient_zero hr hrL hh hx
      rw [he, inner_zero_right]
    have hy := hb.trans_le (support_far hv hb.le (le_of_not_gt hx))
    have he : gradient (g (-v)) x = 0 := dipolePatchCore_gradient_zero hr hrL hh hy
    rw [he, inner_zero_left]
  have hp : pairing B (g (-v)) (g v) = 0 := by simp [pairing, hz]
  have he : dipolePatch B h r L v = g v - g (-v) := funext (dipolePatch_eq B h r L v)
  rw [he, ball_sub_energy (hg v hv) (hg (-v) (by rw [norm_neg, hv])), hp, mul_zero, sub_zero]
  unfold g part
  rw [neg_neg]

private theorem patched_lip_far (hpos : 0 < b) (hbB : b < B) (hr : 1 < r)
    (hrL : r < L) (hv : ‖v‖ = b) (hh : 0 < h) (hb : L*h ≤ b) (hB : b+L*h ≤ B)
    (hm : 1/r^2 + h^2/b^2 + 2*regSlope B b * h^2 + patchSlope B b r L * h^2 ≤ 1)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx₁ : r*h ≤ dist x v) (hy₁ : r*h ≤ dist y v)
    (hx₂ : r*h ≤ dist x (-v)) (hy₂ : r*h ≤ dist y (-v)) :
    |patched B h r L v x - patched B h r L v y| ≤ dist x y := by
  have hk := mul_le_mul_of_nonneg_left (regular_diff hpos hbB hv hx hy) (sq_nonneg h)
  have hn := newtonPair_exterior hpos hr hv hh hx₁ hy₁ hx₂ hy₂
  unfold patched
  rw [trial_eq, trial_eq, add_sub_add_comm, add_sub_add_comm (newtonPair _ _ _ _), ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hn (show _ ≤ h^2 * (2*regSlope B b * dist x y) from ?_)))
    (dipolePatch_lip hpos hbB hr hrL hv hh hb hB x y)).trans ?_
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact hk
  · linarith only [mul_le_mul_of_nonneg_right hm (dist_nonneg (x := x) (y := y))]

private theorem patched_lip (hpos : 0 < b) (hbB : b < B) (hr : 1 < r)
    (hrL : r < L) (hv : ‖v‖ = b) (hh : 0 < h) (hb : L*h ≤ b) (hB : b+L*h ≤ B)
    (hm : 1/r^2 + h^2/b^2 + 2*regSlope B b * h^2 + patchSlope B b r L * h^2 ≤ 1)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |patched B h r L v x - patched B h r L v y| ≤ dist x y := by
  refine across_sphere (P := fun _ => True) (c := -v) (R := r*h)
    (fun _ _ _ => trivial) ?_ ?_ hx hy trivial trivial
  · intro x y _ _ hx₂ hy₂
    have hn := patched_lip_near (B := B) hr hrL (show ‖-v‖ = b by rw [norm_neg, hv]) hh hb hx₂ hy₂
    rw [patched_flip, patched_flip, neg_sub_neg, abs_sub_comm] at hn
    exact hn
  · intro x y hx hy _ _ hx₂ hy₂
    refine across_sphere (P := fun z => r*h ≤ dist z (-v)) (c := v) (R := r*h)
      ?_ (fun _ _ _ _ => patched_lip_near hr hrL hv hh hb) ?_ hx hy hx₂ hy₂
    · intro z _ hz
      have hle := mul_le_mul_of_nonneg_right hrL.le hh.le
      exact (hle.trans hb).trans (support_far hv hb (hz.le.trans hle))
    · intro u w hu hw hu₂ hw₂ hu₁ hw₁
      exact patched_lip_far hpos hbB hr hrL hv hh hb hB hm hu hw hu₁ hw₁ hu₂ hw₂

/-- For fixed radii 1 < r < L the patch preserves the center values, obeys the
unit Lipschitz constraint on the entire control ball, and gives exact cones
on both charge balls, at all sufficiently small positive h. -/
theorem dipolePatch_admissible (hpos : 0 < b) (hbB : b < B) (hr : 1 < r)
    (hrL : r < L) (hv : ‖v‖ = b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      dipolePatch B h r L v v = 0 ∧ dipolePatch B h r L v (-v) = 0 ∧
      (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B →
        |(trial B h v + dipolePatch B h r L v) x -
          (trial B h v + dipolePatch B h r L v) y| ≤ dist x y) ∧
      (∀ x, dist x v ≤ h → (trial B h v + dipolePatch B h r L v) x = trial B h v v - dist x v) ∧
      (∀ x, dist x (-v) ≤ h →
        (trial B h v + dipolePatch B h r L v) x = trial B h v (-v) + dist x (-v)) := by
  let S := {h : ℝ | L*h < b ∧ b+L*h < B ∧
    1/r^2 + h^2/b^2 + 2*regSlope B b * h^2 + patchSlope B b r L * h^2 < 1}
  have ho : IsOpen S := by
    unfold S
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hz : (0:ℝ) ∈ S := by
    have hh : 1/r^2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    simpa [S, hpos, hbB] using hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with h hh hs
  change 0 < h at hh
  obtain ⟨hb,hB,hm⟩ := hs
  have hneg : ‖-v‖ = b := by rw [norm_neg, hv]
  refine ⟨add_eq_left.mp (patched_at (B := B) hr hrL hv hh hb.le), ?_,
    fun _ _ => patched_lip hpos hbB hr hrL hv hh hb.le hB.le hm.le,
    fun _ => patched_cone hr hrL hv hh hb.le, ?_⟩
  · rw [dipolePatch_eq, dipolePatchCore_zero hr hrL hh
      (show L*h ≤ dist (-v) v by rw [dist_comm, opposite_dist hv]; linarith)]
    simp [dipolePatchCore]
  · intro x hx
    have hn := patched_cone (B := B) hr hrL hneg hh hb.le hx
    rw [patched_flip, show trial B h (-v) (-v) = -trial B h v (-v) by
      simp only [trial, neg_neg]; ring] at hn
    change patched B h r L v x = _
    linarith only [hn]

/-- Exact additive cost of the admissible dipole patch. -/
theorem dipolePatch_energy (hpos : 0 < b) (hbB : b < B) (hr : 1 < r)
    (hrL : r < L) (hv : ‖v‖ = b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      dirichlet B (trial B h v + dipolePatch B h r L v) =
        cost (offset B b) h + dirichlet B (dipolePatch B h r L v) := by
  filter_upwards [Ioo_mem_nhdsGT hpos, Ioo_mem_nhdsGT (sub_pos.mpr hbB),
    dipolePatch_admissible hpos hbB hr hrL hv] with h hh hs ha
  exact cone_energy_split hv hh.1 hh.2.le (by linarith [hs.2]) ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2

end Neumann
