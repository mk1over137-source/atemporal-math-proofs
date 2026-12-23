-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSelect
public import WeightedAngle

@[expose] public section

/-!
# Independent outward motions for the penalized problem

Following the finite-step idea of Mohan Kolli's Neumann `HeatStepBound` and `HeatPath`,
bisect each interval repeatedly. The selected functions minimize exactly, so each
bisection halves the total quadratic error without creating a selection error.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {P : Profiles} {D : Domain n} {b r t l : ℝ} {e p q : Space n}

private theorem quadratic_antitone {f : ℝ → ℝ} (c : ℝ)
    (h : ∀ x ∈ Icc 0 b, ∀ a : ℝ, 0 ≤ a → x + a ≤ b →
      f (x + a) ≤ f x + c * a ^ 2) : AntitoneOn f (Icc 0 b) := by
  have hd (k : ℕ) : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, x ≤ y →
      f y ≤ f x + (2 : ℝ)⁻¹ ^ k * (c * (y - x) ^ 2) := by
    induction k with
    | zero =>
      intro x hx y hy hxy
      simpa only [pow_zero, one_mul, add_sub_cancel] using
        h x hx (y - x) (sub_nonneg.mpr hxy) (by simpa using hy.2)
    | succ k ih =>
      intro x hx y hy hxy
      let m := (x + y) / 2
      have h₁ : x ≤ m := by unfold m; linarith only [hxy]
      have h₂ : m ≤ y := by unfold m; linarith only [hxy]
      have hm : m ∈ Icc 0 b := ⟨hx.1.trans h₁, h₂.trans hy.2⟩
      have ha := ih x hx m hm h₁
      have hb := ih m hm y hy h₂
      unfold m at ha hb
      rw [pow_succ]
      linarith only [ha, hb]
  intro x hx y hy hxy
  have ht : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' ((ht.mul_const (c * (y - x) ^ 2)).const_add (f x))
    (fun k => hd k x hx y hy hxy)

private theorem reverse_order {u : Space n → ℝ} (ho : Ordered r t e u) :
    Ordered t r (-e) (fun x => -u x) := by
  intro c hc x y hxy hz
  apply neg_le_neg
  refine ho (-c) ⟨neg_le_neg hc.2, neg_le.mp hc.1⟩ y x ?_ ?_
  · simpa only [neg_smul, smul_neg] using hxy.symm
  · simpa only [inner_neg_right, neg_le_neg_iff] using hz

private theorem cost_step (D : Domain n) (hl : 0 ≤ l) (he : ‖e‖ = 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {u : Space n → ℝ} (hu : LipschitzWith P.K u)
    (ho : Ordered r t e u) {a : ℝ} (ha : 0 ≤ a) :
    let F := fun (x y : ℝ) => cost P D.w l (x • e) ((-y) • e) u
    let c := l * (P.K : ℝ) ^ 2 * ∫ z, D.w z
    F (r + a) t ≤ F r t + c * a ^ 2 ∧ F r (t + a) ≤ F r t + c * a ^ 2 := by
  have hd := ho.lower_move ((neg_nonpos.mpr ht).trans hr) he ha hr P.down P.hL hu
    D.nn D.anti D.int (loss_integrable D.int D.off P.hL.continuous hu.continuous _)
    (loss_integrable D.int D.off P.hL.continuous hu.continuous _)
  have hv := (reverse_order ho).lower_move ((neg_nonpos.mpr hr).trans ht)
    (by rwa [norm_neg]) ha ht P.up.neg P.hU.neg hu.neg D.nn D.anti D.int
    (loss_integrable D.int D.off P.hU.continuous.neg hu.continuous.neg _)
    (loss_integrable D.int D.off P.hU.continuous.neg hu.continuous.neg _)
  simp only [smul_neg, ← neg_smul] at hv
  dsimp only [cost, penalty, loss]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd hl]
  · linarith only [mul_le_mul_of_nonneg_left hv hl]

/-- The comparison at fixed penalty for two independent radial movements.
The bound holds against every competitor in the prescribed range. -/
theorem Selected.soft_aligned (hs : Selected P D b) (hl : 0 < l) (he : ‖e‖ = 1)
    {r₀ t₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 r) (ht₀ : t₀ ∈ Icc 0 t) (hr : r ≤ b) (ht : t ≤ b) :
    ∃ u, P.Good u ∧ Ordered r t e u ∧
      ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
        cost P D.w l (r • e) ((-t) • e) u ≤ cost P D.w l (r₀ • e) ((-t₀) • e) v := by
  have hex (x y : ℝ) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) :=
    hs l hl (x • e) ((-y) • e)
      (by simpa only [norm_smul, he, mul_one, Real.norm_of_nonneg hx.1] using hx.2)
      (by simpa only [norm_smul, norm_neg, he, mul_one, Real.norm_of_nonneg hy.1] using hy.2)
  choose! g hg ho hmin using hex
  let F := fun (x y : ℝ) => cost P D.w l (x • e) ((-y) • e) (g x y)
  let c := l * (P.K : ℝ) ^ 2 * ∫ z, D.w z
  have hstep (x y : ℝ) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (a : ℝ) (ha : 0 ≤ a) :=
    cost_step D hl.le he hx.1 hy.1 (hg x y hx hy).1
      (ho x y hx hy x y e he hx hy rfl rfl) ha
  have hr' : r ∈ Icc 0 b := ⟨hr₀.1.trans hr₀.2, hr⟩
  have ht' : t ∈ Icc 0 b := ⟨ht₀.1.trans ht₀.2, ht⟩
  have hx : r₀ ∈ Icc 0 b := ⟨hr₀.1, hr₀.2.trans hr⟩
  have hy : t₀ ∈ Icc 0 b := ⟨ht₀.1, ht₀.2.trans ht⟩
  have h₁ : AntitoneOn (fun x => F x t₀) (Icc 0 b) := by
    apply quadratic_antitone c
    intro x hx' a ha ha'
    have hv := hg x t₀ hx' hy
    exact (hmin (x + a) t₀ ⟨add_nonneg hx'.1 ha, ha'⟩ hy _ _ hv.1 hv.2).trans
      (hstep x t₀ hx' hy a ha).1
  have h₂ : AntitoneOn (F r) (Icc 0 b) := by
    apply quadratic_antitone c
    intro y hy' a ha ha'
    have hv := hg r y hr' hy'
    exact (hmin r (y + a) hr' ⟨add_nonneg hy'.1 ha, ha'⟩ _ _ hv.1 hv.2).trans
      (hstep r y hr' hy' a ha).2
  refine ⟨g r t, hg r t hr' ht', ho r t hr' ht' r t e he hr' ht' rfl rfl, ?_⟩
  intro J v hv hv'
  exact (h₂ hy ht' ht₀.2).trans ((h₁ hx hr' hr₀.2).trans (hmin r₀ t₀ hx hy J v hv hv'))

/-- At fixed positive penalty, the ordered selection at the new centers costs no more
than any bounded Lipschitz test at the original centers. -/
theorem Selected.soft_compare (hs : Selected P D b) (hl : 0 < l) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b) :
    ∃ u, P.Good u ∧ Ordered r t e u ∧
      ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
        cost P D.w l (r • e) ((-t) • e) u ≤ cost P D.w l p q v := by
  obtain ⟨u, hu, ho, hmin⟩ := hs.soft_aligned hl he ⟨norm_nonneg _, hp⟩ ⟨norm_nonneg _, hq⟩ hr ht
  refine ⟨u, hu, ho, ?_⟩
  intro J v hv hv'
  have hw (x y : Space n) (h : ‖x‖ = ‖y‖) : D.w x = D.w y :=
    le_antisymm (D.anti _ _ h.ge) (D.anti _ _ h.le)
  obtain ⟨z, hz, hzE, hzL, hzU, hzv⟩ := angular_polarization D.int D.off hw D.nn
    P.down P.hL.continuous P.up P.hU.continuous he hv p q
  have hz' (x) : z x ∈ Icc 0 P.s := by
    obtain ⟨y, hy⟩ := hzv x
    exact hy.symm ▸ hv' y
  refine (hmin J z hz hz').trans ?_
  unfold cost penalty
  rw [hzE]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hzL hzU) hl.le)

end Weighted
