-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHeat

@[expose] public section

/-! # Iteration with two independent penalties

Adapted from the monotone iteration in Mohan Kolli's Neumann companion `HeatIteration`.
Both lattice terms use the previous iterate at the current point. The two obstacles
may cross. The common limit has every order shared by the data and the transition.
-/

noncomputable section

namespace Weighted

open Set Filter
open scoped NNReal Topology

variable {n : ℕ} {K : ℝ≥0} {h a s r t lam : ℝ} {e : Space n}
  {T : Space n → Space n} {L U u v : Space n → ℝ}

/-- One explicit update with penalty coefficient `a = h * lam`. -/
def heatStep (h a : ℝ) (T : Space n → Space n) (L U u : Space n → ℝ) (x : Space n) :=
  (heatAverage h u (T x) + a * max (L x) (u x) + a * min (U x) (u x)) / (1 + 2 * a)

private theorem step_lipschitz (hh : 0 < h) (ha : 0 ≤ a) (hT : LipschitzWith 1 T)
    (hL : LipschitzWith K L) (hU : LipschitzWith K U) (hu : LipschitzWith K u) :
    LipschitzWith K (heatStep h a T L U u) := by
  have hp := transition_lipschitz hh hu hT
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := hp.dist_le_mul x y
  have h₂ := (hL.max hu).dist_le_mul x y
  have h₃ := (hU.min hu).dist_le_mul x y
  simp only [max_self, Real.dist_eq, Function.comp_apply] at h₁ h₂ h₃
  rw [Real.dist_eq, heatStep, heatStep, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < 1 + 2 * a), div_le_iff₀ (by positivity),
    add_sub_add_comm, add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left h₃ ha]

private theorem step_bounds (hh : 0 < h) (ha : 0 ≤ a)
    (bL : ∀ x, L x ≤ s) (bU : ∀ x, 0 ≤ U x)
    (hu : Measurable u) (bu : ∀ x, u x ∈ Icc 0 s) (T : Space n → Space n)
    (x : Space n) : heatStep h a T L U u x ∈ Icc 0 s := by
  have hp := heatAverage_bounds hh hu bu (T x)
  have h₁ : 0 ≤ max (L x) (u x) := (bu x).1.trans (le_max_right _ _)
  have h₂ : 0 ≤ min (U x) (u x) := le_min (bU x) (bu x).1
  unfold heatStep
  constructor
  · exact div_nonneg (add_nonneg (add_nonneg hp.1 (mul_nonneg ha h₁))
      (mul_nonneg ha h₂)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    have h₃ := max_le (bL x) (bu x).2
    have h₄ := (min_le_right (U x) (u x)).trans (bu x).2
    linarith only [hp.2, mul_le_mul_of_nonneg_left h₃ ha, mul_le_mul_of_nonneg_left h₄ ha]

private theorem step_mono (hh : 0 < h) (ha : 0 ≤ a)
    (hu : LipschitzWith K u) (hv : LipschitzWith K v) (huv : u ≤ v)
    (T : Space n → Space n) (L U : Space n → ℝ) :
    heatStep h a T L U u ≤ heatStep h a T L U v := by
  intro x
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (heatAverage_mono hh hu hv huv (T x))
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (huv x)) ha))
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl (huv x)) ha)) (by positivity)

private theorem step_order (hh : 0 < h) (ha : 0 ≤ a)
    (hL : Ordered r t e L) (hU : Ordered r t e U)
    (hT : ∀ v, Ordered r t e v → Ordered r t e (v ∘ T)) (ho : Ordered r t e u)
    (hu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ s) :
    Ordered r t e (heatStep h a T L U u) := by
  intro c hc x y hd hz
  have hp := ho.transition hu bu hh hT c hc x y hd hz
  have hm := ho c hc x y hd hz
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add hp
      (mul_le_mul_of_nonneg_left (max_le_max (hL c hc x y hd hz) hm) ha))
      (mul_le_mul_of_nonneg_left (min_le_min (hU c hc x y hd hz) hm) ha)) (by positivity)

private theorem step_tendsto (hh : 0 < h) {f : ℕ → Space n → ℝ}
    (hm : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ s)
    (hl : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (a : ℝ) (T : Space n → Space n) (L U : Space n → ℝ) (x : Space n) :
    Tendsto (fun j => heatStep h a T L U (f j) x) atTop (𝓝 (heatStep h a T L U u x)) := by
  have ht := heatAverage_tendsto hh hm hb hl (T x)
  exact ((ht.add ((tendsto_const_nhds.max (hl x)).const_mul a)).add
    ((tendsto_const_nhds.min (hl x)).const_mul a)).div_const _

/-- The update is monotone on the invariant class, where its integrals converge. -/
theorem heatStep_iteration (hh : 0 < h) (ha : 0 ≤ a) (hT : LipschitzWith 1 T)
    (hL : LipschitzWith K L) (hU : LipschitzWith K U) (hs : 0 ≤ s)
    (bL : ∀ x, L x ≤ s) (bU : ∀ x, 0 ≤ U x) :
    ∃ f : ℕ → Space n → ℝ, f 0 = 0 ∧ (∀ j, f (j+1) = heatStep h a T L U (f j)) ∧
      Monotone f ∧ ∀ j, LipschitzWith K (f j) ∧ ∀ x, f j x ∈ Icc 0 s := by
  let F := {u : Space n → ℝ // LipschitzWith K u ∧ ∀ x, u x ∈ Icc 0 s}
  let z : F := ⟨0, LipschitzWith.const' 0, fun _ => ⟨le_rfl, hs⟩⟩
  let S : F → F := fun u => ⟨heatStep h a T L U u.val,
    step_lipschitz hh ha hT hL hU u.property.1,
    step_bounds hh ha bL bU u.property.1.continuous.measurable u.property.2 T⟩
  have hS : Monotone S := fun u v huv =>
    step_mono hh ha u.property.1 v.property.1 huv T L U
  have h0 : z ≤ S z := fun x => ((S z).property.2 x).1
  have hm := hS.monotone_iterate_of_le_map h0
  refine ⟨fun j => (S^[j] z).val, rfl, ?_, fun _ _ hij => hm hij, fun j => (S^[j] z).property⟩
  intro j
  exact congrArg Subtype.val (Function.iterate_succ_apply' S j z)

private theorem stationary_eq (hh : h ≠ 0) (ha : 1 + 2 * (h * lam) ≠ 0)
    (hf : heatStep h (h * lam) T L U u = u) (x : Space n) :
    (u x - heatAverage h u (T x)) / h =
      lam * (max (L x - u x) 0 - max (u x - U x) 0) := by
  have hx := congrFun hf x
  rw [heatStep, div_eq_iff ha] at hx
  have h₁ := max_sub_sub_right (L x) (u x) (u x)
  have h₂ := max_sub_sub_left (u x) (U x) (u x)
  rw [sub_self] at h₁ h₂
  rw [h₁, h₂, div_eq_iff hh]
  linarith only [hx]

/-- The increasing limit satisfies the discrete stationary equation. No order assumption
is needed to obtain the limit. For aligned obstacles it has the displaced-sphere order. -/
theorem stationary (hh : 0 < h) (hlam : 0 ≤ lam) (hT : LipschitzWith 1 T)
    (hL : LipschitzWith K L) (hU : LipschitzWith K U) (hs : 0 ≤ s)
    (bL : ∀ x, L x ≤ s) (bU : ∀ x, 0 ≤ U x) :
    ∃ u, LipschitzWith K u ∧ (∀ x, u x ∈ Icc 0 s) ∧
      (∀ x, (u x - heatAverage h u (T x)) / h =
        lam * (max (L x - u x) 0 - max (u x - U x) 0)) ∧
      ∀ (r t : ℝ) (e : Space n), Ordered r t e L → Ordered r t e U →
        (∀ v, Ordered r t e v → Ordered r t e (v ∘ T)) → Ordered r t e u := by
  have ha := mul_nonneg hh.le hlam
  obtain ⟨f, h0, hi, hm, hf⟩ := heatStep_iteration hh ha hT hL hU hs bL bU
  let u : Space n → ℝ := fun x => ⨆ j, f j x
  have hl (x : Space n) : Tendsto (fun j => f j x) atTop (𝓝 (u x)) := by
    apply tendsto_atTop_ciSup (fun i j hij => hm hij x)
    exact ⟨s, by rintro _ ⟨j, rfl⟩; exact ((hf j).2 x).2⟩
  have hmeas (j : ℕ) := (hf j).1.continuous.measurable
  have hb (j : ℕ) (x : Space n) : ‖f j x‖ ≤ s := by
    rw [Real.norm_of_nonneg ((hf j).2 x).1]
    exact ((hf j).2 x).2
  refine ⟨u, ?_, fun x => ?_, stationary_eq hh.ne' (by positivity) ?_, ?_⟩
  · exact (isClosed_setOfPred_lipschitzWith K).mem_of_tendsto (tendsto_pi_nhds.mpr hl)
      (.of_forall fun j => (hf j).1)
  · exact isClosed_Icc.mem_of_tendsto (hl x) (.of_forall fun j => (hf j).2 x)
  · funext x
    apply tendsto_nhds_unique (step_tendsto hh hmeas hb hl (h * lam) T L U x)
    have hx := (tendsto_add_atTop_iff_nat 1).mpr (hl x)
    simpa only [hi] using hx
  · intro r t e hoL hoU hoT
    have ho (j : ℕ) : Ordered r t e (f j) := by
      induction j with
      | zero =>
        rw [h0]
        exact fun _ _ _ _ _ _ => le_rfl
      | succ j ih =>
        rw [hi]
        exact step_order hh ha hoL hoU hoT ih (hmeas j) (hb j)
    intro c hc x y hd hz
    exact le_of_tendsto_of_tendsto' (hl y) (hl x) fun j => ho j c hc x y hd hz

end Weighted
