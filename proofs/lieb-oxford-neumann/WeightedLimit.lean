-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBalance
public import WeightedMass
public import WeightedOptimal
public import WeightedSmoothTrial
public import WeightedSmooth
public import WeightedDiscrete
public import WeightedHard

@[expose] public section

/-! # Pass from the Gaussian step to a local minimum -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {P : Profiles} {D : Domain n} {p q : Space n} {b l : ℝ}
variable {u : Space n → ℝ} {g f : ℕ → Space n → ℝ}

private theorem loss_mono {w : Space n → ℝ} (hi : Integrable w)
    (hw : ∀ x, D.w x ≤ w x) (p : Space n) {L : ℝ → ℝ} {s : ℝ}
    (hL : Continuous L) (hu : Continuous u) (hs : 0 ≤ s)
    (hb : ∀ x, L ‖x - p‖ - u x ≤ s) :
    loss D.w L p u ≤ loss w L p u := by
  have hi' := loss_integrable D.int D.off hL hu p
  have hj : Integrable (fun x => w x * max (L ‖x - p‖ - u x) 0 ^ 2) := by
    have hc : Continuous (fun x => max (L ‖x - p‖ - u x) 0 ^ 2) := by fun_prop
    refine (hi.mul_const (s^2)).mono' (hi.1.mul hc.aestronglyMeasurable) ?_
    filter_upwards with x
    have hn := (D.nn x).trans (hw x)
    rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right ..) (max_le (hb x) hs) 2) hn
  exact integral_mono hi' hj fun x => mul_le_mul_of_nonneg_right (hw x) (sq_nonneg _)

theorem penalty_mono {w : Space n → ℝ} (hi : Integrable w)
    (hw : ∀ x, D.w x ≤ w x) (p q : Space n) (hu : P.Good u) :
    penalty P D.w p q u ≤ penalty P w p q u := by
  have hs := (P.bL 0).1.trans (P.bL 0).2
  apply add_le_add
  · exact loss_mono hi hw p P.hL.continuous hu.1.continuous hs fun x =>
      (sub_le_self _ (hu.2 x).1).trans (P.bL _).2
  · refine loss_mono hi hw q P.hU.continuous.neg hu.1.continuous.neg hs fun x => ?_
    simp only [neg_sub_neg]
    exact (sub_le_self _ (P.bU _).1).trans (hu.2 x).2

/-- The energy and the obstacle penalty may be evaluated on different approximants
as long as the two sequences have the same pointwise limit. -/
theorem cost_lsc (D : Domain n) (p q : Space n) (hu : P.Good u) (hg : ∀ j, P.Good (g j))
    (hf : ∀ j, P.Good (f j))
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x)))
    (ht' : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    {C : ℝ} (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      energy D.w (g j) + l * penalty P D.w p q (f j) ≤ C + ε) :
    cost P D.w l p q u ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := (penalty_tendsto D p q hf ht').const_mul l
  have hi := h.eventually (lt_mem_nhds (show l * penalty P D.w p q u - ε / 2 <
      l * penalty P D.w p q u by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((he (ε/2) (by positivity)).and hi)
  rw [cost, ← le_sub_iff_add_le]
  apply energy_lsc D.int D.nn D.anti D.off D.cont
    (g := fun j => g (j + N)) (fun j => (hg _).1) hu.1
    (fun x => (ht x).comp (tendsto_add_atTop_nat N))
  intro j
  obtain ⟨ha, hb⟩ := hN (j + N) (Nat.le_add_left _ _)
  change _ < l * penalty P D.w p q (f (j + N)) at hb
  linarith only [ha,hb]

variable {ι : Type} [Fintype ι] {S : Shells ι}
variable {a : ℕ → ℝ}

theorem aligned_limit (ho : ∀ j, Aligned b p q (f j))
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) : Aligned b p q u :=
  fun r t e he hr ht' hp hq =>
    ordered_tendsto (fun j => ho j r t e he hr ht' hp hq) ht

private theorem smoothed_limit
    (ha : ∀ j, 0 < a j) (ha' : Tendsto a atTop (𝓝 0))
    (he : ∀ j x, (f j x - g j x) / a j =
      l * (max (P.L ‖x - p‖ - f j x) 0 - max (f j x - P.U ‖x - q‖) 0))
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) (x : Space n) :
    Tendsto (fun j => g j x) atTop (𝓝 (u x)) := by
  have hd (j) : g j x = f j x - l * (max (P.L ‖x - p‖ - f j x) 0 -
      max (f j x - P.U ‖x - q‖) 0) * a j := by
    rw [← he, div_mul_cancel₀ _ (ha j).ne', sub_sub_cancel]
  simp_rw [hd]
  have hv := ht x
  have hh := (((hv.const_sub (P.L ‖x - p‖)).max (tendsto_const_nhds (x := (0:ℝ)))).sub
    ((hv.sub_const (P.U ‖x - q‖)).max (tendsto_const_nhds (x := (0:ℝ))))).const_mul l
  simpa only [mul_zero, sub_zero] using hv.sub (hh.mul ha')

private theorem step_bound (hi : Integrable (S.weight (n := n)))
    (hj : Integrable (fun x : Space n => S.weight x * ‖x‖ ^ 3))
    (hw : ∀ x, D.w x ≤ S.weight x) (hl : 0 ≤ l)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hA : h * S.A ≤ 1)
    (hu : P.Good u)
    (he : ∀ x, (u x - heatAverage h u (drift S.force h x)) / h =
      l * (max (P.L ‖x - p‖ - u x) 0 - max (u x - P.U ‖x - q‖) 0))
    {v : Space n → ℝ} (hv : Measurable v) (bv : ∀ x, v x ∈ Icc 0 P.s) :
    energy D.w (heatAverage h u ∘ drift S.force h) + l * penalty P D.w p q u ≤
    jump S.weight (drift S.force h) h v + l * penalty P S.weight p q v +
      P.s * P.K * constant S n * Real.sqrt h := by
  obtain ⟨hd,hb⟩ := S.balance hi hj hh hh'
  have hT := S.lip (n := n) hh.le hA
  have hm := transition_lipschitz hh hu.1 hT
  have hs : 0 ≤ P.s := (P.bL 0).1.trans (P.bL 0).2
  have hx : energy D.w (heatAverage h u ∘ drift S.force h) ≤
      energy S.weight (heatAverage h u ∘ drift S.force h) :=
    integral_mono (energy_int D.int hm) (energy_int hi hm)
      (fun x => mul_le_mul_of_nonneg_right (hw x) (sq_nonneg _))
  have hy := energy_le_jump hh hT hu.1.continuous.measurable hu.2 S.weight_nn hi
  have hz := stationary_optimal hh hl S.weight_nn hi hT.continuous.measurable hu he hv bv hd
  refine (add_le_add (hx.trans hy) (mul_le_mul_of_nonneg_left
    (penalty_mono hi hw p q hu) hl)).trans (hz.trans (add_le_add le_rfl ?_))
  apply (div_le_iff₀ hh).mpr
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ P.s * P.K)).trans_eq (by ring)

theorem admissible_steps (S : Shells ι) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝[>] 0) ∧
      ∀ j, 0 < a j ∧ a j ≤ 1 ∧ a j * S.A ≤ 1 := by
  have hs : Tendsto (fun x : ℝ => x * S.A) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (continuousAt_id.mul continuousAt_const :
        ContinuousAt (fun x : ℝ => x * S.A) 0))
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 ∧ h * S.A ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      hs.eventually (gt_mem_nhds zero_lt_one)] with x hx hy hz
    exact ⟨hx, le_of_lt hy, le_of_lt hz⟩
  obtain ⟨a,ha⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually he)
  exact ⟨fun j => a (j+N), ha.comp (tendsto_add_atTop_nat N),
    fun j => hN _ (Nat.le_add_left N j)⟩

/-- Remove the time step before removing exterior confinement. -/
theorem Shells.confined (hi : Integrable (S.weight (n := n)))
    (hj : Integrable (fun x : Space n => S.weight x * ‖x‖ ^ 3))
    (hw : ∀ x, D.w x ≤ S.weight x) (hb : ∀ i, b ≤ S.R i)
    (P : Profiles) (p q : Space n) (hl : 0 ≤ l) :
    ∃ u, P.Good u ∧ Aligned b p q u ∧
      ∀ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v → (∀ x, v x ∈ Icc 0 P.s) →
        cost P D.w l p q u ≤ cost P S.weight l p q v := by
  obtain ⟨a, ha, h⟩ := admissible_steps S
  choose f hf ho he using fun j => S.discrete hb P p q hl (h j).1 (h j).2.2
  obtain ⟨u, hu, φ, hφ, ht⟩ := good_subseq hf
  have ht' := ha.comp hφ.tendsto_atTop
  have hz := tendsto_nhds_of_tendsto_nhdsWithin ht'
  let g := fun j => heatAverage (a j) (f j) ∘ drift S.force (a j)
  have hg (j) : P.Good (g j) := by
    have hT := S.lip (n := n) (h j).1.le (h j).2.2
    exact ⟨transition_lipschitz (h j).1 (hf j).1 hT, fun _ =>
      heatAverage_bounds (h j).1 (hf j).1.continuous.measurable (hf j).2 _⟩
  have hlim := smoothed_limit (f := f ∘ φ) (g := g ∘ φ)
    (fun j => (h (φ j)).1) hz (fun j => he (φ j)) ht
  refine ⟨u,hu,aligned_limit (f := f ∘ φ) (fun j => ho (φ j)) ht, ?_⟩
  intro J v hv bv
  apply cost_lsc D p q hu (g := g ∘ φ) (f := f ∘ φ)
    (fun j => hg (φ j)) (fun j => hf (φ j)) hlim ht
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  have hr : Tendsto (fun j => P.s * P.K * constant S n * Real.sqrt (a (φ j)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      hz.sqrt.const_mul (P.s * P.K * constant S n)
  have hjump := jump_trial S.weight_nn hi hj S.cont_force S.force_bound hv hε'
  filter_upwards [ht'.eventually hjump, hr.eventually (gt_mem_nhds hε')] with j h₁ h₂
  have hstep := step_bound hi hj hw hl (h (φ j)).1 (h (φ j)).2.1 (h (φ j)).2.2
    (hf (φ j)) (he (φ j)) hv.continuous.measurable bv
  apply hstep.trans
  change jump S.weight (drift S.force (a (φ j))) (a (φ j)) v ≤ _ at h₁
  unfold cost
  linarith only [h₁,h₂]

end Weighted
