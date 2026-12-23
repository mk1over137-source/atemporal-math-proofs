-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPath
public import WeightedLsc

@[expose] public section

/-!
# Passage from penalized costs to hard constraints

Compactness adapts Mohan Kolli's Neumann `antipodal/PoleLimit.lean`. At fixed centers,
bounded penalized costs give vanishing squared losses. Positivity on the open ball
and continuity upgrade the almost everywhere constraints to pointwise ones.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {P : Profiles} {D : Domain n} {b r t C : ℝ}
variable {e p q : Space n} {g : ℕ → Space n → ℝ} {u : Space n → ℝ}

private theorem good_compact (P : Profiles) :
    IsCompact {f : C(Space n, ℝ) | P.Good f} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have him : ContinuousMap.toFun '' {f : C(Space n, ℝ) | P.Good f} =
        {f : Space n → ℝ | LipschitzWith P.K f} ∩ {f : Space n → ℝ | ∀ x, f x ∈ Icc 0 P.s} := by
      ext f
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
        fun h => ⟨⟨f, h.1.continuous⟩, h, rfl⟩⟩
    rw [him]
    exact (isCompact_pi_infinite (s := fun _ : Space n => Icc 0 P.s)
      (fun _ => isCompact_Icc)).inter_left (isClosed_setOfPred_lipschitzWith P.K)
  · exact (LipschitzWith.uniformEquicontinuous _ P.K (fun f => f.property.1)).equicontinuous

/-- A sequence with the common range and Lipschitz bounds has a pointwise convergent
subsequence with the same bounds. -/
theorem good_subseq (hg : ∀ j, P.Good (g j)) :
    ∃ u, P.Good u ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun j => g (φ j) x) atTop (𝓝 (u x)) := by
  let F : ℕ → C(Space n, ℝ) := fun j => ⟨g j, (hg j).1.continuous⟩
  obtain ⟨f, hf, φ, hφ, ht⟩ := (good_compact P).tendsto_subseq (x := F) hg
  exact ⟨f, hf, φ, hφ, fun x => ht.eval (tendsto_const_nhds (x := x))⟩

private theorem loss_tendsto (D : Domain n) (p : Space n) {L : ℝ → ℝ} {s : ℝ}
    (hL : Continuous L) (hg : ∀ j, Continuous (g j)) (hs : 0 ≤ s)
    (hb : ∀ j x, L ‖x - p‖ - g j x ≤ s)
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => loss D.w L p (g j)) atTop (𝓝 (loss D.w L p u)) := by
  unfold loss
  refine tendsto_integral_of_dominated_convergence (fun x => D.w x * s ^ 2)
    (fun j => (loss_integrable D.int D.off hL (hg j) p).1) (D.int.mul_const _) ?_ ?_
  · intro j
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (D.nn x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right ..) (max_le (hb j x) hs) 2) (D.nn x)
  · filter_upwards with x
    exact Tendsto.const_mul _ ((((ht x).const_sub _).max tendsto_const_nhds).pow 2)

/-- At fixed centers the two penalties converge along pointwise convergent selections. -/
theorem penalty_tendsto (D : Domain n) (p q : Space n) (hg : ∀ j, P.Good (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => penalty P D.w p q (g j)) atTop (𝓝 (penalty P D.w p q u)) := by
  have hs := (P.bL 0).1.trans (P.bL 0).2
  have h₁ := loss_tendsto D p P.hL.continuous (fun j => (hg j).1.continuous) hs
    (fun j x => (sub_le_self _ ((hg j).2 x).1).trans (P.bL _).2) ht
  have h₂ := loss_tendsto D q P.hU.continuous.neg (fun j => (hg j).1.continuous.neg) hs
    (fun j x => by
      simp only [Pi.neg_apply, neg_sub_neg]
      exact (sub_le_self _ (P.bU _).1).trans ((hg j).2 x).2) (fun x => (ht x).neg)
  exact h₁.add h₂

private theorem loss_nn (D : Domain n) (L : ℝ → ℝ) (p : Space n) (u : Space n → ℝ) :
    0 ≤ loss D.w L p u :=
  integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)

private theorem lower_of_zero {L : ℝ → ℝ} (hL : Continuous L) (hu : Continuous u)
    (hz : loss D.w L p u = 0) (x : Space n) (hx : ‖x‖ < D.B) :
    L ‖x - p‖ ≤ u x := by
  let F := fun z => D.w z * max (L ‖z - p‖ - u z) 0 ^ 2
  have ha : F =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg
    (fun z => mul_nonneg (D.nn z) (sq_nonneg _)) (loss_integrable D.int D.off hL hu p)).mp hz
  have hc : ContinuousOn F {z | ‖z‖ < D.B} := by
    have hw : ContinuousOn D.w {z | ‖z‖ < D.B} :=
      fun z h => (D.cont z h).continuousWithinAt
    unfold F
    fun_prop
  have h := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae ha)
    (isOpen_lt continuous_norm continuous_const) hc continuousOn_const (show ‖x‖ < D.B from hx)
  change D.w x * max (L ‖x - p‖ - u x) 0 ^ 2 = 0 at h
  have hm := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (D.pos x hx).ne')
  exact sub_nonpos.mp ((le_max_left _ _).trans hm.le)

private theorem zero_of_lower {L : ℝ → ℝ}
    (h : ∀ x, ‖x‖ < D.B → L ‖x - p‖ ≤ u x) : loss D.w L p u = 0 := by
  have hz (x : Space n) : D.w x * max (L ‖x - p‖ - u x) 0 ^ 2 = 0 := by
    rcases lt_or_ge ‖x‖ D.B with hx | hx
    · simp [max_eq_right (sub_nonpos.mpr (h x hx))]
    · simp [D.off x hx]
  simp only [loss, hz, integral_zero]

/-- The penalty of a continuous function vanishes exactly when it lies between
the obstacles throughout the open ball. -/
theorem penalty_eq_zero_iff (hu : Continuous u) :
    penalty P D.w p q u = 0 ↔
      ∀ x, ‖x‖ < D.B → P.L ‖x - p‖ ≤ u x ∧ u x ≤ P.U ‖x - q‖ := by
  constructor
  · intro hz x hx
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (loss_nn D _ _ _) (loss_nn D _ _ _)).mp hz
    refine ⟨lower_of_zero P.hL.continuous hu h₁ x hx, ?_⟩
    exact neg_le_neg_iff.mp (lower_of_zero P.hU.continuous.neg hu.neg h₂ x hx)
  · intro h
    unfold penalty
    rw [zero_of_lower (fun x hx => (h x hx).1), zero_add]
    exact zero_of_lower (fun x hx => neg_le_neg (h x hx).2)

/-- Order at a fixed pair is closed under pointwise convergence. -/
theorem ordered_tendsto (ho : ∀ j, Ordered r t e (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x))) : Ordered r t e u := by
  intro c hc x y hxy hz
  exact le_of_tendsto_of_tendsto' (ht y) (ht x) fun j => ho j c hc x y hxy hz

private theorem cost_bounds {l : ℝ} (hl : 0 < l) (h : cost P D.w l p q u ≤ C) :
    energy D.w u ≤ C ∧ penalty P D.w p q u ≤ C / l := by
  have hE : 0 ≤ energy D.w u := integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  have hP : 0 ≤ penalty P D.w p q u := add_nonneg (loss_nn D _ _ _) (loss_nn D _ _ _)
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hl.le hP)).trans h, (le_div_iff₀ hl).mpr ?_⟩
  rw [mul_comm]
  exact (le_add_of_nonneg_left hE).trans h

private theorem hard_limit {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hg : ∀ j, P.Good (g j)) (hu : P.Good u)
    (ht : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (u x)))
    (h : ∀ j, cost P D.w (φ j + 1 : ℝ) p q (g j) ≤ C) :
    (∀ x, ‖x‖ < D.B → P.L ‖x - p‖ ≤ u x ∧ u x ≤ P.U ‖x - q‖) ∧ energy D.w u ≤ C := by
  have hb (j : ℕ) := cost_bounds (by positivity) (h j)
  refine ⟨(penalty_eq_zero_iff hu.1.continuous).mp ?_,
    energy_lsc D.int D.nn D.anti D.off D.cont (fun j => (hg j).1) hu.1 ht (fun j => (hb j).1)⟩
  have h0 : Tendsto (fun j : ℕ => C / (j + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  exact le_antisymm (le_of_tendsto_of_tendsto' (penalty_tendsto D p q hg ht)
    (h0.comp hφ.tendsto_atTop) (fun j => (hb j).2))
    (add_nonneg (loss_nn D _ _ _) (loss_nn D _ _ _))

/-- At fixed centers, any common upper bound for the positive-penalty problems
is attained or improved by a hard admissible function. It has the axial order
for every aligned representation of those centers. -/
theorem Selected.hard_fixed (hs : Selected P D b) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (h : ∀ l : ℝ, 0 < l → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
      (∀ x, v x ∈ Icc 0 P.s) ∧ cost P D.w l p q v ≤ C) :
    ∃ u, P.Good u ∧ (∀ (r t : ℝ) (e : Space n), ‖e‖ = 1 → r ∈ Icc 0 b → t ∈ Icc 0 b →
      p = r • e → q = (-t) • e → Ordered r t e u) ∧
      (∀ x, ‖x‖ < D.B → P.L ‖x - p‖ ≤ u x ∧ u x ≤ P.U ‖x - q‖) ∧ energy D.w u ≤ C := by
  choose g hg ho hmin using fun j : ℕ => hs (j + 1 : ℝ) (by positivity) p q hp hq
  have hc (j : ℕ) : cost P D.w (j + 1 : ℝ) p q (g j) ≤ C := by
    obtain ⟨J, v, hv, hv', hc⟩ := h (j + 1 : ℝ) (by positivity)
    exact (hmin j J v hv hv').trans hc
  obtain ⟨u, hu, φ, hφ, ht⟩ := good_subseq hg
  refine ⟨u, hu, ?_, hard_limit hφ (g := g ∘ φ) (fun j => hg (φ j)) hu ht (fun j => hc (φ j))⟩
  intro r t e he hr ht' hp' hq'
  exact ordered_tendsto (g := g ∘ φ) (fun j => ho (φ j) r t e he hr ht' hp' hq') ht

/-- Move arbitrary centers onto opposite rays and independently increase both radii.
A uniform cost bound before movement gives an ordered hard competitor afterwards. -/
theorem Selected.hard_compare (hs : Selected P D b) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t) (hr : r ≤ b) (ht : t ≤ b)
    (h : ∀ l : ℝ, 0 < l → ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
      (∀ x, v x ∈ Icc 0 P.s) ∧ cost P D.w l p q v ≤ C) :
    ∃ u, P.Good u ∧ Ordered r t e u ∧
      (∀ x, ‖x‖ < D.B → P.L ‖x - r • e‖ ≤ u x ∧ u x ≤ P.U ‖x - (-t) • e‖) ∧
      energy D.w u ≤ C := by
  have hr' := (norm_nonneg p).trans hp
  have ht' := (norm_nonneg q).trans hq
  have hp' : ‖r • e‖ ≤ b := by rwa [norm_smul, he, mul_one, Real.norm_of_nonneg hr']
  have hq' : ‖(-t) • e‖ ≤ b := by
    rwa [norm_smul, norm_neg, he, mul_one, Real.norm_of_nonneg ht']
  have hc (l : ℝ) (hl : 0 < l) : ∃ (J : ℝ≥0) (v : Space n → ℝ), LipschitzWith J v ∧
      (∀ x, v x ∈ Icc 0 P.s) ∧ cost P D.w l (r • e) ((-t) • e) v ≤ C := by
    obtain ⟨J, v, hv, hv', hvC⟩ := h l hl
    obtain ⟨u, hu, _, hmin⟩ := hs.soft_compare hl he hp hq hr ht
    exact ⟨P.K, u, hu.1, hu.2, (hmin J v hv hv').trans hvC⟩
  obtain ⟨u, hu, ho, hlim⟩ := hs.hard_fixed hp' hq' hc
  exact ⟨u, hu, ho r t e he ⟨hr', hr⟩ ⟨ht', ht⟩ rfl rfl, hlim⟩

end Weighted
