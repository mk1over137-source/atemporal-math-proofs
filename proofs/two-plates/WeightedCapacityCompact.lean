-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Approximation in nested midpoint-stable classes

Minimize the squared weighted graph norm up to a vanishing error at each
level. The midpoint identity makes both components Cauchy in ordinary L².
This avoids any need for a common Lipschitz constant or boundary traces.
-/

noncomputable section

namespace Weighted

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

private theorem graph_near_inf {X : Type*} {K : ℕ → X → Prop} {Q : X → ℝ} {C : ℝ}
    (hne : ∀ j, ∃ u, K j u) (hb : ∀ j u, K j u → Q u ∈ Icc 0 C)
    (hmono : ∀ i j, i ≤ j → ∀ u, K j u → K i u)
    (mid : X → X → X) (hmid : ∀ i u v, K i u → K i v → K i (mid u v)) :
    ∃ f : ℕ → X, (∀ j, K j (f j)) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, 2 * (Q (f i) + Q (f j)) - 4 * Q (mid (f i) (f j)) < ε := by
  let S (i : ℕ) := {x : ℝ | ∃ u, K i u ∧ Q u = x}
  let A (i : ℕ) := sInf (S i)
  have hs (i : ℕ) : (S i).Nonempty := by
    obtain ⟨u, hu⟩ := hne i
    exact ⟨Q u, u, hu, rfl⟩
  have hlo (i : ℕ) : BddBelow (S i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hb i u hu).1
  have hi (i : ℕ) (u : X) (hu : K i u) : A i ≤ Q u := csInf_le (hlo i) ⟨u, hu, rfl⟩
  have hA : Monotone A := by
    intro i j hij
    apply le_csInf (hs j)
    rintro _ ⟨u, hu, rfl⟩
    exact hi i u (hmono i j hij u hu)
  have hB : BddAbove (range A) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hne i
    exact (hi i u hu).trans (hb i u hu).2
  let L := ⨆ j, A j
  have hc (i : ℕ) : ∃ u, K i u ∧ Q u < L + 1 / ((i : ℝ) + 1) := by
    have hδ : 0 < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hs i)
      ((le_ciSup hB i).trans_lt (lt_add_of_pos_right L hδ))
    exact ⟨u, hu, h⟩
  choose f hf hf' using hc
  refine ⟨f, hf, fun ε hε => ?_⟩
  have hL : Tendsto A atTop (𝓝 L) := tendsto_atTop_ciSup hA hB
  have hd : 0 < ε / 8 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hL.eventually (lt_mem_nhds (sub_lt_self L hd))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)))
  refine ⟨N, fun i hi' j hj => ?_⟩
  have hh := hi N _ (hmid N _ _ (hmono N i hi' _ (hf i)) (hmono N j hj _ (hf j)))
  linarith only [hh, (hN N le_rfl).1, (hN i hi').2, (hN j hj).2, hf' i, hf' j]

private theorem graph_distance_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      (hf.sub hg).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem graph_component_limit {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure X} {f : ℕ → X → E}
    (hf : ∀ j, MemLp (f j) 2 μ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, (∫ x, ‖f i x - f j x‖ ^ 2 ∂μ) < ε) :
    ∃ g : X → E, StronglyMeasurable g ∧ MemLp g 2 μ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (∫ x, ‖f j x - g x‖ ^ 2 ∂μ) ≤ ε := by
  have h : CauchySeq (fun i => (hf i).toLp (f i)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
    rw [graph_distance_sq]
    exact hN i hi j hj
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨g, Lp.stronglyMeasurable g, Lp.memLp g, fun ε hε => ?_⟩
  have ht := (hg.dist (tendsto_const_nhds (x := g))).pow 2
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  rw [← graph_distance_sq (hf i) (Lp.memLp g), Lp.toLp_coeFn]
  exact hi.le

variable {n : ℕ} {D : Domain n} {J L : ℝ≥0} {u v : Space n → ℝ} {m C : ℝ}

private def graphCost (D : Domain n) (u : Space n → ℝ) : ℝ :=
  (∫ x, D.w x * u x ^ 2) + energy D.w u

private theorem graphCost_bound (hu : LipschitzWith J u) (hb : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (he : energy D.w u ≤ C) : graphCost D u ∈ Icc 0 ((∫ x, D.w x) + C) := by
  constructor
  · exact add_nonneg (integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _))
      (integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _))
  · apply add_le_add _ he
    apply integral_mono (weight_mul_continuous D.int D.off (hu.continuous.pow 2)) D.int
    exact fun x => mul_le_of_le_one_right (D.nn x)
      (pow_le_one₀ (hb x).1 (hb x).2)

private theorem graphCost_midpoint (D : Domain n) (hu : LipschitzWith J u)
    (hv : LipschitzWith L v) :
    graphCost D (u - v) = 2 * (graphCost D u + graphCost D v) -
      4 * graphCost D (fun x => (u x + v x) / 2) := by
  have hcap {f : Space n → ℝ} (hf : Continuous f) :=
    weight_mul_continuous D.int D.off (show Continuous (fun x => f x ^ 2) from hf.pow 2)
  have hmid : Continuous (fun x => (u x + v x) / 2) :=
    (hu.continuous.add hv.continuous).div_const 2
  have h : 4 * (∫ x, D.w x * ((u x + v x) / 2) ^ 2) + (∫ x, D.w x * (u - v) x ^ 2) =
      2 * ((∫ x, D.w x * u x ^ 2) + ∫ x, D.w x * v x ^ 2) := by
    rw [← integral_const_mul, ← integral_add ((hcap hmid).const_mul 4)
      (hcap (hu.continuous.sub hv.continuous)), ← integral_add (hcap hu.continuous)
        (hcap hv.continuous), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  unfold graphCost
  linarith only [h, energy_midpoint D.int hu hv]

private theorem control_integral {f : Space n → ℝ}
    (hw : ∀ x, ‖x‖ < D.B → m ≤ D.w x) (hf : IntegrableOn f (ball 0 D.B))
    (hi : Integrable (fun x => D.w x * f x)) (hn : ∀ x, 0 ≤ f x) :
    m * (∫ x in ball 0 D.B, f x) ≤ ∫ x, D.w x * f x := by
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := ball 0 D.B) hi
    (.of_forall fun x => mul_nonneg (D.nn x) (hn x)))
  exact setIntegral_mono_on (hf.const_mul _) hi.integrableOn measurableSet_ball
    fun x hx => mul_le_mul_of_nonneg_right (hw x (mem_ball_zero_iff.mp hx)) (hn x)

private theorem graphCost_sub (hw : ∀ x, ‖x‖ < D.B → m ≤ D.w x)
    (hu : LipschitzWith J u) (hv : LipschitzWith L v) :
    m * ((∫ x in ball 0 D.B, ‖u x - v x‖ ^ 2) +
      (∫ x in ball 0 D.B, ‖fderiv ℝ u x - fderiv ℝ v x‖ ^ 2)) ≤ graphCost D (u - v) := by
  have he : (∫ x in ball 0 D.B, ‖fderiv ℝ u x - fderiv ℝ v x‖ ^ 2) =
      ∫ x in ball 0 D.B, ‖fderiv ℝ (u - v) x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu.ae_differentiableAt,
      ae_restrict_of_ae hv.ae_differentiableAt] with x h₁ h₂
    rw [fderiv_sub h₁ h₂]
  rw [he, mul_add]
  have h := h1_lipschitz D (hu.sub hv)
  simp only [Real.norm_eq_abs, sq_abs]
  exact add_le_add
    (control_integral hw h.2.1.integrable_sq
      (weight_mul_continuous D.int D.off ((hu.sub hv).continuous.pow 2)) (fun _ => sq_nonneg _))
    (control_integral hw h.2.2.1.norm.integrable_sq (energy_int D.int (hu.sub hv))
      (fun _ => sq_nonneg _))

private theorem graph_limit (hm : 0 < m) (hw : ∀ x, ‖x‖ < D.B → m ≤ D.w x)
    {f : ℕ → Space n → ℝ} (hf : ∀ j, ∃ J : ℝ≥0, LipschitzWith J (f j))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, graphCost D (f i - f j) < ε) :
    ∃ v G, H1 D v G ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ x in ball 0 D.B, (f j x - v x) ^ 2) ≤ ε ∧
      (∫ x in ball 0 D.B, ‖fderiv ℝ (f j) x - G x‖ ^ 2) ≤ ε := by
  choose k hk using hf
  let A (i j : ℕ) := ∫ x in ball 0 D.B, ‖f i x - f j x‖ ^ 2
  let B (i j : ℕ) := ∫ x in ball 0 D.B, ‖fderiv ℝ (f i) x - fderiv ℝ (f j) x‖ ^ 2
  have hh (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ i ≥ N, ∀ j ≥ N, A i j < ε ∧ B i j < ε := by
    obtain ⟨N, hN⟩ := hc (m * ε) (mul_pos hm hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h : A i j + B i j < ε := lt_of_mul_lt_mul_left
      ((graphCost_sub hw (hk i) (hk j)).trans_lt (hN i hi j hj)) hm.le
    have ha : 0 ≤ A i j := integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ B i j := integral_nonneg fun _ => sq_nonneg _
    exact ⟨(le_add_of_nonneg_right hb).trans_lt h, (le_add_of_nonneg_left ha).trans_lt h⟩
  have hmem (j : ℕ) := h1_lipschitz D (hk j)
  obtain ⟨v, hv, hv', ht⟩ := graph_component_limit (fun j => (hmem j).2.1) (by
    intro ε hε
    obtain ⟨N, hN⟩ := hh ε hε
    exact ⟨N, fun i hi j hj => (hN i hi j hj).1⟩)
  obtain ⟨G, _, hG, ht'⟩ := graph_component_limit (fun j => (hmem j).2.2.1) (by
    intro ε hε
    obtain ⟨N, hN⟩ := hh ε hε
    exact ⟨N, fun i hi j hj => (hN i hi j hj).2⟩)
  simp only [Real.norm_eq_abs, sq_abs] at ht
  refine ⟨v, G, ⟨hv.aestronglyMeasurable, hv', hG, ?_⟩,
    fun ε hε => (ht ε hε).and (ht' ε hε)⟩
  intro ε hε
  obtain ⟨j, hj⟩ := ((ht ε hε).and (ht' ε hε)).exists
  exact ⟨k j, f j, hk j, hj⟩

/-- Simultaneous strong approximation from nested classes of Lipschitz functions.
Only the values and the weighted energies need common bounds. -/
theorem capacity_compact (D : Domain n) {C m : ℝ} (hm : 0 < m)
    (hw : ∀ x, ‖x‖ < D.B → m ≤ D.w x) (K : ℝ → (Space n → ℝ) → Prop)
    (hne : ∀ ε : ℝ, 0 < ε → ∃ u, K ε u)
    (hprop : ∀ ε : ℝ, 0 < ε → ∀ u, K ε u →
      (∃ J : ℝ≥0, LipschitzWith J u) ∧ (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ energy D.w u ≤ C)
    (hmono : ∀ ε δ : ℝ, 0 < ε → ε ≤ δ → ∀ u, K ε u → K δ u)
    (hmid : ∀ ε : ℝ, 0 < ε → ∀ u v, K ε u → K ε v → K ε (fun x => (u x + v x) / 2)) :
    ∃ v G, H1 D v G ∧ ∀ ε : ℝ, 0 < ε → ∃ u, K ε u ∧
      (∫ x in ball 0 D.B, (u x - v x) ^ 2) ≤ ε ∧
      (∫ x in ball 0 D.B, ‖fderiv ℝ u x - G x‖ ^ 2) ≤ ε := by
  obtain ⟨δ, hd, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hb (i : ℕ) (u) (hu : K (δ i) u) :
      graphCost D u ∈ Icc 0 ((∫ x, D.w x) + C) := by
    obtain ⟨⟨_, hl⟩, hr, he⟩ := hprop _ (hp i) u hu
    exact graphCost_bound hl hr he
  obtain ⟨f, hf, hc⟩ := graph_near_inf (fun i => hne _ (hp i)) hb
    (fun _ j hij => hmono _ _ (hp j) (hd.antitone hij))
    (fun u v x => (u x + v x) / 2) (fun i => hmid _ (hp i))
  have hl (i : ℕ) := (hprop _ (hp i) _ (hf i)).1
  obtain ⟨v, G, hG, hv⟩ := graph_limit hm hw hl (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨_, ha⟩ := hl i
    obtain ⟨_, hb'⟩ := hl j
    rw [graphCost_midpoint D ha hb']
    exact hN i hi j hj)
  refine ⟨v, G, hG, fun ε hε => ?_⟩
  obtain ⟨j, hj, hj'⟩ := ((ht.eventually (gt_mem_nhds hε)).and (hv ε hε)).exists
  exact ⟨f j, hmono _ ε (hp j) hj.le _ (hf j), hj'⟩

end Weighted
