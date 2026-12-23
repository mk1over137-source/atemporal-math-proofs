-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCapacityCompact
public import WeightedCapacityEnergy
public import WeightedCapacityClosure

@[expose] public section

/-! # Comparison of free-boundary condenser capacities -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped NNReal Topology ENNReal

variable {n : ℕ} {D : Domain n} {p q : Space n} {α β ε C : ℝ}
  {u v : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}


open Condenser

/-- The full H¹ infimum, with the two values required almost everywhere on the
respective intersections with the open ball. There is no common slope bound,
no range condition and no prescription on the outer boundary. -/
def condenserCapacity (D : Domain n) (α β : ℝ) (p q : Space n) : ℝ≥0∞ :=
  ⨅ (u : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (_ : H1 D u G)
    (_ : Trace D p α 1 u) (_ : Trace D q β 0 u),
    ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2)

private theorem capacity_trial (h : H1 D u G) (ha : Trace D p α 1 u)
    (hb : Trace D q β 0 u) :
    condenserCapacity D α β p q ≤ ENNReal.ofReal (∫ x, D.w x * ‖G x‖ ^ 2) :=
  iInf_le_of_le u (iInf_le_of_le G (iInf_le_of_le h
    (iInf_le_of_le ha (iInf_le_of_le hb le_rfl))))

/-- A separated pair has a finite upper bound from the clipped distance. -/
theorem capacity_finite (D : Domain n) (h : α + β < ‖p - q‖) :
    condenserCapacity D α β p q ≠ ⊤ := by
  let d := ‖p - q‖ - (α + β)
  have hd : 0 < d := sub_pos.mpr h
  let f := fun x => min d (max 0 (‖x - q‖ - β))
  have hf : LipschitzWith 1 f := by
    simpa only [f, Function.comp_def, dist_eq_norm, one_mul] using
      ((collar_lipschitz β).const_min d).comp (LipschitzWith.dist_left q)
  let g := fun x => f x / d
  have hg : LipschitzWith ⟨d⁻¹, inv_nonneg.mpr hd.le⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have he := hf.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at he
    rw [Real.dist_eq]
    change |f x / d - f y / d| ≤ d⁻¹ * dist x y
    rw [← sub_div, abs_div, abs_of_pos hd, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hd.le)
  have ha : Trace D p α 1 g := by
    filter_upwards with x
    intro _ hx
    have hle : d ≤ max 0 (‖x - q‖ - β) := by
      apply le_max_of_le_right
      rw [norm_sub_rev x p] at hx
      unfold d
      linarith only [hx, norm_sub_le_norm_sub_add_norm_sub p x q]
    exact (congrArg (· / d) (min_eq_left hle)).trans (div_self hd.ne')
  have hb : Trace D q β 0 g := by
    filter_upwards with x
    intro _ hx
    simp [g, f, max_eq_left (sub_nonpos.mpr hx), min_eq_right hd.le]
  exact ne_of_lt ((capacity_trial (h1_lipschitz D hg) ha hb).trans_lt ENNReal.ofReal_lt_top)

private theorem capacity_closed {m : ℝ} (hm : 0 < m)
    (hw : ∀ x, ‖x‖ < D.B → m ≤ D.w x) (hw' : ∀ x, D.w x ≤ 1)
    (hne : ∀ ε : ℝ, 0 < ε → ∃ u, Near D p q α β C ε u) :
    condenserCapacity D α β p q ≤ ENNReal.ofReal C := by
  obtain ⟨v, F, hv, ha⟩ := capacity_compact D (C := C + 1) hm hw
    (Near D p q α β C) hne
    (fun _ _ _ h => ⟨h.lip, h.range, h.bound.trans (add_le_add le_rfl (min_le_right ..))⟩)
    (fun _ _ _ h _ hu => ⟨hu.lip, hu.range, hu.bound.trans
      (add_le_add le_rfl (min_le_min_right _ h)), hu.high.trans h, hu.low.trans h⟩)
    (fun _ _ _ _ hu hw => hu.mid hw)
  refine le_trans (capacity_trial hv (trace_limit hv hw' ?_) (trace_limit hv hw' ?_))
    (ENNReal.ofReal_le_ofReal (energy_limit hv hw' ?_))
  · intro ε hε
    obtain ⟨u, hu, hd, _⟩ := ha ε hε
    obtain ⟨J, hJ⟩ := hu.lip
    exact ⟨J, u, hJ, hd, hu.high⟩
  · intro ε hε
    obtain ⟨u, hu, hd, _⟩ := ha ε hε
    obtain ⟨J, hJ⟩ := hu.lip
    exact ⟨J, u, hJ, hd, hu.low⟩
  · intro ε hε
    obtain ⟨u, hu, _, hd⟩ := ha ε hε
    obtain ⟨J, hJ⟩ := hu.lip
    exact ⟨J, u, hJ, hd, hu.bound.trans (add_le_add le_rfl (min_le_left ..))⟩

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b r t : ℝ} {e : Space n}

private theorem Shells.capacity_move (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) :
    let F := condenserCapacity (S.domain B n) α β
    F (r • e) ((-t) • e) ≤ F p q := by
  let D := S.domain B n
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : Space n) B).exists_isMinOn
    ⟨0, mem_closedBall_self hB.le⟩ S.cont_weight.continuousOn
  have hw : ∀ x, ‖x‖ < D.B → S.weight y ≤ D.w x := by
    intro x hx
    change ‖x‖ < B at hx
    change S.weight y ≤ (ball 0 B).indicator S.weight x
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    exact hy (mem_closedBall_zero_iff.mpr hx.le)
  refine le_iInf fun u => le_iInf fun F => le_iInf fun h => le_iInf fun ha => le_iInf fun hc => ?_
  have hC : 0 ≤ ∫ x, D.w x * ‖F x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  have hsel : ∀ P, Selected P D b := fun P => S.selected P hB hb hR
  exact capacity_closed (Real.exp_pos _) hw (S.le_one B)
    (fun _ hε => transfer hsel he hp hq hr ht (h.upper (S.le_one B)) hC ha hc hε)

/-- Section 6. The extended capacities satisfy both comparisons, and the
whole chain is finite for strictly separated initial plates. -/
theorem Shells.capacity_comparison (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) (α β : ℝ) :
    let F := condenserCapacity (S.domain B n) α β
    F (r • e) ((-t) • e) ≤ F (‖p‖ • e) ((-‖q‖) • e) ∧
    F (‖p‖ • e) ((-‖q‖) • e) ≤ F p q ∧ (α + β < ‖p - q‖ → F p q ≠ ⊤) := by
  refine ⟨S.capacity_move hB hb hR he ?_ ?_ hr ht,
    S.capacity_move hB hb hR he le_rfl le_rfl (hp.trans hr) (hq.trans ht), capacity_finite _⟩
  · simpa [norm_smul, he] using hp
  · simpa [norm_smul, he] using hq

end Weighted
