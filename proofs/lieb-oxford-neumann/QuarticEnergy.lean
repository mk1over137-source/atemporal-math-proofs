module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Quartic

@[expose] public section

/-!
# From two sharp energy estimates to a fourth-order envelope expansion

The upper cost is required for a single admissible repaired antipodal
trial. The lower cost is required for every admissible separated pair.
The gap condition forces the separation for small positive radii.
-/

open Set Metric Filter
open scoped Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B a : ℝ}

/-- The two geometric hypotheses at the seventh energy order. -/
def QuarticCosts (b B a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    (∃ (v : V) (e : V → ℝ), ‖v‖ = b ∧
      (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |(trial B h v + e) x - (trial B h v + e) y| ≤ dist x y) ∧
      (∀ x, dist x v ≤ h → (trial B h v + e) x = trial B h v v - dist x v) ∧
      (∀ x, dist x (-v) ≤ h → (trial B h v + e) x = trial B h v (-v) + dist x (-v)) ∧
      dirichlet B e ≤ (6*a^2+ε)*h^7) ∧
    (∀ (v w : V) (f : V → ℝ), ‖v‖ ≤ b → ‖w‖ ≤ b → 2*h ≤ dist v w →
      LipschitzOnWith 1 f (closedBall 0 B) → f v - f w = gap (offset B b) h →
      cost (offset B b) h + (6*a^2-ε)*h^7 ≤ dirichlet B f)

/-- Both comparisons hold at the exact gap. Positivity of the lower
energy bound holds eventually even when ε exceeds 6a². -/
theorem quartic_bounds_of_costs (hb : 0 < b) (hbB : b < B) (bounds : QuarticCosts b B a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      quarticRatio (offset B b) (6*a^2+ε) h ≤ gapEnvelope b B (gap (offset B b) h) ∧
      gapEnvelope b B (gap (offset B b) h) ≤ quarticRatio (offset B b) (6*a^2-ε) h := by
  intro ε hε
  let Q := offset B b
  have hg := gap_tendsto_right Q
  obtain ⟨_,_,ρ,hρ,hs⟩ := small_gap_bounds hb hbB
  have hc : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < 8 + 3*Q*h + (6*a^2-ε)*h^4 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num)
  have hq : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < 2 + Q*h :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num)
  filter_upwards [bounds ε hε, Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT (sub_pos.mpr hbB),
    hg (Ioo_mem_nhdsGT hρ), hg (Ioo_mem_nhdsGT (show 0 < 4*(B-b) by linarith)),
    eventually_nhdsWithin_of_eventually_nhds hc, eventually_nhdsWithin_of_eventually_nhds hq]
      with h hcost hh hB hd hsmall hden hbranch
  obtain ⟨hne,hbdd,_,_⟩ := hs (gap Q h) hd.1 hd.2
  have hd3 := (pow_pos hd.1 3).le
  rw [quartic_ratio_eq _ _ hh.1, quartic_ratio_eq _ _ hh.1]
  constructor
  · obtain ⟨v,e,hv,hL,hp,hm,he⟩ := hcost.1
    have hv' : ‖-v‖ ≤ b := by rw [norm_neg,hv]
    have hgap : (trial B h v + e) v - (trial B h v + e) (-v) = gap Q h := by
      rw [hp v (by simpa using hh.1.le), hm (-v) (by simpa using hh.1.le),
        dist_self, dist_self, sub_zero, add_zero]
      exact trial_gap hbB hv hh.1 hh.2.le
    have hpos := (gap_energy_bound hb hbB hd.1 hsmall.2 hv.le hv' hL hgap).1
    have hmem : (gap Q h)^3 / dirichlet B (trial B h v + e) ∈ gapRatios b B (gap Q h) :=
      ⟨trial B h v + e,v,-v,hv.le,hv',hL,hgap,rfl⟩
    refine le_trans (div_le_div_of_nonneg_left hd3 hpos ?_) (le_csSup hbdd hmem)
    rw [cone_energy_split hv hh.1 hh.2.le (by linarith [hB.2]) hL hp hm]
    exact add_le_add_right he _
  · have hpos : 0 < cost Q h + (6*a^2-ε)*h^7 := by
      rw [show cost Q h + (6*a^2-ε)*h^7 = h^3*(8+3*Q*h+(6*a^2-ε)*h^4) by
        unfold cost; ring]
      exact mul_pos (pow_pos hh.1 3) hden
    apply csSup_le hne
    rintro _ ⟨f,v,w,hv,hw,hL,hgap,rfl⟩
    have hsep : 2*h ≤ dist v w := by
      have hdist := hL v w (hv.trans hbB.le) (hw.trans hbB.le)
      rw [hgap, abs_of_pos hd.1] at hdist
      refine le_trans ?_ hdist
      change 2*h ≤ gap Q h
      unfold gap
      linarith only [mul_pos hh.1 hbranch]
    have hlip : LipschitzOnWith 1 f (closedBall 0 B) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [mem_closedBall, dist_zero_right] at hx hy
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hL x y hx hy
    exact div_le_div_of_nonneg_left hd3 hpos (hcost.2 v w f hv hw hsep hlip hgap)

theorem small_gap_quartic_of_costs (hb : 0 < b) (hbB : b < B) (bounds : QuarticCosts b B a) :
    Tendsto (fun d => (gapEnvelope b B d - cubicModel (offset B b) d) / d^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*a^2/128)) :=
  small_gap_quartic_of_bounds (quartic_bounds_of_costs hb hbB bounds)

/-- The difference from the optimized comparison has no offset term. -/
theorem optimized_deficit_limit
    (hlim : Tendsto (fun d => (gapEnvelope b B d - cubicModel (offset B b) d) / d^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*a^2/128))) :
    Tendsto (fun d => (16 / ((optScale 1 (offset B b) d)^2 *
      (3-optScale 1 (offset B b) d)) - gapEnvelope b B d) / d^4)
      (𝓝[>] 0) (𝓝 (3*a^2/128)) := by
  simpa only [← sub_div, sub_sub_sub_cancel_right, sub_sub_cancel] using
    (optimized_quartic_limit (offset B b)).sub hlim

/-- If a is positive, the envelope is strictly below the optimized
comparison at every sufficiently small positive gap. -/
theorem eventually_strict_optimized (ha : 0 < a)
    (hlim : Tendsto (fun d => (gapEnvelope b B d - cubicModel (offset B b) d) / d^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*a^2/128))) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      gapEnvelope b B d < 16 / ((optScale 1 (offset B b) d)^2 * (3-optScale 1 (offset B b) d)) := by
  have hp := (tendsto_order.mp (optimized_deficit_limit hlim)).1 0 (by positivity)
  filter_upwards [hp, self_mem_nhdsWithin] with d hd hpos
  have hd4 : 0 < d^4 := pow_pos hpos 4
  exact sub_pos.mp ((div_pos_iff_of_pos_right hd4).mp hd)

end Neumann
