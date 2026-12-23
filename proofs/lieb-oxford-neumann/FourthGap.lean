module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PairDrift
public import TwoPoles
public import SharpPatch
public import QuarticEnergy

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b h : ℝ} {v w : V}

/-- Uniform lower energy at the prescribed gap. Pairs away from a diameter
pay at order h⁴. Near a diameter the two local fields force the h⁷ term. -/
theorem sharp_lower_cost (hb : 0 < b) (hbB : b < B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (v w : V) (f : V → ℝ), ‖v‖ ≤ b → ‖w‖ ≤ b →
      2*h ≤ dist v w → LipschitzOnWith 1 f (closedBall 0 B) →
      f v - f w = gap (offset B b) h →
      cost (offset B b) h + (6*(poleSlope B b)^2-ε)*h^7 ≤ dirichlet B f := by
  let L := min (b/3) ((B-b)/2)
  have hL : 0 < L := lt_min (by positivity) (by linarith)
  have hB : b + L < B := by linarith [show L ≤ (B-b)/2 from min_le_right ..]
  have hLb : 2*L < b := by linarith [show L ≤ b/3 from min_le_left ..]
  obtain ⟨M,_,hM⟩ := uniform_field hb hbB
  obtain ⟨n,η,hη,hn⟩ := flux_parameters (poleSlope B b) M hL hε
  obtain ⟨δ,hδ,hδb,hg⟩ := near_diameter_slopes hb hbB hη
  let C := 6*(poleSlope B b)^2-ε
  have hc : Continuous (fun h : ℝ => C*h^3) := by fun_prop
  have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^3 < 3*(δ/(2*b^2)) :=
    hc.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show C*(0:ℝ)^3 < 3*(δ/(2*b^2)) by rw [zero_pow (by decide),mul_zero]; positivity))
  filter_upwards [Ioo_mem_nhdsGT hL,hn,hM η hη,hs] with h hh htest ht hfar
  intro x y f hx hy hd hf he
  by_cases hxy : 2*b-δ < dist x y
  · have hp : b ≤ dist x y := by linarith
    obtain ⟨a,ha,haM,hx'⟩ := ht x y hx hy hp
    obtain ⟨c,hc',hcM,hy'⟩ := ht y x hy hx (by rwa [dist_comm])
    obtain ⟨hsmall,hnn,hcost⟩ := htest
    have hl := two_poles hh.1 hh.2 hB hx hy (hLb.le.trans hp) hf he haM hcM hη.le hsmall hx' hy'
    rw [ha,hc'] at hl
    have hl' := mul_le_mul_of_nonneg_left (hg x y hx hy hxy).le hnn
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (hcost.trans (sub_le_sub hl' le_rfl)) (pow_nonneg hh.1.le 7)) _) hl
  · have hl := pair_drift hb hh.1 (by linarith [hh.2]) hx hy hd hf he
    refine le_trans (add_le_add_right ?_ _) hl
    have hd' := div_le_div_of_nonneg_right (show δ ≤ 2*b-dist x y by linarith)
      (by positivity : 0 ≤ 2*b^2)
    change C*h^7 ≤ _
    rw [show C*h^7 = C*h^3*h^4 by ring]
    exact mul_le_mul_of_nonneg_right (hfar.le.trans
      (mul_le_mul_of_nonneg_left hd' (by norm_num))) (pow_nonneg hh.1.le _)

/-- Both costs are proved for every pair of nested radii. -/
theorem sharp_quartic_costs (hb : 0 < b) (hbB : b < B) :
    QuarticCosts b B (poleSlope B b) := by
  intro ε hε
  exact (sharp_patch hb hbB hε).and (sharp_lower_cost hb hbB hε)

/-- Sharp fourth coefficient of the supremum at prescribed positive gaps. -/
theorem small_gap_fourth_order (hb : 0 < b) (hbB : b < B) :
    Tendsto (fun s => (gapEnvelope b B s - cubicModel (offset B b) s) / s^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*(poleSlope B b)^2/128)) :=
  small_gap_quartic_of_costs hb hbB (sharp_quartic_costs hb hbB)

/-- The optimized comparison misses a strictly positive fourth-order cost. -/
theorem small_gap_optimized_loss (hb : 0 < b) (hbB : b < B) :
    Tendsto (fun s => (16 / ((optScale 1 (offset B b) s)^2 *
      (3-optScale 1 (offset B b) s)) - gapEnvelope b B s) / s^4)
      (𝓝[>] 0) (𝓝 (3*(poleSlope B b)^2/128)) :=
  optimized_deficit_limit (small_gap_fourth_order hb hbB)

theorem small_gap_strict (hb : 0 < b) (hbB : b < B) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      gapEnvelope b B s < 16 / ((optScale 1 (offset B b) s)^2 * (3-optScale 1 (offset B b) s)) :=
  eventually_strict_optimized (poleSlope_pos hb hbB) (small_gap_fourth_order hb hbB)

end Neumann
