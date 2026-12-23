module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatMove
public import HeatStepBound

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

variable {b l : ℝ} {N : ℕ}

theorem heat_path (hB : 0 < B) (hb : b < B) (hm : 0 < m) (hh : 0 < h)
    (hh' : h ≤ 1) (hmh : m * h ≤ 1) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : ‖e‖ = 1)
    (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hst : s ≤ r + t)
    (hf : LipschitzWith 1 v) (hv : ∀ x, v x ∈ Icc 0 s)
    (hp : v (r • e) = s) (hq : v ((-t) • e) = 0) (hN : 0 < N) :
    ∃ u, HeatTrial b b s e u ∧ heatCost B m h l s b b e u ≤
      heatDir B m h v + 2*(l*(∫ z : V, heatWeight B m ‖z‖))*b^2/N +
        (2*N+1)*(s*|heatBalanceConstant B m| * Real.sqrt h) := by
  have hex (x y : ℝ) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) :=
    heat_fixed_point hB ⟨mul_nonneg hm.le hh.le,hmh⟩ hh (mul_nonneg hh.le hl)
      ⟨hx.1,hx.2.trans hb.le⟩ ⟨hy.1,hy.2.trans hb.le⟩ hs he
  choose! F hF hfix using hex
  let I := fun x y => heatCost B m h l s x y e (F x y)
  let c := l*(∫ z : V, heatWeight B m ‖z‖)
  let d := s*|heatBalanceConstant B m| * Real.sqrt h
  have hc : 0 ≤ c := mul_nonneg hl (integral_nonneg fun _ => heatWeight_nonneg ..)
  have hd : 0 ≤ d := by unfold d; positivity
  have hcst (x y : ℝ) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) (hxy : s ≤ x+y)
      (w : V → ℝ) (hw : Continuous w) (hw' : ∀ z, w z ∈ Icc 0 s) :
      I x y ≤ heatCost B m h l s x y e w + d := by
    refine (heatCost_optimal hB hm hh hh' hl he hxy (hfix x y hx hy)
      (hF x y hx hy) hw hw').trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hs)
      (Real.sqrt_nonneg _)
  have move (x y : ℝ) (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b)
      (a : ℝ) (ha : 0 < a) :
      heatCost B m h l s (x+a) y e (F x y) ≤ I x y + c*a^2 ∧
      heatCost B m h l s x (y+a) e (F x y) ≤ I x y + c*a^2 := by
    have H := hF x y hx hy
    have ht' := H.order.heatPenalty_move he ha.le hx.1 hy.1
      (fun z => heatWeight_nonneg B m ‖z‖) (heatWeight_antitone B hm.le)
      (heatWeight_moments hB hm).1 H.lip.continuous H.bounds hl (heatDir B m h (F x y))
    unfold c
    rw [mul_right_comm l _ (a^2)]
    exact ht'
  have hs' : I b b ≤ I r t + 2*c*b^2/N + 2*N*d := by
    refine heat_step_bound I hr ht hst hc hd hN ?_ ?_
    · intro x hx y hy hxy a ha ha'
      exact (hcst (x+a) y ⟨add_nonneg hx.1 ha.le,ha'⟩ hy (by linarith)
        _ (hF x y hx hy).lip.continuous (hF x y hx hy).bounds).trans
          (add_le_add (move x y hx hy a ha).1 le_rfl)
    · intro x hx y hy hxy a ha ha'
      exact (hcst x (y+a) hx ⟨add_nonneg hy.1 ha.le,ha'⟩ (by linarith)
        _ (hF x y hx hy).lip.continuous (hF x y hx hy).bounds).trans
          (add_le_add (move x y hx hy a ha).2 le_rfl)
  have hi := hcst r t hr ht hst v hf.continuous hv
  rw [heatCost,heatPenalty_zero B m hf hp hq,mul_zero,add_zero] at hi
  have hbb : b ∈ Icc 0 b := ⟨hr.1.trans hr.2,le_rfl⟩
  refine ⟨F b b,hF b b hbb hbb,?_⟩
  change I b b ≤ heatDir B m h v + 2*c*b^2/N + (2*N+1)*d
  linarith only [hi,hs']

end Neumann
