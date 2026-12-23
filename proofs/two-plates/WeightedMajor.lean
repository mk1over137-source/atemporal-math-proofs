-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRatio

@[expose] public section

/-! # A Gaussian majorant as in HeatBalanceMajor of the Neumann companion -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {h : ℝ}

/-- Product of the initial weight and the Gaussian density centered at the drifted point. -/
def heatTransfer (T : Space n → Space n) (h : ℝ) (f : Space n → ℝ)
    (p : Space n × Space n) : ℝ :=
  f p.1 * heatDensity n h ‖T p.1 - p.2‖

theorem heatTransfer_integral {T : Space n → Space n} {f : Space n → ℝ}
    (hd : Continuous T) (hh : 0 < h) (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) (hi : Integrable f) :
    Integrable (heatTransfer T h f) (volume.prod volume) ∧
    (∫ p, heatTransfer T h f p ∂volume.prod volume) = ∫ x, f x := by
  have hm (x : Space n) : (∫ y : Space n, heatDensity n h ‖T x-y‖) = 1 :=
    (integral_sub_left_eq_self (fun z : Space n => heatDensity n h ‖z‖) volume _).trans
      (heatDensity_mass n hh)
  have ht (x : Space n) : (∫ y : Space n, heatTransfer T h f (x,y)) = f x := by
    simp only [heatTransfer,integral_const_mul,hm,mul_one]
  have ha : Continuous (heatTransfer T h f) := by
    unfold heatTransfer heatDensity
    fun_prop
  have hI : Integrable (heatTransfer T h f) (volume.prod volume) := by
    apply (integrable_prod_iff ha.aestronglyMeasurable).mpr
    constructor
    · refine .of_forall fun x => Integrable.const_mul ?_ (f x)
      change Integrable (fun y : Space n => heatDensity n h ‖T x-y‖)
      by_contra hn
      exact one_ne_zero ((hm x).symm.trans (integral_undef hn))
    · convert! hi using 1
      ext x
      have hpos (p : Space n × Space n) : 0 ≤ heatTransfer T h f p :=
        mul_nonneg (hf₀ p.1) (heatDensity_nonneg n hh _)
      simp only [Real.norm_of_nonneg (hpos _),ht]
  refine ⟨hI,(integral_prod _ hI).trans ?_⟩
  exact integral_congr_ae (.of_forall ht)

/-- Sum of two Gaussian terms used to bound the weighted asymmetry. -/
def heatMajor (h : ℝ) (p : Space n × Space n) : ℝ :=
  heatInflate n * heatTransfer (drift S.force h) (2*h) (fun x => S.weight x) p +
    heatTransfer (drift S.force h) h (fun x => S.weight x * ‖x‖^3) p

theorem heatMajor_bound (hh : 0 < h) (hh' : h ≤ 1) (x y : Space n) :
    (pair S.weight (drift S.force h) h x y * heatLogBudget S.A h x y) * ‖x-y‖ ≤
      (h * Real.sqrt h * heatCostFactor S.A) * heatMajor S h (x,y) := by
  let d := ‖drift S.force h x - y‖
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (heatLogBudget_cubic S hh hh' x y)
    (heatPair_pos S hh _ _).le).trans ?_
  have hm := S.A_nn
  have ht : 0 ≤ heatCostFactor S.A * S.weight x := by
    unfold heatCostFactor Shells.weight
    positivity
  have hu := mul_le_mul_of_nonneg_left (heatDensity_third (n := n) hh d (norm_nonneg _)) ht
  simp only [pair,heatMajor,heatTransfer]
  unfold d at hu
  linarith only [hu]

theorem heatMajor_defect (hh : 0 < h) (hh' : h ≤ 1) (x y : Space n) :
    |pair S.weight (drift S.force h) h x y - pair S.weight (drift S.force h) h y x| *
      ‖x-y‖ ≤
      (h * Real.sqrt h * heatCostFactor S.A) *
        (heatMajor S h (x,y) + heatMajor S h (y,x)) := by
  refine (mul_le_mul_of_nonneg_right (heatPair_defect S hh x y) (norm_nonneg _)).trans ?_
  rw [add_mul,mul_add]
  exact add_le_add (heatMajor_bound S hh hh' x y)
    (by rw [norm_sub_rev]; exact heatMajor_bound S hh hh' y x)

end Weighted
