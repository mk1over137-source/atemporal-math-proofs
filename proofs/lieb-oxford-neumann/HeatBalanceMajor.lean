module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceMoments

@[expose] public section

/-! # A Gaussian majorant with unchanged drift and enlarged variance -/

open MeasureTheory Set Metric
open scoped InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B m h : ℝ} {x y : V}

/-- Product of the initial weight and the Gaussian density centered at the drifted point. -/
def heatTransfer (B θ h : ℝ) (f : V → ℝ) (p : V × V) : ℝ :=
  f p.1 * heatDensity h ‖heatDrift B θ p.1 - p.2‖

theorem heatTransfer_integral {θ : ℝ} {f : V → ℝ}
    (hB : 0 < B) (hh : 0 < h) (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) (hi : Integrable f) :
    Integrable (heatTransfer B θ h f) (volume.prod volume) ∧
    (∫ p, heatTransfer B θ h f p ∂volume.prod volume) = ∫ x, f x := by
  have hm (x : V) : (∫ y : V, heatDensity h ‖heatDrift B θ x-y‖) = 1 :=
    (integral_sub_left_eq_self (fun z : V => heatDensity h ‖z‖) volume _).trans
      (heatDensity_mass hh)
  have ht (x : V) : (∫ y : V, heatTransfer B θ h f (x,y)) = f x := by
    simp only [heatTransfer,integral_const_mul,hm,mul_one]
  have hd : Continuous (heatDrift B θ) := by
    have hp := (heatProj_lipschitz hB).continuous
    unfold heatDrift
    fun_prop
  have ha : Continuous (heatTransfer B θ h f) := by
    unfold heatTransfer heatDensity
    fun_prop
  have hI : Integrable (heatTransfer B θ h f) (volume.prod volume) := by
    apply (integrable_prod_iff ha.aestronglyMeasurable).mpr
    constructor
    · refine .of_forall fun x => Integrable.const_mul ?_ (f x)
      change Integrable (fun y : V => heatDensity h ‖heatDrift B θ x-y‖)
      by_contra hn
      exact one_ne_zero ((hm x).symm.trans (integral_undef hn))
    · convert! hi using 1
      ext x
      have hpos (p : V × V) : 0 ≤ heatTransfer B θ h f p :=
        mul_nonneg (hf₀ p.1) (heatDensity_nonneg hh _)
      simp only [Real.norm_of_nonneg (hpos _),ht]
  refine ⟨hI,(integral_prod _ hI).trans ?_⟩
  exact integral_congr_ae (.of_forall ht)

/-- Sum of two Gaussian terms used to bound the weighted asymmetry. -/
def heatMajor (B m h : ℝ) (p : V × V) : ℝ :=
  heatInflate * heatTransfer B (m*h) (2*h) (fun x => heatWeight B m ‖x‖) p +
    heatTransfer B (m*h) h (fun x => heatWeight B m ‖x‖ * ‖x‖^3) p

theorem heatMajor_bound (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (hh' : h ≤ 1) (x y : V) :
    (heatPair B m h x y * heatLogBudget m h x y) * ‖x-y‖ ≤
      (h * Real.sqrt h * heatCostFactor m) * heatMajor B m h (x,y) := by
  let d := ‖heatDrift B (m*h) x - y‖
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (heatLogBudget_cubic hB hm hh hh' x y)
    (heatPair_pos hh _ _ _ _).le).trans ?_
  have ht : 0 ≤ heatCostFactor m * heatWeight B m ‖x‖ := by
    unfold heatCostFactor heatWeight
    positivity
  have hu := mul_le_mul_of_nonneg_left (heatDensity_third hh d (norm_nonneg _)) ht
  simp only [heatPair,heatMajor,heatTransfer]
  unfold d at hu
  linarith only [hu]

theorem heatMajor_defect (hB : 0 < B) (hm : 0 ≤ m) (hh : 0 < h) (hh' : h ≤ 1) (x y : V) :
    |heatPair B m h x y - heatPair B m h y x| * ‖x-y‖ ≤
      (h * Real.sqrt h * heatCostFactor m) * (heatMajor B m h (x,y) + heatMajor B m h (y,x)) := by
  refine (mul_le_mul_of_nonneg_right (heatPair_defect hB hm hh x y) (norm_nonneg _)).trans ?_
  rw [add_mul,mul_add]
  exact add_le_add (heatMajor_bound hB hm hh hh' x y)
    (by rw [norm_sub_rev]; exact heatMajor_bound hB hm hh hh' y x)

end Neumann
