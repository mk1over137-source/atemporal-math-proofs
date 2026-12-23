-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedStep
public import WeightedForce

@[expose] public section

/-! # Stationarity for the finite radial potential -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {h : ℝ}

variable {b r t : ℝ} {e p q : Space n}

/-- Coefficients of the radial step as a blend of projection maps. -/
def coeff (h : ℝ) : Option ι → ℝ
  | none => 1 - h * S.A
  | some i => h * S.a i

private theorem coeff_sum (h : ℝ) : ∑ i, coeff S h i = 1 := by
  rw [Fintype.sum_option]
  simp only [coeff, ← Finset.mul_sum, Shells.A]
  ring

private theorem coeff_nn (hh : 0 ≤ h) (hh' : h * S.A ≤ 1) : ∀ i, 0 ≤ coeff S h i
  | none => sub_nonneg.mpr hh'
  | some i => mul_nonneg hh (S.ha i)

theorem Shells.blend_eq (h : ℝ) :
    drift (S.force (n := n)) h = blend (coeff S h) S.R := by
  ext x : 1
  rw [drift, force, blend, Fintype.sum_option]
  simp only [coeff, component, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sub_smul, one_smul, Shells.A, mul_smul, ← Finset.smul_sum]
  abel

theorem Shells.lip (hh : 0 ≤ h) (hh' : h * S.A ≤ 1) :
    LipschitzWith 1 (drift (S.force (n := n)) h) := by
  rw [S.blend_eq]
  exact blend_lipschitz (coeff_nn S hh hh') (coeff_sum S h) fun i => (S.hR i).le

theorem Shells.order (hh : 0 ≤ h) (hh' : h * S.A ≤ 1) (hb : ∀ i, b ≤ S.R i)
    (he : ‖e‖ = 1) (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b)
    (v : Space n → ℝ) (hv : Ordered r t e v) : Ordered r t e (v ∘ drift S.force h) := by
  rw [S.blend_eq]
  exact hv.blend (coeff_nn S hh hh') (coeff_sum S h) hb hr ht he

private theorem shifted {x y : Space n} {c : ℝ} (hd : ‖x - c • e‖ = ‖y - c • e‖)
    (a : ℝ) : ‖x - a • e‖^2 - ‖y - a • e‖^2 =
      2 * (c-a) * (⟪x,e⟫_ℝ - ⟪y,e⟫_ℝ) := by
  have hi := congrArg (fun z : ℝ => z^2) hd
  simp only [norm_sub_sq_real, real_inner_smul_right] at hi ⊢
  linarith only [hi]

/-- Order of both obstacles also holds when the lower value exceeds the upper. -/
theorem Profiles.ordered (P : Profiles) (r t : ℝ) (e : Space n) :
    Ordered r t e (fun x => P.L ‖x - r • e‖) ∧
    Ordered r t e (fun x => P.U ‖x - (-t) • e‖) := by
  constructor
  · intro c hc x y hd hz
    apply P.down
    have hi := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 by norm_num)
        (sub_nonpos.mpr hc.2)) (sub_nonneg.mpr hz)
    exact le_of_sq_le_sq (by linarith only [hi, shifted hd r]) (norm_nonneg _)
  · intro c hc x y hd hz
    apply P.up
    have hi := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (sub_nonneg.mpr hc.1)) (sub_nonneg.mpr hz)
    exact le_of_sq_le_sq (by linarith only [hi, shifted hd (-t)]) (norm_nonneg _)

/-- Order for every axial presentation of this pair. -/
def Aligned (b : ℝ) (p q : Space n) (u : Space n → ℝ) : Prop :=
  ∀ (r t : ℝ) (e : Space n), ‖e‖ = 1 → r ∈ Icc 0 b → t ∈ Icc 0 b →
    p = r • e → q = (-t) • e → Ordered r t e u

theorem Shells.discrete (hb : ∀ i, b ≤ S.R i) (P : Profiles) (p q : Space n)
    {l : ℝ} (hl : 0 ≤ l) (hh : 0 < h) (hh' : h * S.A ≤ 1) :
    ∃ u, P.Good u ∧ Aligned b p q u ∧
      (∀ x, (u x - heatAverage h u (drift S.force h x)) / h =
        l * (max (P.L ‖x - p‖ - u x) 0 - max (u x - P.U ‖x - q‖) 0)) := by
  have hn (v : Space n) : LipschitzWith 1 (fun x => ‖x-v‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_right] using
      (dist_norm_norm_le (x - v) (y - v))
  obtain ⟨u, hu, hr, hfix, ho⟩ := stationary hh hl (S.lip hh.le hh')
    (P.hL.comp (hn p)) (P.hU.comp (hn q)) ((P.bL 0).1.trans (P.bL 0).2)
    (fun x => (P.bL _).2) (fun x => (P.bU _).1)
  refine ⟨u, ⟨by simpa using hu, hr⟩, ?_, hfix⟩
  rintro r t e he ha hc rfl rfl
  exact ho r t e (P.ordered r t e).1 (P.ordered r t e).2 (S.order hh.le hh' hb he ha hc)

end Weighted
