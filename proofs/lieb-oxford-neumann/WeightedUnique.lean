-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedRigid
public import WeightedMinimum

@[expose] public section

/-! # Uniqueness up to a constant after relaxation

If the difference cannot be recovered at zero cost, the midpoint admits
arbitrarily accurate trials at a strictly smaller cost. Selection turns these
into a feasible Lipschitz competitor, contradicting the common minimum.
-/

noncomputable section
namespace Weighted

open Filter Set MeasureTheory
open scoped NNReal Topology

variable {n : ℕ} {P : Profiles} {D : Domain n} {p q : Space n}
  {u v f g : Space n → ℝ} {C b ε : ℝ}

/-- A zero upper bound for the relaxed energy implies constancy in the open ball
up to a null set. -/
theorem Upper.rigid (h : Upper D u 0) : ∃ c : ℝ, ∀ᵐ x, ‖x‖ < D.B → u x = c := by
  choose J f hf hi hdist hE using fun j : ℕ => h.2 (1 / (j + 1 : ℝ)) (by positivity)
  apply D.relaxed_rigid (fun j => ⟨J j, hf j⟩) hi
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)) hdist
  · simp only [zero_add] at hE
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)) hE

private theorem residual_bound {a d z : Space n → ℝ} {k : ℝ}
    (hz : AEStronglyMeasurable z volume) (hk : 0 ≤ k)
    (ha : Integrable (fun x => D.w x * a x ^ 2)) (hd : Integrable (fun x => D.w x * d x ^ 2))
    (ha' : (∫ x, D.w x * a x ^ 2) ≤ ε) (hd' : (∫ x, D.w x * d x ^ 2) ≤ ε)
    (hle : ∀ x, z x ^ 2 ≤ k * (a x ^ 2 + d x ^ 2)) :
    Integrable (fun x => D.w x * z x ^ 2) ∧ (∫ x, D.w x * z x ^ 2) ≤ k * (ε + ε) := by
  have hi := (ha.add hd).const_mul k
  have h (x) : D.w x * z x ^ 2 ≤ k * (D.w x * a x ^ 2 + D.w x * d x ^ 2) := by
    rw [← mul_add, mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (hle x) (D.nn x)
  have hj : Integrable (fun x => D.w x * z x ^ 2) := by
    refine hi.mono' (D.int.1.mul (hz.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (D.nn x) (sq_nonneg _))]
    exact h x
  refine ⟨hj, (integral_mono hj hi h).trans ?_⟩
  rw [integral_const_mul, integral_add' ha hd]
  exact mul_le_mul_of_nonneg_left (add_le_add ha' hd') hk

private theorem trial_errors {δ : ℝ} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hi : Integrable (fun x => D.w x * (f x - u x) ^ 2))
    (hj : Integrable (fun x => D.w x * (g x - v x) ^ 2))
    (hi' : (∫ x, D.w x * (f x - u x) ^ 2) ≤ δ)
    (hj' : (∫ x, D.w x * (g x - v x) ^ 2) ≤ δ) :
    let M := fun x => D.w x * ((f x + g x) / 2 - (u x + v x) / 2) ^ 2
    let R := fun x => D.w x * ((f x - g x) - (u x - v x)) ^ 2
    Integrable M ∧ (∫ x, M x) ≤ δ ∧ Integrable R ∧ (∫ x, R x) ≤ 4 * δ := by
  have hmeas : AEStronglyMeasurable
      (fun x => (f x + g x) / 2 - (u x + v x) / 2) volume := by
    simp only [div_eq_mul_inv]
    exact ((hf.add hg).mul aestronglyMeasurable_const).sub
      ((hu.add hv).mul aestronglyMeasurable_const)
  have h₁ := residual_bound (D := D) (a := f - u) (d := g - v)
    hmeas
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hi hj hi' hj' (fun x => by
      simp only [Pi.sub_apply]
      linarith only [sq_nonneg ((f x - u x) - (g x - v x))])
  have h₂ := residual_bound (D := D) (a := f - u) (d := g - v)
    ((hf.sub hg).sub (hu.sub hv)) (by norm_num : (0 : ℝ) ≤ 2) hi hj hi' hj' (fun x => by
      simp only [Pi.sub_apply]
      linarith only [sq_nonneg ((f x - u x) + (g x - v x))])
  exact ⟨h₁.1, h₁.2.trans_eq (by ring), h₂.1, h₂.2.trans_eq (by ring)⟩

private theorem feasible_midpoint (hu : Feasible P D p q u) (hv : Feasible P D p q v) :
    Feasible P D p q (fun x => (u x + v x) / 2) := by
  filter_upwards [hu, hv] with x hu' hv' hx
  constructor <;> linarith only [(hu' hx).1, (hu' hx).2, (hv' hx).1, (hv' hx).2]

/-- Two feasible functions with the optimal relaxed upper bound differ by a constant
almost everywhere on the open ball. A lower bound against Lipschitz trials suffices. -/
theorem Selected.unique (hs : Selected P D b) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hu : Feasible P D p q u) (hv : Feasible P D p q v) (hU : Upper D u C) (hV : Upper D v C)
    (hmin : ∀ (J : ℝ≥0) (g : Space n → ℝ), LipschitzWith J g →
      Feasible P D p q g → C ≤ energy D.w g) :
    ∃ c : ℝ, ∀ᵐ x, ‖x‖ < D.B → u x - v x = c := by
  apply Upper.rigid (u := u - v)
  refine ⟨hU.1.sub hV.1, ?_⟩
  intro ε hε
  by_contra hgap
  have hmid : Upper D (fun x => (u x + v x) / 2) (C - ε / 8) := by
    constructor
    · simp only [div_eq_mul_inv]
      exact (hU.1.add hV.1).mul aestronglyMeasurable_const
    intro ρ hρ
    let δ := min ρ (ε / 8)
    have hd : 0 < δ := lt_min hρ (by positivity)
    have hd' : δ ≤ ε / 8 := min_le_right ..
    obtain ⟨J, f, hf, hi, hi', hE⟩ := hU.2 δ hd
    obtain ⟨K, g, hg, hj, hj', hF⟩ := hV.2 δ hd
    obtain ⟨hm, hm', hr, hr'⟩ :=
      trial_errors hU.1 hV.1 hf.continuous.aestronglyMeasurable
        hg.continuous.aestronglyMeasurable hi hj hi' hj'
    have he : ε < energy D.w (f - g) := by
      by_contra! h
      exact hgap ⟨J + K, f - g, hf.sub hg, hr, hr'.trans (by linarith only [hε, hd']),
        by simpa only [zero_add] using h⟩
    refine ⟨J + K, _, midpoint_lipschitz hf hg, hm, hm'.trans (min_le_left ..), ?_⟩
    linarith only [energy_midpoint D.int hf hg, hE, hF, he, hd', hρ]
  obtain ⟨g, hg, hfeas, hcost⟩ := hs.fixed_upper hp hq (feasible_midpoint hu hv) hmid
  linarith only [hmin _ g hg.1 hfeas, hcost, hε]

end Weighted
