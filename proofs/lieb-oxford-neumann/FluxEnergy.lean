module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateFlux

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {μ : Measure V}

theorem plateFlux_mem (n : ℕ) (G : Lp V 2 μ) :
    MemLp (fun x => plateFlux n (G x)) 2 μ := by
  have hm : Measurable (plateFlux n) := by
    unfold plateFlux
    exact (measurable_const.add ((measurable_const.mul
      (plateSlope_smooth.continuous.measurable.comp measurable_norm)).div
      measurable_norm)).smul measurable_id
  exact (Lp.memLp G).of_le_mul (c := (n:ℝ)+2)
    (hm.comp_aemeasurable (Lp.memLp G).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (.of_forall fun x => plateFlux_norm n (G x))

/-- Pointwise plate flux of a square-integrable field, viewed as an L² field. -/
def fluxL2 (n : ℕ) (G : Lp V 2 μ) : Lp V 2 μ :=
  (plateFlux_mem n G).toLp _

/-- Integral of the plate energy density at the norm of the field. -/
def fluxEnergy (n : ℕ) (G : Lp V 2 μ) := ∫ x, plateLaw n ‖G x‖ ∂μ

theorem fluxEnergy_int (n : ℕ) (G : Lp V 2 μ) :
    Integrable (fun x => plateLaw n ‖G x‖) μ := by
  have hm : Continuous (plateLaw n) :=
    ((continuous_id'.pow 2).div_const 2).add (continuous_const.mul plateH_smooth.continuous)
  refine ((L2.integrable_inner (𝕜 := ℝ) G G).const_mul (((n:ℝ)+2)/2)).mono'
    (hm.comp_aestronglyMeasurable (Lp.memLp G).aestronglyMeasurable.norm) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (plateLaw_nonneg n (norm_nonneg _)),real_inner_self_eq_norm_sq]
  simpa [plateFlux,plateLaw,plateH_zero zero_le_one] using (plateFlux_taylor n (G x) 0).2

theorem fluxEnergy_taylor (n : ℕ) (P Q : Lp V 2 μ) :
    let R := fluxEnergy n P - fluxEnergy n Q - ⟪fluxL2 n Q,P-Q⟫_ℝ
    ‖P-Q‖^2 / 2 ≤ R ∧ R ≤ ((n:ℝ)+2)/2 * ‖P-Q‖^2 := by
  have hi := fluxEnergy_int n P
  have hj := fluxEnergy_int n Q
  have hk := L2.integrable_inner (𝕜 := ℝ) (fluxL2 n Q) (P-Q)
  have hl := L2.integrable_inner (𝕜 := ℝ) (P-Q) (P-Q)
  have hd : Integrable (fun x => plateLaw n ‖P x‖ - plateLaw n ‖Q x‖) μ := hi.sub hj
  dsimp only [fluxEnergy]
  rw [← real_inner_self_eq_norm_sq (P-Q), L2.inner_def, L2.inner_def,
    ← integral_sub hi hj, ← integral_sub hd hk,
    ← integral_div, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hl.div_const 2) ((hi.sub hj).sub hk)
    filter_upwards [Lp.coeFn_sub P Q,(plateFlux_mem n Q).coeFn_toLp] with x hx hy
    simp only [Pi.sub_apply] at hx
    simp only [Pi.sub_apply,fluxL2,hx,hy,real_inner_self_eq_norm_sq]
    exact (plateFlux_taylor n (P x) (Q x)).1
  · apply integral_mono_ae ((hi.sub hj).sub hk) (hl.const_mul _)
    filter_upwards [Lp.coeFn_sub P Q,(plateFlux_mem n Q).coeFn_toLp] with x hx hy
    simp only [Pi.sub_apply] at hx
    simp only [Pi.sub_apply,fluxL2,hx,hy,real_inner_self_eq_norm_sq]
    exact (plateFlux_taylor n (P x) (Q x)).2

theorem fluxEnergy_continuous (n : ℕ) (μ : Measure V) : Continuous (fluxEnergy n (μ:=μ)) := by
  rw [continuous_iff_continuousAt]
  intro Q
  have h : Tendsto (fun P : Lp V 2 μ => P-Q) (𝓝 Q) (𝓝 0) := by
    simpa using (show Tendsto (fun P => P) (𝓝 Q) (𝓝 Q) from tendsto_id).sub_const Q
  have hj : Tendsto (fun P : Lp V 2 μ => fluxEnergy n Q + ⟪fluxL2 n Q,P-Q⟫_ℝ)
      (𝓝 Q) (𝓝 (fluxEnergy n Q)) := by
    simpa using (tendsto_const_nhds (x := fluxL2 n Q) |>.inner (𝕜 := ℝ) h).const_add
      (fluxEnergy n Q)
  have hk := hj.add ((h.norm.pow 2).const_mul (((n:ℝ)+2)/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hj (by simpa using hk) ?_ ?_
  · intro P
    linarith only [(fluxEnergy_taylor n P Q).1,sq_nonneg ‖P-Q‖]
  · intro P
    linarith only [(fluxEnergy_taylor n P Q).2]

end Neumann
