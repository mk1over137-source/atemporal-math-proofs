module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateWeak

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

/-- Both exact plate values, with no pointwise bounds on the range or
prescribed upper bound on the Lipschitz constant. -/
def affinePlate (s δ r t : ℝ) (e : V) (f : V → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K f) ∧
  (∀ z ∈ closedBall (r • e) δ, f z = s-δ) ∧
  (∀ z ∈ closedBall ((-t) • e) δ, f z = δ)

theorem plateGrad_memLp (B : ℝ) (hf : LipschitzWith K f) :
    MemLp (gradient f) 2 (volume.restrict (ball (0:V) B)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:V) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hg : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  apply MemLp.of_bound hg.aestronglyMeasurable (K : ℝ)
  filter_upwards with x
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hf

open Classical in
/-- Gradient in the square-integrable space on the ball, with zero as fallback. -/
def plateGrad (B : ℝ) (f : V → ℝ) : Lp V 2 (volume.restrict (ball (0:V) B)) :=
  if h : MemLp (gradient f) 2 (volume.restrict (ball (0:V) B))
  then h.toLp (gradient f) else 0

theorem plateGrad_ae (B : ℝ) (hf : LipschitzWith K f) :
    ⇑(plateGrad B f) =ᵐ[volume.restrict (ball (0:V) B)] gradient f := by
  rw [plateGrad, dite_eq_left (plateGrad_memLp B hf)]
  exact (plateGrad_memLp B hf).coeFn_toLp

end Neumann
