module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiSites

@[expose] public section

/-! Conditional theorem for Li's revised argument. We quantify the remaining
estimates over positive regular *densities* only, without any law-level
screening, averaging or closure assumptions. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Integrand for averaging `F` against the density times its cube root. -/
def moment (h : R3 → ℝ) (F : R3 → ℝ) := fun x => h x * (weight h x * F x)

/-- A sufficient interface for the analytic results in §§2–3.
j and k are Li's two deficits multiplied by I. -/
def DensityEstimates (h : R3 → ℝ) : Prop :=
  ∃ j k : ℝ, 0 ≤ j ∧ j+k ≤ reserve h ∧
    Integrable (moment h (Pdir (-1) (5/4) h)) ν ∧
    (∫ x, moment h (Pdir (-1) (5/4) h) x ∂ν) ≤ V (5/4)*j ∧
    Integrable (moment h (Pdir (-1) (5/2) h)) ν ∧
    (∫ x, moment h (Pdir (-1) (5/2) h) x ∂ν) ≤ V (5/2)*j ∧
    Integrable (moment h (absorb h)) ν ∧
    (∫ x, moment h (absorb h) x ∂ν) ≤ 0.008*raw.power h + 4.4*V (17/5)*j + 64000*k

/-- Combine the absorption term and the two negative deviations into a single bound on the
integrated site loss. -/
theorem density_budget (hd : DensityEstimates h) : DensityBudget h := by
  obtain ⟨j,k,hj,hR,h1i,h1,h2i,h2,h3i,h3⟩ := hd
  have he : (fun x => h x * loss h x) =
      (moment h (absorb h) + (fun x => 2*moment h (Pdir (-1) (5/2) h) x)) +
         (fun x => 38.3 * moment h (Pdir (-1) (5/4) h) x) := by
    funext x
    simp only [Pi.add_apply,moment,loss,debit]
    ring
  unfold DensityBudget
  rw [he]
  refine ⟨(h3i.add (h2i.const_mul 2)).add (h1i.const_mul 38.3),?_⟩
  rw [integral_add' (h3i.add (h2i.const_mul 2)) (h1i.const_mul 38.3),
      integral_add' h3i (h2i.const_mul 2),integral_const_mul,integral_const_mul]
  refine (budget (I:=raw.power h) (k:=k) hj h1 ?_).trans ?_
  · linarith only [h2,h3]
  · linarith only [hR]

/-- The three estimates used by closure, proved together in `LiUnconditional`. -/
def RequiredEstimates : Prop :=
  ∀ (h : R3 → ℝ) (cap decay : ℝ), TrialDensity h cap decay →
    DensityEstimates h ∧ Packing h ∧ Overlap h

/-- The three regular-density estimates imply the normalized energy bound for smooth data at any
decrement up to `gain`. -/
theorem smooth_of_estimates (est : RequiredEstimates) {d : ℝ} (hd : d ≤ gain) :
    SmoothRawNBodyBound (9/10 - d) := by
  intro n f m hn _ hreg hs
  obtain ⟨c,r,hh⟩ := hreg
  obtain ⟨hdens,hp,ho⟩ := est f c r (trialDensity_of_rawState hn hh hs)
  have ha := averaged hn hh hs hp ho (density_budget hdens)
  have he := screen hn hh hs
  have hi := (Neumann.Endpoint.screening hn hh hs).1
  change _ ≤ pairEnergy m - raw.energy f
  linarith only [ha,he,mul_le_mul_of_nonneg_right hd hi.le]

/-- Apply closure and convert the smooth bound to physical units. -/
theorem physical_of_estimates (est : RequiredEstimates) {d : ℝ} (hd : d ≤ gain) :
    LiebOxfordUpperBound (coeff d) := by
  rw [coeff,Neumann.Endpoint.scale_conversion,← div_eq_mul_inv]
  exact T2.A.closure (smooth_of_estimates est hd)

/-- Specialize the conditional bound to Li's decrement of `6/10^7`. -/
theorem quoted_of_estimates (est : RequiredEstimates) :
    LiebOxfordUpperBound ((9/10 - 6/10^7)*((4*Real.pi/3)^(1/3:ℝ))) := by
  have h := physical_of_estimates est (d:=quoted) (by norm_num [quoted,gain])
  convert h using 1
  norm_num [coeff,quoted,Neumann.Endpoint.conversion]

/-- Under the density estimates, the refined coefficient bounds the infimum of admissible
nonnegative constants strictly below the displayed decimal. -/
theorem strict_of_estimates (est : RequiredEstimates) :
    sInf {k : ℝ | 0 ≤ k ∧ LiebOxfordUpperBound k} < 1.450791776106 := by
  exact lt_of_le_of_lt (csInf_le ⟨0, fun _ h => h.1⟩
    ⟨decimals.2.2.2.le, physical_of_estimates est (d:=gain) le_rfl⟩) decimals.1

/-- Given the three estimates, compare the direct and expected pair energies in extended
nonnegative reals at the exact coefficient `coeff gain`. -/
theorem classical_of_estimates (est : RequiredEstimates)
    (law : Measure (Fin N → R3)) [IsProbabilityMeasure law] (ρ : R3 → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → R3, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal (coeff gain) * ∫⁻ x : R3, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) :=
  Neumann.Endpoint.classical_of_physical decimals.2.2.2
    (physical_of_estimates est le_rfl) law ρ hρ h1 hm

end YongLi
