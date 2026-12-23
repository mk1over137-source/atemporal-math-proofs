module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Extremal

@[expose] public section

/-!
The radial expression, including the polar integrals of the regular part.
The transition from Euclidean integrals to these coordinates and Green's
formula are external. This file makes their use explicit in the comparison.
-/
namespace Neumann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarized energy expression including the correction at the boundary. -/
noncomputable def polarTerm (B h : ℝ) (v w : E) : ℝ :=
  2 * selfTerm h - 2 * crossTerm h (dist v w) +
    (regMean B h v v - regMean B h w v - regMean B h v w + regMean B h w w)

theorem polar_eq {B h : ℝ} {v w : E}
    (hh : 0 < h) (hv : ‖v‖ + h < B) (hw : ‖w‖ + h < B) :
    polarTerm B h v w = interaction B h v w := by
  have hv' : ‖v‖ < B := by linarith
  have hw' : ‖w‖ < B := by linarith
  rw [polarTerm, regMean_eq hh hv hv', regMean_eq hh hw hv', regMean_eq hh hv hw',
    regMean_eq hh hw hw']
  rfl

/-- Exact maximum of the polar expression, attained at any diameter. -/
theorem polar_max {B b h : ℝ} {v w z : E}
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hz : ‖z‖ = b)
    (hh : 0 < h) (hhb : h ≤ b) (hhB : b + h < B) (hd : 2*h ≤ dist v w) :
    polarTerm B h v w ≤ polarTerm B h z (-z) ∧
      polarTerm B h z (-z) = 8 / (3*h) + offset B b := by
  have hB : b < B := by linarith
  have hm : polarTerm B h z (-z) = 8 / (3*h) + offset B b := by
    rw [polar_eq hh (by linarith : ‖z‖ + h < B) (by rw [norm_neg, hz]; exact hhB)]
    exact interaction_antipodal hB hz hh hhb
  refine ⟨?_, hm⟩
  rw [hm, polar_eq hh (by linarith : ‖v‖ + h < B) (by linarith)]
  exact interaction_le (hh.trans_le hhb) hB hv hw hh hd

/-- The correction is strictly smaller than the one in the original note. -/
theorem improve_original {B b : ℝ} (hb : 0 < b) (hbB : b < B) :
    offset B b < 4*(b^2/B^2)/B * (1/(1-b^2/B^2) + 1) := by
  have hB := hb.trans hbB
  have ht : b^2/B^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  exact (sub_lt_self _ (by positivity : 0 < 1/b)).trans
    (correctionCost_lt hB (by positivity) ht)

/-- The two specified inner products are the Euclidean Green inputs. -/
theorem polar_comparison {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {v w : E} {B b h L x y : ℝ} (F G : ℝ → ℝ)
    (hb : 0 < b) (hhB : b + h < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hh : 0 < h) (hL : 0 < L) (hscale : 4 * L * h = x - y)
    (hd : x - y ≤ L * dist v w)
    (hf : ContinuousOn F (Set.Icc 0 h)) (hg : ContinuousOn G (Set.Icc 0 h))
    (hf' : ∀ s ∈ Set.Icc 0 h, |F s - x| ≤ L * s)
    (hg' : ∀ s ∈ Set.Icc 0 h, |G s - y| ≤ L * s)
    (hgreen : inner ℝ u g = 3 * ((∫ s in (0 : ℝ)..h, radialDensity h s * F s) -
      (∫ s in (0 : ℝ)..h, radialDensity h s * G s)))
    (henergy : ‖u‖ ^ 2 = 3 * polarTerm B h v w) :
    (x - y) ^ 3 ≤ (8 * L + (3 / 4) * offset B b * (x - y)) * ‖g‖ ^ 2 := by
  rw [polar_eq hh (by linarith : ‖v‖ + h < B) (by linarith)] at henergy
  exact comparison u g F G hb (by linarith) hv hw hh hL hscale hd hf hg hf' hg' hgreen henergy

end Neumann
