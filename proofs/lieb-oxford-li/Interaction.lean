module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Correction
public import Radial
public import Energy

@[expose] public section

/-!
# The separated two-charge interaction and its maximum

All angular integrals here use the polar cosine variable. This calculation
takes place in the radial representation of the energy from the paper.
-/
namespace Neumann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial self-interaction of one smeared charge. -/
noncomputable def selfTerm (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..h, radialDensity h t * shellNewton h t

/-- Angularly averaged interaction of two smeared charges at separation `d`. -/
noncomputable def crossTerm (h d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..h, radialDensity h t *
    ((∫ u in (-1 : ℝ)..1, shellNewton h (Real.sqrt (t^2 + d^2 - 2*t*d*u))) / 2)

/-- Signed four-term contribution of the regular kernel to a dipole. -/
noncomputable def regularPair (B : ℝ) (v w : E) : ℝ :=
  regKernel B v v - regKernel B w v - regKernel B v w + regKernel B w w

/-- Total interaction from the self, cross and regular terms. -/
noncomputable def interaction (B h : ℝ) (v w : E) : ℝ :=
  2 * selfTerm h - 2 * crossTerm h (dist v w) + regularPair B v w

/-- Correction cost after subtracting the antipodal Coulomb contribution. -/
noncomputable def offset (B b : ℝ) : ℝ := correctionCost B (b^2/B^2) - 1/b

theorem interaction_eq {B h : ℝ} {v w : E} (hh : 0 < h) (hd : 2*h ≤ dist v w) :
    interaction B h v w = 8 / (3*h) - 2 / dist v w + regularPair B v w := by
  have h1 : selfTerm h = 4 / (3*h) := angular_radial_self_interaction hh
  have h2 : crossTerm h (dist v w) = 1 / dist v w := angular_radial_cross_interaction hh hd
  rw [interaction, h1, h2]
  ring

theorem interaction_le {B b h : ℝ} {v w : E}
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hh : 0 < h) (hd : 2*h ≤ dist v w) :
    interaction B h v w ≤ 8 / (3*h) + offset B b := by
  have hdist : dist v w ≤ 2 * b := by
    rw [dist_eq_norm]
    linarith [norm_sub_le v w]
  rw [interaction_eq hh hd, offset]
  exact retain_cross hb (by linarith) hdist (pair_correction_le (hb.trans hbB) hbB hv hw)

/-- At opposite ends of a diameter both estimates give equality. -/
theorem interaction_antipodal {B b h : ℝ} {v : E}
    (hbB : b < B) (hv : ‖v‖ = b) (hh : 0 < h) (hhb : h ≤ b) :
    interaction B h v (-v) = 8 / (3*h) + offset B b := by
  have hd : dist v (-v) = 2*b := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hv]
    norm_num
  have h0 := hh.trans_le hhb
  rw [interaction_eq hh (by linarith : 2*h ≤ dist v (-v)), hd, regularPair,
    pair_correction_antipodal (h0.trans hbB) hbB hv, offset]
  have hdiv : 2 / (2*b) = 1 / b := by field_simp
  rw [hdiv]
  ring

/-- For the prescribed scale, two applications of the Green identity are the
remaining inputs. The scalar profiles F and G are the spherical averages. -/
theorem comparison {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {v w : E} {B b h L x y : ℝ} (F G : ℝ → ℝ)
    (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hh : 0 < h) (hL : 0 < L) (hscale : 4 * L * h = x - y)
    (hd : x - y ≤ L * dist v w)
    (hf : ContinuousOn F (Set.Icc 0 h)) (hg : ContinuousOn G (Set.Icc 0 h))
    (hf' : ∀ s ∈ Set.Icc 0 h, |F s - x| ≤ L * s)
    (hg' : ∀ s ∈ Set.Icc 0 h, |G s - y| ≤ L * s)
    (hgreen : inner ℝ u g = 3 * ((∫ s in (0 : ℝ)..h, radialDensity h s * F s) -
      (∫ s in (0 : ℝ)..h, radialDensity h s * G s)))
    (henergy : ‖u‖ ^ 2 = 3 * interaction B h v w) :
    (x - y) ^ 3 ≤ (8 * L + (3 / 4) * offset B b * (x - y)) * ‖g‖ ^ 2 := by
  have hD : 0 < x - y := by rw [← hscale]; positivity
  have hsep : 2*h ≤ dist v w := by
    apply le_of_mul_le_mul_left _ hL
    nlinarith
  apply two_point_energy u g hD hh hscale
    (radial_average_pair hh F G hf hg hf' hg') hgreen
  rw [henergy]
  calc
    _ ≤ 3 * (8 / (3*h) + offset B b) :=
      mul_le_mul_of_nonneg_left (interaction_le hb hbB hv hw hh hsep) (by norm_num)
    _ = _ := by field_simp

end Neumann
