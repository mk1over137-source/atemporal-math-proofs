module
-- mk1over137-source · ORCID https://orcid.org/0009-0008-0270-2045
public import Mathlib

@[expose] public section

/-!
# Sensitivity of the scalar upper endpoint in PR 294890

These constants are those of Sections 1 and 3–5 of the proposed reduction at
https://github.com/lefttosolve2/open-math-agents/pull/294890 (commit c6966504).
Only the local packing-loss factor F varies. The scalar implications do not
assert that a physical measure satisfies any of the analytic inputs.
-/

open Real
noncomputable section
namespace Neumann.Endpoint

/-- Cube root of the fixed charge used in the endpoint estimate. -/
def z : ℝ := 0.986
/-- Fixed charge at which the mass and gradient bounds are evaluated. -/
def u : ℝ := z^3
/-- One third of the interval from the chosen charge to one. -/
def step : ℝ := (1-u)/3
/-- Intermediate charge one step above the chosen charge. -/
def s : ℝ := u + step
/-- Integral of the curvature weight times t to the power 2/3 from zero to u. -/
def M : ℝ := 9/20 * (8*z^6/6 - 15*z^7/7 + 10*z^9/9 - 3*z^11/11)
/-- Coefficient of J in the upper bound for the energy of the reciprocal radius. -/
def G : ℝ := 6*z^2/M
/-- Coefficient of I in the lower bound for the inverse fourth moment. -/
def Q : ℝ := (1 + 2*(1-s)/3)/z^2
/-- Coefficient of the loss J in the lower bound for the inverse fourth moment. -/
def P : ℝ := 12/(z^2 * step * (1-s)^2)

/-- Positive parameter used to split the mixed transport term by Young's inequality. -/
def tau : ℝ := 0.0012
/-- Lower bound on the ratio of the reduced radius to the original radius. -/
def ell : ℝ := 0.92
/-- Normalization constant in the mass term of the pair estimate. -/
def k0 : ℝ := 1.12256
/-- Reference packing weight for a relative oscillation of 0.013. -/
def w0 : ℝ := (1-0.013)^3
/-- Coefficient of the geometric mean of mass and energy in the transport estimate. -/
def T : ℝ := 4*(1/5)*(1 + 1.411/ell)^3/(ell*k0)
/-- Mass coefficient remaining after the pair estimate and the transport allowance. -/
def p : ℝ := w0 - 1/(k0*u) - tau

/-- Upper cutoff used in the third bound for the lens factor. -/
def a : ℝ := 0.9974
/-- Geometric factor determined by the cube root of the fixed charge in the pair bound. -/
def g : ℝ := (1-z)^2 * (2+z)/2
/-- Maximum of the three geometric bounds for the lens factor. -/
def lens : ℝ :=
  max 125 (max (4*(1+0.94)/((2+0.94)*(1-0.94))) (1/(a*(2+a)*(1-a))))
/-- Coefficient of the pair loss in the upper bound on the transported mass. -/
def pair : ℝ := 6*1.42^3*lens/(ell^7 * 0.96^3 * g^2 * k0 * u)

/-- Combined coefficient of J after inserting the packing loss factor F. -/
def H (F : ℝ) : ℝ := G * (F + T^2/(4*tau)) + p*P
/-- Larger of the scaled gradient coefficient and the pair loss coefficient. -/
def denom (F : ℝ) : ℝ := max (200 * H F) pair
/-- Improvement over the coefficient 9/10 before conversion to atomic units. -/
def delta (F : ℝ) : ℝ := p*Q / denom F
/-- Cube root of the volume of the unit ball in three dimensions. -/
def conversion : ℝ := (4*π/3) ^ ((3:ℝ)⁻¹)
/-- Scalar upper endpoint in atomic units for packing loss factor F. -/
def endpoint (F : ℝ) : ℝ := (9/10 - delta F) * conversion

theorem G_pos : 0 < G := by norm_num [G, M, z]
theorem p_pos : 0 < p := by norm_num [p, w0, k0, u, z, tau]
theorem Q_pos : 0 < Q := by norm_num [Q, s, step, u, z]

theorem lens_eq : lens = 1/(a*(2+a)*(1-a)) := by
  unfold lens
  rw [max_eq_right (by norm_num [a] : (4*(1+0.94)/((2+0.94)*(1-0.94)):ℝ) ≤
    1/(a*(2+a)*(1-a)))]
  norm_num [a]

theorem pair_pos : 0 < pair := by
  rw [pair, lens_eq]
  norm_num [a,ell,g,z,k0,u]

theorem denom_pos (F : ℝ) : 0 < denom F :=
  pair_pos.trans_le (le_max_right _ _)

theorem conversion_cube : conversion^3 = 4*π/3 := by
  simpa only [Nat.cast_ofNat, conversion] using
    (Real.rpow_inv_natCast_pow (n := 3) (show 0 ≤ 4*π/3 by positivity) (by norm_num))

theorem conversion_lower : 1.6119 < conversion := by
  have hp : 0 ≤ conversion := by unfold conversion; positivity
  apply lt_of_pow_lt_pow_left₀ 3 hp
  rw [conversion_cube]
  linarith [Real.pi_gt_d6]

theorem delta_antitone : Antitone delta := by
  intro F F' h
  have hh : H F ≤ H F' := by
    unfold H
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left h _) G_pos.le) _
  exact div_le_div_of_nonneg_left (mul_pos p_pos Q_pos).le (denom_pos F)
    (max_le_max_right pair (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 200)))

theorem fixed_pair_inequality : pair ≤ 200 * H 518000 := by
  rw [pair, lens_eq]
  norm_num [a,ell,g,z,k0,u,H,G,M,T,tau,p,P,w0,step,s]

theorem denom_eq {F : ℝ} (hF : 518000 ≤ F) : denom F = 200 * H F := by
  apply max_eq_left
  refine fixed_pair_inequality.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold H
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hF _) G_pos.le) _

theorem delta_at_518000 : (6558167 : ℝ)/10^19 < delta 518000 := by
  rw [delta, denom_eq le_rfl]
  norm_num [H,G,M,T,tau,p,P,Q,w0,step,s,z,u,ell,k0]

theorem delta_at_524000 : delta 524000 < (6487543 : ℝ)/10^19 := by
  rw [delta, denom_eq (by norm_num)]
  norm_num [H,G,M,T,tau,p,P,Q,w0,step,s,z,u,ell,k0]

theorem conversion_pos : 0 < conversion :=
  lt_trans (by norm_num) conversion_lower

theorem delta_range (F : ℝ) : 0 < delta F ∧ delta F < 9/10 := by
  refine ⟨div_pos (mul_pos p_pos Q_pos) (denom_pos F), ?_⟩
  have h : p*Q/pair < 9/10 := by
    rw [pair, lens_eq]
    norm_num [a,ell,g,z,k0,u,p,tau,Q,w0,step,s]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (mul_pos p_pos Q_pos).le pair_pos
    (le_max_right _ _)) h

/-- Holding all other coefficients fixed, the decrease exceeds 1.138e-14
in the atomic-unit scalar endpoint. No physical hypotheses enter this comparison. -/
theorem endpoint_decrease {Fnew Fold : ℝ}
    (hn : Fnew ≤ 518000) (ho : 524000 ≤ Fold) :
    1138 / 10^17 < endpoint Fold - endpoint Fnew := by
  have hd : (70624 : ℝ)/10^19 < delta Fnew - delta Fold := by
    linarith only [delta_at_518000, delta_at_524000, delta_antitone hn, delta_antitone ho]
  unfold endpoint
  have h := mul_lt_mul_of_pos_right hd conversion_pos
  have h' := mul_lt_mul_of_pos_left conversion_lower
    (show (0:ℝ) < 70624/10^19 by norm_num)
  linarith only [h,h']

theorem endpoint_upper {F : ℝ} (hF : F ≤ 518000) :
    endpoint F < 1.450792758613765506 := by
  have hd := delta_at_518000.trans_le (delta_antitone hF)
  have h : (9/10 - 6558167 / 10^19) * conversion < 1.450792758613765506 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [mul_pow, conversion_cube]
    linarith only [Real.pi_lt_d20]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left hd (9/10)) conversion_pos).trans h

/-- The algebraic part of Section 5. The input J is the averaging deficit
and L is the overlap loss. -/
theorem deficit_of_reduction {I J L F : ℝ} (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hred : p*Q*I ≤ H F*J + pair*L) :
    delta F * I ≤ J/200 + L := by
  have hd := denom_pos F
  rw [delta, div_mul_eq_mul_div, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (200*H F) pair) hJ
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (200*H F) pair) hL
  unfold denom
  linarith only [h1, h2, hred]

/-- Z denotes the already normalized quantity Z/(κu) of the proposal. -/
theorem reduction_of_packing {A E I J L Z F : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcharge : Q*I - P*J ≤ A) (hgrad : E ≤ G*J)
    (hlo : w0*A - F*E - T*Real.sqrt (A*E) ≤ Z)
    (hhi : Z ≤ A/(k0*u) + pair*L) :
    p*Q*I ≤ H F*J + pair*L := by
  have ht : 0 < tau := by norm_num [tau]
  have hy : T*Real.sqrt (A*E) ≤ tau*A + T^2/(4*tau)*E := by
    rw [Real.sqrt_mul hA]
    have hn := sq_nonneg (2*tau*Real.sqrt A - T*Real.sqrt E)
    rw [show T^2 / (4*tau) * E = T^2 * E / (4*tau) by ring]
    field_simp
    nlinarith only [hn, show tau^2*(Real.sqrt A)^2 = tau^2*A by rw [Real.sq_sqrt hA],
      show T^2*(Real.sqrt E)^2 = T^2*E by rw [Real.sq_sqrt hE]]
  have hp : p*A ≤ (F + T^2/(4*tau))*E + pair*L := by
    unfold p
    rw [show A/(k0*u) = (1/(k0*u))*A by ring] at hhi
    linarith only [hlo,hhi,hy]
  have hc := mul_le_mul_of_nonneg_left hcharge p_pos.le
  have hge := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ F + T^2/(4*tau) by positivity)
  unfold H
  linarith only [hp,hc,hge]

/-- A conditional atomic-unit endpoint. D is the normalized indirect deficit
and I the positive density integral. Analytic bounds are explicit hypotheses. -/
theorem conditional_endpoint {A E I J L Z F D : ℝ} (hI : 0 < I)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hscreen : D ≤ 9/10 * I - J/200 - L)
    (hcharge : Q*I - P*J ≤ A) (hgrad : E ≤ G*J)
    (hlo : w0*A - F*E - T*Real.sqrt (A*E) ≤ Z)
    (hhi : Z ≤ A/(k0*u) + pair*L) :
    (D/I)*conversion ≤ endpoint F := by
  have hd := deficit_of_reduction hJ hL
    (reduction_of_packing hA hE hF hcharge hgrad hlo hhi)
  apply mul_le_mul_of_nonneg_right _ conversion_pos.le
  rw [div_le_iff₀ hI]
  linarith only [hd,hscreen]

end Neumann.Endpoint
