module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import LiVarianceScalar

@[expose] public section

/-!
# Polynomial certificates for the layer inequality

Here `z` is the cube root of charge. The credit has two formulas meeting at `tau`.
The certificates absorb interval lengths and binomial coefficients into their rational
coefficients. Each term is nonnegative on the corresponding closed interval.
-/

noncomputable section
namespace LiVariance

/-- The cutoff radius in Li’s variance comparison. -/
def tau : ℝ := 4/7

/-- The distribution function of the charge evaluated at `z ^ 3`. -/
def F (z : ℝ) := 3/2*z - z^3/2

/-- The integral of the distribution function from zero to charge `z ^ 3`. -/
def M (z : ℝ) := 9/8*z^4-z^6/4

/-- Weight of the earlier charge after averaging over the later charge. -/
def A (z : ℝ) := 2*F z*(1/8-z^3+M z)

/-- Weight of the later charge after averaging over the earlier charge. -/
def C (z : ℝ) := 2*(1-F z)*M z

/-- Coefficient of `U` in the integrated covariance bound. -/
def weight (z : ℝ) := (1-29/100)*A z + (29/100)*C z

/-- Integral of the weight of `U` against a layer ending at charge `z ^ 3`. -/
def cost (z : ℝ) :=
    213/1600*z^6 - 213/6400*z^8 - 197/400*z^9 + 1701/4000*z^10
    + 339/2200*z^11 - 63/320*z^12 + 9/400*z^14

/-- Contribution of the `E` term for a unit mass at charge `z ^ 3`. -/
def charge (z : ℝ) := (3/4)*(4/25)*z^5*A z

/-- Available deficit for layers whose endpoint lies below the cutoff. -/
def creditLo (z : ℝ) := z^6/4*(3*(4/5-tau+tau^5/5)-z^3*(tau⁻¹-tau)^2)

/-- Available deficit when the layer extends past the cutoff. -/
def creditHi (z : ℝ) :=
  3/5*z^6 - 27/28*z^7 + 1/2*z^9 - 27/220*z^11 - tau^7/28 + tau^11/44

/-- The degree-eight certificate after extracting the factor `z ^ 6` below the cutoff. -/
theorem creditLo_bound {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ tau) :
    0 ≤ creditLo z - cost z - charge z := by
  have h : 0 ≤ tau-z := sub_nonneg.mpr ht
  have h' : creditLo z - cost z - charge z =
    z^6 * (4505991/20971520*(tau-z)^8 +
    4505991/2621440*z*(tau-z)^7 +
    97031613/13107200*z^2*(tau-z)^6 +
    93865723/3276800*z^3*(tau-z)^5 +
    18223759099/262144000*z^4*(tau-z)^4 +
    64936438609/720896000*z^5*(tau-z)^3 +
    2699204641/45056000*z^6*(tau-z)^2 +
    6679917307/360448000*z^7*(tau-z) +
    10830310673/5767168000*z^8) := by
    unfold creditLo cost charge A F M tau
    ring
  rw [h']
  positivity

/-- The degree-fourteen certificate between the cutoff and the top of the charge range. -/
theorem creditHi_bound {z : ℝ} (hz : tau ≤ z) (ht : z ≤ 1) :
    0 ≤ creditHi z - cost z - charge z := by
  have h : 0 ≤ z-tau := sub_nonneg.mpr hz
  have h1 : 0 ≤ 1-z := sub_nonneg.mpr ht
  have h' : creditHi z - cost z - charge z =
    693139883072/6576582375*(1-z)^14 +
    11851750643488/6576582375*(z-tau)*(1-z)^13 +
    88895840961452/6576582375*(z-tau)^2*(1-z)^12 +
    389618359873148/6576582375*(z-tau)^3*(1-z)^11 +
    405432821183033/2391484500*(z-tau)^4*(1-z)^10 +
    1596922735851611/4782969000*(z-tau)^5*(1-z)^9 +
    5907770978050949/12754584000*(z-tau)^6*(1-z)^8 +
    180961471937813/398580750*(z-tau)^7*(1-z)^7 +
    15779559325950371/51018336000*(z-tau)^8*(1-z)^6 +
    10737893579838131/76527504000*(z-tau)^9*(1-z)^5 +
    5924085813085223/153055008000*(z-tau)^10*(1-z)^4 +
    2211954276866663/420901272000*(z-tau)^11*(1-z)^3 +
    326830279892753/1683605088000*(z-tau)^12*(1-z)^2 +
    25140790760981/841802544000*(z-tau)^13*(1-z) +
    3591541537283/1683605088000*(z-tau)^14 := by
    unfold creditHi cost charge A F M tau
    ring
  rw [h']
  positivity

end LiVariance
