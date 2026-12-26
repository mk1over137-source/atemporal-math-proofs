-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PetalStar

/-!
# The Casson invariant on star diagrams

The formula of Polyak and Viro for the Casson invariant, written out for the star diagrams. This was
done before by Even-Zohar, Hass, Linial and Nowik, arXiv:1411.3308, Section 2. The formula is the
definition used here. That it computes the Casson invariant of the knot is cited and not proved.
-/

@[expose] public section

namespace Petal

/-- The strands `p < q` cross in the star diagram with `N` strands unless they are cyclic neighbours.
The number `N` is odd in all theorems. For even `N` there is no such diagram. -/
def Crosses (N p q : ℕ) : Prop := p + 1 < q ∧ ¬(p = 0 ∧ q + 1 = N)

/-- The crossings on strand `p` come in four groups. First are the strands `q < p` with `p - q` odd,
then `q > p` with `q - p` even, then `q < p` with `p - q` even, and last `q > p` with `q - p` odd. -/
def group (p q : ℕ) : ℕ :=
  if q < p then if Even (p - q) then 2 else 0 else if Even (q - p) then 1 else 3

/-- Along strand `p` the knot meets strand `q` before strand `r`. In each of the four groups the
numbers of the strands decrease. This is the order in arXiv:1411.3308, Proposition 10. -/
def MeetsBefore (p q r : ℕ) : Prop := group p q < group p r ∨ group p q = group p r ∧ r < q

/-- The knot passes the crossing with strand `q` on strand `p` before the crossing with strand `s` on
strand `r`. -/
def Precedes (p q r s : ℕ) : Prop := p < r ∨ p = r ∧ MeetsBefore p q s

/-- The knot passes the crossing of `p < q` and that of `r < s` alternately, first on strand `p`, then
on `r`, then on `q` and then on `s`. -/
def Linked (p q r s : ℕ) : Prop := Precedes p q r s ∧ Precedes r s q p ∧ Precedes q p s r

instance (N p q : ℕ) : Decidable (Crosses N p q) := by unfold Crosses; infer_instance
instance (p q r : ℕ) : Decidable (MeetsBefore p q r) := by unfold MeetsBefore; infer_instance
instance (p q r s : ℕ) : Decidable (Precedes p q r s) := by unfold Precedes; infer_instance
instance (p q r s : ℕ) : Decidable (Linked p q r s) := by unfold Linked; infer_instance

/-- **The Casson invariant** of the star diagram with crossing choice `c`, by the formula of Polyak and
Viro. The sum is over the pairs of linked crossings `e, f` such that the knot first passes `e` below
and `f` above. The term is the product of the signs of the two crossings. The sign of the crossing of
`p < q` is `(-1) ^ (q - p)` if `p` is the upper strand, up to a factor that is the same for all
crossings, and the opposite otherwise. -/
def casson {N : ℕ} (c : Choice N) : ℤ :=
  ∑ e : Crossing N, ∑ f : Crossing N,
    if Crosses N e.1.1 e.1.2 ∧ Crosses N f.1.1 f.1.2 ∧ Linked e.1.1 e.1.2 f.1.1 f.1.2 ∧
        c e = false ∧ c f = true then
      -(-1) ^ (e.1.1 + e.1.2 + f.1.1 + f.1.2 : ℕ) else 0

end Petal
