import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open Finset

/-- Use pairs to represent edges, including loops in the orbit quotients. -/
abbrev GerlingConverseTarget.Edge (V : Type) := V × V

/-- Merge the endpoints of the selected edges to label their components. -/
def GerlingConverseTarget.merge {V : Type} [DecidableEq V] (a b v : V) : V :=
  if v = b then a else v

def GerlingConverseTarget.representatives {V : Type} [DecidableEq V] :
    List (GerlingConverseTarget.Edge V) → V → V
  | [] => id
  | (u, v) :: es =>
    let r := GerlingConverseTarget.representatives es
    fun w => GerlingConverseTarget.merge (r u) (r v) (r w)

def GerlingConverseTarget.edgeList {n : ℕ} (S : Finset (GerlingConverseTarget.Edge (Fin n))) :
     List (GerlingConverseTarget.Edge (Fin n)) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)).filter (· ∈ S)

def GerlingConverseTarget.rep {n : ℕ} (S : Finset (GerlingConverseTarget.Edge (Fin n))) :
     Fin n → Fin n :=
  GerlingConverseTarget.representatives (GerlingConverseTarget.edgeList S)

def GerlingConverseTarget.allReps {n : ℕ} (S : Finset (GerlingConverseTarget.Edge (Fin n))) :
     Finset (Fin n) :=
  univ.image (GerlingConverseTarget.rep S)

def GerlingConverseTarget.properReps {n : ℕ} (S : Finset (GerlingConverseTarget.Edge (Fin n))) :
     Finset (Fin n) :=
  S.image (fun e => GerlingConverseTarget.rep S e.1)

def GerlingConverseTarget.subsetExponent {n : ℕ} (S : Finset (GerlingConverseTarget.Edge (Fin n))) :
     ℕ × ℕ :=
  ((GerlingConverseTarget.allReps S).card - (GerlingConverseTarget.properReps S).card,
    (GerlingConverseTarget.properReps S).card)

def GerlingConverseTarget.normalized {V : Type} [LinearOrder V] (u v : V) : GerlingConverseTarget.Edge V :=
  (min u v, max u v)

def GerlingConverseTarget.graph {n : ℕ} (E : Finset (GerlingConverseTarget.Edge (Fin n))) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ E)

/-- Store each edge of the simple graph once, in increasing vertex order. -/
structure GerlingConverseTarget.GraphAction (G : Type) [Group G] (n : ℕ) where
  edges : Finset (GerlingConverseTarget.Edge (Fin n))
  ordered : ∀ e ∈ edges, e.1 < e.2
  action : G →* Equiv.Perm (Fin n)
  preserves : ∀ g u v,
    (GerlingConverseTarget.graph edges).Adj (action g u) (action g v) ↔
      (GerlingConverseTarget.graph edges).Adj u v

/-- Identify the vertices in each cycle of the permutation. -/
def GerlingConverseTarget.cycleSetoid {n : ℕ} (g : Equiv.Perm (Fin n)) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (fun u v => g u = v)

/-- Project the edges, retaining loops and collapsing parallel copies. -/
def GerlingConverseTarget.quotientEdges {n m : ℕ} (E : Finset (GerlingConverseTarget.Edge (Fin n)))
    (q : Fin n → Fin m) :
    Finset (GerlingConverseTarget.Edge (Fin m)) :=
  E.image (fun e => GerlingConverseTarget.normalized (q e.1) (q e.2))

/-- Polynomials in x with coefficients in the rational polynomial ring in y. -/
abbrev GerlingConverseTarget.Bivariate := Polynomial (Polynomial ℚ)

/-- Inclusion and exclusion for the events of both endpoints receiving the same proper color. -/
noncomputable def GerlingConverseTarget.bivariate {n : ℕ} (E : Finset (GerlingConverseTarget.Edge (Fin n))) :
    GerlingConverseTarget.Bivariate :=
  ∑ S ∈ E.powerset, (-1 : GerlingConverseTarget.Bivariate) ^ S.card *
    Polynomial.X ^ (GerlingConverseTarget.subsetExponent S).1 *
    (Polynomial.C Polynomial.X) ^ (GerlingConverseTarget.subsetExponent S).2

/-- Relabel the orbit vertices by an initial segment of the natural numbers. -/
noncomputable def GerlingConverseTarget.cycleLabels {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Quotient (GerlingConverseTarget.cycleSetoid g) ≃
      Fin (Nat.card (Quotient (GerlingConverseTarget.cycleSetoid g))) := by
  letI := Fintype.ofFinite (Quotient (GerlingConverseTarget.cycleSetoid g))
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm

noncomputable def GerlingConverseTarget.cyclePolynomial {n : ℕ} (E : Finset (GerlingConverseTarget.Edge (Fin n)))
    (g : Equiv.Perm (Fin n)) : GerlingConverseTarget.Bivariate :=
  GerlingConverseTarget.bivariate
    (GerlingConverseTarget.quotientEdges E (GerlingConverseTarget.cycleLabels g ∘ Quotient.mk _))

/-- Sum the orbital averages over all subgroups of the acting group. -/
noncomputable def GerlingConverseTarget.multiorbital {G : Type} [Group G] [Fintype G] {n : ℕ}
    (A : GerlingConverseTarget.GraphAction G n) : GerlingConverseTarget.Bivariate := by
  classical
  letI : Fintype (Subgroup G) := Fintype.ofInjective SetLike.coe SetLike.coe_injective
  exact ∑ H : Subgroup G, Polynomial.C (Polynomial.C ((Nat.card H : ℚ)⁻¹)) *
    ∑ g ∈ univ.filter (· ∈ H), GerlingConverseTarget.cyclePolynomial A.edges (A.action g)

/-- Average the quotient polynomials over the full acting group. -/
noncomputable def GerlingConverseTarget.orbital {G : Type} [Group G] [Fintype G] {n : ℕ}
    (A : GerlingConverseTarget.GraphAction G n) : GerlingConverseTarget.Bivariate :=
  Polynomial.C (Polynomial.C ((Fintype.card G : ℚ)⁻¹)) *
    ∑ g : G, GerlingConverseTarget.cyclePolynomial A.edges (A.action g)

/-- The implication asked about on page 25 of arXiv:2609.01866v5. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n m : ℕ)
    (A : GerlingConverseTarget.GraphAction G n) (B : GerlingConverseTarget.GraphAction G m),
    Function.Injective A.action → Function.Injective B.action →
    GerlingConverseTarget.multiorbital A = GerlingConverseTarget.multiorbital B →
      GerlingConverseTarget.orbital A = GerlingConverseTarget.orbital B
