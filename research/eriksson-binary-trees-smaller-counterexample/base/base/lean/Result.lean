import Order
import Mathlib.Algebra.MonoidAlgebra.MapDomain

noncomputable section
namespace Seven
open MvPolynomial

def transition (T : Shape) : E →+ V where
  toFun d := exponent T d.toMultiset
  map_zero' := by simp [exponent]
  map_add' x y := by simp [exponent]

variable {K : Type*} [Field K]

/-- Laurent target with four exponent coordinates, in order 00,01,10,11. -/
def phi (T : Shape) : MvPolynomial Word7 K →+* AddMonoidAlgebra K V :=
  AddMonoidAlgebra.mapDomainRingHom K (transition T)

theorem phi_monomial (T : Shape) (d : E) (r : K) :
    phi T (monomial d r) = AddMonoidAlgebra.single (transition T d) r := by
  exact AddMonoidAlgebra.mapDomain_single (f:=transition T) (a:=d) (r:=r)

theorem phi_X (T : Shape) (w : Word7) :
    phi T (X w : MvPolynomial Word7 K) = AddMonoidAlgebra.single (column T w) 1 := by
  rw [X, phi_monomial]
  simp [transition, exponent]

/-- A supported term in the kernel has company in its fiber. -/
theorem companion {T : Shape} {f : MvPolynomial Word7 K} (h : phi T f = 0)
    {a : E} (ha : a ∈ f.support) :
    ∃ b ∈ f.support, b ≠ a ∧ transition T b = transition T a := by
  classical
  by_contra! hn
  let u : E →₀ K := AddMonoidAlgebra.coeff f
  have hu : a ∈ u.support := ha
  have hz : Finsupp.mapDomain (transition T) u = 0 :=
    congrArg AddMonoidAlgebra.coeff h
  have h0 := DFunLike.congr_fun hz (transition T a)
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single a] at h0
  · simp at h0
    exact Finsupp.mem_support_iff.mp hu h0
  · intro b hb ne
    exact Finsupp.single_eq_of_ne (Ne.symm (hn b hb ne))
  · exact fun hh => (hh hu).elim

def binom (u v : E) : MvPolynomial Word7 K := monomial u 1 - monomial v 1

/-- All strictly weight-decreasing linear and quadratic binomials in the kernel. -/
def basis (T : Shape) (K : Type*) [Field K] : Set (MvPolynomial Word7 K) :=
  {g | ∃ u v : E, g = binom u v ∧
    (u.toMultiset.card = 1 ∨ u.toMultiset.card = 2) ∧ v.toMultiset.card = u.toMultiset.card ∧
    transition T u = transition T v ∧ wt T v.toMultiset < wt T u.toMultiset}

theorem binom_degree {T : Shape} {u v : E} (h : wt T v.toMultiset < wt T u.toMultiset) :
    (order T).degree (binom u v : MvPolynomial Word7 K) = u := by
  classical
  have hu : (order T).degree (monomial u (1:K)) = u := by
    simp [MonomialOrder.degree_monomial]
  have hv : (order T).degree (monomial v (1:K)) = v := by
    simp [MonomialOrder.degree_monomial]
  unfold binom
  rw [MonomialOrder.degree_sub_of_lt, hu]
  rw [hu,hv]
  exact lt_order h

/-- Gröbner property phrased by leading exponent divisibility, together with
the total degree bound. The order is a Mathlib monomial order. -/
def QuadraticGB (T : Shape) (o : MonomialOrder Word7)
    (G : Set (MvPolynomial Word7 K)) : Prop :=
  (∀ g ∈ G, phi T g = 0 ∧ g ≠ 0 ∧ g.totalDegree ≤ 2) ∧
  (∀ f : MvPolynomial Word7 K, phi T f = 0 → f ≠ 0 →
    ∃ g ∈ G, o.degree g ≤ o.degree f)

theorem quadratic (T : Shape) (K : Type*) [Field K] :
    QuadraticGB T (order T) (basis T K) := by
  classical
  constructor
  · rintro g ⟨u,v,rfl,card,card',e,h⟩
    refine ⟨?_,?_,?_⟩
    · rw [binom, map_sub, phi_monomial, phi_monomial, e, sub_self]
    · intro hz
      have eq := binom_degree (K:=K) h
      rw [hz, MonomialOrder.degree_zero] at eq
      rw [← eq] at card
      simp at card
    · apply le_trans (totalDegree_sub _ _)
      rw [totalDegree_monomial _ one_ne_zero, totalDegree_monomial _ one_ne_zero]
      have hc : u.toMultiset.card ≤ 2 := by omega
      have hc' : v.toMultiset.card ≤ 2 := by omega
      rw [Finsupp.card_toMultiset] at hc hc'
      exact max_le hc hc'
  · intro f h ne
    let a := (order T).degree f
    have ha : a ∈ f.support := MonomialOrder.degree_mem_support ne
    obtain ⟨b,hb,ne',e⟩ := companion h ha
    have lt : wt T b.toMultiset ≤ wt T a.toMultiset :=
      wt_le (MonomialOrder.le_degree hb)
    have diff : b.toMultiset ≠ a.toMultiset :=
      fun eq => ne' (Finsupp.orderIsoMultiset.injective eq)
    obtain ⟨s,t,sub,card,card',ee,hh⟩ := has_move (T:=T) e lt diff
    have win : wt T t.toFinsupp.toMultiset < wt T s.toFinsupp.toMultiset := by simpa
    refine ⟨binom s.toFinsupp t.toFinsupp,
      ⟨_,_,rfl,by simpa,by simpa,by change exponent T s.toFinsupp.toMultiset = exponent T t.toFinsupp.toMultiset; simpa using ee,win⟩, ?_⟩
    rw [binom_degree win]
    exact Finsupp.orderIsoMultiset.le_iff_le.mp (by simpa using sub)

#print axioms phi_X
#print axioms quadratic

end Seven
