import Tree
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases

noncomputable section
namespace Eriksson
open MvPolynomial

variable {W : Type} {K : Type*} [Field K]

def out (f : W → V) (s : Multiset W) := (s.map f).sum

@[simp] lemma out_zero (f : W → V) : out f 0 = 0 := by simp [out]

@[simp] lemma out_cons (f : W → V) (a : W) (s : Multiset W) :
    out f (a ::ₘ s) = f a + out f s := by simp [out]

@[simp] lemma total_add (a b : V) : total (a+b) = total a + total b := by
  simp only [total, Prod.fst_add, Prod.snd_add]
  omega

@[simp] lemma total_smul (n : ℕ) (a : V) : total (n • a) = n * total a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [succ_nsmul, total_add, ih, Nat.succ_mul]

lemma total_out {f : W → V} {E : ℕ} (he : ∀ i, total (f i) = E) (s : Multiset W) :
    total (out f s) = s.card * E := by
  induction s using Multiset.induction_on with
  | empty => simp [total]
  | cons a s ih => rw [out_cons, total_add, he, ih, Multiset.card_cons, Nat.succ_mul, add_comm]

/-- On the small part of the face, equality of the slope and maximal 10 count
forces every letter to have the same column. -/
theorem rigidity {f : W → V} {d : ℕ} (hs : ∀ i, Slope (f i) d) (s : Multiset W)
    (hx : (out f s).2.1 = 0) (hk : (out f s).2.2.1 + (out f s).2.2.2 ≤ 4*(d-1)) :
    (out f s).2.2.2 ≤ 3 * (out f s).2.2.1 ∧
    ((out f s).2.2.2 = 3 * (out f s).2.2.1 →
      (out f s).2.2.1 ≤ s.card ∧
      ((out f s).2.2.1 = s.card → ∀ i ∈ s, (f i).2 = (0,1,3))) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [out_cons, Prod.snd_add, Prod.fst_add, Multiset.card_cons] at hx hk ⊢
    have ha := hs a (by omega) (by omega)
    specialize ih (by omega) (by omega)
    refine ⟨by omega, fun eq => ⟨by omega, ?_⟩⟩
    intro hc i hi
    rcases Multiset.mem_cons.mp hi with rfl|hi
    · exact Prod.ext (by simp only; omega) (Prod.ext (by simp only; omega) (by simp only; omega))
    · exact (ih.2 (by omega)).2 (by omega) i hi

/-- Test the output exponent, keeping exactly the powers of the distinguished
column of degree below d. -/
def Ray (A : V) (d : ℕ) (v : V) := ∃ j < d, v = j • A

lemma small_ray {f : W → V} {d E : ℕ} {A : V} (hE : 0 < E)
    (he : ∀ i, total (f i) = E) (hs : ∀ i, Slope (f i) d)
    (hA : A.2 = (0,1,3)) (ht : total A = E)
    (s : Multiset W) (h : s.card < d) :
    Ray A d (out f s) ↔ ∀ i ∈ s, f i = A := by
  constructor
  · rintro ⟨j,hj,eq⟩
    have hc : s.card = j := by
      apply Nat.eq_of_mul_eq_mul_right hE
      rw [← total_out he, eq, total_smul, ht]
    have ho : (out f s).2 = (0,j,j*3) := by
      rw [eq]
      change j • A.2 = _
      rw [hA]
      simp [Prod.smul_mk]
    have h₁ := congrArg Prod.fst ho
    have h₂ := congrArg (fun p => p.2.1) ho
    have h₃ := congrArg (fun p => p.2.2) ho
    dsimp only at h₁ h₂ h₃
    intro i hi
    have hv := ((rigidity hs s h₁ (by omega)).2 (by omega)).2 (by omega) i hi
    refine Prod.ext ?_ (hv.trans hA.symm)
    have htot := he i
    simp only [total, hv, hA] at htot ht
    omega
  · intro hAll
    refine ⟨s.card,h,?_⟩
    clear h
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [out_cons, hAll a (by simp), ih (fun i hi => hAll i (by simp [hi])),
        Multiset.card_cons, succ_nsmul, add_comm]

abbrev Four := Fin 4 →₀ ℕ

def encode : V →+ Four where
  toFun a := Finsupp.equivFunOnFinite.symm ![a.1,a.2.1,a.2.2.1,a.2.2.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp

def decode (m : Four) : V := (m 0,m 1,m 2,m 3)

@[simp] theorem decode_encode (a : V) : decode (encode a) = a := by
  simp [decode, encode]

def transition (f : W → V) : (W →₀ ℕ) →+ Four where
  toFun m := encode (out f m.toMultiset)
  map_zero' := by simp
  map_add' m n := by simp [out]

/-- Ordinary four-variable polynomial parameterization. -/
def model (f : W → V) : MvPolynomial W K →+* MvPolynomial (Fin 4) K :=
  AddMonoidAlgebra.mapDomainRingHom K (transition f)

theorem model_monomial (f : W → V) (m : W →₀ ℕ) (r : K) :
    model f (monomial m r) = monomial (encode (out f m.toMultiset)) r :=
  AddMonoidAlgebra.mapDomain_single (f:=transition f) (a:=m) (r:=r)

theorem model_X (f : W → V) (i : W) :
    model f (X i : MvPolynomial W K) = monomial (encode (f i)) 1 := by
  rw [X, model_monomial]
  simp [out]

open scoped Classical in
def select (A : V) (d : ℕ) : MvPolynomial (Fin 4) K →+ K :=
  let test (v : Four) : K →+ K := if Ray A d (decode v) then AddMonoidHom.id K else 0
  (Finsupp.liftAddHom test).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

open scoped Classical in
theorem select_monomial (A : V) (d : ℕ) (v : V) (r : K) :
    select A d (monomial (encode v) r) = if Ray A d v then r else 0 := by
  let test (m : Four) : K →+ K := if Ray A d (decode m) then AddMonoidHom.id K else 0
  change Finsupp.liftAddHom test (Finsupp.single (encode v) r) = _
  rw [Finsupp.liftAddHom_apply_single]
  simp only [test, decode_encode]
  split <;> rfl

def point (f : W → V) (A : V) (i : W) : K := if f i = A then 1 else 0

theorem agree_low {f : W → V} {d E : ℕ} {A : V} (hE : 0 < E)
    (he : ∀ i, total (f i) = E) (hs : ∀ i, Slope (f i) d)
    (hA : A.2 = (0,1,3)) (ht : total A = E)
    (p : MvPolynomial W K) (h : p.totalDegree < d) :
    eval (point f A) p = select A d (model f p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have small : m.toMultiset.card < d := by
    rw [Finsupp.card_toMultiset]
    exact lt_of_le_of_lt (le_totalDegree hm) h
  rw [model_monomial, select_monomial, eval_monomial,
    if_congr (small_ray hE he hs hA ht _ small) rfl rfl]
  simp only [Finsupp.mem_toMultiset, Finsupp.prod]
  split
  · rename_i hall
    rw [Finset.prod_eq_one (fun i hi => by simp [point, hall i hi]), mul_one]
  · rename_i hn
    push Not at hn
    obtain ⟨i,hi,hne⟩ := hn
    rw [Finset.prod_eq_zero hi (by simp [point, hne, zero_pow (Finsupp.mem_support_iff.mp hi)]),
      mul_zero]

theorem low_killed {f : W → V} {d E : ℕ} {A : V} (hE : 0 < E)
    (he : ∀ i, total (f i) = E) (hs : ∀ i, Slope (f i) d)
    (hA : A.2 = (0,1,3)) (ht : total A = E) :
    Ideal.span {p : MvPolynomial W K | model f p = 0 ∧ p.totalDegree < d}
      ≤ RingHom.ker (eval (point f A)) := by
  apply Ideal.span_le.mpr
  rintro p ⟨h,hdeg⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, agree_low hE he hs hA ht p hdeg, h, map_zero]

theorem relation {A B Z : V} {d E : ℕ} (hd : 3 ≤ d)
    (ha : A.2 = (0,1,3)) (hb : B.2 = (0,d,3*d)) (hz : Z.2 = (0,0,0))
    (ta : total A = E) (tb : total B = E) (tz : total Z = E) :
    d • A = B + (d-1) • Z := by
  simp only [total, ha, hb, hz] at ta tb tz
  refine Prod.ext ?_ ?_
  · change d • A.1 = B.1 + (d-1) • Z.1
    simp only [smul_eq_mul]
    have eq : d * Z.1 = (d-1) * Z.1 + Z.1 := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
      ring
    have eq' : d * (A.1+4) = d * Z.1 := by rw [show A.1+4 = Z.1 by omega]
    rw [Nat.mul_add] at eq'
    omega
  · change d • A.2 = B.2 + (d-1) • Z.2
    rw [ha, hb, hz]
    simp [Prod.smul_mk, Prod.mk_add_mk, mul_comm]

/-- There cannot be any generating set of degree strictly less than d. -/
def Needs (K : Type*) [Field K] (f : W → V) (d : ℕ) : Prop :=
  ∀ G : Set (MvPolynomial W K), Ideal.span G = RingHom.ker (model f) →
    ∃ p ∈ G, d ≤ p.totalDegree

theorem obstruction {f : W → V} {d E : ℕ} (K : Type*) [Field K] (hd : 3 ≤ d)
    (hE : 0 < E) (he : ∀ i, total (f i) = E) (hs : ∀ i, Slope (f i) d)
    {a b z : W} (ha : (f a).2 = (0,1,3))
    (hb : (f b).2 = (0,d,3*d)) (hz : (f z).2 = (0,0,0)) :
    Needs K f d := by
  intro G hG
  by_contra! hn
  have sub : RingHom.ker (model f (K:=K)) ≤ RingHom.ker (eval (point f (f a))) := by
    refine le_trans ?_ (low_killed hE he hs ha (he a))
    rw [← hG]
    apply Ideal.span_mono
    intro p hp
    have mem := Ideal.subset_span hp
    rw [hG, SetLike.mem_coe, RingHom.mem_ker] at mem
    exact ⟨mem,hn p hp⟩
  let q : MvPolynomial W K := X a ^ d - X b * X z ^ (d-1)
  have hq : q ∈ RingHom.ker (model f) := by
    have eq := congrArg encode (relation hd ha hb hz (he a) (he b) (he z))
    rw [map_add, map_nsmul, map_nsmul] at eq
    simp only [q, RingHom.mem_ker, map_sub, map_mul, map_pow, model_X,
      monomial_pow, monomial_mul, one_pow, one_mul, eq, sub_self]
  have ne : f b ≠ f a := by
    intro e
    rw [e,ha] at hb
    simp at hb
    omega
  have abs := RingHom.mem_ker.mp (sub hq)
  simp [q, point, ne] at abs

end Eriksson
