import Debut
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
open Relation
variable {F : ℕ → ℕ → Prop}

structure Occurrences (F : ℕ → ℕ → Prop) : Prop where
  valid : ∀ {p i}, F p i → p.Prime ∧ 1 ≤ i ∧ p ∣ a i
  unique : ∀ {p i j}, F p i → F p j → i = j
  exists_le : ∀ {p i}, Shared p i → ∃ j ≤ i, F p j

lemma occurrences_arrives : Occurrences Arrives :=
  ⟨fun h => ⟨h.prime,h.pos,h.dvd⟩,fun h h' => h.unique h',
    fun h => first_dividing h.2.1 (le_trans (by decide) h.1) h.2.2.1⟩

lemma occurrences_debut : Occurrences Debut :=
  ⟨fun h => ⟨h.prime,le_trans (by decide) h.shared.1,h.shared.2.2.1⟩,
    fun h h' => h.unique h',fun h => h.debut⟩

def ChildAt (F : ℕ → ℕ → Prop) (p r j : ℕ) : Prop :=
  F r j ∧ 3 ≤ j ∧ joint (j-1) = p

def ChildOf (F : ℕ → ℕ → Prop) (p r : ℕ) : Prop :=
  ∃ j, ChildAt F p r j

lemma ChildAt.prior (h : ChildAt F p r j) (hf : Occurrences F) :
    ∃ i < j, F p i := by
  obtain ⟨_,hj,rfl⟩ := h
  obtain ⟨i,hi,hh⟩ := hf.exists_le (joint_spec (by omega : 2 ≤ j-1))
  exact ⟨i,by omega,hh⟩

lemma ChildAt.bound (h : ChildAt F p r j) (hr : Regime l B) :
    a j ≤ (max B p)^l := by
  obtain ⟨_,hj,rfl⟩ := h
  have hp := joint_spec (by omega : 2 ≤ j-1)
  have ht := hr.at_divisor hp.1 hp.2.1.two_le hp.2.2.1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at ht

lemma ChildOf.bound (h : ChildOf F p r) (hf : Occurrences F) (hr : Regime l B) :
    r ≤ (max B p)^l := by
  obtain ⟨j,hj⟩ := h
  have ht := (a_odd_and_ge_35 (by have := hj.2.1; omega : 2 ≤ j)).2
  exact (Nat.le_of_dvd (by omega) (hf.valid hj.1).2.2).trans (hj.bound hr)

lemma Occurrences.root (hf : Occurrences F) (h : F p j) :
    ∃ q ≤ 35, ReflTransGen (ChildOf F) q p := by
  induction j using Nat.strong_induction_on generalizing p with
  | h j ih =>
    rcases le_or_gt 3 j with hj|hj
    · have he : ChildAt F (joint (j-1)) p j := ⟨h,hj,rfl⟩
      obtain ⟨i,hi,hi'⟩ := he.prior hf
      obtain ⟨q,hq,hprev⟩ := ih i hi hi'
      exact ⟨q,hq,hprev.tail ⟨j,he⟩⟩
    obtain ⟨_,hj',hd⟩ := hf.valid h
    refine ⟨p,?_,.refl⟩
    interval_cases j
    · exact (Nat.le_of_dvd (by decide : 0 < 34) hd).trans (by decide)
    exact Nat.le_of_dvd (by decide : 0 < 35) hd

lemma Occurrences.unbounded (hf : Occurrences F) (hnp : ¬Perm) (A : ℕ) :
    ∃ p > A, ∃ j, F p j := by
  obtain ⟨i,hi,ht⟩ := tail hnp A
  have hp := joint_spec hi
  obtain ⟨j,_,hj⟩ := hf.exists_le hp
  exact ⟨joint i,(ht i le_rfl).trans_le (Nat.minFac_le_of_dvd hp.2.1.two_le hp.2.2.1),j,hj⟩

#print axioms Occurrences.root

def TallTree (F : ℕ → ℕ → Prop) (p : ℕ) : Prop :=
  ¬ BddAbove {q | ReflTransGen (ChildOf F) p q}

lemma tall_choice (S : Set ℕ) (hs : S.Finite)
    (hu : ∀ A, ∃ r ∈ S, ∃ q > A, ReflTransGen (ChildOf F) r q) :
    ∃ r ∈ S, TallTree F r := by
  by_contra! hn
  have hb : BddAbove (⋃ r ∈ S, {q | ReflTransGen (ChildOf F) r q}) := by
    rw [hs.bddAbove_biUnion]
    intro r hr
    exact Classical.byContradiction (hn r hr)
  obtain ⟨A,hA⟩ := hb
  obtain ⟨r,hr,q,hq,h⟩ := hu A
  exact hq.not_ge (hA (Set.mem_iUnion₂.mpr ⟨r,hr,h⟩))

lemma Occurrences.tall (hf : Occurrences F) (hnp : ¬Perm) :
    ∃ p ≤ 35, TallTree F p := by
  apply tall_choice (Set.Iic 35) (Set.finite_Iic _)
  intro A
  obtain ⟨r,hr,j,hj⟩ := hf.unbounded hnp A
  obtain ⟨p,hp,h⟩ := hf.root hj
  exact ⟨p,hp,r,hr,h⟩

lemma TallTree.step (h : TallTree F p) (hf : Occurrences F) (hr : Regime l B) :
    ∃ r, ChildOf F p r ∧ TallTree F r := by
  have hs : {r | ChildOf F p r}.Finite :=
    (Set.finite_Iic ((max B p)^l)).subset (fun r h' => ChildOf.bound h' hf hr)
  apply tall_choice _ hs
  intro A
  have hex : ∃ q > max A p, ReflTransGen (ChildOf F) p q := by
    by_contra! he
    exact h ⟨max A p,fun q hq => le_of_not_gt (fun hh => he q hh hq)⟩
  obtain ⟨q,hq,hpath⟩ := hex
  rcases hpath.cases_head with he|⟨r,hr',hrest⟩
  · omega
  exact ⟨r,hr',q,by omega,hrest⟩

structure FirstRay (F : ℕ → ℕ → Prop) (Q T : ℕ → ℕ) : Prop where
  early : Q 0 ≤ 35
  strict : StrictMono T
  atTime : ∀ i, F (Q i) (T i)
  step : ∀ i, ChildAt F (Q i) (Q (i+1)) (T (i+1))

lemma Occurrences.ray (hf : Occurrences F) (hnp : ¬Perm) (hr : Regime l B) :
    ∃ Q T, FirstRay F Q T := by
  obtain ⟨p,hp,h⟩ := hf.tall hnp
  let S := {q // TallTree F q}
  have hex (q : S) : ∃ r : S, ChildOf F q.val r.val := by
    obtain ⟨r,hc,ht⟩ := q.property.step hf hr
    exact ⟨⟨r,ht⟩,hc⟩
  choose f hstep using hex
  let V : ℕ → S := Nat.rec (motive := fun _ => S) ⟨p,h⟩ (fun _ v => f v)
  let Q := fun i => (V i).val
  have hc (i : ℕ) : ChildOf F (Q i) (Q (i+1)) := hstep (V i)
  have he (i : ℕ) : ∃ t, F (Q i) t := by
    obtain ⟨j,hj⟩ := hc i
    obtain ⟨t,_,ht⟩ := hj.prior hf
    exact ⟨t,ht⟩
  choose T ht using he
  have hch (i : ℕ) : ChildAt F (Q i) (Q (i+1)) (T (i+1)) := by
    obtain ⟨j,hj⟩ := hc i
    rwa [hf.unique (ht (i+1)) hj.1]
  refine ⟨Q,T,hp,strictMono_nat_of_lt_succ ?_,ht,hch⟩
  intro i
  obtain ⟨t,hlt,ht'⟩ := (hch i).prior hf
  rwa [hf.unique (ht i) ht']

#print axioms Occurrences.ray

variable {Q T : ℕ → ℕ}

lemma FirstRay.inj (h : FirstRay F Q T) (hf : Occurrences F) : Function.Injective Q := by
  intro i j he
  exact h.strict.injective (hf.unique (he ▸ h.atTime i) (h.atTime j))

lemma FirstRay.large (h : FirstRay F Q T) (hf : Occurrences F)
    (hnp : ¬Perm) (X : ℕ) : ∃ N, ∀ i ≥ N, X < Q i := by
  obtain ⟨N,_,hN⟩ := tail hnp X
  refine ⟨N,fun i hi => ?_⟩
  obtain ⟨hp,_,hd⟩ := hf.valid (h.atTime i)
  exact (hN _ (hi.trans (h.strict.id_le i))).trans_le (Nat.minFac_le_of_dvd hp.two_le hd)

lemma FirstRay.parent (h : FirstRay F Q T) (i : ℕ) : Shared (Q i) (T (i+1)-1) := by
  obtain ⟨_,ht,he⟩ := h.step i
  rw [← he]
  exact joint_spec (by omega)

lemma FirstRay.birth (h : FirstRay Arrives Q T) (i : ℕ) :
    Birth (Q i) (Q (i+1)) (T (i+1)) :=
  ⟨h.atTime _,(h.step i).2.1,h.parent i⟩

lemma FirstRay.forbidden (h : FirstRay Arrives Q T) (hij : i+1 < j)
    (hy : (Y-32).Prime) (hp : Q i ∣ Y) (hs : Q j ∣ Y) : a (T (i+1)) < Y :=
  (h.birth i).forbidden (h.atTime j) (h.strict hij) hy hp hs

lemma FirstRay.prod (h : FirstRay F Q T) (hf : Occurrences F) (i : ℕ) :
    Q i * Q (i+1) ∣ a (T (i+1)) := by
  have hs := h.parent i
  have hd := hs.2.2.2
  obtain ⟨hp,hpos,hpr⟩ := hf.valid (h.atTime (i+1))
  rw [Nat.sub_add_cancel hpos] at hd
  exact ((Nat.coprime_primes hs.2.1 hp).mpr ((h.inj hf).ne
    (Nat.ne_of_lt (Nat.lt_succ_self _)))).mul_dvd_of_dvd_of_dvd hd hpr

lemma FirstRay.bound (h : FirstRay F Q T) (hf : Occurrences F)
    (hr : Regime l B) (i : ℕ) : Q (i+1) ≤ (max B (Q i))^l :=
  ChildOf.bound ⟨_,h.step i⟩ hf hr

lemma FirstRay.entry (h : FirstRay F Q T) (hf : Occurrences F)
    (hr : Regime l B) (i : ℕ) (hb : B ≤ Q i) :
    Q i * Q (i+1) ≤ a (T (i+1)) ∧ a (T (i+1)) ≤ Q i ^ l := by
  have hj := (h.step i).2.1
  have ht := (a_odd_and_ge_35 (by omega : 2 ≤ T (i+1))).2
  exact ⟨Nat.le_of_dvd (by omega) (h.prod hf i),by
    simpa only [max_eq_right hb] using (h.step i).bound hr⟩

lemma FirstRay.forward (h : FirstRay F Q T) (hij : i < j)
    (hd : Q i ∣ a (T (j+1))) : a (T (i+1)) < a (T (j+1)) := by
  have hs := h.parent i
  have ht := (h.step i).2.1
  have hl : T (i+1) < T (j+1) := h.strict (Nat.succ_lt_succ hij)
  have he := later_ge hs.1 (by omega : T (i+1)-1+1 ≤ T (j+1)) hs.2.1 hs.2.2.1 hd
  rw [Nat.sub_add_cancel (by omega)] at he
  exact he.lt_of_ne (a_ne_of_lt (by omega) hl)

#print axioms FirstRay.forward
