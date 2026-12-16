import Trips
import Pure
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {b d C A U V q c l i j k m e r v s t n R : ℕ} {G H : ℕ → ℕ}

def Earlier (U q : ℕ) : Prop :=
  ∃ k s, Shared s k ∧ s ≠ q ∧ s ≤ U ∧ a (k+1) ≤ s*U ∧ q ∣ a (k+1) ∧ q ∣ a (k+2)

def LaunchLow (U q : ℕ) : Prop :=
  ∃ i, Shared q i ∧ a i ≤ q*U ∧ q*U < a (i+1) ∧ Earlier U q

def Upward (H : ℕ → ℕ) (A : ℕ) :=
  {q : ℕ // A < q ∧ q ≤ H A ∧ LaunchLow (H A) q}

instance finite_upward (H : ℕ → ℕ) (A : ℕ) : Finite (Upward H A) :=
  Finite.of_injective (fun x : Upward H A =>
    (⟨x.val,Nat.lt_succ_of_le x.property.2.1⟩ : Fin (H A+1)))
    fun _ _ he => Subtype.ext (congrArg Fin.val he)

noncomputable def upCount (H : ℕ → ℕ) (A : ℕ) := Nat.card (Upward H A)

lemma Ramp.first_large (w : Ramp G H C) (hu : 35 ≤ U)
    (ht : 2 ≤ t) (htj : t < j) (hg : U < G j)
    (h : ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ v ≤ U, a t = r*v) :
    ∃ i, t ≤ i ∧ i < j ∧ G i ≤ U ∧ G i * U < a (i+1) ∧
      (∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ v ≤ U, a i = r*v) ∧
      (∀ k, t ≤ k → k < i → G k ≤ U ∧ a (k+1) ≤ G k*U) := by
  have hclaim (u : ℕ) (htu : t ≤ u) (huj : u ≤ j)
      (hh : ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ v ≤ U, a u = r*v) :
      ∃ i, t ≤ i ∧ i < j ∧ G i ≤ U ∧ G i * U < a (i+1) ∧
        (∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ v ≤ U, a i = r*v) ∧
        (∀ k, u ≤ k → k < i → G k ≤ U ∧ a (k+1) ≤ G k*U) := by
    induction huj using Nat.decreasingInduction with
    | self =>
      have hs := w.common j (ht.trans htu)
      exact (hg.not_ge (factor_limit hu hs.1 (Or.inr hh) hs.2.1 hs.2.2.1)).elim
    | of_succ u huj ih =>
      have hs := w.common u (ht.trans htu)
      have hgu := factor_limit hu hs.1 (Or.inr hh) hs.2.1 hs.2.2.1
      rcases lt_or_ge (G u*U) (a (u+1)) with hlt|hle
      · exact ⟨u,htu,huj,hgu,hlt,hh,by intro k hk hk'; omega⟩
      obtain ⟨v,he⟩ := hs.2.2.2
      have hv := Nat.le_of_mul_le_mul_left (he.ge.trans hle) hs.2.1.pos
      obtain ⟨i,hti,hij,hg',hb,hm,hall⟩ :=
        ih (Nat.le_succ_of_le htu) ⟨_,hs.2.1,hgu,v,hv,he⟩
      refine ⟨i,hti,hij,hg',hb,hm,?_⟩
      intro k huk hki
      rcases huk.eq_or_lt with rfl|h
      · exact ⟨hgu,hle⟩
      exact hall k h hki
  exact hclaim t le_rfl htj.le h

lemma Ramp.small_source (w : Ramp G H C) (ha : C ≤ A) (hpow : H A < A^2)
    (hq : Shared q i) (hbig : q*H A < a (i+1))
    (hh : ∃ r : ℕ, r.Prime ∧ r ≤ H A ∧ ∃ v ≤ H A, a i = r*v) :
    A < q ∧ a i ≤ q*H A := by
  have hg := w.grows A
  have haq : A < q := by
    by_contra! hle
    have hb := w.bound _ ha i hq.1 _ hq.2.1 hq.2.2.1 hle
    obtain ⟨d,he⟩ := hq.2.2.2
    rw [he] at hb hbig
    exact (Nat.lt_of_mul_lt_mul_left hbig).not_ge
      (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hb))
  have hfact (s : ℕ) (hs : s.Prime) (hd : s ∣ a i) : A < s := by
    by_contra! hle
    have hb := w.bound _ ha i hq.1 _ hs hd hle
    apply hbig.not_ge
    apply hb.le.trans
    rw [mul_add,mul_one]
    exact (Nat.add_le_add_left (hle.trans hg) _).trans
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨r,hr,hru,v,hv,he⟩ := hh
  refine ⟨haq,?_⟩
  have hd := hq.2.2.1
  rw [he] at hd ⊢
  rcases hq.2.1.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hq.2.1 hr).mp h]
    exact Nat.mul_le_mul_left _ hv
  obtain ⟨u,rfl⟩ := h
  have hun : u = 1 := by
    by_contra hne
    have hge := (a_odd_and_ge_35 hq.1).2
    have hu : 0 < u := Nat.pos_of_ne_zero
      (by intro hz; rw [hz,mul_zero,mul_zero] at he; omega)
    have hd' : u.minFac ∣ a i := by
      rw [he]
      exact ((Nat.minFac_dvd _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
    have hau := (hfact _ (Nat.minFac_prime hne) hd').trans_le (Nat.minFac_le hu)
    rw [pow_two] at hpow
    exact hpow.not_ge ((Nat.mul_le_mul haq.le hau.le).trans hv)
  rw [hun,mul_one,mul_comm r q]
  exact Nat.mul_le_mul_left _ hru


lemma Ramp.first_up (w : Ramp G H C) (ha : C ≤ A) (hpow : H A < A^2)
    (hj : 2 ≤ j) (hg : H A < G j) :
    ∃ i, 2 ≤ i ∧ i < j ∧ (∀ t, i ≤ t → t ≤ j → A < G t) ∧
      A < G i ∧ G i ≤ H A ∧ a i ≤ G i * H A ∧ G i * H A < a (i+1) ∧ Earlier (H A) (G i) := by
  obtain ⟨t,⟨ht,htj,hta,hall,hprod,_⟩,_,htu,_⟩ := w.rise ha hj hg
  have hu := (w.low.trans ha).trans (w.grows _)
  have htj' : t+1 < j := by
    rcases (show t+1 ≤ j from htj).eq_or_lt with rfl|hl
    · omega
    exact hl
  obtain ⟨i,hti,hij,hgu,hbig,hh,hprev⟩ := w.first_large hu (Nat.le_succ_of_le ht)
    htj' hg ⟨_,(w.common _ ht).2.1,hta.trans (w.grows _),_,htu,hprod⟩
  have hi : 2 ≤ i := by omega
  obtain ⟨haq,hle⟩ := w.small_source ha hpow (w.common _ hi) hbig hh
  refine ⟨i,hi,hij,fun u hui => hall u (by omega),haq,hgu,hle,hbig,?_⟩
  obtain ⟨k,htk,hki,hne,hall'⟩ :=
    final_before (P := fun x => G x ≠ G i) (i := t) (by omega) (by omega : t < i)
  have hk1 : G (k+1) = G i := by
    rcases (show k+1 ≤ i from hki).eq_or_lt with he|hl
    · rw [he]
    exact not_not.mp (hall' _ (by omega) hl)
  have hk := w.common (k+1) (by omega)
  rw [hk1] at hk
  refine ⟨k,G k,w.common k (by omega),hne,?_,?_,hk.2.2⟩
  · rcases htk.eq_or_lt with rfl|hl
    · exact hta.trans (w.grows _)
    exact (hprev k hl hki).1
  rcases htk.eq_or_lt with rfl|hl
  · rw [hprod]
    exact Nat.mul_le_mul_left _ htu
  exact (hprev k hl hki).2

lemma Ramp.up_pos (w : Ramp G H C) (ha : C ≤ A) (hpow : H A < A^2) :
    0 < upCount H A := by
  obtain ⟨M,hM⟩ := w.escapes (H A)
  obtain ⟨i,hi,_,_,hag,hg,hle,hbig,hearly⟩ := w.first_up ha hpow (by omega : 2 ≤ M+2)
    (hM _ (by omega))
  let _ : Nonempty (Upward H A) := ⟨⟨G i,hag,hg,i,w.common i hi,hle,hbig,hearly⟩⟩
  exact Nat.card_pos

lemma Ramp.inject_up (w : Ramp G H C) (ha : C ≤ A) (hpow : H A < A^2) :
    Nonempty (Falls G H A ↪ Upward H A) := by
  have hh (x : Falls G H A) := w.first_up ha hpow x.property.1 x.property.2.1
  choose i hi using hh
  let f (x : Falls G H A) : Upward H A :=
    ⟨G (i x),(hi x).2.2.2.1,(hi x).2.2.2.2.1,i x,w.common _ (hi x).1,
      (hi x).2.2.2.2.2⟩
  have hsep (x y : Falls G H A) (hlt : x.val < y.val) : f x ≠ f y := by
    intro he
    have heq : G (i x) = G (i y) := congrArg Subtype.val he
    have hlt' : x.val+1 < i y := by
      by_contra! hle
      exact ((hi y).2.2.1 _ hle hlt).not_ge x.property.2.2
    have hx := w.common _ (hi x).1
    have hy := w.common _ (hi y).1
    have hxy := later_ge hx.1 (show i x+1 ≤ i y by have := (hi x).2.1; omega)
      hx.2.1 hx.2.2.1 (heq.symm ▸ hy.2.2.1)
    have hle := (hi y).2.2.2.2.2.1
    rw [← heq] at hle
    exact (hi x).2.2.2.2.2.2.1.not_ge (hxy.trans hle)
  refine ⟨⟨f,?_⟩⟩
  intro x y he
  rcases lt_trichotomy x.val y.val with hl|he'|hl
  · exact (hsep x y hl he).elim
  · exact Subtype.ext he'
  exact (hsep y x hl he.symm).elim


open scoped Classical in
lemma Ramp.charge_up (w : Ramp G H C) (ha : C ≤ A) (hpow : H A < A^2)
    (hA : R^4 ≤ A^5) (S : Finset ℕ) (hs : ∀ q ∈ S, A < q ∧ q.Prime) :
    (S.filter (Stained G H A R)).card ≤ 2 * upCount H A := by
  classical
  let T := S.filter (Stained G H A R)
  have he (x : ↥T) : Stained G H A R x.val := (Finset.mem_filter.mp x.property).2
  unfold Stained at he
  choose j c hj using he
  have hx (x : ↥T) := hs x.val (Finset.mem_filter.mp x.property).1
  obtain ⟨e⟩ := w.inject_up ha hpow
  let f (x : ↥T) : Bool × Upward H A :=
    (decide (x.val = G (j x).val),e (j x))
  have hf : Function.Injective f := by
    intro x y heq
    have hjxy : j x = j y := e.injective (congrArg Prod.snd heq)
    have hd : decide (x.val = G (j x).val) = decide (y.val = G (j y).val) :=
      congrArg Prod.fst heq
    rw [hjxy] at hd
    have hc : x.val*c x = y.val*c y := by
      rw [← (hj x).2,← (hj y).2,hjxy]
    have hs' := w.common _ (j y).property.1
    have hv : a ((j y).val+1) = x.val*c x := by rw [← (hj x).2,hjxy]
    have hlow := w.low
    have hg := (a_odd_and_ge_35 (Nat.le_succ_of_le (j y).property.1)).2
    apply Subtype.ext
    by_cases hxy : x.val = G (j y).val
    · simp [hxy] at hd
      exact hxy.trans hd.symm
    have hy : y.val ≠ G (j y).val := by intro h; simp [hxy,h] at hd
    exact cofactor_single (by omega) hA hs'.2.1 ((w.grows A).trans_lt (j y).property.2.1)
      (hx x).2 (hx y).2 (hx y).1 hxy hy (by rw [← hv]; exact lt_of_lt_of_le (by decide : 0 < 35) hg) (hj x).1 (hv ▸ hs'.2.2.2) hc
  let _ := Fintype.ofFinite (Upward H A)
  have hbound := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hbound
  unfold upCount
  rw [Nat.card_eq_fintype_card]
  exact hbound


def UpRange (H : ℕ → ℕ) (U V q : ℕ) : Prop :=
  ∃ X, U ≤ X ∧ H X ≤ V ∧ X < q ∧ q ≤ H X ∧ LaunchLow (H X) q

lemma Ramp.sample_ups (w : Ramp G H C) (hmin : ∀ V ≥ U, m ≤ upCount H V)
    (n : ℕ) :
    ∃ S : Finset ℕ, n*m ≤ S.card ∧ ∀ q ∈ S, UpRange H U (H^[n] U) q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih
    let V := H^[n] U
    have huv : U ≤ V := w.iter_le U n
    let _ := Fintype.ofFinite (Upward H V)
    let f (x : Upward H V) := x.val
    let T := Finset.univ.image f
    have ht : T.card = upCount H V := by
      rw [show T = _ from rfl, Finset.card_image_of_injOn (show Function.Injective f from
        Subtype.val_injective).injOn,Finset.card_univ]
      exact Nat.card_eq_fintype_card.symm
    have hm (q : ℕ) (hq : q ∈ T) : V < q ∧ q ≤ H V ∧ LaunchLow (H V) q := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
      exact x.property
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨_,_,hle,_,hqv,_⟩ := h q hq
      exact (hm q hq').1.not_ge (hqv.trans hle)
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,ht,add_mul,one_mul]
      exact Nat.add_le_add hs (hmin V huv)
    intro q hq
    rw [Function.iterate_succ_apply']
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨X,hx,hx',hs⟩ := h q hq
      exact ⟨X,hx,hx'.trans (w.grows V),hs⟩
    exact ⟨V,huv,le_rfl,hm q hq⟩



def PureAbove (A R q : ℕ) : Prop :=
  q.Prime ∧ A < q ∧ ∃ s r, q < r ∧ r ≤ R ∧ A < s ∧ s < r ∧ s ≠ q ∧
    s.Prime ∧ (q*s-32).Prime ∧ (q*r-32).Prime ∧
    ∀ c ≥ 2, c ≤ r → (q*c-32).Prime → A < c ∧ c.Prime

lemma Ramp.above_pure (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : H V ≤ R)
    (h : UpRange H (H (H A)) V q) (hno : ¬Stained G H A R q) :
    PureAbove A R q := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hlow := w.low
  have hah := w.grows A
  have hhh := w.grows (H A)
  have hv := w.grows V
  obtain ⟨X,hx,hv',hxq,hqv,i,hsh,hstart,hdep,k,s,hsk,hne,hsx,hks,hdq,hdq'⟩ := h
  have hqp := hsh.2.1
  obtain ⟨r,he⟩ := hsh.2.2.2
  have hxr : H X < r := Nat.lt_of_mul_lt_mul_left (he ▸ hdep : q*H X < q*r)
  have hrv : r ≤ R := by
    have hb := w.bound V (by omega) i hsh.1 q hqp hsh.2.2.1 (by omega)
    rw [he] at hb
    exact (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hb)).trans hr
  have hi := hsh.1
  obtain ⟨p,hp',hep⟩ := a_prime_sub_32 (by omega : 1 ≤ i+1)
  have hpr : (q*r-32).Prime := by rw [← he,hep,Nat.add_sub_cancel]; exact hp'
  have hgood (c : ℕ) (hc : 2 ≤ c) (hcr : c ≤ r) (hprime : (q*c-32).Prime) :
      A < c ∧ c.Prime := by
    have hex : ∃ k ≥ 1, a k = q*c := by
      rcases hcr.eq_or_lt with rfl|hl
      · exact ⟨i+1,by omega,he⟩
      have hg := hprime.two_le
      have heq : q*c-32+32 = q*c := by omega
      obtain ⟨k,hk,_,hak⟩ := saturated hi hqp hsh.2.2.1 hprime
        (by rw [heq]; exact dvd_mul_right _ _)
        (by rw [heq,he]; exact Nat.mul_lt_mul_of_pos_left hl hqp.pos)
      exact ⟨k,hk,hak.trans heq⟩
    obtain ⟨k,hk,hak⟩ := hex
    have hge := (Nat.le_mul_of_pos_right q (by omega : 0 < c)).trans hak.ge
    have hk3 : 3 ≤ k := by
      by_contra! hbad
      rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · have : a 1 = 34 := rfl
        omega
      · have : a 2 = 35 := rfl
        omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    by_contra hbad
    have hf := w.composite_fall hd hp ha hA hqp (hx.trans_lt hxq)
      (by omega : 2 ≤ j) hak hc (hcr.trans hrv) hbad
    exact hno ⟨⟨j,by omega,hf⟩,c,hcr.trans hrv,hak⟩
  have hsp := hsk.2.1
  have hdiv := ((Nat.coprime_primes hqp hsp).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd
    hdq hsk.2.2.2
  obtain ⟨u,hu⟩ := hdiv
  have hqu : q*u ≤ H X := by
    rw [hu,mul_comm q s,mul_assoc] at hks
    exact Nat.le_of_mul_le_mul_left hks hsp.pos
  have hks' := hsk.1
  have hug := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  have hu1 : u = 1 := by
    by_contra hne'
    have hu2 : 2 ≤ u := by
      have hu0 : u ≠ 0 := by intro hz; rw [hz,mul_zero] at hu; omega
      omega
    have hu4 := small_cofactor (by omega : 1 ≤ A) hA
      (by omega : A < q) (hqu.trans (hv'.trans (hv.trans hr)))
    have hud : u ∣ a (k+1) := by rw [hu]; exact dvd_mul_left _ _
    have hlow' := w.tiny hd hp ha (by omega : 2 ≤ k+1) hu2 hud hu4
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ k+2)).2
    have hqa := (Nat.le_of_dvd (by omega : 0 < a (k+2)) hdq').trans hlow'
    omega
  rw [hu1,mul_one] at hu
  have hps : (q*s-32).Prime := by
    rw [← hu]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos k))
  have hsr := hsx.trans_lt hxr
  exact ⟨hqp,by omega,s,r,hqv.trans_lt hxr,hrv,(hgood s hsp.two_le hsr.le hps).1,
    hsr,hne,hsp,hps,hpr,hgood⟩

lemma Ramp.local_above (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (hdn : (2^(n+5)-1)*4 ≤ d)
    (D : ℕ) : ∃ A ≥ D, 35 ≤ A ∧ ∃ S : Finset ℕ, n ≤ S.card ∧
    ∀ q ∈ S, PureAbove A (H^[n+5] A) q := by
  classical
  let P (m : ℕ) := ∃ V ≥ max (C^4) D, upCount H V = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have ha' : C^4 ≤ A := by omega
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha'
  have ha35 := w.low.trans hca
  have hah := (w.grows A).trans (w.grows _)
  have hmin (V : ℕ) (hv : H (H A) ≤ V) : upCount H A ≤ upCount H V :=
    he.le.trans (Nat.find_min' hex ⟨V,by omega,rfl⟩)
  obtain ⟨S,hs,hq⟩ := w.sample_ups hmin (n+2)
  let R := H^[n+5] A
  have hA : R^4 ≤ A^5 := narrow_iter hp (by omega) hd hdn
  have hupper : H (H^[n+2] (H (H A))) ≤ R := by
    unfold R
    rw [Function.iterate_succ_apply' H (n+4) A,Function.iterate_succ_apply H (n+3),
      Function.iterate_succ_apply H (n+2)]
  have hpr (q : ℕ) (hq' : q ∈ S) : A < q ∧ q.Prime := by
    obtain ⟨X,hX,_,hgt,_,hcl⟩ := hq q hq'
    obtain ⟨i,hi,_⟩ := hcl
    exact ⟨by omega,hi.2.1⟩
  have hpow : H A < A^2 := by
    have hle : H A ≤ R := by
      unfold R
      rw [Function.iterate_succ_apply]
      exact w.iter_le _ _
    by_contra! hbad
    have ht := (Nat.pow_le_pow_left (hbad.trans hle) 4).trans hA
    rw [← pow_mul] at ht
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < A)).mp ht
    omega
  have hf := w.charge_up hca hpow hA S hpr
  refine ⟨A,by omega,ha35,S.filter (fun q => ¬ Stained G H A R q),?_,?_⟩
  · have hcard := Finset.card_filter_add_card_filter_not (s := S) (Stained G H A R)
    rw [add_mul] at hs
    have := Nat.le_mul_of_pos_right n (w.up_pos hca hpow)
    omega
  intro q hq'
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq'
  exact w.above_pure hd hp ha' hA hupper (hq q hm) hn

def NearAbove (k n : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ R, R^k ≤ A^(k+1) ∧
    ∃ S : Finset ℕ, n ≤ S.card ∧ ∀ q ∈ S, PureAbove A R q

theorem near_above (h : ¬Perm) (k n : ℕ) :
    ∃ d ≥ 3, (∀ b ≥ 3, LargeGaps b d) ∨ NearAbove k n := by
  let d := 3 + (2^(n+5)-1)*4 + (2^(n+5)-1)*k
  have hd : 3 ≤ d := by unfold d; omega
  refine ⟨d,hd,?_⟩
  by_cases hh : ∀ b ≥ 3, LargeGaps b d
  · exact Or.inl hh
  right
  push Not at hh
  obtain ⟨b,hb,hg⟩ := hh
  obtain ⟨T,ht⟩ := limit_of_no_gaps hb hg
  obtain ⟨G,H,C,w,hp⟩ := make_ramp h hd ht
  intro D
  obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_above (by omega) hp
    (by unfold d; omega : (2^(n+5)-1)*4 ≤ d) D
  exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hp (by omega) (by omega) (by unfold d; omega),S,hs,hq⟩

theorem upward_alternative (h : ¬Perm) :
    (∃ d ≥ 3, ∀ b ≥ 3, LargeGaps b d) ∨ (∀ k n : ℕ, NearAbove k n) := by
  by_cases hd : ∃ d ≥ 3, ∀ b ≥ 3, LargeGaps b d
  · exact Or.inl hd
  right
  intro k n
  obtain ⟨d,hd',h'⟩ := near_above h k n
  exact h'.resolve_left (fun hg => hd ⟨d,hd',hg⟩)

#print axioms upward_alternative

