import Vantage
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {b d C U V q c k m A n R : ℕ} {H G : ℕ → ℕ}

def Stained (G H : ℕ → ℕ) (A R q : ℕ) : Prop :=
  ∃ x : Falls G H A, ∃ c ≤ R, a (x.val+1) = q*c

lemma cofactor_single {s q' d : ℕ} (ha : 1 ≤ A) (hA : R^4 ≤ A^5)
    (hs : s.Prime) (has : A < s) (hqp : q.Prime) (hp' : q'.Prime)
    (hq : A < q') (hneq : q ≠ s) (hne' : q' ≠ s)
    (hpos : 0 < q*c) (hc : c ≤ R)
    (hsd : s ∣ q*c) (heq : q*c = q'*d) : q = q' := by
  have hsc : s ∣ c := (hs.dvd_mul.mp hsd).resolve_left (fun h =>
    hneq ((Nat.prime_dvd_prime_iff_eq hs hqp).mp h).symm)
  obtain ⟨u,hcu⟩ := hsc
  have hu := small_cofactor ha hA has (show s*u ≤ R by rwa [← hcu])
  have hub := (Nat.le_self_pow (by decide : 4 ≠ 0) u).trans hu
  have hsd' : s ∣ q'*d := heq ▸ hsd
  have hsd'' : s ∣ d := (hs.dvd_mul.mp hsd').resolve_left (fun h =>
    hne' ((Nat.prime_dvd_prime_iff_eq hs hp').mp h).symm)
  obtain ⟨v,hdv⟩ := hsd''
  have he : q*u = q'*v := by
    apply Nat.eq_of_mul_eq_mul_left hs.pos
    rw [hcu,hdv] at heq
    rwa [mul_left_comm s q,mul_left_comm s q']
  have hup : 0 < u := Nat.pos_of_ne_zero (by intro hz; simp [hcu,hz] at hpos)
  have hdiv : q' ∣ q*u := by rw [he]; exact dvd_mul_right _ _
  rcases hp'.dvd_mul.mp hdiv with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hp' hqp).mp h).symm
  exact (hq.not_ge ((Nat.le_of_dvd hup h).trans hub)).elim

open scoped Classical in
lemma Ramp.few_stained (w : Ramp G H C) (ha : C ≤ A)
    (hA : R^4 ≤ A^5) (S : Finset ℕ) (hs : ∀ q ∈ S, A < q ∧ q.Prime) :
    (S.filter (Stained G H A R)).card ≤ 2 * supply G H A := by
  classical
  let T := S.filter (Stained G H A R)
  have he (x : ↥T) : Stained G H A R x.val := (Finset.mem_filter.mp x.property).2
  unfold Stained at he
  choose j c hj using he
  have hx (x : ↥T) := hs x.val (Finset.mem_filter.mp x.property).1
  obtain ⟨e⟩ := w.falls_injection ha
  let f (x : ↥T) : Bool × Bridge G H A :=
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
  let _ := Fintype.ofFinite (Bridge G H A)
  have hbound := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hbound
  unfold supply
  rw [Nat.card_eq_fintype_card]
  exact hbound


def PureAt (A R q : ℕ) : Prop :=
  q.Prime ∧ A < q ∧ q ≤ R ∧
    ∃ s r, A < s ∧ s < q ∧ s < r ∧ r ≤ R ∧ s.Prime ∧ r.Prime ∧ r ≠ q ∧
      (q*s-32).Prime ∧ (q*r-32).Prime ∧
      ∀ c ≥ 2, c ≤ r → (q*c-32).Prime → A < c ∧ c.Prime

lemma Ramp.pure (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : H V ≤ R)
    (h : Covered G H (H (H A)) V q) (hno : ¬Stained G H A R q) :
    PureAt A R q := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hlow := w.low
  have hah := w.grows A
  have hhh := w.grows (H A)
  have hv := w.grows V
  obtain ⟨X,hx,hv',hxq,hqv,hcl,s,hsx,hsp,hsp'⟩ := h
  obtain ⟨i,hsh,hdep,t,ht,hpt,hne,hdv⟩ := w.ascending hcl
  have hqp := hsh.2.1
  obtain ⟨r,he⟩ := hsh.2.2.2
  have hxr : X < r := Nat.lt_of_mul_lt_mul_left (he ▸ hdep : q*X < q*r)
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
  have hsr := hsx.trans_lt hxr
  have hrp := (hgood r (by omega) le_rfl hpr).2
  have hne' : r ≠ q := by
    have hdiv : t ∣ q*r := he ▸ dvd_of_mul_left_dvd hdv
    have htr := (Nat.prime_dvd_prime_iff_eq hpt hrp).mp
      ((hpt.dvd_mul.mp hdiv).resolve_left (fun h => hne
        ((Nat.prime_dvd_prime_iff_eq hpt hqp).mp h).symm))
    exact htr ▸ hne.symm
  exact ⟨hqp,by omega,by omega,s,r,(hgood s hsp.two_le hsr.le hsp').1,
    by omega,hsr,hrv,hsp,hrp,hne',hsp',hpr,hgood⟩


lemma Ramp.local_pure (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (hdn : (2^(n+5)-1)*4 ≤ d)
    (D : ℕ) : ∃ A ≥ D, 35 ≤ A ∧ ∃ S : Finset ℕ, n ≤ S.card ∧
    ∀ q ∈ S, PureAt A (H^[n+5] A) q := by
  classical
  let P (m : ℕ) := ∃ V ≥ max (C^4) D, supply G H V = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have ha' : C^4 ≤ A := by omega
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha'
  have ha35 := w.low.trans hca
  have hah := (w.grows A).trans (w.grows _)
  have hmin (V : ℕ) (hv : H (H A) ≤ V) : supply G H A ≤ supply G H V :=
    he.le.trans (Nat.find_min' hex ⟨V,by omega,rfl⟩)
  obtain ⟨S,hs,hq⟩ := w.sample_bridges hmin (n+2)
  let R := H^[n+5] A
  have hA : R^4 ≤ A^5 := narrow_iter hp (by omega) hd hdn
  have hupper : H (H^[n+2] (H (H A))) ≤ R := by
    unfold R
    rw [Function.iterate_succ_apply' H (n+4) A,Function.iterate_succ_apply H (n+3),
      Function.iterate_succ_apply H (n+2)]
  have hpr (q : ℕ) (hq' : q ∈ S) : A < q ∧ q.Prime := by
    obtain ⟨X,hX,_,hgt,_,hcl,_⟩ := hq q hq'
    obtain ⟨i,hi,_⟩ := w.ascending hcl
    exact ⟨by omega,hi.2.1⟩
  have hf := w.few_stained hca hA S hpr
  refine ⟨A,by omega,ha35,S.filter (fun q => ¬ Stained G H A R q),?_,?_⟩
  · have hcard := Finset.card_filter_add_card_filter_not (s := S) (Stained G H A R)
    rw [add_mul] at hs
    have := Nat.le_mul_of_pos_right n (w.supply_pos hca)
    omega
  intro q hq'
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq'
  exact w.pure hd hp ha' hA hupper (hq q hm) hn

def NearPure (k n : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ R, R^k ≤ A^(k+1) ∧
    ∃ S : Finset ℕ, n ≤ S.card ∧ ∀ q ∈ S, PureAt A R q

theorem near_pure (h : ¬Perm) (k n : ℕ) :
    ∃ d ≥ 3, (∀ b ≥ 3, LargeGaps b d) ∨ NearPure k n := by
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
  obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_pure (by omega) hp
    (by unfold d; omega : (2^(n+5)-1)*4 ≤ d) D
  exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hp (by omega) (by omega) (by unfold d; omega),S,hs,hq⟩

theorem universal_alternative (h : ¬Perm) :
    (∃ d ≥ 3, ∀ b ≥ 3, LargeGaps b d) ∨ (∀ k n : ℕ, NearPure k n) := by
  by_cases hd : ∃ d ≥ 3, ∀ b ≥ 3, LargeGaps b d
  · exact Or.inl hd
  right
  intro k n
  obtain ⟨d,hd',h'⟩ := near_pure h k n
  exact h'.resolve_left (fun hg => hd ⟨d,hd',hg⟩)

#print axioms universal_alternative

