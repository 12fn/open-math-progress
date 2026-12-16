import TvCount
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

structure TvTop (p q t : ℕ) : Prop where
  size : 2*(p*q)<3*t
  low : t<p*q
  lo : (t*p).choose (q-1)≤(p*q).choose (t-1)
  hi : (p*q).choose (t-1)≤2*(t*p).choose (q-1)

lemma tv_top {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hp' : 256≤p) (ht : t=3^(k+1)) (hl : 2*(p*q)<3*t) (hu : t<p*q)
    (he : a (3^k*(p*q))=1) : TvTop p q t := by
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) hpq
  have hh : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have h1 : 18*q<t := by nlinarith
  have h2 := hp.odd_of_ne_two (by omega)
  have h3 := hq.odd_of_ne_two (by omega)
  rw [←ht,he,sub_self,G_F hp.one_lt (by nlinarith),G_F hq.one_lt (by nlinarith),
    G_swap t,G_F (by omega : 1<t) (odd_step hh (h2.mul h3) hu),F_odd _ h2,F_odd _ h3,F_odd _ hh] at h
  have h0 : 18*q^2≤t*p*q := by nlinarith [Nat.le_mul_of_pos_right t hp.pos]
  have h4 := mag_asc hp.pos hpq h0
  rw [mag_prod hp.pos (show t*p*q=p*(t*q) by ring),
    mag_prod hq.pos (show t*p*q=q*(t*p) by ring)] at h4
  exact ⟨hl,hu,by omega,by omega⟩

lemma tv_grow {t n : ℕ} (ht : 12≤t) (hn : t≤n) (j : ℕ) (h : 2*(n+j)<3*t) :
    2^j*n.choose (t-1)≤(n+j).choose (t-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := ih (by omega)
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    apply (Nat.mul_le_mul_left 2 hh).trans
    apply (Nat.mul_le_mul_right_iff (show 0<n+j+1-(t-1) by omega)).mp
    rw [←Nat.choose_mul_succ_eq]
    nlinarith [Nat.mul_le_mul_left ((n+j).choose (t-1)) (show 2*(n+j+1-(t-1))≤n+j+1 by omega)]

lemma tv_pow {p : ℕ} (hp : 256≤p) : 2*p^2<2^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p h ih => rw [pow_succ 2];nlinarith

lemma tv_jump {t p q : ℕ} (ht : 12≤t) (hp : 256≤p) (hq : 0<q)
    (hn : t<p*q) (h : 2*(p*(q+1))<3*t)
    (hb : (t*p).choose (q-1)≤(p*q).choose (t-1)) :
    2*(t*p).choose (q+1-1)<(p*(q+1)).choose (t-1) := by
  have hh := Nat.choose_succ_right_eq (t*p) (q-1)
  rw [Nat.sub_add_cancel hq] at hh
  have h1 : (t*p).choose q ≤ p^2*(t*p).choose (q-1) := by
    apply (Nat.mul_le_mul_right_iff hq).mp
    rw [hh,mul_right_comm]
    have h0 : t*p-(q-1)≤p^2*q := by nlinarith [Nat.mul_le_mul_right p hn.le,Nat.sub_le (t*p) (q-1)]
    rw [mul_comm (p^2*q)]
    exact Nat.mul_le_mul_left _ h0
  rw [Nat.add_sub_cancel,mul_add,mul_one]
  rw [mul_add,mul_one] at h
  apply lt_of_lt_of_le _ (tv_grow ht hn.le p h)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ hb)))
  rw [←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (tv_pow hp) (Nat.choose_pos (by omega))

lemma tv_top_unique {p q r t : ℕ} (hp : 256≤p) (hq : p<q)
    (ha : TvTop p q t) (hb : TvTop p r t) (h : q<r) : False := by
  have ht : 12≤t := by nlinarith [ha.size]
  have hu := hb.size
  have aux : ∀ i, q < i → i≤r → 2*(t*p).choose (i-1)<(p*i).choose (t-1) := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base =>
      intro h'
      exact tv_jump ht hp (by omega) ha.low
        ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h')).trans_lt hu) ha.lo
    | succ i hi ih =>
      intro h'
      have h1 := ih (by omega)
      exact tv_jump ht hp (by omega) (ha.low.trans_le (Nat.mul_le_mul_left p (by omega)))
        ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h')).trans_lt hu) (by omega)
  exact hb.hi.not_gt (aux r h le_rfl)
