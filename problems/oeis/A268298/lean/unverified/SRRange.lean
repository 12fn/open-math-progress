import SRDelta
open Finset OMA.S_oeis_a268298
namespace A268298

def srRangeCheck (p y t : ℕ) : Prop := ∀ i : Fin 81,
  let q := t*y/10000000-40+i.val
  ¬ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1)

set_option maxHeartbeats 3000000 in
lemma sr_range_check {p t y k : ℕ} (hs : srPair p y) (ht : t=3^(k+1)) (hl : 5≤k) (hu : k<10) :
    srRangeCheck p y t := by
  subst t
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases k <;> unfold srRangeCheck <;> decide +kernel

lemma sr_range {p q t y k : ℕ} (hs : srPair p y) (ht : t=3^(k+1)) (hl : 5≤k) (hu : k<10)
    (hd : |10000000*(q:ℝ)-t*y| ≤ 400000000) :
    ¬ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1) := by
  have h := sr_delta_nat (r:=400000000) (by norm_num; exact hd)
  let i : Fin 81 := ⟨q-(t*y/10000000-40),by omega⟩
  have hi := sr_range_check hs ht hl hu i
  dsimp only [i] at hi
  rw [show t*y/10000000-40+(q-(t*y/10000000-40))=q by omega] at hi
  exact hi

theorem sr_below {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hs : p=311 ∨ p=347) (he : a (3^k*(p*q))=1) :
    5≤k ∧ q<3^(k+1) ∧ 2*q<p*q+1-3^(k+1) ∧ 2*(p*q+1-3^(k+1))<5*q := by
  have hk := sr_after hp hq hpq hs he
  let t := 3^(k+1)
  have ht : 729 ≤ t := Nat.pow_le_pow_right (by decide : 0<3) (show 6 ≤ k+1 by omega)
  have hh := semiprime_tight hp hq hpq (by omega) (ht.trans' (by decide)) he
  change (t<p ∧ _) ∨ (p<t ∧ t<q ∧ 2*t<t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨ _ at hh
  refine ⟨hk,?_⟩
  rcases hh with ⟨hf,_⟩|⟨hpt,htq,hl,hu⟩|h
  · omega
  · obtain ⟨y,hy⟩ : ∃ y, srPair p y := by
      rcases hs with rfl|rfl
      · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,.inr ⟨rfl,rfl⟩⟩
    have ha := sr_delta_large (t:=t) hp hq hy rfl hpt htq hl hu he
    have hb : k<10 := by
      by_contra! h
      have hx : 177147 ≤ t := Nat.pow_le_pow_right (by decide : 0<3) (show 11 ≤ k+1 by omega)
      exact (Nat.not_le_of_lt ha hx)
    have hd := sr_delta (t:=t) hp hq hy rfl hpt htq hl hu he
    have hg := sr_log_small (p:=p) (by omega) (by omega) (by omega : 0<t) hq.pos
      (by rw [mul_comm];omega) ha.le
    have hf := sr_range (t:=t) (q:=q) hy rfl hk hb (by
      have h1 : (t:ℝ)<177147 := by exact_mod_cast ha
      linarith only [hd,hg,h1])
    have h9 : 5*t<t*p+1 := by rw [mul_comm t];exact Nat.lt_succ_of_le (Nat.mul_le_mul_right t (by omega))
    exact (hf (variable_plus (t:=t) hp hq (by omega) (by omega) hpq k rfl htq (by omega) (by omega) he)).elim
  · exact h
