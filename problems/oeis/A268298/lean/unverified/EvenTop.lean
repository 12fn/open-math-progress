import EvenInterior
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_top_congr {p k s w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 3 ≤ s) (ht : p^2 < 3^(k+1)) (hw : p^s*w+3^(k+1)=p^(2*s)+1)
    (he : a (3^k*p^(2*s))=1) :
    F (p^(2*s)-1) (p^s*w) ≡ (w:ℤ)*(1+p) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have ho := hp.odd_of_ne_two hp2
  obtain ⟨v,hv,_⟩ := pure_even_obstruction hp hp3 hp2 (by omega : 0 < s) he
  have hd : p^3 ∣ 3^(k+1)-1 := (pow_dvd_pow p hs).trans ⟨v,by omega⟩
  have hi := inner_endpoint (r:=2*s-2) hp hp3 hp2 (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at hi
  have hl := hi.1
  have h := even_inner_digit hp ho ht hd (by omega : 2 ≤ s)
  have hodd : Odd (p^s*w) := by
    obtain ⟨a,ha⟩ := ho.pow (n:=2*s)
    obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
    exact ⟨a-b,by omega⟩
  rw [hi.2,F_odd _ ((by decide : Odd 3).pow (n:=k+1)),
    Nat.choose_symm_of_eq_add (show p^(2*s)=3^(k+1)-1+(p^s*w) by omega)] at h
  have hh := F_shift_id (by positivity : 0 < p^(2*s)) (by omega : 0 < p^s*w)
  conv_rhs at hh => unfold F
  rw [Nat.add_sub_cancel,hodd.neg_one_pow,neg_one_mul,mul_neg,neg_neg,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,show (p:ℤ)^(2*s)=(p:ℤ)^s*p^s by rw [← pow_add,two_mul]] at hh
  have h1 : F (p^(2*s)-1) (p^s*w)*(p:ℤ)^s = (w:ℤ)*↑((p^(2*s)).choose (p^s*w)) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0)
    linear_combination hh
  have h2 := h.mul_left (w:ℤ)
  rw [← h1,mul_comm _ ((p:ℤ)^s),mul_left_comm (w:ℤ),pow_add] at h2
  exact Int.ModEq.mul_left_cancel' (by positivity : (p:ℤ)^s ≠ 0) h2
#print axioms even_top_congr

lemma even_top_window {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 3 ≤ s)
    (ht : 2*p^(2*s) < 3*3^(k+1)) (he : a (3^k*p^(2*s))=1) :
    ∃ w : ℕ, p^s*w+3^(k+1)=p^(2*s)+1 ∧ 2*p^(s-1) < w ∧ 2*w < 5*p^(s-1) ∧
      2*((w:ℤ)*(1+p)) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  obtain ⟨v,hv,_,hv',_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hv'.le
  have hw' : p^s*w+3^(k+1)=p^(2*s)+1 := by
    rw [two_mul,pow_add p,hv,hw];ring
  have hl : 2*p+1 ≤ p^s := by
    have := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    nlinarith
  have hlt : 3^(k+1)+2*p ≤ p^(2*s) := by
    have hh := Nat.mul_le_mul_left (p^s) hv'
    rw [Nat.mul_succ,← pow_add,← two_mul] at hh
    omega
  have hq := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ 2*s-1)
  have h := size_left (j:=2*s-1) (m:=0) (k:=k) hp (by omega)
    (by rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)];exact hlt)
    (by rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)];exact ht)
    hq (by rwa [Nat.add_zero,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s),
    show p^(2*s)+1-3^(k+1)=p^s*w by omega] at h
  have hbig : p^2 < 3^(k+1) := by
    have := Nat.pow_le_pow_right hp0 (by omega : 3 ≤ 2*s)
    nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have hc := even_top_congr hp hp3 (by omega) hs hbig hw' he
  have hb := top_block hp (hp.odd_of_ne_two (by omega)) h.1 (by have := h.2;omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)] at hb
  have h1 := (hc.symm.mul_left 2).trans hb
  rw [show 2*s-1=s+(s-1) by omega,pow_add, mul_left_comm 2 (p^s) _,mul_left_comm 2 (p^s) w,
    mul_left_comm 5 (p^s) _,Nat.mul_lt_mul_left (by positivity : 0 < p^s),
    Nat.mul_lt_mul_left (by positivity : 0 < p^s)] at h
  exact ⟨w,hw',h.1,h.2,h1⟩
#print axioms even_top_window
