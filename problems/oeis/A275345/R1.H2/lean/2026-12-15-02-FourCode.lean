import FourSpace
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t a b : Multiset ℕ} {u v : ℝ} {d : ℕ}

lemma Quartet.card_le (h : Quartet s) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons]
    have := h.cons.1.1
    have := ih h.cons.2
    omega

def pairCode (s t : Multiset ℕ) (d : ℕ) (i : Fin 4) : ℕ :=
  (s.count (i.val+1)+2*d-t.count (i.val+1))/(d/16000+1)

lemma Quartet.code_lt (hs : Quartet s) (hd : s.sum ≤ 2*d) (t : Multiset ℕ) (i : Fin 4) :
    pairCode s t d i < 64000 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d/16000+1)).2
  have := (Multiset.count_le_card (i.val+1) s).trans (hs.card_le.trans hd)
  omega

lemma code_close (ht : Quartet t) (hb : Quartet b)
    (hd : t.sum ≤ 2*d) (he : b.sum ≤ 2*d)
    (hc : pairCode s t d = pairCode a b d)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4) :
    ((s+b)-(t+a)).count i ≤ d/16000 := by
  have hh := congrFun hc ⟨i-1,by omega⟩
  simp only [pairCode,Nat.sub_add_cancel hi] at hh
  have hx := @Nat.lt_div_mul_add (s.count i + 2*d - t.count i) (d/16000+1) (by omega)
  rw [hh] at hx
  have hy := Nat.div_mul_le_self (a.count i+2*d-b.count i) (d/16000+1)
  have hr := (Multiset.count_le_card i t).trans (ht.card_le.trans hd)
  have hl := (Multiset.count_le_card i b).trans (hb.card_le.trans he)
  rw [Multiset.count_sub,Multiset.count_add,Multiset.count_add]
  omega

lemma common_split (s t : Multiset ℕ) : s = (s ∩ t)+(s-t) := by
  rw [add_comm,Multiset.sub_add_inter]

lemma MatchAt.four_code (h : MatchAt s t u) (g : MatchAt a b v)
    (hs : Quartet s) (ht : Quartet t) (ha : Quartet a) (hb : Quartet b)
    (hd : d ≤ s.sum) (hd' : s.sum ≤ 2*d) (he : d ≤ a.sum) (he' : a.sum ≤ 2*d)
    (hc : pairCode s t d = pairCode a b d) : s+b=t+a := by
  have hx := common_split (s+b) (t+a)
  have hy := common_split (t+a) (s+b)
  rw [Multiset.inter_comm] at hy
  have hm := hs.add hb
  rw [hx] at hm
  have hle : ((s+b)-(t+a)).sum ≤ 10*(d/16000) := by
    have hl (i : ℕ) := code_close ht hb (h.hd.ge.trans hd') (g.hd.ge.trans he') hc (i := i)
    rw [hm.right.weight]
    have h1 := hl (i := 1) (by decide) (by decide)
    have h2 := hl (i := 2) (by decide) (by decide)
    have h3 := hl (i := 3) (by decide) (by decide)
    have h4 := hl (i := 4) (by decide) (by decide)
    omega
  by_cases hsmall : d < 8800
  · have hn := hm.right.card_le
    have hzero := Multiset.card_eq_zero.mp (show ((s+b)-(t+a)).card=0 by omega)
    have hw : (s+b).sum = (t+a).sum := by rw [Multiset.sum_add,Multiset.sum_add,h.hd,g.hd]
    have hh := ht.add ha
    rw [hy] at hh
    rw [hzero,add_zero] at hx
    have hw2 := ((congrArg Multiset.sum hx).symm.trans hw).trans (congrArg Multiset.sum hy)
    rw [Multiset.sum_add] at hw2
    have := hh.right.card_le
    have hz := Multiset.card_eq_zero.mp (show ((t+a)-(s+b)).card=0 by omega)
    rw [hz,add_zero] at hy
    exact hx.trans hy.symm
  exact h.four_space g hs ht ha hb hx hy (by omega) (by omega)

end
end Granvik
