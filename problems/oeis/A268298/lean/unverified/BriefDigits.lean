import BriefJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma brief_digits {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : p<41) (hc : p ≡ 2 [MOD 3])
    (hr : 7 ≤ r) (hl : 2*p^r<3*3^(k+1)) (ht : 3^(k+1)<p^r) (he : a (3^k*p^r)=1) :
    ¬ ((p^r+1).choose (3^(k+1)) ≡ 217 [MOD 729] ∨
       (p^r+1).choose (3^(k+1)) ≡ 163 [MOD 729] ∨
       (p^r+1).choose (3^(k+1)) ≡ 22 [MOD 27]) := by
  have hb := brief_band hp hp5 hu hc hr hl he
  have hk : 5 < k+1 := by
    have hh := (Nat.pow_le_pow_left hp5 7).trans (Nat.pow_le_pow_right hp.pos hr)
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  intro hh
  rcases or_assoc.mpr hh with h1'|h2
  · obtain ⟨h,h0,h1,h2,h3⟩ := brief_read hk rfl hl ht
    have hx : fastC (243+h) h ≡ 217 [MOD 729] ∨ fastC (243+h) h ≡ 163 [MOD 729] :=
      h1'.imp (h3.symm.trans ·) (h3.symm.trans ·)
    have hd := brief_choices ⟨h,by omega⟩ hx
    dsimp only at hd
    unfold briefBand at hb
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨h,h0,_,_,h3⟩ := brief_read (by omega : 2<k+1) rfl hl ht
  exact brief_none ⟨h,by omega⟩ (h3.symm.trans h2)

lemma brief_first {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 3 ≤ s)
    (he : a (3^k*p^(2*s+1))=1) :
    p ∣ 3^(k+1)+3^(k+1)/p ∨ p^s ∣ 3^(k+1)-1 := by
  rcases (pure_odd_obstruction hp (by omega) (by omega) (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
  · exact .inl h.1
  exact .inr ⟨v,hv⟩

lemma brief_one {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : p<41) (hc : p ≡ 1 [MOD 3])
    (hs : 3 ≤ s) (hs' : s<69)
    (hl : 2*p^(2*s+1)<3*3^(k+1)) (ht : 3^(k+1)<p^(2*s+1)) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  intro he
  have hk := Nat.log_eq_of_pow_le_of_lt_pow ht.le
    (show p^(2*s+1)<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [Nat.ModEq] at hc
  have hq : 6*(p/6)+1=p := by omega
  have h := brief_one_check ⟨s,hs'⟩ hs ⟨p/6,by omega⟩ (by dsimp;omega) (by dsimp;rwa [hq])
  dsimp only [briefOne] at h
  rw [hq,hk,show (2*s+1)/2=s by omega] at h
  obtain ⟨hn,hd⟩ := of_decide_eq_true h hl (brief_first hp hp5 hs he)
  obtain ⟨j,hj,hv⟩ := odd_harmonic_digit hp (by omega) (by omega) (by omega : 2 ≤ s) hn he
  rw [hj,Nat.mul_div_cancel_left _ hp.pos] at hd
  exact hd hv
