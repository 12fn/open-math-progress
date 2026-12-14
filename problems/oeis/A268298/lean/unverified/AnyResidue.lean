import AnyLift
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_last_digit {p q k t : ℕ} (hp : 5 ≤ p) (_hpq : p < q)
    (ht : t=3^(k+1)) (hl : 2*(p*q)<3*t) (hm : t+1<p*q) :
    (p*q+1).choose t ≡ 1 [MOD 9] ∨ (p*q+1).choose t ≡ 4 [MOD 9] := by
  have h := Nat.mul_le_mul_right q hp
  have hk : 1 < k+1 := by
    by_contra! hh
    rw [show k=0 by omega] at ht
    omega
  obtain ⟨i,hi,_,_,hv⟩ := brief_read hk ht hl (by omega : t<p*q)
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl|rfl
  · exact .inl (hv.trans (by decide +kernel))
  exact .inr (hv.trans (by decide +kernel))

lemma pair_two_test : ∀ x y : Fin 9, x.val%3=1 → y.val%3=1 → ∀ z : Fin 5,
    z.val=1 ∨ z.val=4 →
    ¬9 ∣ ((x.val+1)*x.val+(y.val+1)*y.val)*((x.val+1)*(y.val+1)+1)+x.val*y.val*z.val :=
  by decide +kernel

lemma pair_two_impossible {p q z : ℕ} (hp : 1<p) (hq : 1<q) (hp2 : p ≡ 2 [MOD 3])
    (hq2 : q ≡ 2 [MOD 3]) (hz : z ≡ 1 [MOD 9] ∨ z ≡ 4 [MOD 9])
    (hd : 9 ∣ (p*(p-1)+q*(q-1))*(p*q+1)+(p-1)*(q-1)*z) : False := by
  let x : Fin 9 := ⟨(p-1)%9,by omega⟩
  let y : Fin 9 := ⟨(q-1)%9,by omega⟩
  have ha : p-1 ≡ x.val [MOD 9] := by simp [x,Nat.ModEq]
  have hb : q-1 ≡ y.val [MOD 9] := by simp [y,Nat.ModEq]
  have ha' : p ≡ x.val+1 [MOD 9] := by simpa [Nat.sub_add_cancel hp.le] using ha.add_right 1
  have hb' : q ≡ y.val+1 [MOD 9] := by simpa [Nat.sub_add_cancel hq.le] using hb.add_right 1
  obtain ⟨w,hw,hw'⟩ : ∃ w : Fin 5, (w.val=1 ∨ w.val=4) ∧ z ≡ w.val [MOD 9] := by
    rcases hz with h|h
    · exact ⟨1,.inl rfl,h⟩
    exact ⟨4,.inr rfl,h⟩
  rw [Nat.ModEq] at hp2 hq2
  have hd' := (((ha'.mul ha).add (hb'.mul hb)).mul ((ha'.mul hb').add_right 1)).add
    ((ha.mul hb).mul hw')
  exact pair_two_test x y (by dsimp [x];omega) (by dsimp [y];omega) w hw
    ((hd'.dvd_iff (dvd_refl _)).mp hd)
