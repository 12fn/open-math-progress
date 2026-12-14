import RelMiddle
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rel_transfer {m x a b : ℕ} (h : a ≡ b [MOD 3]) (hx : 3^m ∣ x) :
    a*x ≡ b*x [MOD 3^(m+1)] := by
  obtain ⟨k,rfl⟩ := hx
  rw [mul_comm a,mul_comm b,pow_succ,mul_assoc,mul_assoc]
  exact (h.mul_left k).mul_left' _

lemma rel_link {X Y a b c : ℕ} (h : tripleRel (a*X) (b*Y) (c*X))
    (ha : a ≡ 1 [MOD 3]) (hb : b ≡ 1 [MOD 3]) (hc : c ≡ 0 [MOD 3])
    (hX : 3 ∣ X) (hY : 3 ∣ Y) :
    ∀ i : ℕ, 3^(i+1) ∣ X ∨ 3^(i+1) ∣ Y → 3^(i+2) ∣ X+Y := by
  apply pair_lift_induct hX hY
  intro i hx hy
  have he := ((rel_transfer ha hx).add (rel_transfer hb hy)).add (rel_transfer hc hx)
  rw [one_mul,one_mul,zero_mul,add_zero] at he
  exact (he.dvd_iff (dvd_refl _)).mp (h _ (dvd_mul_of_dvd_right hx _)
    (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _))

lemma rel_middle_one {p q J : ℕ} (hp5 : 5 ≤ p) (hp : p ≡ 1 [MOD 3]) (hq : q ≡ 1 [MOD 3])
    (h : middleTest p q J) :
    ∀ i : ℕ, 3^(i+1) ∣ q-1 ∨ 3^(i+1) ∣ (p-1)^2 → 3^(i+2) ∣ q-1+(p-1)^2 := by
  have ha : p-1 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hb : q-1 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hc : p*q+1 ≡ 2 [MOD 3] := (hp.mul hq).add_right 1
  have hd : p-2 ≡ 2 [MOD 3] := by rw [Nat.ModEq] at *;omega
  apply rel_link (a:=2*q*(p*q+1)) (b:=p*(p-2)*(p*q+1)) (c:=2*(p-1)*J)
  · unfold middleTest at h;convert! h using 1 <;> ring
  · exact ((hq.mul_left 2).mul hc).trans (by decide)
  · exact ((hp.mul hd).mul hc).trans (by decide)
  · simpa using (ha.mul_left 2).mul_right J
  · exact Nat.modEq_zero_iff_dvd.mp hb
  exact dvd_pow (Nat.modEq_zero_iff_dvd.mp ha) (by decide)

lemma rel_middle_mixed {p q J : ℕ} (hp : p ≡ 1 [MOD 3]) (hq : q ≡ 2 [MOD 3])
    (h : middleTest p q J) :
    ∀ i : ℕ, 3^(i+1) ∣ p*q+1 ∨ 3^(i+1) ∣ 2*(p-1)*J →
      3^(i+2) ∣ p*q+1+2*(p-1)*J := by
  have ha : p-1 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hb : q-1 ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hc : p*q+1 ≡ 0 [MOD 3] := ((hp.mul hq).add_right 1).trans (by decide)
  apply rel_link (a:=2*q*(q-1)) (b:=q-1) (c:=p*(p-1)^2*(p-2))
  · unfold middleTest tripleRel at h
    intro m hx hy hz
    rw [show (q-1)*(2*(p-1)*J)=2*(p-1)*(q-1)*J by ring] at hy ⊢
    rw [add_right_comm]
    exact h _ hx hz hy
  · exact ((hq.mul_left 2).mul hb).trans (by decide)
  · exact hb
  · simpa [sq] using ((ha.mul ha).mul_left p).mul_right (p-2)
  · exact Nat.modEq_zero_iff_dvd.mp hc
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp ha) _) _

lemma rel_middle_two {p q J : ℕ} (hp : p ≡ 2 [MOD 3]) (hq : q ≡ 2 [MOD 3])
    (h : middleTest p q J) : J ≡ 2 [MOD 3] := by
  have ha : p-1 ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hb : q-1 ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hc : p*q+1 ≡ 2 [MOD 3] := ((hp.mul hq).add_right 1).trans (by decide)
  have hd : p-2 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have he := ((((hq.mul_left 2).mul hb).mul hc).add
    (((hp.mul (ha.pow 2)).mul hd).mul hc)).add (((ha.mul_left 2).mul hb).mul_right J)
  have hv := (he.dvd_iff (dvd_refl _)).mp (h 0 (one_dvd _) (one_dvd _) (one_dvd _))
  rw [Nat.ModEq]
  norm_num at hv
  omega
