import AnyDouble
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_lift_induct {A B : ℕ} (ha : 3 ∣ A) (hb : 3 ∣ B)
    (step : ∀ i : ℕ, 3^(i+1) ∣ A → 3^(i+1) ∣ B → 3^(i+2) ∣ A+B) :
    ∀ i : ℕ, 3^(i+1) ∣ A ∨ 3^(i+1) ∣ B → 3^(i+2) ∣ A+B := by
  intro i
  induction i with
  | zero => exact fun _ => step 0 ha hb
  | succ i ih =>
    intro h
    have h' := ih (h.imp ((pow_dvd_pow 3 (Nat.le_succ _)).trans ·)
      ((pow_dvd_pow 3 (Nat.le_succ _)).trans ·))
    rcases h with h|h
    · exact step (i+1) h ((Nat.dvd_add_right h).mp h')
    exact step (i+1) ((Nat.dvd_add_left h).mp h') h

lemma pair_equal_all {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hq5 : 5 ≤ q) (hpq : p≠q) (ht : t=3^(k+1)) (hl : 2*(p*q)<3*t) (hm : t+1<p*q)
    (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 1 [MOD 3]) (he : a (3^k*(p*q))=1) :
    ∀ i : ℕ, 3^(i+1) ∣ p-1 ∨ 3^(i+1) ∣ q-1 → 3^(i+2) ∣ p+q-2 := by
  have eq : p+q-2=p-1+(q-1) := by omega
  rw [eq]
  apply pair_lift_induct ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hp1.symm)
    ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hq1.symm)
  intro i ha hb
  rw [← eq,pow_succ' 3 (i+1)]
  exact pair_equal_lift hp.one_lt hq.one_lt hp1 hq1 ha hb (dvd_pow_self _ (by omega))
    ((by decide : Nat.Coprime 3 2).pow_left _)
    (pair_nine_scale hp hq hp5 hq5 hpq ht hl hm (by positivity) ha (.inl hb) he)

lemma pair_mixed_all {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hq5 : 5 ≤ q) (hpq : p≠q) (ht : t=3^(k+1)) (hl : 2*(p*q)<3*t) (hm : t+1<p*q)
    (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 2 [MOD 3])
    (hz : (p*q+1).choose t ≡ 1 [MOD 3]) (he : a (3^k*(p*q))=1) :
    ∀ i : ℕ, 3^(i+1) ∣ p-1 ∨ 3^(i+1) ∣ q+1 → 3^(i+2) ∣ p+q := by
  have eq : p+q=p-1+(q+1) := by omega
  rw [eq]
  apply pair_lift_induct ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hp1.symm)
    (by rw [Nat.ModEq] at hq1;omega)
  intro i ha hb
  have hc : 3^(i+1) ∣ p*q+1 := by
    rw [show p*q+1=(p-1)*q+(q+1) by rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left q hp.pos;omega]
    exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  rw [← eq,pow_succ' 3 (i+1)]
  exact pair_mixed_lift hp.one_lt hq.one_lt hq1 hz ha hb (dvd_pow_self _ (by omega))
    (pair_nine_scale hp hq hp5 hq5 hpq ht hl hm (by positivity) ha (.inr hc) he)
