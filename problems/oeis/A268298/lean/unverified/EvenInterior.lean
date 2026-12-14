import TopBlock
open Finset OMA.S_oeis_a268298
namespace A268298

lemma third_choose_zero {p t : ℕ} (hp : p.Prime) (ht : p^2 < t) (hd : p^3 ∣ t-1) :
    (p:ℤ) ∣ (↑((t*p).choose (p^3)) : ℤ) := by
  have hp0 := hp.pos
  have h2 : 0 < p^2 := by positivity
  have h3 : p^2 < p^3 := pow_lt_pow_right₀ hp.one_lt (by decide)
  have h0 : 1 ≤ t := by omega
  have hu : p ∣ (t-1).choose (p^2) := by
    have hh := choose_front (m:=0) (b:=3) hp hd (by omega) (by omega : 1 < p^2+1)
      (by rw [Nat.add_sub_cancel];exact Nat.not_dvd_of_pos_of_lt h2 h3)
    rw [F,Nat.add_sub_cancel,pow_one] at hh
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh with h|h
    · exact ((Nat.prime_iff_prime_int.mp hp).not_dvd_one
        (dvd_neg.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))).elim
    exact_mod_cast h
  have h1 := dvd_mul_of_dvd_left hu t
  rw [← Nat.sub_add_cancel h0] at h1
  rw [Nat.add_sub_cancel,Nat.choose_mul_succ_eq,Nat.sub_add_cancel h0] at h1
  have hn : ¬ p ∣ t-p^2 := by
    intro h
    have ht' := (Nat.dvd_sub_iff_left ht.le (dvd_pow_self p (by decide : 2 ≠ 0))).mp h
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right h0 ht').mp
      ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd))
  have h2' := (hp.dvd_or_dvd h1).resolve_right hn
  have h := (choose_twodigit hp t (p^2)).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  rw [← pow_succ] at h
  exact h.dvd_iff.mpr (by exact_mod_cast h2')

lemma even_inner_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p^2 < t) (hd : p^3 ∣ t-1) :
    inner p 2 t 1 ≡ (p:ℤ)^2*(1+p) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have h2 : 0 < p^2 := by positivity
  have ht0 : 0 < t := by omega
  have h3 : p^3+1 < t*p := by nlinarith [hp.one_lt]
  have hf := F_D_mod (x:=t*p) (a:=1) (b:=3) hp (by decide) (by decide) (by simp)
    (dvd_refl (p^3)) (by positivity) (by positivity)
  have hv : G (t*p) (p^3) ≡ 0 [ZMOD (p:ℤ)^4] := by
    rw [G_F (one_lt_pow₀ hp.one_lt (by decide)) h3]
    apply hf.trans
    rw [Int.modEq_zero_iff_dvd,D,Nat.cast_pow,mul_assoc,show (p:ℤ)^4=p^3*(p:ℤ) by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (third_choose_zero hp ht hd)) _
  have h := ((G_next hp ht0 (by decide : 0 < 1) hp.one_lt).add
    (G_twodigit hp ho ht0 (by decide : 0 < 1) (by decide : 2 ≤ 2))).add hv
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,show 2-1=1 by decide,
    Nat.sub_self,Nat.sub_zero,pow_one,one_mul] at h ⊢
  apply h.trans
  have hv' : D 1 t=0 := by
    rw [D,Nat.choose_eq_zero_of_lt (by nlinarith [hp.one_lt] : 1 < t)]
    simp
  rw [hv',D,Nat.choose_one_right,Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hd
  rw [show t=1+p^3*v by omega]
  exact ⟨-((p:ℤ)*v*(1+p)),by push_cast;norm_num;ring⟩

theorem even_inner_digit {p t s : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p^2 < t)
    (hd : p^3 ∣ t-1) (hs : 2 ≤ s) :
    inner p (2*s-2) t 1 ≡ (p:ℤ)^s*(1+p) [ZMOD (p:ℤ)^(s+2)] := by
  induction s, hs using Nat.le_induction with
  | base => exact even_inner_seed hp ho ht hd
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+2 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h
#print axioms even_inner_digit
