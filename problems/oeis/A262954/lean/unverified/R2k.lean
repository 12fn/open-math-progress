import R2j
open OMA.S_oeis_a262954
namespace A262954

namespace DivSum

theorem rec_dbl {p m : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1) (c : ℕ) :
    sigma c (p*(p*m)) + chi c p * sigma c m = (1+chi c p)*sigma c (p*m) := by
  have ha : (p*m)%2=1 := by rw [Nat.mul_mod,ho,hm]
  simpa only [if_pos (dvd_mul_right p m),Nat.mul_div_cancel_left _ hp.pos]
    using sigma_rec hp ho ha c

theorem sigma_at_fourth {p m : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1) (c : ℕ) :
    sigma c (p^4*m) = if valid c p then
      5*sigma c m - 4*(if p ∣ m then sigma c (m/p) else 0) else sigma c m := by
  have h₁ : (p*m)%2=1 := by rw [Nat.mul_mod,ho,hm]
  have h₂ : (p*(p*m))%2=1 := by rw [Nat.mul_mod,ho,h₁]
  have ha := sigma_rec hp ho hm c
  have hb := rec_dbl hp ho hm c
  have hc := rec_dbl hp ho h₁ c
  have hd := rec_dbl hp ho h₂ c
  rw [show p^4*m = p*(p*(p*(p*m))) by ring]
  by_cases h : valid c p
  · simp only [chi,if_pos h] at *
    omega
  · simp only [chi,if_neg h] at *
    omega

theorem sigma_fourth_min {p m c : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1)
    (hc : c=1 ∨ c=2) (hs : valid c p) (hd : ¬p^2 ∣ m) :
    3*sigma c m ≤ sigma c (p^4*m) := by
  rw [sigma_at_fourth hp ho hm,if_pos hs]
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := h
    have he : ¬p ∣ q := by rw [sq] at hd; exact fun h => hd (mul_dvd_mul_left _ h)
    have hr := sigma_rec hp ho (odd_dvd hm (dvd_mul_left ..)) c
    simp only [chi,if_pos hs,if_neg he] at hr
    rw [Nat.mul_div_cancel_left _ hp.pos]
    omega
  · have := sigma_nonneg hc hm
    omega


theorem sigma_prime {p : ℕ} (hp : p.Prime) (c : ℕ) : sigma c p = 1 + chi c p := by
  unfold sigma
  rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]),Finset.sum_singleton]
  simp [chi,valid]

set_option maxRecDepth 8192 in
theorem sigma_base {r : ℕ} (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) :
    sigma 1 r = 4 := by
  have h {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h₁ : p%8=5) (h₂ : q%8=5)
      (hne : p ≠ q) : sigma 1 (p*q) = 4 := by
    have he := sigma_rec hp (by omega) (by omega : q%2=1) 1
    have hd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    rw [sigma_prime hq] at he
    norm_num [chi,valid,h₁,h₂,hd] at he
    exact he
  rcases hr with rfl|rfl|rfl|rfl
  · exact h (p := 5) (q := 709) (by norm_num) (by norm_num) rfl rfl (by norm_num)
  · exact h (p := 5) (q := 3461) (by norm_num) (by norm_num) rfl rfl (by norm_num)
  · have he := rec_dbl (p := 3) (m := 5*1933) (by norm_num) rfl rfl 1
    change sigma 1 (3*(3*(5*1933))) = 4
    rw [h (p := 5) (q := 1933) (by norm_num) (by norm_num) rfl rfl (by norm_num)] at he
    rw [show chi 1 3 = -1 by decide] at he
    rw [show (1:ℤ) + -1=0 by decide,zero_mul,neg_one_mul] at he
    rw [add_neg_eq_zero] at he
    exact he
  · exact h (p := 509) (q := 797) (by norm_num) (by norm_num) rfl rfl (by norm_num)

theorem base_sq_free {r p : ℕ} (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673)
    (hp : p.Prime) (hc : valid 1 p) : ¬p^2 ∣ r := by
  have h : ∀ j : Fin 638, 1 < j.val → j.val ≠ 3 →
      ¬j.val^2 ∣ 3545 ∧ ¬j.val^2 ∣ 17305 ∧ ¬j.val^2 ∣ 86985 ∧ ¬j.val^2 ∣ 405673 := by
    decide +kernel
  have h₁ : p ≠ 3 := by rintro rfl; exact absurd hc (by decide)
  intro hd
  have h₂ := Nat.le_of_dvd (by omega : 0 < r) hd
  have h₃ : p < 638 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have := h ⟨p,h₃⟩ hp.one_lt h₁
  change ¬p^2 ∣ 3545 ∧ ¬p^2 ∣ 17305 ∧ ¬p^2 ∣ 86985 ∧ ¬p^2 ∣ 405673 at this
  rcases hr with rfl|rfl|rfl|rfl
  · exact this.1 hd
  · exact this.2.1 hd
  · exact this.2.2.1 hd
  · exact this.2.2.2 hd


theorem fourth_prime {p r : ℕ} (hp : p.Prime) (ho : p%2=1) (hr : r.Prime)
    (hr₀ : r%8=1) (hs : p%8 ≠ 7) :
    12 ≤ sigma 1 (p^4*r) + sigma 2 (p^4*r) := by
  have hv : valid 1 p ∨ valid 2 p := by simp [valid]; omega
  have h₁ : sigma 1 r = 2 := by rw [sigma_prime hr]; simp [chi,valid,hr₀]
  have h₂ : sigma 2 r = 2 := by rw [sigma_prime hr]; simp [chi,valid,hr₀]
  rw [sigma_at_fourth hp ho (by omega : r%2=1),sigma_at_fourth hp ho (by omega : r%2=1),h₁,h₂]
  by_cases hd : p ∣ r
  · have h := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    subst r
    have ha : sigma 1 1 = 1 := by simp [sigma,chi,valid]
    have hb : sigma 2 1 = 1 := by simp [sigma,chi,valid]
    rw [Nat.div_self hp.pos,ha,hb]
    norm_num [valid,hr₀]
  · simp only [if_neg hd]
    split_ifs <;> norm_num1
    tauto

theorem fourth_unit {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hs : p%8 ≠ 7) :
    6 ≤ sigma 1 (p^4*1) + sigma 2 (p^4*1) := by
  have hv : valid 1 p ∨ valid 2 p := by simp [valid]; omega
  have h₁ : sigma 1 1 = 1 := by simp [sigma,chi,valid]
  have h₂ : sigma 2 1 = 1 := by simp [sigma,chi,valid]
  rw [sigma_at_fourth hp ho (by decide : 1%2=1),sigma_at_fourth hp ho (by decide : 1%2=1),h₁,h₂]
  simp only [if_neg hp.not_dvd_one]
  split_ifs <;> norm_num
  tauto

theorem fourth_double {p r : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) (hs : valid 1 p) :
    12 ≤ sigma 1 (p^4*r) + sigma 2 (p^4*r) := by
  have hr' : r%2=1 := by omega
  have h₁ := sigma_fourth_min hp ho hr' (.inl rfl) hs (base_sq_free hr hp hs)
  rw [sigma_base hr] at h₁
  have h₂ : (p^4*r)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,ho,hr']
  have := sigma_nonneg (.inr rfl) h₂
  omega


theorem lifted_bound {p d n r x : ℕ} (hp : p.Prime) (hn : ¬GoalAt n)
    (he : 8*n+1=p^4*(8*d+1)) (hr : 8*d+1 = 8*x^4+r) (h₀ : 0<r) :
    sigma 1 (p^4*r)+sigma 2 (p^4*r) ≤ if r=1 then 4 else 8 := by
  rw [hr,mul_add,show p^4*(8*x^4) = 8*(p*x)^4 by ring] at he
  have hh := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by decide : 4 ≠ 0) p)
  have hh' := Nat.le_mul_of_pos_right (p^4) h₀
  have hx : (p*x)^4 < n := by omega
  have ha : a n ≤ 1 := by
    by_contra! h
    exact hn ⟨fun _ => by omega,fun _ => by omega⟩
  have hy : (atX n (p*x)).ncard ≤ 1 := by
    simpa using (sum_atX n {(p*x)}).trans ha
  have hu := atX_lower hx
  rw [show res n (p*x)=p^4*r by unfold res; omega] at hu
  by_cases h : r=1
  · rw [if_pos h]
    split at hu
    · rename_i ht
      let t := ((n-(p*x)^4)/8).sqrt
      have hsq : (p^2)^2=(8*t)^2+1 := by
        change n-(p*x)^4=8*t^2 at ht
        rw [h,mul_one] at he
        rw [← pow_mul,mul_pow]
        norm_num
        omega
      have hlt : 8*t < p^2 := by nlinarith
      have hle : 8*t+1 ≤ p^2 := by omega
      have hgt : 1<p^2 := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by decide) p)
      nlinarith [Nat.pow_le_pow_left hle 2]
    · omega
  · rw [if_neg h]
    split at hu <;> omega

def inertBase (p d : ℕ) :=
  p%8=7 ∨ p%8=3 ∧ (d=524 ∨ d=2164 ∨ d=14969 ∨ d=51334)

theorem must_inert {p d n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : ¬GoalAt n)
    (he : 8*n+1=p^4*(8*d+1)) (hd : d ∈ special) : inertBase p d := by
  rw [Nat.odd_iff] at ho
  unfold inertBase
  by_cases hs : p%8=7
  · exact .inl hs
  have h {r x : ℕ} (hr : 8*d+1=8*x^4+r) (hr' : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) :
      p%8=3 := by
    by_contra hc
    have h₁ := lifted_bound hp hn he hr (by omega)
    have h₂ := fourth_double hp ho hr' (by simp [valid]; omega)
    split at h₁ <;> omega
  simp only [special,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h₁ := lifted_bound (x:=0) (r:=1) hp hn he rfl (by decide)
    rw [if_pos rfl] at h₁
    have := fourth_unit hp ho hs
    omega
  · have h₁ := lifted_bound (x:=1) (r:=97) hp hn he rfl (by decide)
    have := fourth_prime (r:=97) hp ho (by norm_num) rfl hs
    split at h₁ <;> omega
  · have h₁ := lifted_bound (x:=0) (r:=3593) hp hn he rfl (by decide)
    have := fourth_prime (r:=3593) hp ho (by norm_num) rfl hs
    split at h₁ <;> omega
  · exact .inr ⟨h (x:=3) rfl (.inl rfl),by decide⟩
  · exact .inr ⟨h (x:=1) (r:=17305) rfl (by decide),by decide⟩
  · exact .inr ⟨h (x:=8) (r:=86985) rfl (by decide),by decide⟩
  · exact .inr ⟨h (x:=5) (r:=405673) rfl (by decide),by decide⟩

theorem least_sharp {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      8*n+1 = p^4*(8*d+1) := by
  rcases least_failure hn ih with h|⟨p,d,hp,ho,hd,he⟩
  · exact .inl h
  · exact .inr ⟨p,d,hp,hd,must_inert hp ho hn he hd,he⟩

end DivSum
end A262954
