import Primitive
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {t q v : ℕ}

theorem small_sq (hv : v%2=1) (ha : allSplit 1 (v^2)) (hs : sigma 1 (v^2) ≤ 3)
    (h : v≠1) : v.Prime := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  have hd' : q ∣ v^2 := dvd_pow hd (by decide)
  have hm := modtwo hv 2
  have hn : v^2 ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd (v^2) q)
  have hh := sigma_powers hq (odd_dvd hv hd) (Nat.not_dvd_ordCompl hq hn) hc 1 ((v^2).factorization q)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos (ha q hq hd')] at hh
  have hk : allSplit 1 (v^2/q^((v^2).factorization q)) :=
    fun p hp hd => ha p hp (hd.trans (Nat.ordCompl_dvd _ _))
  have hk' := split_nonzero hc hk
  have h₀ := sigma_nonneg (.inl rfl) hc
  have hn' : v ≠ 0 := by omega
  have h₁ : 0 < v.factorization q := Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto)
  have h₂ : 2 ≤ (v^2).factorization q := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]; omega
  generalize he : (v^2).factorization q=k at hh h₂ hk hk' h₀ hc
  have hx : k=2 ∧ sigma 1 (v^2/q^k)=1 := by
    have hq' : (1:ℤ) ≤ sigma 1 (v^2/q^k) := by omega
    have hh' : (k:ℤ)+1 ≤ sigma 1 (v^2) := by rw [hh]; exact le_mul_of_one_le_right (by omega) hq'
    have : k=2 := by omega
    rw [this] at hh ⊢
    norm_num at hh
    omega
  have ha' := Nat.ordProj_mul_ordCompl_eq_self (v^2) q
  rw [he,card_one hc hx.2 hk,mul_one,hx.1] at ha'
  rwa [← Nat.pow_left_injective (by decide : 2 ≠ 0) ha']

theorem eight_two (he : m=8*(8*t^2)+1) (hs : mass m=8)
    (ha : allSplit 1 m) (h₂ : sigma 2 m=2) : m.Prime := by
  have hm : m%8=1 := by omega
  obtain ⟨p,v,hp,_,hv,rfl⟩ := two_shape (by omega : m%2=1) h₂
  obtain ⟨h₁,ho⟩ := two_mod hm
  by_cases hv' : v=1
  · simpa [hv'] using hp
  have hd : ¬p ∣ v^2 := fun h => hv p hp (hp.dvd_of_dvd_pow h) (.inl h₁)
  have hh := sigma_powers hp (by omega) hd (modtwo ho _) 1 1
  norm_num [s,valid,h₁] at hh
  have hs' := mass_eq hm
  have hl := (abs_le.mp (bounds hm).2.2).1
  have hq := small_sq ho (fun r hr hd => ha r hr (hd.trans (dvd_mul_left ..))) (by omega) hv'
  have hu := ha v hq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..))
  have hw := hv v hq (dvd_refl _)
  have hq5 : v%8=5 := hu.resolve_left (fun h => hw (.inl h))
  exact (no_double hp h₁ hq hq5 he hs h₂).elim
end A262954.Twist
