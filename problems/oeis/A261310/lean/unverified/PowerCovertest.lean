import Carries
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m k M : ℕ}

theorem power_cover (n : ℕ) :
    ∃ M : ℕ, 0 < M ∧ M ≤ 4^n ∧ ∀ p k : ℕ, p.Prime → p^k ≤ n → p^k ∣ M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine ⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
      intro p k hp hk
      have : 0 < p^k := pow_pos hp.pos _
      rw [show p^k = 1 by omega]
    let m := (n+1)/2
    obtain ⟨L,hL,hu,hv⟩ := ih m (by unfold m;omega)
    have hm : m ≤ n := by unfold m;omega
    have he : n-m ≤ m := by unfold m;omega
    refine ⟨L*n.choose m,Nat.mul_pos hL (Nat.choose_pos hm),
      (Nat.mul_le_mul_right _ hu).trans (choose_half (by omega) rfl),?_⟩
    intro p k hp hk
    by_cases hl : p^k ≤ m
    · exact dvd_mul_of_dvd_left (hv p k hp hl) _
    have hd := large_carry hp hm he (lt_of_not_ge hl) hk
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ] at hk ⊢
      have hh := Nat.mul_le_mul_left (p^k) hp.two_le
      exact Nat.mul_dvd_mul (hv p k hp (by omega)) hd

noncomputable def powerEvents (b n r : ℕ) : Finset ℕ := by
  classical
  exact (events b n).filter fun i => ∃ p k : ℕ, p.Prime ∧ r < p^k ∧ p^k ∣ g i

namespace Cycle
variable (h : Cycle b n)
include h

theorem power_many (hc : ¬(X n).Prime) (hM : 2^15*M ≤ B b) (hp : 0 < M)
    (hd : ∀ x : ℕ, x.Coprime 10 → x ≤ r → x ∣ M) :
    533 ≤ (powerEvents b n r).card := by
  classical
  apply (h.outside533 hc hM hp).trans
  apply card_le_card
  intro i hi
  obtain ⟨he,hg⟩ := mem_filter.mp hi
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hg
  push Not at hg
  obtain ⟨p,k,hp,hk,hu⟩ := hg
  exact mem_filter.mpr ⟨he,p,k,hp,lt_of_not_ge (fun hl => hu
    (hd _ ((size_clean i).of_dvd_left hk) hl)),hk⟩

theorem growing_power (hc : ¬(X n).Prime) (hr : 2^(15+2*r) ≤ B b) :
    533 ≤ (powerEvents b n r).card := by
  obtain ⟨M,hM,hu,hv⟩ := power_cover r
  rw [pow_add,pow_mul] at hr
  apply h.power_many hc ((Nat.mul_le_mul_left (2^15) hu).trans hr) hM
  intro x hx hl
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  have hy : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h] at hx;exact absurd hx (by decide)
  exact hv _ _ hp ((Nat.le_of_dvd hy hk).trans hl)

end Cycle
end ZeroSpacing

