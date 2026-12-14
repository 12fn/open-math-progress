import TgTable
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tg_close {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5≤p) (hpq : p<q)
    (hc : q≤6*p) (he : a (3^k*(p*q))=1) :
    20≤p ∧ 2*(p*q)<3*3^(k+1) ∧ 3^(k+1)<p*q ∧ pairClass p q := by
  have hk : 1≤k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at he
    exact semiprime hp hq (by omega) (by omega) hpq he
  have h20 : 20≤p := by
    by_contra! h
    have hm := two_prime_min hp hq hpq
    have h3 : ¬3∣p*q := fun h =>
      (by have := Nat.minFac_le_of_dvd (by decide : 1<3) h;omega)
    have ht : 3^(k+1)<p*q := by
      rcases lt_trichotomy (3^(k+1)) (p*q) with ht|ht|ht
      · exact ht
      · exact (h3 (ht ▸ dvd_pow_self 3 (by omega : k+1 ≠ 0))).elim
      · exact (high_odd (by nlinarith : 1<p*q) h3
          ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))) ht he).elim
    have hk' : k<6 := by
      by_contra! hf
      have h1 : 3^7 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : p*q ≤ 19*114 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hl : ∀ l : ℕ, l.Prime → tgBad p q k l := fun l hl =>
      semi_lucas_check hp hq hp5 rfl hpq hl he
    exact tg_table ⟨p,h⟩ hp5 hp ⟨q,by omega⟩ hpq hc hq ⟨k,hk'⟩ hk ht
      ⟨hl _ (by decide),hl _ (by decide),hl _ (by decide),hl _ (by decide),
        hl _ (by decide),hl _ (by decide),hl _ (by decide)⟩
  rcases (semiprime_window hp hq h20 hpq he).2 with ⟨h,h'⟩|⟨h,_⟩
  · exact ⟨h20,h,h',pair_upper_class hp hq hp5 hpq h h' he⟩
  have h9 : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤k+1 by omega)
  nlinarith

lemma tg_twin {p q : ℕ} (hq : q=p+2) (hc : pairClass p q) : False := by
  rcases hc with ⟨hp,hq',_⟩|⟨hp,hq',_⟩|⟨hp,_,h⟩
  · unfold Nat.ModEq at hp hq';omega
  · unfold Nat.ModEq at hp hq';omega
  unfold Nat.ModEq at hp
  have h1 : ∀ i : ℕ, 3^(i+1) ∣ p+1 := by
    intro i
    induction i with
    | zero => rw [zero_add,pow_one];omega
    | succ i ih =>
      have hh := h i (.inr ih)
      rw [show q+p=2*(p+1) by omega] at hh
      exact ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left hh
  have hh := Nat.le_of_dvd (by omega : 0<p+1) (h1 p)
  have h2 := Nat.lt_two_pow_self (n:=p+1)
  exact (not_le_of_gt h2) ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans hh)
