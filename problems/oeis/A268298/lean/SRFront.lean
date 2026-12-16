import SREdge
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 6000000 in
lemma sr_front {p q t : ℕ} (hp : p=311 ∨ p=347) (ht : t=9 ∨ t=27 ∨ t=81 ∨ t=243)
    (hq : q.Prime) (hw : 2*t*p < 3*q ∧ 2*q < 3*(t*p) ∧
    ((q+1<t*p ∧ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1)) ∨
     (t*p+1<q ∧ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)))) :
    p=311 ∧ t=243 ∧ q=64879 := by
  rcases hp with rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;>
    rcases hw with ⟨hl,hu,⟨hs,hd⟩|⟨hs,hd⟩⟩
  · have hf : q ∣ 80*71*47491 := by
      have h : (q:ℤ) ∣ (269748880:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((80*71*47491:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 47491 by norm_num)).mp h; omega
  · have hf : q ∣ 12*2089*10753 := by
      have h : (q:ℤ) ∣ (269556204:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((12*2089*10753:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2089 by norm_num)).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 10753 by norm_num)).mp h; omega
  · have hf : q ∣ 3068*261983 := by
      have h : (q:ℤ) ∣ (803763844:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((3068*261983:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 261983 by norm_num)).mp h; omega
  · have hf : q ∣ 12*1429*46861 := by
      have h : (q:ℤ) ∣ (803572428:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((12*1429*46861:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 46861 by norm_num)).mp h; omega
  · have hf : q ∣ 80*28319267 := by
      have h : (q:ℤ) ∣ (2265541360:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((80*28319267:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 28319267 by norm_num)).mp h; omega
  · have hf : q ∣ 1500*6319*239 := by
      have h : (q:ℤ) ∣ (2265361500:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((1500*6319*239:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
  · have hf : q ∣ 43804*64879 := by
      have h : (q:ℤ) ∣ (2841959716:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((43804*64879:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 64879 by norm_num)).mp h; omega
  · have hf : q ∣ 276*281*36643 := by
      have h : (q:ℤ) ∣ (2841884508:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((276*281*36643:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
  · have hf : q ∣ 8*4457*10513 := by
      have h : (q:ℤ) ∣ (374851528:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((8*4457*10513:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4457 by norm_num)).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 10513 by norm_num)).mp h; omega
  · have hf : q ∣ 12*31217629 := by
      have h : (q:ℤ) ∣ (374611548:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((12*31217629:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31217629 by norm_num)).mp h; omega
  · have hf : q ∣ 484*2310769 := by
      have h : (q:ℤ) ∣ (1118412196:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((484*2310769:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2310769 by norm_num)).mp h; omega
  · have hf : q ∣ 84*13311589 := by
      have h : (q:ℤ) ∣ (1118173476:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((84*13311589:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13311589 by norm_num)).mp h; omega
  · have hf : q ∣ 472*1483*4561 := by
      have h : (q:ℤ) ∣ (3192590536:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((472*1483*4561:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
  · have hf : q ∣ 132*313*77267 := by
      have h : (q:ℤ) ∣ (3192363372:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((132*313*77267:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 77267 by norm_num)).mp h; omega
  · have hf : q ∣ 30532*169177 := by
      have h : (q:ℤ) ∣ (5165312164:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((30532*169177:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with h|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 169177 by norm_num)).mp h; omega
  · have hf : q ∣ 2436*757*2801 := by
      have h : (q:ℤ) ∣ (5165189652:ℤ) := by exact hd
      exact_mod_cast (show (q:ℤ) ∣ ((2436*757*2801:ℕ):ℤ) by norm_num;exact h)
    simp only [hq.dvd_mul] at hf
    rcases hf with (h|h)|h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega

theorem sr_after {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hs : p=311 ∨ p=347) (he : a (3^k*(p*q))=1) : 5 ≤ k := by
  have hk := (semiprime_window hp hq (by omega) hpq he).1
  by_contra! hf
  have ht : 3^(k+1)=9 ∨ 3^(k+1)=27 ∨ 3^(k+1)=81 ∨ 3^(k+1)=243 := by
    interval_cases k <;> decide
  have hw := sr_div_cases hp hq (by omega) rfl hpq (by omega) he
  obtain ⟨rfl,ht',rfl⟩ := sr_front hs ht hq hw
  exact sr_edge (semi_lucas_check hp hq (by decide) ht'.symm hpq (by decide) he)
