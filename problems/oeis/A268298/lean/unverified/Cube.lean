import Window
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_high_transfer {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (ht : ¬p ∣ 3^(k+1)-1)
    (hn : ¬(p:ℤ)^(r+2) ∣ inner p r (3^(k+1)) 1) (i : ℕ) :
    a (3^k*p^(r+2*i+2)) ≠ 1 := by
  intro he
  have hp0 := hp.pos
  have hh := (inner_endpoint hp hp3 hp2 he).2
  apply inner_persist hp (by positivity) (by decide) (by omega) hn i
  rw [hh]
  exact (pow_dvd_pow _ (by omega : r+2+i ≤ r+2*i+2)).trans
    (Int.modEq_zero_iff_dvd.mp (F_mod hp (dvd_refl _) (by positivity)
      (one_lt_pow₀ (by decide) (by omega)) ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma small_seeds : (inner 11 1 81 1 ≠ F (11^3) 81 ∧ ¬(11:ℤ)^5 ∣ inner 11 3 81 1) ∧
    (inner 17 1 81 1 ≠ F (17^3) 81 ∧ ¬(17:ℤ)^5 ∣ inner 17 3 81 1) := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma small_odd {p s : ℕ} (hp : p.Prime) (h : p=11 ∨ p=17) (hs : 0 < s) :
    a (3^3*p^(2*s+1)) ≠ 1 := by
  have hh : inner p 1 81 1 ≠ F (p^3) 81 ∧ ¬ (p:ℤ)^5 ∣ inner p 3 81 1 := by
    rcases h with rfl|rfl
    · exact small_seeds.1
    · exact small_seeds.2
  rw [show (81 : ℕ) = 3^(3+1) by decide] at hh
  by_cases h1 : s=1
  · subst s
    intro he
    exact hh.1 (inner_endpoint (r := 1) hp (by omega) (by omega) he).2
  rw [show 2*s+1=3+2*(s-2)+2 by omega]
  exact odd_high_transfer (k := 3) (r := 3) hp (by omega) (by omega) (by rcases h with rfl|rfl <;> decide) hh.2 _

def digitTest (p t : ℕ) : Prop :=
  p ∣ t+t/p ∨ (p ∣ t-1 ∧ p ∣ ((t-1)/p)*(t+t/p)+1) ∨
    (p^2 ∣ t-1 ∧ p ∣ ((t-1)/p^2)*(t+t/p)+1)

instance (p t : ℕ) : Decidable (digitTest p t) := by unfold digitTest;infer_instance

lemma small_digits : ∀ p : Fin 20, ∀ k : Fin 7,
    p.val.Prime → 5 ≤ p.val → 4*p.val ≤ 3^(k.val+1) →
    3*3^(k.val+1) ≤ 2*p.val^3 → digitTest p.val (3^(k.val+1)) →
    k.val=3 ∧ (p.val=11 ∨ p.val=17) := by
  decide +kernel

lemma small_cubic_odd {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp20 : p < 20)
    (hs : 0 < s) (ht : 4*p ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*p^3) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  intro he
  have hk : k < 7 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 8 ≤ k+1)
    have h2 := Nat.pow_le_pow_left (by omega : p ≤ 19) 3
    omega
  have hd : digitTest p (3^(k+1)) := by
    obtain ⟨_,h⟩ := pure_odd_obstruction hp (by omega) (by omega) hs he
    rcases h with ⟨hh,_⟩ | ⟨v,hv,hv'⟩
    · exact Or.inl hh
    have hs' : s ≤ 2 := by
      by_contra! hn
      have h1 := Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ s)
      have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hv;omega)
      have h2 := Nat.le_mul_of_pos_right (p^s) hv0
      omega
    have h1 : p^s ∣ 3^(k+1)-1 ∧ p ∣ ((3^(k+1)-1)/p^s)*(3^(k+1)+3^(k+1)/p)+1 := by
      rw [hv,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
      exact ⟨dvd_mul_right _ _,hv'⟩
    right
    interval_cases s
    · left;simpa only [pow_one] using h1
    · right;exact h1
  obtain ⟨hk3,hh⟩ : k=3 ∧ (p=11 ∨ p=17) := small_digits ⟨p,hp20⟩ ⟨k,hk⟩ hp hp5 ht hu hd
  subst k
  exact small_odd hp hh hs he

theorem cofactor_cubic {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hr : 0 < r)
    (hu : 3*3^(k+1) ≤ 2*p^3) : a (3^k*p^r) ≠ 1 := by
  by_cases hp20 : 20 ≤ p
  · exact pure_cubic hp hp20 hr hu
  by_cases hp2 : p=2
  · subst p;rw [← Nat.sub_add_cancel hr];exact cofactor_power_two k _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  by_cases ht : 3^(k+1) < 4*p
  · exact prime_power_strip hp hp3 hr ht
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul]
    by_cases h : s=1
    · subst s;exact cofactor_prime_square hp hp3 k
    intro he
    obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp hp3 hp2 (by omega) he
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    have h3 := Nat.mul_le_mul_right v h2
    nlinarith [Nat.mul_le_mul_left (p^2) h1,Nat.mul_le_mul_left (p^2) hp5]
  · rw [hs]
    by_cases h : s=0
    · subst s;simpa using prime_cofactor hp hp3 k
    exact small_cubic_odd hp hp5 (by omega) (by omega) (by omega) hu
#print axioms cofactor_cubic
