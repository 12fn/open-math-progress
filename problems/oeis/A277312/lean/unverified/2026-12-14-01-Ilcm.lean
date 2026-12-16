import Imoment
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def room (n : ℕ) := Real.log n - n.primeFactors.card * Real.log 2

lemma room_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    room (Nat.lcm a b) ≤ room a + room b := by
  have hp := Nat.lcm_pos ha hb
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hh := congrArg (fun n : ℕ => Real.log n) (Nat.gcd_mul_lcm a b)
  simp only [Nat.cast_mul] at hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity)] at hh
  have he : a.primeFactors.card + b.primeFactors.card ≤
      (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card := by
    rw [Nat.primeFactors_gcd ha.ne' hb.ne',← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card (union_subset
      (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hp.ne')
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hp.ne'))) _
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add,Nat.cast_add] at he'
  unfold room
  linarith only [hh,primeCard hg,mul_le_mul_of_nonneg_right he'
    (by linarith [Real.log_two_gt_d9] : 0 ≤ Real.log 2)]

lemma room_finset {S : Finset ℕ} {f : ℕ → ℕ} (hp : ∀ l ∈ S, 0 < f l) :
    0 < S.lcm f ∧ room (S.lcm f) ≤ ∑ l ∈ S, room (f l) := by
  induction S using Finset.induction_on with
  | empty => simp [room]
  | @insert a s ha ih =>
    obtain ⟨h0,h1⟩ := ih (fun p h => hp p (mem_insert_of_mem h))
    have h2 := hp a (mem_insert_self ..)
    rw [lcm_insert,sum_insert ha]
    exact ⟨Nat.lcm_pos h2 h0,(room_lcm h2 h0).trans (add_le_add_right h1 _)⟩

lemma merge_loss {k : ℕ} (hs : Squarefree k) (ho : Odd k) :
    (∑ q ∈ k.primeFactors, ((q-1).primeFactors.card:ℝ)) * Real.log 2 ≤
      (carmichael k).primeFactors.card * Real.log 2 + dropLog k := by
  have hpr (q : ℕ) (hq : q ∈ k.primeFactors) : carmichael q = q-1 := by
    apply lam_prime (Nat.prime_of_mem_primeFactors hq)
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    rw [Nat.odd_iff] at ho
    omega
  have h1 := (room_finset (S:=k.primeFactors) (f:=carmichael)
    (fun q hq => lam_pos (Nat.prime_of_mem_primeFactors hq).pos)).2
  rw [← sqfree_lcm hs] at h1
  have h2 : ∑ q ∈ k.primeFactors, room (carmichael q) ≤
      ∑ q ∈ k.primeFactors, (Real.log q - (q-1).primeFactors.card * Real.log 2) := by
    apply sum_le_sum
    intro q hq
    have hp := lam_pos (Nat.prime_of_mem_primeFactors hq).pos
    have he := Real.log_le_log (by positivity) (Nat.cast_le.mpr
      (lam_le_self (Nat.prime_of_mem_primeFactors hq).pos))
    rw [room,hpr q hq]
    rw [hpr q hq] at he
    exact sub_le_sub he le_rfl
  rw [sum_sub_distrib,← sum_mul,← Real.log_prod (fun q hq => by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hq).ne_zero),← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs] at h2
  unfold room at h1 h2
  unfold dropLog
  linarith only [h1,h2]
#print axioms merge_loss

end OMA.A277312
