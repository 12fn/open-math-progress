import FCSharp
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_div_dyadic (r : ℕ) : (3*2^r).divisors.card = 2*(r+1) := by
  rw [((by decide : Nat.Coprime 3 2).pow_right r).divisors_mul,card_map,card_attach,
    card_product,Nat.divisors_prime_pow Nat.prime_two,card_map,card_range]
  rw [show Nat.divisors 3 = {1,3} by decide];simp

lemma fc_log_dyadic (r : ℕ) : fcLog (3*2^r) ≤ 160*((r:ℝ)+1) := by
  unfold fcLog
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_mul (by norm_num)
    (by positivity),Real.log_pow]
  norm_num
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<36)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r)]

theorem dy_prime_count : ∃ A : ℝ, 0<A ∧ ∀ r : ℕ, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ a (p*2^r)=1) → (S.card:ℝ) ≤ A*((r:ℝ)+1)^2 := by
  obtain ⟨A,hA,hh⟩ := fc_sharp (by decide : 0<72)
  refine ⟨1+320*A,by positivity,?_⟩
  intro r S hs
  have h3 : ¬3 ∣ 2^r := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h0 (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 3^(0+1)*2^r ≤ 72*p ∧ a (3^0*(2^r*p))=1 := by
    obtain ⟨h1,h2⟩ := hs p hp
    have h := lt_of_not_ge (fun h => prime_dyad h1 h h2)
    exact ⟨h1,by norm_num;omega,by simpa [mul_comm] using h2⟩
  have hc := hh 0 _ h3 S h0
  dsimp only at hc
  rw [pow_one,fc_div_dyadic] at hc
  push_cast at hc
  apply hc.trans
  calc
    _ ≤ 1+A*(2*((r:ℝ)+1))*(160*(r+1:ℝ)) := by gcongr; exact fc_log_dyadic r
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) r]
