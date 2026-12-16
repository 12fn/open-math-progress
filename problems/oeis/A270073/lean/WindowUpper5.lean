import WindowSum5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

theorem sum_blocks (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 20≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^4)
    (hm : 1<M) (hkm : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hs : S⊆Boxes.box 0 K) (k : ℝ) (hk' : 0≤k) :
    k*(∑ e∈S ×ˢ A.primes, block A i V e) ≤
      (S.card*(A.primes.card:ℝ)+204*k^4*p+k*S.card*4)*V^2 := by
  have hv₂ : p≤(fieldBox i V).card^2 := by
    rw [field_card hp hi hv,← pow_mul]
    exact hv'
  have h₁ := mean hc hp' (by omega) _ hv₂ _ _ (ratio_inj A hp hi hu hk hku hs) k hk'
  rw [field_card hp hi hv,Nat.cast_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (sum_le_sum (s:=keep A S) (fun e he =>
    from_block A hp hi hv hu (keep_sub A S he))) hk'
  have h₃ : (∑ e∈(S ×ˢ A.primes) \ keep A S, block A i V e) ≤
      S.card*4*(V:ℝ)^2 := by
    apply (sum_le_card_nsmul _ _ _ (fun e _ => block_bound A i e)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss A hm hkm ha hs) (sq_nonneg _)
  have h₄ : ((keep A S).card:ℝ)≤S.card*(A.primes.card:ℝ) := by
    have hh := card_le_card (keep_sub A S)
    rw [card_product] at hh
    exact_mod_cast hh
  rw [← sum_sdiff (keep_sub A S) (f:=block A i V)]
  linear_combination h₁+h₂+k*h₃+(V:ℝ)^2*h₄

end FourSquareRefinement.Window
