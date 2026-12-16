import HighMean5
namespace FourSquareRefinement.High
open Finset Moment Boxes Window
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

theorem sum_blocks (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 80≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^64)
    (hm : 1<M) (hkm : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hs : S⊆Boxes.box 0 K) (k : ℝ) (hk' : 0≤k) :
    k*(∑ e∈S ×ˢ A.primes, Window.block A i V e) ≤
      (S.card*(A.primes.card:ℝ)+(10000+32^64)*k^64*p+k*S.card*4)*V^2 := by
  have hv₂ : p≤(fieldBox i V).card^32 := by
    rw [field_card hp hi hv,← pow_mul]
    exact hv'
  have h₁ := mean hc hp' (by omega) _ hv₂ _ _ (ratio_inj A hp hi hu hk hku hs) k hk'
  rw [field_card hp hi hv,Nat.cast_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (sum_le_sum (s:=keep A S) (fun e he =>
    from_block A hp hi hv hu (keep_sub A S he))) hk'
  have h₃ : (∑ e∈(S ×ˢ A.primes) \ keep A S, Window.block A i V e) ≤
      S.card*4*(V:ℝ)^2 := by
    apply (sum_le_card_nsmul _ _ _ (fun e _ => block_bound A i e)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss A hm hkm ha hs) (sq_nonneg _)
  have h₄ : ((keep A S).card:ℝ)≤S.card*(A.primes.card:ℝ) := by
    have hh := card_le_card (keep_sub A S)
    rw [card_product] at hh
    exact_mod_cast hh
  rw [← sum_sdiff (keep_sub A S) (f:=Window.block A i V)]
  linear_combination h₁+h₂+k*h₃+(V:ℝ)^2*h₄

theorem many (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 80≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^64) (hv₀ : 0<V)
    (hm : 1<M) (hkm : 2*K^2<M^4) (A : Supply U) (ha : ∀ q∈A.primes, M<q)
    (hl : 400000≤A.primes.card) (hP : (10000+32^64)*100000^64*p≤K^2*A.primes.card)
    {S : Finset Pair} (hS : S⊆Boxes.box 0 K) (hSz : 9999*K^2≤10000*S.card)
    (hs : ∀ z∈S, ∀ d, bounded (2*U*V) d → z+d∈Boxes.box 0 K) :
    4999*K^2≤10000*(outliers p K).card := by
  have h₁ := sum_blocks A hc hp hp' hi hu hk hku hv hv' hm hkm ha hS 100000 (by norm_num)
  have h₂ := sum_lower A hc hp hi hk hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ)≤100000 by norm_num)
  rw [← mul_assoc] at h₃
  have h₄ := le_of_mul_le_mul_right (h₃.trans h₁) (by positivity)
  have h₅ : ((10000+32^64):ℝ)*100000^64*p≤(K:ℝ)^2*A.primes.card := by exact_mod_cast hP
  have h₆ := gap_real (P:=A.primes.card) (S:=S.card) (K:=(K:ℝ)^2)
    (B:=(outliers p K).card) (by exact_mod_cast (show 0<A.primes.card by omega))
    (sq_nonneg _) (by exact_mod_cast hSz) (by linarith only [h₄,h₅]) (by exact_mod_cast hl)
  exact_mod_cast h₆


end FourSquareRefinement.High
