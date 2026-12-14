import WindowLower5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

lemma gap_real {P S B K : ℝ} (hp : 0<P) (hk : 0≤K)
    (hs : 9999*K≤10000*S)
    (hh : 100000*((S-2*B)*P) ≤ S*P+K*P+100000*S*4) (hl : 400000≤P) :
    4999*K≤10000*B := by
  have ht : S≤S*P/400000 := by
    have he : 0≤S := by linarith
    nlinarith
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_le_mul_of_nonneg_right hs hp.le]

variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]

theorem many (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 20≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^4) (hv₀ : 0<V)
    (hm : 1<M) (hkm : 2*K^2<M^4) (A : Supply U) (ha : ∀ q∈A.primes, M<q)
    (hl : 400000≤A.primes.card) (hP : 204*100000^4*p≤K^2*A.primes.card)
    {S : Finset Pair} (hS : S⊆Boxes.box 0 K) (hSz : 9999*K^2≤10000*S.card)
    (hs : ∀ z∈S, ∀ d, bounded (2*U*V) d → z+d∈Boxes.box 0 K) :
    4999*K^2≤10000*(outliers p K).card := by
  have h₁ := sum_blocks A hc hp hp' hi hu hk hku hv hv' hm hkm ha hS 100000 (by norm_num)
  have h₂ := sum_lower A hc hp hi hk hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ)≤100000 by norm_num)
  rw [← mul_assoc] at h₃
  have h₄ := le_of_mul_le_mul_right (h₃.trans h₁) (by positivity)
  have h₅ : (204:ℝ)*100000^4*p≤(K:ℝ)^2*A.primes.card := by exact_mod_cast hP
  have h₆ := gap_real (P:=A.primes.card) (S:=S.card) (K:=(K:ℝ)^2)
    (B:=(outliers p K).card) (by exact_mod_cast (show 0<A.primes.card by omega))
    (sq_nonneg _) (by exact_mod_cast hSz) (by linarith only [h₄,h₅]) (by exact_mod_cast hl)
  exact_mod_cast h₆

end FourSquareRefinement.Window
