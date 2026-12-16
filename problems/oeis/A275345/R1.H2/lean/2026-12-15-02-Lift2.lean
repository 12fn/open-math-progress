import SecondG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def geomLift (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.range p, X^i) - X^2 * chunk s p

variable {p : ℕ} {s t : Multiset ℕ} [Fact p.Prime]

lemma one_X_ne (p : ℕ) [Fact p.Prime] : (1-X : (ZMod p)[X]) ≠ 0 := by
  rw [← neg_sub, neg_ne_zero, ← C_1]
  exact X_sub_C_ne_zero _

lemma geomLift_red (s : Multiset ℕ) :
    red p (geomLift s p) = residual s p := by
  unfold geomLift red residual
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_sum]
  congr 1
  apply mul_right_cancel₀ (one_X_ne p)
  rw [geom_sum_mul_neg,← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos,
      sub_pow_char (p := p) _ _,one_pow]

lemma split_lift (hs : ∀ e ∈ s, e < p) :
    (1-X^p) * radix s = (1-X)^(s.sum+1) * geomLift s p -
       C (p : ℤ) * X^(p+2) * gen s.sum (slope s p) := by
  have h := slope_gen hs
  rw [radix,geomLift,pow_succ (1-X : ℤ[X])]
  rw [show (1-X : ℤ[X])^s.sum * (1-X) * ((∑ i ∈ Finset.range p, X^i)-X^2*chunk s p) =
        (1-X)^s.sum * (1-X^p) - (1-X)^(s.sum+1) * X^2 * chunk s p by
       rw [mul_sub, mul_assoc _ _ (∑ i ∈ Finset.range p, (X : ℤ[X])^i),
         mul_comm (1-X : ℤ[X]) (∑ i ∈ Finset.range p, X^i),geom_sum_mul_neg,pow_succ]; ring]
  linear_combination X^(p+2) * h - X^2 * chunk_sum s p

lemma second_lift (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J := by
  apply p_dvd_red
  unfold red
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  change red p (radix s) * red p (geomLift t p) - red p (radix t) * red p (geomLift s p) = 0
  rw [radix_chunk hs hp, radix_chunk ht (by rwa [← hd]), ← hd,
    geomLift_red, geomLift_red]
  unfold residual
  ring


lemma divided_identity {J : ℤ[X]} (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p)
    (hJ : radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J) :
    (1-X^p) * J = X^(p+2) *
      (gen t.sum (slope t p) * geomLift s p - gen s.sum (slope s p) * geomLift t p) := by
  have hh := split_lift hs
  rw [show (1-X : ℤ[X])^(s.sum+1) = (1-X)^(t.sum+1) by rw [hd]] at hh
  apply mul_left_cancel₀ (C_ne_zero.mpr (show (p : ℤ) ≠ 0 by
    exact_mod_cast (Fact.out : p.Prime).ne_zero))
  linear_combination geomLift t p * hh - geomLift s p * split_lift ht - (1-X^p) * hJ

lemma div_identity_red {J : ℤ[X]} (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hJ : radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J) :
    (1-X)^p * red p J = (1-X)^(s.sum+1-p) * (X^(p+2) *
      (red p (secondBlock t p) * residual s p - red p (secondBlock s p) * residual t p)) := by
  have hh := congrArg (red p) (divided_identity hd hs ht hJ)
  have h1 := slope_block hs hp
  have h2 := slope_block ht (by rwa [← hd])
  have h3 := geomLift_red (p := p) s
  have h4 := geomLift_red (p := p) t
  rw [← hd] at h2 hh
  rw [sub_pow_char (p := p) _ _,one_pow]
  unfold red at hh h1 h2 h3 h4 ⊢
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
    map_X,h1,h2,h3,h4] at hh
  rw [hh]; ring


lemma block_cancel {p : ℕ} [Fact p.Prime] {J : ℤ[X]} {H : (ZMod p)[X]} {k : ℕ}
    (he : (1-X)^p * red p J = (1-X)^k * (X^(p+2) * H))
    (hj : (1-X)^k ∣ red p J) : (1-X)^p ∣ H := by
  obtain ⟨K,hK⟩ := hj
  rw [hK,mul_left_comm] at he
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := p+2)).dvd_of_dvd_mul_left
  exact ⟨K,(mul_left_cancel₀ (pow_ne_zero k (one_X_ne p)) he).symm⟩

lemma block_cross {p : ℕ} [Fact p.Prime] {A B C D : (ZMod p)[X]}
    (he : (1-X)^p ∣ B * ((1-X)^(p-1)-X^2*C) - A * ((1-X)^(p-1)-X^2*D)) :
    (1-X)^(p-1) ∣ A * D - B * C := by
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := 2)).dvd_of_dvd_mul_left
  obtain ⟨H,hH⟩ := (pow_dvd_pow (1-X) (Nat.sub_le p 1)).trans he
  refine ⟨H - B + A,?_⟩
  linear_combination hH

lemma MatchAt.second_test {u : ℝ} (h : MatchAt s t u)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hq : (p : ℤ) ∣ (minpoly ℤ u).eval 1) :
    (1-X)^(p-1) ∣ red p (secondBlock s p) * red p (chunk t p) -
      red p (secondBlock t p) * red p (chunk s p) := by
  obtain ⟨J,hJ⟩ := second_lift h.hd hs ht hp
  have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hs hp]; exact dvd_mul_right _ _
  have hh := ramified_factor h.left_dvd (once_radix hpos hd) hq hf
  have hj : (1-X)^(s.sum+1-p) ∣ red p J :=
    hh.trans (Polynomial.map_dvd _ (h.lift_dvd hJ))
  exact block_cross (block_cancel (div_identity_red h.hd hs ht hp hJ) hj)

end
end Granvik
