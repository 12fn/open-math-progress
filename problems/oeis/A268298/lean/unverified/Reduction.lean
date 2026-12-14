import TvFourth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma not_power_three {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) :
    ¬ ∃ i : ℕ, 3^k*M=3^i := by
  rintro ⟨i,hi⟩
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hd : M ∣ 3^i := hi ▸ dvd_mul_left M (3^k)
  exact hM.ne' ((hc.pow_right i).eq_one_of_dvd hd)

/- Restrictions on the factors of any putative counterexample. -/
set_option maxHeartbeats 1000000 in
structure Candidate (k M : ℕ) : Prop where
  nontrivial : 1 < M
  three_free : ¬3 ∣ M
  large : 1000 < 3^k*M
  composite : ¬M.Prime
  low : 2*3^(k+1) < 5*M
  odd_low : Odd M → 3^(k+1) < M
  four_low : 4 ∣ M → 8*3^(k+1) < 5*M
  eight_low : 8 ∣ M → 4*3^(k+1) < M
  odd_factors : Odd M → closePair (3^(k+1)) M ∨ crossing (3^(k+1)) M
  least_factor : 20 ≤ M.minFac →
    (2*M < 3*3^(k+1) ∧ 3^(k+1) < M) ∨ 2*3^(k+1)*M.minFac^2 < 3*M
  dense : ∃ f g : ℕ, f*g=M ∧ 1 < f ∧ 3^(k+1)*M < 9*(min (3^(k+1)*g) f)^2
  proper : 3*3^(k+1) ≤ 2*M → cutoff (3^(k+1)) M < M/M.minFac
  no_isolated_three : 3^(k+1) ∣ M+1 → (3^(k+1))^2 ≤ M+1
  pure : ∀ p r : ℕ, p.Prime → 0 < r → M=p^r →
    p ≠ 2 ∧ 7 ≤ r ∧ 2*p^3 < 3*3^(k+1) ∧
      (20 ≤ p → ∃ b m : ℕ, r=b+2*m ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1))
  two_primes : ∀ p q : ℕ, p.Prime → q.Prime → p < q → M=p*q →
    1 ≤ k ∧ p ≠ 2 ∧ (20 ≤ p → (2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p)))
  small_left : k=0 → ∀ p r L : ℕ, p.Prime → (L=2 ∨ L=5 ∨ L=7) → M ≠ L*p^r
  large_factor : ∀ p L : ℕ, p.Prime → M=L*p → 2*p < 5*(3^(k+1)*L)
  lucas : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    (p:ℤ) ∣ reduced (p^r) (3^(k+1)) L
  no_isolated : ∀ p r L : ℕ, p.Prime → p ≠ 2 → L.Coprime p → 0 < r → M=L*p^r →
    p^r ∣ 3^(k+1)*L+1 → (p^r)^2 ≤ 3^(k+1)*L+1
  odd_factor : ∀ p s L : ℕ, p.Prime → 0 < s → M=L*p^(2*s+1) → p ≤ 3^(k+1)*L
  even_factor : ∀ p s L : ℕ, p.Prime → L.Coprime p → 0 < s → M=L*p^(2*s) →
    (∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3^(k+1)*f)) →
      (p:ℤ) ∣ central (3^(k+1)) L
  even_deep : ∀ p s L : ℕ, p.Prime → 2 ≤ s → M=L*p^(2*s) → 3^(k+1)*L < p →
    (p:ℤ)^2 ∣ central (3^(k+1)) L + p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f))

  endpoints : ∀ p r L s : ℕ, p.Prime → L.Coprime p → M=L*p^(r+2) →
    0 < s → 2*s ≤ r+3 → (p:ℤ)^s ∣ boundary p (r+2) (3^(k+1)) L
  lifted : ∀ p h i L : ℕ, p.Prime → L.Coprime p → M=L*p^(h+2*i+2) →
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L + boundary p (h+2*i+2) (3^(k+1)) L
  simple_factor : ∀ p L : ℕ, p.Prime → Odd p → L.Coprime p → M=L*p →
    (p:ℤ)^2 ∣ combined p (3^(k+1)) L
  paired_signs : ∀ f g D l : ℕ, 1 < f → 0 < g → f*g=M →
    min (3^(k+1)*g) f=D → 3^(k+1)*M=D*l → 3 ≤ D → 3*D ≤ 2*l →
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧ G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x
  three_digits : (3:ℤ)^(k+2) ∣ threeDigit k M
  odd_composite : k=0 → ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L →
    M=L*p^(2*s+1) → s=0 ∧ 3*L < p
  even_class : ∀ p s : ℕ, p.Prime → 0 < s → M=p^(2*s) →
    8 ≤ s ∧ 16389 ≤ p ∧ Odd (k+1) ∧ orderOf (3:ZMod p)=k+1 ∧ k+1 ∣ p-1 ∧
    p^s ∣ 3^(p-1)-1 ∧ ∃ b m : ℕ, 2*s=b+2*m ∧ s+6 ≤ b ∧ (s+8 ≤ b ∨ m ≤ 2) ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1)
  larger_power_factor : ∀ p q r : ℕ, p.Prime → q.Prime → q < p → 2 ≤ r → M=q*p^r →
    2 ≤ k ∧ (Even r → 2*q < 3*3^(k+1)) ∧ (Odd r → p < 8*3^(k+1))
  sigma_factor : ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L → 0 < s →
    M=L*p^(2*s+1) → 8*3^(k+1)*(L/L.minFac) ≤ p →
    2*(3^(k+1)*L) < 3*p ∧ 2*p ∣ (3^(k+1)-1)*(∑ f ∈ L.divisors, f)+2
  middle_factor : ∀ p L s : ℕ, p.Prime → 1 < L → Odd L → L < p → M=L*p^(2*s+1) →
    (p < 3^(k+1)*L ∧ L.minFac ≤ 3^(k+1)) ∨
    (s=0 ∧ 3^(k+1)*L < p ∧ 3^(k+1) < L.minFac ∧
      (256 ≤ 3^(k+1) → 2*L < p+1-3^(k+1)*L ∧ 2*(p+1-3^(k+1)*L)<5*L))
  large_even : ∀ p L : ℕ, p.Prime → Even L → M=L*p → 3^(k+1)*L<p →
    ¬4 ∣ L ∧ 2*(3^(k+1)*L)<p
  high_rough : 256 ≤ M.minFac → 2*M < 3*3^(k+1) →
    2*(M/M.minFac) < M+1-3^(k+1) ∧ 2*(M+1-3^(k+1))<5*(M/M.minFac)
  separated : ∀ f g u v D T Q : ℕ, Odd M → f*g=M → u*v=M →
    ((3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D)) → min (3^(k+1)*v) u=Q →
    256 ≤ Q → 9*Q ≤ T → 256*Q ≤ D → T < D →
    (∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x < Q) →
    2*D < 3*T ∧ 2*(D+1-T) < 5*Q ∧ (D ≤ 2*Q^2 → 2*Q < D+1-T)
  two_prime_gap : ∀ p q : ℕ, p.Prime → q.Prime → p < q → 256 ≤ p → 256 ≤ 3^(k+1) →
    M=p*q → let t := 3^(k+1)
    (t<p ∧ t*p<q ∧ 2*p < q+1-t*p ∧ 2*(q+1-t*p)<5*p) ∨
    (p<t ∧ t<q ∧ 2*t < t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨
    (q<t ∧ 2*q < p*q+1-t ∧ 2*(p*q+1-t)<5*q)
  short_odd : ∀ p : ℕ, p.Prime → M=p^5 ∨ M=p^7 → 3*3^(k+1) ≤ 2*M
  pure_size : ∀ p b m : ℕ, p.Prime → 256 ≤ p → 3 ≤ b → 0 < m →
    2*p^b < 3*3^(k+1) → 2*3^(k+1) < 3*p^b → M=p^(b+2*m) →
    let t := 3^(k+1)
    (t+2*p^(b-1)<p^b ∧ 2*p^b<2*t+5*p^(b-1)) ∨
    (p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1))
  near_cube : ∀ p s : ℕ, p.Prime → 256 ≤ p → 2 ≤ s →
    2*p^3 < 3*3^(k+1) → 2*3^(k+1) < 3*p^3 → M=p^(2*s+1) →
    let t := 3^(k+1)
    (p-1)^3<t ∧ t+2*p^2<p^3 ∧ 2*p^3<2*t+5*p^2 ∧ p ≡ 2 [MOD 3] ∧
      p-1 ∣ t+1 ∧ ¬3 ∣ k+1 ∧ p ∣ t+t/p
  grouped : k=0 → ∀ p q b r : ℕ, p.Prime → q.Prime → 5 ≤ q → 0 < b → 2 ≤ r →
    q^b < p → M ≠ q^b*p^r
  grouped_square : ∀ p q i s : ℕ, p.Prime → q.Prime → 0 < i → q^(2*i)<p →
    M=q^(2*i)*p^(2*s) → q ≤ 3^(k+1)
  middle : Odd M → ∀ p q : ℕ, p*q=M → 1 < p → p ≤ q →
    (∀ x : ℕ, x ∣ M → x < q → x ≤ p) →
    let t := 3^(k+1)
    (k=0 → q < 8*p ∧ (1152 ≤ p → q < 6*p ∧ ∃ x : ℕ, x ∣ M ∧ x<p ∧ p < 1152*x) ∧
      (6912 ≤ M.minFac → ¬p.Prime ∧ ¬q.Prime)) ∧
    (1 ≤ k → 2*q < 3*(t*p) ∧ (t*p < q ∨ ∃ x : ℕ, x ∣ M ∧ x<p ∧ p ≤ t*x)) ∧
    (1 ≤ k → 2*t^2 ≤ M.minFac → p.Prime ∨ q.Prime →
       t*p < q ∧ (256 ≤ t → 2*p < q+1-t*p ∧ 2*(q+1-t*p) < 5*p))
  triple : k=0 → ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime →
    6912 ≤ u → 6912 ≤ v → 6912 ≤ w → M ≠ u*v*w
  odd_length : Odd M → ∀ A B s : ℕ, 0 < A → 0 < B →
    (∀ x : ℕ, x.Prime → x ∣ M → A ≤ x ∧ x ≤ B) → M.primeFactorsList.length = 2*s+1 →
    (k=0 ∧ A^(s+1) < 8*B^s) ∨ (1 ≤ k ∧ 2*A^(s+1) < 3*(3^(k+1)*B^s))
  seventh : ∀ p : ℕ, p.Prime → M=p^7 → p ≡ 2 [MOD 3] ∧ 256 ≤ p ∧
    (2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1)))
  central_bounds : ∀ p q : ℕ, p*q=M → 0 < p →
    (∀ x : ℕ, x ∣ M → x < q → x ≤ p) →
    let t := 3^(k+1)
    2*q < 5*(t*p) ∧ (4 ∣ M → q < t*p) ∧ (1 ≤ k → 4 ∣ M → 8*q < 5*(t*p)) ∧
      (1 ≤ k → 8 ∣ M → 4*q < t*p)
  central_even : ∀ d R : ℕ, 2*d*R=M → 5 ≤ d → 3^(k+1)*(2*d)<R →
    (∀ x : ℕ, x ∣ M → x < R → x ≤ 2*d) →
    (∀ x : ℕ, x ∣ M → x < 2*d → x=d ∨ 2*x ≤ d) →
    Odd d ∧ 2*(3^(k+1)*(2*d)) < R ∧ 2*R < 5*(3^(k+1)*(2*d))
  twice_gap : ∀ d : ℕ, M=2*d → 1 < d → 384 ≤ d.minFac →
    3^(k+1) < d ∧ d.minFac*3^(k+1)<384*d
  double_gap : ∀ d R : ℕ, M=2*d*R → 384 ≤ 3^(k+1) → 5 ≤ d → 3^(k+1)*(2*d)<R →
    (∀ x : ℕ, x ∣ M → x < R → x ≤ 2*d) →
      ∃ x : ℕ, x ∣ M ∧ x < 2*d ∧ x ≠ d ∧ d < 192*x
  double_prime : ∀ d p : ℕ, M=2*d*p → p.Prime → 1 < d → 384 ≤ d.minFac →
    384 ≤ 3^(k+1) → p ≤ 3^(k+1)*(2*d)
  dyadic : 8 ∣ M → 8*3^(k+1) < M ∧ (16 ∣ M → 16*3^(k+1) < M)
  harmonic : ∀ p r : ℕ, p.Prime → 41 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    (p ≡ 1 [MOD 3] ∧ r=23) ∨ (p ≡ 2 [MOD 3] ∧
      (r=16 ∨ r=46 ∨ r=17 ∨ ∃ w : ℕ, r=3^w*47 ∨ r=3^w*51 ∨ r=3^w*133))
  period_one : ∀ p b m w : ℕ, p.Prime → 256 ≤ p → p ≡ 1 [MOD 3] → 3 ≤ b →
    M=p^(b+2*m) → 2*p^b < 3*3^(k+1) → 2*3^(k+1) < 3*p^b → 3^w < b →
    2*3^w < b+m ∨ (b+m=2*3^w ∧ p^b ≤ 3^(k+1) ∧ m ≠ 1)
  tight_pair : closePair (3^(k+1)) M ∨ densePair (3^(k+1)) M
  tight_cross : Odd M → closePair (3^(k+1)) M ∨ crossNine (3^(k+1)) M
  balanced : Odd M → ∀ A B n : ℕ, 18 ≤ A → A ≤ B →
    (∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) → M.primeFactorsList.length=n →
    B^(n/2) ≤ 2*A^(n/2) → A^(2-n%2) < 3*3^(k+1)
  rough_length : Odd M → ∀ A B s : ℕ, 0 < A → A ≤ B →
    (∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) → M.primeFactorsList.length ≤ 2*s+2 →
    9*B^s ≤ A^(s+1) → ∃ i j : ℕ, i+j=M.primeFactorsList.length ∧
      2*A^i < 3*(3^(k+1)*B^j) ∧ 2*(3^(k+1)*A^j) < 3*B^i
  all_lengths : ∀ L R A B : ℕ, L*R=M → (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) →
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i
  all_odd_lengths : ∀ L R A B s : ℕ, L*R=M → 0 < A → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*s+1 →
    A^(s+1) < 9*3^(k+1)*R*B^s
  block_neg : ∀ L r A B s : ℕ, M=L*2^(r+1) → Odd L → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*(s+1) →
    5*B^(s+1) ≤ 3^(k+1)*A^(s+1)*2^r → B^(s+1)*2^(r+1) < 4*(3^(k+1)*A^(s+1)) →
    A^(s+1) < 2*(2^(r+1)*(3^(k+1)*B^s))+2
  block_pos : k=0 → ∀ L A B s : ℕ, M=L*2 → Odd L → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*(s+1) →
    15 ≤ A^(s+1) → 3*B^(s+1) ≤ 4*A^(s+1) → A^(s+1) < 12*B^s+2
  dyad_prime : k=0 → ∀ p r : ℕ, p.Prime → M=p*2^r → 2^r < 24*p
  dyad_near : ∀ L r : ℕ, M=L*2^r → Odd L → 128*(3^(k+1)*L) ≤ 2^r →
    11520000 ≤ 3^(k+1)*M → nearDyad (3^(k+1)) L
  finite_bounds : ∀ p L r : ℕ, p.Prime → 0 < r → M=L*p^r →
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L
  scale_window : ∀ b D R x y : ℕ, M=R*D^2 → x*y=R → b+3 ≤ x*D →
    9*x ≤ 3^(k+1)*y → commonScale (3^(k+1)) M b D → D ≤ rateLimit (3^(k+1)*R) R
  top_classes : ∀ p r : ℕ, p.Prime → 41 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ (∃ w, r=3^(w+1)*47 ∧ (729 ≤ p → w<2)) ∨
      (p<256 ∧ ∃ w, r=3^w*51) ∨ ∃ w, r=3^w*133 ∧ (6561 ≤ p → w<4))
  top_two : ∀ p r : ℕ, p.Prime → 6561 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423)
  top_limit_bound : ∀ p r : ℕ, p.Prime → 5 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    1594323 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359)))
  far_two : ∀ p q t : ℕ, p.Prime → q.Prime → p < q → M=p*q → t=3^(k+1) → t*p+1 < q →
    ((q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)) ∧
    (t < p → (p:ℤ) ∣ ((t:ℤ)-1)*↑((t*q+1)/p : ℕ)*(q+1)-
      (t-1)*t*↑(((q+1)/p).choose t)*(t*q+1)+q*(t*q+1)*(q+1))
  odd_harmonic : ∀ p s : ℕ, p.Prime → 5 ≤ p → 2 ≤ s → M=p^(2*s+1) →
    let t := 3^(k+1)
    ¬p^(s-1) ∣ t-1 → ∃ j : ℕ, t/p+t%p=p*j ∧
      (p:ℤ) ∣ (j:ℤ)-↑(t%p)*partialH p (t%p)+↑(t/p^3)-(if t ≤ p^3 then 1 else 0)
  cube_harmonic : ∀ p s : ℕ, p.Prime → 256 ≤ p → 2 ≤ s → M=p^(2*s+1) →
    2*p^3 < 3*3^(k+1) → 2*3^(k+1) < 3*p^3 →
    let z := 3^(k+1)%p
    3 ∣ z ∧ (p:ℤ) ∣ (z:ℤ)*partialH p z+3
  endpoint_weight : ∀ b j W : ℕ, 3^(k+1)=3^(b+j) → M/M.minFac < 3^(k+1) →
    3^(k+1)+1<M → M+1 ∣ W →
    (∀ x : ℕ, x ∣ M → 1 < x → x < M → x-1 ∣ W ∧ (x ≤ 3^b ∨ 3^j ∣ W/(x-1))) →
    3^(j+1) ∣ ∑ z ∈ M.divisorsAntidiagonal, anyWeight W M (3^(k+1)) z.1 z.2
  upper_pairs : ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p<q → M=p*q →
    2*M<3*3^(k+1) → 3^(k+1)<M → pairClass p q
  square_ratio : k=0 → ∀ g : ℕ, Odd g → M=g^2 →
    500 ≤ g ∧ ∃ u v : ℕ, u.Coprime v ∧ u*v ∣ g ∧ 1<v ∧ 3*v<u ∧ u<5*v
  square_pair : k=0 → ∀ p q s : ℕ, p.Prime → q.Prime → 5 ≤ q → q<p → M=(q*p^s)^2 →
    500 ≤ q*p^s ∧ 3*q<p ∧ p<5*q
  no_prime_square : k=0 → ∀ p q : ℕ, p.Prime → q.Prime → M≠p*q^2
  between_powers : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → 5 ≤ q → q<p → p<q^2 → M≠p*q^r
  chain_counts : k=0 → ∀ L q r : ℕ, q.Prime → 0<L → Odd M → M=L*q^r →
    10616832 ≤ M → (∀ z : ℕ, z^2 ≠ M) →
    (6912 ≤ q → 3 ≤ L.divisors.card) ∧ (7962624 ≤ q → 4 ≤ L.divisors.card) ∧
      (108 ≤ q → L.divisors.card ≤ 3 → ∃ u v : ℕ, u*v=M ∧ 3*u<v ∧ v<6*u)
  repeated_prime : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → M=p*q^r → q<6912
  square_odd_power : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → 5 ≤ p → Odd r → M=p^2*q^r → q<7962624
  relative : ∀ b j W m : ℕ, k+1=b+j →
    (∀ f : ℕ, f ∣ M → 1<f → f-1 ∣ W ∧ f+1 ∣ W) →
    (∀ f g : ℕ, f*g=M →
      (3:ℤ)^m ∣ frontBlock b j W f g ∧ (3:ℤ)^m ∣ rearBlock b j W f g) →
    (3:ℤ)^(j+1+m) ∣ ∑ z ∈ M.divisorsAntidiagonal,
      (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2)
  middle_pairs : ∀ p q t : ℕ, p.Prime → q.Prime → 5 ≤ p → M=p*q → t=3^(k+1) →
    p<t → t<q → 2*t<t*p+1-q → 2*(t*p+1-q)<5*t → middleTest p q ((p*q+1)/t)
  no_five : ∀ q : ℕ, q.Prime → 5<q → M≠5*q
  no_eleven_middle : ∀ q : ℕ, q.Prime → 11<q → M=11*q → q<3^(k+1)
  seventh_digit : ∀ p : ℕ, p.Prime → M=p^7 → 2*p^5<3*3^(k+1) → 2*3^(k+1)<3*p^5 →
    9 ∣ 3*((p^7+1)/3^(k+1)) + (if p^5<3^(k+1) then p-2 else 0)
  entropy_pair : ∃ g h x y : ℕ, let P := 3*(3^k*M)
    P=g*y*(h*x) ∧ EntPair P (4*Real.log (2*P:ℝ)) g h x y
  next_prime : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    p^r+1 ∣ 3^(k+1)*L → (p^r+1 ∣ L ∨ 3^(k+1) ∣ p^r+1) →
    p^r*(p^r-1) ≤ 2*(3^(k+1)*L)
  next_three : 3^(k+1)+1 ∣ M → 3^(k+1)*(3^(k+1)-1) ≤ 2*M
  dyad_middle : k=0 → ∀ p s : ℕ, p.Prime → p%4=3 → 3 ≤ s → M=p*2^(2*s) → 3*p ≤ 2^(2*s)+1
  dyad_seven : k=0 → ∀ p s : ℕ, p.Prime → M=p*2^s → p%8≠7
  third_term : ¬IsSquare M → ∃ i j, magClose (3*(3^k*M)) i j ∧
    (j ≤ 2*i → ∃ c, magThird (3*(3^k*M)) i j c)
  dyad_even : k=0 → ∀ p s : ℕ, p.Prime → 5 ≤ p → M=p*2^(2*s) → dyEvenClass p s
  dyad_three : k=0 → ∀ p r : ℕ, p.Prime → p%8=3 → 5 ≤ p → M=p*2^r →
    5 ≤ r ∧ 2^r < 24*p ∧ 3*p ≤ 2^r+1 ∧ exactTwo (3*(p:ℤ)-1) ((r-1)/2)
  power_approx : ∀ p r : ℕ, p.Prime → 256 ≤ p → 0<r → M=p^r →
    ∃ b, 0<b ∧ b≤r ∧ pcBand (3^(k+1)) b p
  specific_middle : ∀ p q : ℕ, p.Prime → q.Prime → p<q → M=p*q →
    p=311 ∨ p=347 → 5≤k ∧ q<3^(k+1) ∧ 2*q<p*q+1-3^(k+1) ∧ 2*(p*q+1-3^(k+1))<5*q
  twins : ∀ p q : ℕ, p.Prime → q.Prime → M=p*q → q≠p+2
  above_gap : ∀ p q : ℕ, p.Prime → q.Prime → p<q → M=p*q → 256≤p → 256≤3^(k+1) →
    3^(k+1)<q → min p (3^(k+1))≤96*(Nat.dist p (3^(k+1)))^4
  below_gap : ∀ p q : ℕ, p.Prime → q.Prime → p<q → M=p*q → 256≤p →
    q<3^(k+1) → Even (k+1) → 6*p < (q-p)^2+2*(q-p)+12

set_option maxHeartbeats 1000000 in
lemma candidate_of_eq {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3^k*M)=1) :
    Candidate k M := by
  have hM0 : 0 < M := by omega
  have hnp : ¬M.Prime := by
    intro hp
    exact prime_cofactor hp (fun h => h3 (by rw [h])) k he
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have pos {L d : ℕ} (hh : M=L*d) : 0 < L := by
    by_contra! h;rw [show L=0 by omega,zero_mul] at hh;omega
  have cop {L d : ℕ} (hh : M=L*d) : ¬3 ∣ L := fun hd => h3 (hh.symm ▸ dvd_mul_of_dvd_left hd d)
  refine ⟨hM,h3,?_,hnp,?_,?_,?_,?_,fun ho => odd_crossing hM ho h3 he,
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hu
    exact not_power_three hM h3 ((checked_prefix (by positivity) hu).mp he)
  · exact lt_of_not_ge fun h => high_cofactor_gap hM h3 h he
  · intro ho
    rcases lt_trichotomy (3^(k+1)) M with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd hM h3 ho h he).elim
  · intro hd
    exact lt_of_not_ge fun h => (high_four hM0 h3 hd h).ne he
  · intro hd
    exact lt_of_not_ge fun h => (high_eight hM0 h3 hd h).ne he
  · by_contra! hn
    exact sparse hM h3 hn he
  · intro hd
    by_contra! hh
    have h := isolated_three hM0 h3 hd hh
    rw [he] at h
    exact (by decide : ¬ (1:ℤ) ≡ 0 [ZMOD 3]) h
  · intro p r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_pow_self _ hr.ne'
    rw [hx] at he
    have hr3 : 7 ≤ r := by
      by_contra! h
      interval_cases r
      · rw [pow_one] at he;exact prime_cofactor hp hp3 k he
      · exact cofactor_prime_square hp hp3 k he
      · exact cofactor_cube hp hp3 k he
      · exact cofactor_fourth hp hp3 k he
      · exact cofactor_fifth hp hp3 k he
      exact cofactor_sixth hp hp3 k he
    exact ⟨fun h => cofactor_power_two k (r-1) (by rwa [Nat.sub_add_cancel hr,← h]),
      hr3,lt_of_not_ge fun h => cofactor_cubic hp hp3 hr h he,
      fun h => (pure_window hp h (by omega : 3 ≤ r) he).2⟩
  · intro p q hp hq hpq hx
    have hp3 : p ≠ 3 := fun h => cop hx (by rw [h])
    have hq3 : q ≠ 3 := fun h => h3 (by rw [hx,h];exact dvd_mul_left _ _)
    rw [hx] at he
    have hk : 1 ≤ k := by
      by_contra! h
      rw [show k=0 by omega,pow_zero,one_mul] at he
      exact semiprime hp hq hp3 hq3 hpq he
    refine ⟨hk,?_,fun h => (semiprime_window hp hq h hpq he).2⟩
    intro h
    rw [h] at he
    have h5 : 5 ≤ q := by
      obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
      omega
    exact cofactor_twice_prime hq h5 k he
  · intro hk p r L hp hL hx
    rw [hk,pow_zero,one_mul,hx] at he
    by_cases h : p=3
    · cases r with
      | zero =>
        rw [pow_zero,mul_one] at hx
        apply hnp
        rcases hL with rfl|rfl|rfl <;> rw [hx] <;> decide
      | succ r =>
        apply h3
        rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rcases hL with rfl|hL
    · exact twice_prime_power hp h r he
    · exact small_cofactor_power hp h hL r he
  · intro p L hp hx
    exact lt_of_not_ge fun h => large_prime_gap hp (pos hx) (by rwa [← hx]) h (by rwa [← hx])
  · intro p r L hp ho hc hr hx
    exact lucas_obstruction hp ho hc (pos hx) (by rwa [← hx]) hr (by rwa [← hx])
  · intro p r L hp hp2 hc hr hx hd
    by_contra! h
    have hh := isolated_prime hp hp2 hc (pos hx) (by rwa [← hx]) hr hd h
    rw [← hx,he,Int.modEq_iff_dvd,show (2:ℤ)-1=1 by norm_num] at hh
    exact hp.not_dvd_one (by exact_mod_cast hh)
  · intro p s L hp hs hx
    exact le_of_not_gt fun h => odd_large_prime hp hs (pos hx) (cop hx) h (by rwa [← hx])
  · intro p s L hp hc hs hx hv
    exact even_general hp hc (pos hx) (by rwa [← hx]) hs hv (by rwa [← hx])
  · intro p s L hp hs hx hh
    exact deep_obstruction hp hs (pos hx) (cop hx) hh (by rwa [← hx])

  · intro p r L s hp hc hx hs hr
    exact endpoint_half hp hc (pos hx) (by rwa [← hx]) hs hr (by rwa [← hx])
  · intro p h i L hp hc hx
    exact boundary_obstruction hp hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro p L hp ho hc hx
    exact combined_obstruction hp ho hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro f g D l hf hg heq hd hp hd3 hl
    exact opposition h3 he hf hg heq hd hp hd3 hl
  · exact threeDigit_obstruction hM0 h3 he
  · intro hk p L s hp hL hl ho hx
    have hc := cop hx
    rw [hk,pow_zero,one_mul,hx] at he
    refine ⟨Classical.byContradiction fun h => odd_factor_all hp hL ho hc hl (by omega : 0 < s) he,?_⟩
    rcases lt_trichotomy p (3*L) with h|h|h
    · exact (odd_factor_close hp hL ho hc hl h s he).elim
    · have := hp.eq_one_or_self_of_dvd L (by rw [h];exact dvd_mul_left _ _)
      omega
    exact h
  · intro p s hp hs hx
    have hp3 : p ≠ 3 := by intro h;apply h3;rw [hx,h];exact dvd_pow_self _ (by omega)
    rw [hx] at he
    obtain ⟨hs8,hp',hh⟩ := even_refined_seven hp hp3 hs he
    obtain ⟨h1,h2,h3',h4⟩ := even_order hp hp3 hs he
    exact ⟨hs8,hp',h1,h2,h3',h4,hh⟩
  · intro p q r hp hq hqp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hq3 : q ≠ 3 := fun h => cop hx (by rw [h])
    rw [hx] at he
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · exact larger_power hp hq hp3 hq3 hqp r (by simpa using he)
      exact nine_larger_power hp hq hp3 hq3 hqp hr he
    have ht : 8 ≤ 3^(k+1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
      omega
    refine ⟨hk,?_,?_⟩
    · rintro ⟨s,hs⟩
      exact lt_of_not_ge fun h => mixed_even_gap hp hq hqp ht h s (by rwa [two_mul,← hs])
    · rintro ⟨s,hs⟩
      rw [hs] at he
      by_contra! h
      by_cases h2 : q=2
      · subst q
        exact odd_large_prime hp (by omega : 0 < s) (by decide : 0 < 2) (by decide) (by omega) he
      have h5 : 5 ≤ q := by have := hq.two_le;obtain ⟨w,hw⟩ := hq.odd_of_ne_two h2;omega
      exact mixed_odd_large hp hq h5 hqp h (by omega) he
  · intro p L s hp hL hl ho hs hx ht
    exact sigma_restriction hp hs hL hl ho (cop hx) ht (by rwa [← hx])
  · intro p L s hp hL ho hl hx
    have hc := cop hx
    rw [hx] at he
    rcases lt_trichotomy p (3^(k+1)*L) with h|h|h
    · exact Or.inl ⟨h,middle_odd_factor hp hL ho hc hl h he⟩
    · have := hp.eq_one_or_self_of_dvd L (by rw [h];exact dvd_mul_left _ _)
      omega
    right
    have hs : s=0 := Classical.byContradiction fun hn =>
      odd_large_prime hp (by omega : 0 < s) (by omega) hc h he
    subst s
    rw [show 2*0+1=1 by decide,pow_one] at he
    exact ⟨rfl,h,larger_minFac hp hL ho hc h he,fun ht => large_factor_window hp hL ho hc ht h he⟩
  · intro p L hp heven hx hu
    have h4 := fun h => large_even_four hp (pos hx) h (by rwa [← hx]) hu (by rwa [← hx])
    refine ⟨h4,?_⟩
    obtain ⟨d,hd⟩ := even_iff_two_dvd.mp heven
    subst L
    have hc := cop hx
    have h5 : 5 ≤ p := by
      have ht : 3 ≤ 3^(k+1) := Nat.le_of_dvd (by positivity) ht3
      have := pos hx
      have hh := Nat.mul_le_mul_right (2*d) ht
      omega
    by_cases hd : d=1
    · rw [hd,mul_one] at hx
      exact (cofactor_twice_prime hp h5 k (by rwa [← hx])).elim
    have hd5 : 5 ≤ d := by
      have hh : ¬ 2 ∣ d := fun h => h4 (mul_dvd_mul_left 2 h)
      have := pos hx
      omega
    exact lt_of_not_ge fun h => large_even_twice hp hd5 (by rwa [← hx]) hu h (by rwa [← hx])
  · intro hd hl
    exact rough_top hM h3 hd hl he
  · intro f g u v D T Q ho hf hu hc huq hq ht hd hdt hs
    exact separated_window ho h3 hf hu hc huq hq ht hd hdt hs he
  · intro p q hp hq hpq hp' ht hx
    exact semiprime_tight hp hq hpq hp' ht (by rwa [← hx])
  · intro p hp hx
    by_contra! h
    rcases hx with hx|hx <;> rw [hx] at he h h3
    · exact cofactor_fifth_top hp (by intro e;rw [e] at h3;exact h3 (by decide)) h he
    exact cofactor_seventh_top hp (by intro e;rw [e] at h3;exact h3 (by decide)) h he
  · intro p b m hp hp' hb hm hl hu hx
    exact pure_band hp hp' hb hm hl hu (by rwa [← hx])
  · intro p s hp hp' hs hl hu hx
    exact odd_near_three hp hp' hs hl hu (by rwa [← hx])
  · intro hk p q b r hp hq h5 hb hr hl hx
    rw [hk,pow_zero,one_mul,hx] at he
    exact separated_powers hp hq h5 hb hr hl he
  · intro p q i s hp hq hi hl hx
    rw [hx] at he
    exact le_of_not_gt fun ht => group_square hp hq hl hi ht he
  · intro ho p q hpq hp hl hadj
    rw [← hpq] at he h3 ho hadj ⊢
    refine ⟨?_,fun hk => central_near ho h3 hp hl hk hadj he,?_⟩
    · intro hk
      have hq := ((central_wide ho h3 hp hadj he).resolve_right (by omega)).2
      rw [hk,pow_zero,one_mul] at he
      exact ⟨hq,fun h => middle_force ho h3 h hl hadj he,fun h => middle_rough h hp hl hadj he⟩
    intro hk hd h
    have hh := central_separated hp hl hadj h hk hd he
    exact ⟨hh.1,hh.2.2⟩
  · intro hk u v w hu hv hw hu' hv' hw' hx
    rw [hk,pow_zero,one_mul,hx] at he
    exact rough_triple hu hv hw hu' hv' hw' he
  · intro ho A B s hA hB hh hlen
    exact odd_length_bound hM ho h3 hA hB hh hlen he
  · intro p hp hx
    have hp3 : p ≠ 3 := by intro h;apply h3;rw [hx,h];decide
    rw [hx] at he
    exact ⟨seventh_class hp hp3 he,seventh_restriction hp hp3 he⟩
  · intro p q hpq hp hadj
    rw [← hpq] at he h3 hadj ⊢
    exact ⟨central_ratio h3 hp hadj he,fun h => central_four h3 hp hadj h he,
      fun hk h => central_four_tight h3 hp hk hadj h he,
      fun hk h => central_eight_tight h3 hp hk hadj h he⟩
  · intro d R hx hd hl hadj hprev
    rw [← hx] at he h3 hadj hprev
    exact central_even_window h3 hd hl hadj hprev he
  · rintro d rfl hd hf
    exact twice_rough hd hf h3 he
  · rintro d R rfl hk hd hl hadj
    by_contra! h
    exact central_double h3 hk hd hl hadj
      (fun x hx hu => or_iff_not_imp_left.mpr (h x hx hu)) he
  · rintro d p rfl hp hd hf hk
    exact le_of_not_gt fun hl => central_double_prime hp hd hf hk h3 hl he
  · intro hd
    have hl : 1000 < 3^k*M := by
      by_contra! hu
      exact not_power_three hM h3 ((checked_prefix (by positivity) hu).mp he)
    exact ⟨lt_of_not_ge fun h => (high_dyadic h3 hl hd (by omega) (.inr h)).ne he,
      fun h16 => lt_of_not_ge fun h => (high_dyadic h3 hl hd h (.inl h16)).ne he⟩
  · rintro p r hp hp' hr rfl hl
    exact top_pattern hp hp' hr hl he
  · rintro p b m w hp hp' hc hb rfl hl hu hj
    by_contra! hn
    exact one_period_band hp hp' hc hb hl hu hj (by omega) (by omega) he
  · have h2 : M ≠ 2 := by intro h;exact hnp (h.symm ▸ Nat.prime_two)
    exact any_dense (by omega) h3 he
  · exact fun ho => odd_nine hM ho h3 he
  · exact fun ho _ _ _ hA hB h hn hc => balanced_length hM ho h3 hA hB h hn hc he
  · exact fun ho _ _ _ hA hB h hn hg => length_window hM ho h3 hA hB h hn hg he
  · exact fun _ _ _ _ hm h => any_length_window hM h3 hm h he
  · exact fun _ _ _ _ _ hm ha hb h hn => odd_any_length hM h3 hm ha hb h hn he
  · rintro L r A B s rfl ho hB h hn hl hu
    exact lt_of_not_ge fun hg => chain_length_neg ho h3 hB h hn hg hl hu he
  · rintro rfl L A B s rfl ho hB h hn ha hl
    exact lt_of_not_ge fun hg => chain_length_pos ho h3 hB h hn hg ha hl (by simpa using he)
  · rintro rfl p r hp rfl
    exact lt_of_not_ge fun h => prime_dyad hp h (by simpa using he)
  · rintro L r rfl ho hb hs
    exact chain_near ho (fun hd => h3 (dvd_mul_of_dvd_left hd _)) hb hs he
  · intro p L r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ hr.ne') _
    exact factor_limits hp hp3 (cop hx) hr (by rwa [← hx])
  · rintro b D R x y rfl hxy hx hy hc
    exact le_of_not_gt fun hd => scale_criterion h3 hd hxy hx hy hc he
  · rintro p r hp hp' hr rfl hl
    exact top_progressions hp hp' hr hl he
  · rintro p r hp hp' hr rfl hl
    exact top_pair hp hp' hr hl he
  · rintro p r hp hp' hr rfl hl
    by_cases h41 : 41 ≤ p
    · exact top_limit hp h41 hr hl he
    exact (brief_no_top hp hp' (by omega) hr hl he).elim
  · rintro p q t hp hq hpq rfl ht hh
    have hp3 : p ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_right _ _)
    have hq3 : q ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_left _ _)
    exact ⟨variable_cubic hp hq hp3 hq3 hpq k ht hh he,
      fun htp => variable_digit hp hq hp3 hq3 hpq k ht htp hh he⟩
  · rintro p s hp hp5 hs rfl
    dsimp only
    intro hn
    exact odd_harmonic_digit hp (by omega) (by omega) hs hn he
  · rintro p s hp hp' hs rfl hl hu
    exact odd_cube_harm hp hp' hs hl hu he
  · intro b j W ht hs hm hd hw
    exact any_top h3 ht hs hm hd hw he
  · rintro p q hp hq hp5 hpq rfl hl ht
    exact pair_upper_class hp hq hp5 hpq hl ht he
  · rintro rfl g ho rfl
    have hg : 1 < g := by by_contra! h;interval_cases g <;> simp at hM
    exact square_coprime hg ho (fun h => h3 (dvd_pow h (by decide))) (by simpa using he)
  · rintro rfl p q s hp hq hq5 hqp rfl
    exact square_blocks hp hq hq5 hqp (by simpa using he)
  · rintro rfl p q hp hq rfl
    obtain ⟨h,_⟩ := (prime_times_square hp hq).mp (by simpa using he)
    exact h3 (by rw [h];exact dvd_mul_right _ _)
  · rintro rfl p q r hp hq hq5 hqp hp2 rfl
    exact prime_between_powers hp hq hq5 hqp hp2 r (by simpa using he)
  · rintro rfl L q r hq hL ho rfl hl hn
    exact chain_center hq hL ho h3 hl hn (by simpa using he)
  · rintro rfl p q r hp hq rfl
    by_contra! h
    exact rough_prime_times_power hp hq (fun h' => h3 (by rw [h'];exact dvd_mul_right _ _)) h r
      (by simpa using he)
  · rintro rfl p q r hp hq hp5 hr rfl
    by_contra! h
    exact rough_square_times_odd hp hq hp5 h hr (by simpa using he)
  · intro b j W m hb hw hd
    exact relative_sum hM0 h3 hb hw hd he
  · rintro p q t hp hq hp5 rfl ht hpt htq hl hu
    exact rel_middle hp hq hp5 ht hpt htq hl hu he
  · rintro q hq h5 rfl
    exact five_times_prime hq h5 k he
  · rintro q hq h11 rfl
    have hne : 3^(k+1) ≠ q := fun h => h3 (dvd_mul_of_dvd_right (h ▸ ht3) _)
    exact lt_of_not_ge fun h => eleven_times_prime hq h11 (h.lt_of_ne hne) he
  · rintro p hp rfl hl hu
    exact seventh_fifth_digit hp (fun h => h3 (by rw [h];decide)) hl hu he
  · obtain ⟨i,j,h⟩ := mag_needed hM h3 he
    exact ent_from_close (by positivity) le_rfl le_rfl h
  · rintro p r L hp ho hc hr rfl
    exact sign_next_prime hp ho hc hr h3 he
  · exact sign_next_three h3 he
  · rintro rfl p s hp hp4 hs rfl
    exact le_of_not_gt fun h => dy_middle_exclusion hp hp4 hs h h3 (by simpa using he)
  · rintro rfl p s hp rfl hp8
    exact dy_all_seven hp hp8 s (by simpa using he)
  · exact tri_needed hM h3 he
  · rintro rfl p s hp hp5 rfl
    exact dy_den_class hp hp5 (by simpa using he)
  · rintro rfl p r hp hp8 hp5 rfl
    exact dy_three_all hp hp8 hp5 (by simpa using he)
  · rintro p r hp hp' hr rfl
    exact pc_band hp hp' hr he
  · rintro p q hp hq hpq rfl hs
    exact sr_below hp hq hpq hs he
  · rintro p q hp hq rfl h
    exact twin_semiprime hp hq h k he
  · rintro p q hp hq hpq rfl hp' ht htq
    exact semiprime_gap hp hq hpq hp' rfl ht htq he
  · rintro p q hp hq hpq rfl hp' ht hk
    exact semiprime_even_gap hp hq hpq hp' he ht hk

/- The remaining nonvanishing problem on the reduced set of factors. -/
def Remaining : Prop :=
  ∀ k M : ℕ, Candidate k M →
    ∑ z ∈ M.divisorsAntidiagonal, G (3^(k+1)*z.2) z.1 ≠ 0

theorem reduced_iff :
    (∀ n : ℕ, 0 < n → (a n = 1 ↔ ∃ k : ℕ, n = 3 ^ k)) ↔ Remaining := by
  constructor
  · intro h k M hc
    have hp : 0 < M := lt_trans Nat.zero_lt_one hc.nontrivial
    rw [← residual hp hc.three_free]
    exact sub_ne_zero.mpr fun he => not_power_three hc.nontrivial hc.three_free
      ((h _ (by positivity)).mp he)
  · intro h n hn
    constructor
    · intro he
      obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
      by_cases hM : M=1
      · exact ⟨k,by rw [hnM,hM,mul_one]⟩
      have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
      rw [hnM] at he
      have hc := candidate_of_eq (by omega : 1 < M) h3 he
      exact (h k M hc (by rw [← residual hM0 h3,he,sub_self])).elim
    · rintro ⟨k,rfl⟩
      exact power_three _

theorem outside_candidates {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hc : ¬Candidate k M) :
    a (3^k*M)=1 ↔ ∃ j : ℕ, 3^k*M=3^j := by
  constructor
  · intro he
    by_cases h : M=1
    · exact ⟨k,by rw [h,mul_one]⟩
    exact (hc (candidate_of_eq (by omega) h3 he)).elim
  · rintro ⟨j,hj⟩
    rw [hj]
    exact power_three _
#print axioms reduced_iff
#print axioms outside_candidates
