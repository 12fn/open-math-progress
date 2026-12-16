import normalize
namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w N M E C D g d a b : ℕ}

theorem quotient_gap {x : ℕ} (hc : C ≤ 2^L) (he : E ≤ 2^L)
    (hg : 16*D+L+1 ≤ g) (hx : (2^g-C)*x = 2^(g+M)-E) :
    Gap D x (2^M) ∧ 2^M ≤ 2*x := by
  have h1 : 2^L ≤ 2^(16*D+L) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  rw [pow_succ] at h2
  have h3 : 2^(16*D)*2^L ≤ 2^g-C := by rw [← pow_add]; omega
  have h4 : C ≤ 2^g := by omega
  have h5 : E ≤ 2^g*2^M := (show E ≤ 2^g by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [pow_add] at hx
  have h6 := Nat.sub_add_cancel h5
  have h7 : E ≤ 2^L*2^M := he.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h8 := Nat.mul_le_mul_right (2^M) hc
  have h9 : (2^g-C)*2^M = 2^g*2^M-C*2^M := Nat.sub_mul _ _ _
  have h10 := Nat.mul_le_mul_right (2^M) h4
  have aux {y : ℕ} (hy : (2^g-C)*y ≤ 2^L*2^M) : 2^(16*D)*y ≤ 2^M := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^L)
    rw [← mul_assoc,mul_comm (2^L)]
    exact (Nat.mul_le_mul_right y h3).trans hy
  refine ⟨⟨aux (by rw [Nat.mul_sub]; omega),aux (by rw [Nat.mul_sub]; omega)⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^g)
  have hu := Nat.mul_le_mul_right x (Nat.sub_le (2^g) C)
  rw [mul_left_comm]
  have h11 := Nat.mul_le_mul_right (2^M) h2
  rw [mul_right_comm] at h11
  have := Nat.le_mul_of_pos_right (2^g) (by positivity : 0 < 2^M)
  omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem log_sixtyfour {l : ℕ} (hl : 1024 ≤ l) : (l+1)^64 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 1024*(l+1+1) ≤ 1025*(l+1)) 64
    rw [mul_pow 1024,mul_pow 1025] at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1024^64)
    refine h.trans ((Nat.mul_le_mul (by decide : 1025^64 ≤ 1024^64*2) ih).trans_eq ?_)
    rw [pow_succ 2 l]; ring

structure Large (n L : ℕ) : Prop where
  lo : 1024 ≤ L
  high : L^64 ≤ n
  up : n ≤ 2^L

theorem Large.parts (h : Large n L) :
    0 < n ∧ n.factorization 2 ≤ L ∧ n ≤ shift n + L ∧ shift n ≤ n ∧ rest n ≤ 2^L := by
  have h1 := h.lo
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h.high
  have h2 := factor_bound hn Nat.prime_two h.up
  exact ⟨hn,h2,by unfold shift; omega,Nat.sub_le _ _,(rest_le _).trans h.up⟩

theorem Large.lower (h : Large n L) {i : ℕ} (hi : i ≤ 63) : 1024*L^i ≤ n := by
  exact (Nat.mul_le_mul h.lo (Nat.pow_le_pow_right (by have := h.lo; omega) hi)).trans
    (by rw [← pow_succ']; exact h.high)

theorem Large.first (h : Large n L) : 1024*L ≤ n := by simpa using h.lower (by decide : 1 ≤ 63)

theorem cost_upper (hl : 1024 ≤ L) (b : ℕ) :
    16*cost (2560*L) b L ≤ L^24*b := by
  have h1 := Nat.pow_le_pow_left hl 15
  have h2 : 16*(2^131*2560) ≤ L^15 := (by decide : 16*(2^131*2560) ≤ 1024^15).trans h1
  unfold cost
  nlinarith only [Nat.mul_le_mul_right (L^9*b) h2]

theorem Large.g_bound (h : Large n L) (hd : d ≤ L) (hg : shift n = g*d) :
    16*cost (2560*L) 3 L+L+1 ≤ g := by
  have hl := h.lo
  have h1 := h.lower (by decide : 25 ≤ 63)
  have h2 := h.parts.2.2.1
  have h3 := Nat.mul_le_mul_left g hd
  have h4 := Nat.mul_le_mul_right L (cost_upper hl 3)
  have h5 : L^2 ≤ L^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  nlinarith only [h1,h2,h3,h4,h5,h6,hg]

theorem pure_impossible (hp : p.Prime) (hp2 : p ≠ 2) (ha : p ≤ 2^(2560*L))
    (hl : 1024 ≤ L) (hv : v ≤ 2^L) (hm : M ≤ 2^L)
    (hd : 16*cost (2560*L) 3 L + L + 1 ≤ M)
    (hx : Gap (cost (2560*L) 3 L) (p^v) (2^M)) (hlo : 2^M ≤ 2*p^v) : False := by
  have hu : M ≤ 1+2560*L*v := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_mul 2 (2560*L),pow_one]
    exact hlo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  have hv' : 0 < v := by by_contra! hh; rw [show v = 0 by omega,mul_zero] at hu; omega
  obtain ⟨q,hq,hq2,hpq,hq'⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
    by_cases h : p = 3
    · exact ⟨5,by decide,by decide,by omega,by decide⟩
    exact ⟨3,by decide,by decide,h,by decide⟩
  apply pair_gap (w := 0) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L) (by decide : 0 < 3)
    hq' hv' (by omega) hm hv (by nlinarith) (by simp) (by omega)
  simpa using hx

theorem exception_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : p ≤ 2^(2560*L)) (hv : v ≤ 2^L)
    (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (he : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) : False := by
  obtain ⟨g,C,d,j,hd',hdL,hN,hE,_,hj,hj'⟩ :=
    exception_power hp hq hq2 h.up hr hpow he hd
  have hG := h.g_bound hdL hN
  have h2 : 2*g ≤ shift n := by rw [hN,mul_comm 2]; exact Nat.mul_le_mul_left g hd'
  have he' := h.parts.2.2.2.2
  have hc := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (hE.symm.trans_le he')
  let M := shift n - g
  have hm : g+M = shift n := Nat.add_sub_of_le (by omega)
  have hm' : M ≤ 2^L := (Nat.sub_le _ _).trans (h.parts.2.2.2.1.trans h.up)
  obtain ⟨hgap,hq'⟩ := quotient_gap (M := M) hc he' hG (by rw [hm]; exact hj' :
    (2^g-C)*p^j = 2^(g+M)-rest n)
  exact pure_impossible hp hp2 ha h.lo (hj.trans hv) hm' (by omega) hgap hq'

#print axioms exception_impossible
end PrimeCollision.PairGrid
