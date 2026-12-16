import Vhit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma peers_jump (R : ℕ) : peers R * jump R ≤ levelR R := by
  have h : R^2 + 60*R ≤ 2^(4*(R+1)) := by
    induction R with
    | zero => decide
    | succ n ih =>
      rw [show 4*(n+1+1) = 4*(n+1)+4 by omega,pow_add]
      have := Nat.lt_two_pow_self (n:=4*(n+1))
      nlinarith
  rw [peers,jump,levelR,← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.div_le_self R 10) _) _).trans h)

lemma row_gcd_bound {m q R : ℕ} (hm : 0 < m) (hq : q.Prime) (h2 : q ≠ 2)
    (hs : Squarefree (m*q)) (h : m*q ≤ peers R * carmichael (m*q)) :
    Nat.gcd (carmichael m) (q-1) ≤ peers R := by
  apply Nat.le_of_mul_le_mul_right _ (lam_pos (Nat.pos_of_ne_zero hs.ne_zero))
  apply le_trans _ h
  rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs),lam_prime hq h2,Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (lam_le_self hm) (Nat.sub_le ..)

lemma later_row {p k R Y : ℕ} (hp : p.Prime) (hpV : levelR R < p)
    (hk : k < p^2) (he : k - carmichael k = p)
    (hY : 2*p ≤ Y) (h : k ≤ peers R*carmichael k)
    (hout : p ∉ (smoothSet Y (levelR R ^ 1000)).image gapPrime) :
    ∃ m g t : ℕ, 2 < m ∧ 0 < g ∧ g ≤ peers R ∧ jump R ≤ t ∧
      rowP m g t = p ∧ m*rowQ g t = k ∧ (rowQ g t).Prime ∧
      rowQ g t = k.primeFactors.sup id := by
  have hV := level_ge R
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hqex : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q := by
    by_contra! hh
    apply hout
    refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs,?_⟩,he⟩
    exact fun q hq => Nat.mem_primesLE.mpr ⟨hh q hq,Nat.prime_of_mem_primeFactors hq⟩
  obtain ⟨m,hm,_,q,hq,hmq,hmax,g,hg,hgd,hvq,t,_,htq,hpt⟩ :=
    row_data hV hp hpV hpk (by omega : k ≤ Y) hs he hn hqex
  have hgp := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
  have hm' : 2 < m := (mem_Icc.mp hm).1
  have hb : g ≤ peers R := by
    rw [hgd]
    apply row_gcd_bound (by omega) hq (by omega)
    · rwa [← hmq]
    · rwa [← hmq]
  have ht' : jump R ≤ t := by
    by_contra! hlt
    have h1 := (Nat.mul_lt_mul_of_pos_left hlt hgp).trans_le
      ((Nat.mul_le_mul_right _ hb).trans (peers_jump R))
    omega
  refine ⟨m,g,t,hm',hgp,hb,ht',hpt,?_⟩
  rw [rowQ,htq]
  exact ⟨hmq.symm,hq,hmax⟩
#print axioms later_row
end OMA.A277312
