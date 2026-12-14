import peakTwo
namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p q k K R : ℕ}

def Jump (n L K R q : ℕ) : Prop :=
  q.Prime ∧ cut n L < q ∧ q ≤ 2^(20480*L^28*K) ∧
  q^(R+1) ∣ 2^n-n ∧
  ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R

theorem find_jump (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n) :
    ∃ q : ℕ, q ≠ p ∧ q.Prime ∧ cut n L < q ∧ q ∣ 2^n-n ∧
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R := by
  classical
  by_contra! hnone
  let s := sourceSet n (cut n L)
  have hs : Supplied n (cut n L) p s (fun _ => R) := by
    refine ⟨fun k hk => ?_,?_⟩
    · obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hk).1
      exact ⟨h1,h2,hR⟩
    intro q hq hd hqA hqp
    have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hd⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hd⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    have hk' : k ∈ s := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,q,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,
        hqA,hprim⟩⟩
    exact ⟨k,hk',hnone q hqp hq hqA hd k hk hkn hprim⟩
  have hu := supplied_count h hn hp hbad hs
  rw [sum_const,smul_eq_mul] at hu
  change K = s.card at hK
  rw [← hK] at hu
  exact hu.not_ge ((show 10240*L^53*K*(K*R) = 10240*L^53*K^2*R by ring).trans_le hsmall)

theorem jump_cap (h : Large n L) (hp : p.Prime)
    (hK : 0 < K) (hR : 0 < R) (hbig : n < 10240*L^53*K^2*(R+1))
    (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2^k-k)
    (htr : ¬p^(2^n-n).factorization p ∣ (2^k-k)^R) :
    R < (2^n-n).factorization p ∧ p ≤ 2^(20480*L^28*K) := by
  let v := (2^n-n).factorization p
  have hv : R < v := lt_of_not_ge fun hle =>
    htr ((Nat.pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hpk R))
  refine ⟨hv,?_⟩
  let T := 256*L^27*K
  have hl := h.lo
  have ht : 0 < T := by unfold T; positivity
  by_contra! hh
  have hlo : 2^(80*T*L) < p := by
    rw [show 80*T*L=20480*L^28*K by unfold T; ring]; exact hh
  have hv' := hR.trans hv
  rcases lifted_power_bound h.up hk hkn hp hv' ht (Nat.lt_mul_div_succ n ht).le hlo hpk
    (Nat.ordProj_dvd _ _) with he|he
  · exact htr (he.2.trans (dvd_pow_self _ hR.ne'))
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le he)
  have h2 := Nat.mul_div_le n T
  have h3 : T ≤ n := by
    have : 80*T*L*v < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (Nat.ordProj_dvd (2^n-n) p)).trans
      (Nat.sub_le _ _)))
    exact (Nat.le_mul_of_pos_left T (by decide : 0 < 80)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans ((Nat.le_mul_of_pos_right _ hv').trans this.le))
  have h4 : T*(80*T*L*v) < 8*n := by
    apply (Nat.mul_lt_mul_of_pos_left h1 ht).trans_le
    nlinarith only [h2,h3]
  have h5 : n < 10240*L^53*K^2*v := hbig.trans_le (Nat.mul_le_mul_left _ hv)
  have h6 := Nat.mul_le_mul_right (K^2*v) (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 53 ≤ 55))
  unfold T at h4
  nlinarith only [h4,h5,h6,show 0 ≤ L^55*(K^2*v) by positivity]

theorem jump_witness (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n)
    (hbig : n < 10240*L^53*K^2*(R+1)) :
    ∃ q, q ≠ p ∧ Jump n L K R q := by
  obtain ⟨q,hqp,hq,hqA,_,k,hk,hkn,hprim,htr⟩ := find_jump h hn hp hbad hK hR hsmall
  have hK' : 0 < K := by by_contra! hh; simp [show K = 0 by omega] at hbig
  obtain ⟨hv,hq'⟩ := jump_cap h hq hK' hR hbig hk hkn hprim.2.1 htr
  exact ⟨q,hqp,hq,hqA,hq',(Nat.pow_dvd_pow q hv).trans (Nat.ordProj_dvd _ _),k,hk,hkn,hprim,htr⟩

theorem jump_pair (h : Large n L) (hn : 2^L ≤ n^2)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card) :
    n < 10240*L^53*K^2 ∨
    let R := n / (10240*L^53*K^2)
    0 < R ∧ ∃ p q, p ≠ q ∧ Jump n L K R p ∧ Jump n L K R q := by
  classical
  by_cases hs : n < 10240*L^53*K^2
  · exact Or.inl hs
  right
  have hk : 0 < K := by
    by_contra! hh
    obtain ⟨p,_,_,hpa,hd,k,hk,hkn,hprim,_⟩ := find_jump h hn Nat.prime_two hbad hK
      (by decide : 0 < 1) (by simp [show K = 0 by omega])
    have hx : k ∈ sourceSet n (cut n L) := by
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hprim.1,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,?_,hprim⟩⟩
      exact hpa
    exact (card_pos.mpr ⟨k,hx⟩).not_ge (hK ▸ hh)
  have hl := h.lo
  have hpos : 0 < 10240*L^53*K^2 := by positivity
  have hR := Nat.div_pos (not_lt.mp hs) hpos
  have h1 := Nat.mul_div_le n (10240*L^53*K^2)
  have h2 := Nat.lt_mul_div_succ n hpos
  obtain ⟨p,_,hp⟩ := jump_witness h hn Nat.prime_two hbad hK hR h1 h2
  obtain ⟨q,hqp,hq⟩ := jump_witness h hn hp.1 hbad hK hR h1 h2
  exact ⟨hR,p,q,hqp.symm,hp,hq⟩

#print axioms jump_pair
end PrimeCollision
