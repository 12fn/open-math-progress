import Continuation117

open OMA.S_oeis_a261302
namespace Investigation
theorem chain_lower_neighbor_composite {p j x C : ℕ} (hp : 3 ≤ p)
    (hc : JumpChain p j x C) : ¬ (3*x+C-2).Prime := by
  cases hc with
  | start =>
    intro hprime
    have hdiv : 3 ∣ 3*p+2-2 := ⟨p, by omega⟩
    rcases hprime.eq_one_or_self_of_dvd 3 hdiv with he | he <;> omega
  | @jump j x C prev d hd hprev hg =>
    obtain ⟨hC,_,_⟩ := jump_chain_basic prev
    let g := Nat.gcd (x-d) (3*x+C)
    let A := x-d-g
    have hgd : g ∣ A := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
    have hgC : g ∣ C+3*d := by
      have hm := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (x-d) (3*x+C)) 3
      have hs := Nat.dvd_sub (Nat.gcd_dvd_right (x-d) (3*x+C)) hm
      simpa only [show (3*x+C)-3*(x-d) = C+3*d by omega] using hs
    have hgD : g ∣ 3*A+C+3*d+g := by
      have hm := dvd_mul_of_dvd_right hgd 3
      have he : 3*A+C+3*d+g = (3*A+(C+3*d))+g := by omega
      rw [he]
      exact dvd_add (dvd_add hm hgC) (dvd_refl g)
    have hge : 1 < g := hg
    intro hprime
    change Nat.Prime (3*A+(C+3*d+g+2)-2) at hprime
    have he : 3*A+(C+3*d+g+2)-2 = 3*A+C+3*d+g := by omega
    rw [he] at hprime
    rcases hprime.eq_one_or_self_of_dvd g hgD with he | he <;> omega

theorem candidate_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) :
    ¬ (2*a n+2*n-1).Prime := by
  obtain ⟨s,j,x,C,d,hs,hzero,hchain,hd,hprev,hx,hindex⟩ := phase_decomposition n hn
  have hc := chain_lower_neighbor_composite (by omega : 3 ≤ 2*s+1) hchain
  have he : 2*a n+2*n-1 = 3*x+C-2 := by omega
  rwa [he]

theorem zero_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) (hz : a n = 0) :
    ¬ (2*n-1).Prime := by
  simpa only [hz, Nat.mul_zero, Nat.zero_add] using candidate_lower_neighbor_composite n hn
end Investigation

open OMA.S_oeis_a261302
namespace Investigation

theorem jump_coprime_candidate (x C d : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    Nat.Coprime (Nat.gcd (x-d) (3*x+C))
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+Nat.gcd (x-d) (3*x+C)+2) := by
  let g := Nat.gcd (x-d) (3*x+C)
  let A := x-d-g
  have hgd : g ∣ A := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
  have hgC : g ∣ C+3*d := by
    have hm := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (x-d) (3*x+C)) 3
    have hs := Nat.dvd_sub (Nat.gcd_dvd_right (x-d) (3*x+C)) hm
    simpa only [show (3*x+C)-3*(x-d) = C+3*d by omega] using hs
  have hgD : g ∣ 3*A+C+3*d+g := by
    have hm := dvd_mul_of_dvd_right hgd 3
    have he : 3*A+C+3*d+g = (3*A+(C+3*d))+g := by omega
    rw [he]
    exact dvd_add (dvd_add hm hgC) (dvd_refl g)
  have hgo : Odd g := Odd.of_dvd_nat hodd (Nat.gcd_dvd_right _ _)
  exact (Nat.coprime_add_iff_right hgD).mpr hgo.coprime_two_right

theorem consecutive_jump_gcds_coprime (x C d e : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    let g := Nat.gcd (x-d) (3*x+C)
    Nat.Coprime g (Nat.gcd (x-d-g-e) (3*(x-d-g)+C+3*d+g+2)) := by
  dsimp only
  exact (jump_coprime_candidate x C d hd hodd).of_dvd_right (Nat.gcd_dvd_right _ _)
end Investigation

open OMA.S_oeis_a261302
namespace Investigation
theorem jump_chain_bad_seed_bound_sharp {p j x C : ℕ} (hc : JumpChain p j x C)
    (hp : 10000 < p) (hcomp : ¬ (3*x+C).Prime) (hbad : x < (3*x+C).minFac) :
    p ≤ 128*(2^j)^2 := by
  let R := (3*p+2).sqrt+1
  have hD : 3*p+2 ≤ R^2 := by
    have := Nat.lt_succ_sqrt' (3*p+2)
    simpa only [Nat.succ_eq_add_one] using le_of_lt this
  have hroot := Nat.sqrt_le' (3*p+2)
  have hlinear : 8*(3*p+2).sqrt+12 ≤ p := by
    by_contra h
    have ht : 100 ≤ (3*p+2).sqrt := by omega
    have hsq := sq_nonneg ((3*p+2).sqrt-50 : ℤ)
    nlinarith
  have hRbound : 4*R^2 ≤ 13*p := by dsimp [R]; nlinarith
  have hRlarge : 16 ≤ R := by nlinarith
  obtain ⟨hC,hcand,hpsum⟩ := jump_chain_basic hc
  have hxR : x ≤ R := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 3*x+C) hcomp
    nlinarith
  have hCb := jump_chain_C_bound hc R hD
  have hmul := Nat.mul_le_mul_left (2^j) (by omega : 4*(6*R+4) ≤ 25*R)
  have hpbound : 4*p ≤ 25*(2^j)*R := by nlinarith
  have hsquare : 16*p^2 ≤ 625*(2^j)^2*R^2 := by nlinarith
  have hmulR := Nat.mul_le_mul_left (625*(2^j)^2) hRbound
  have hfinal : p*p ≤ (128*(2^j)^2)*p := by nlinarith
  exact Nat.le_of_mul_le_mul_right hfinal (by omega)

theorem jump_chain_safe_of_prefix_sharp (s j x C N : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hN0 : 15001 ≤ N)
    (hN : 192*(2^j)^2 ≤ N) (hprefix : Prefix N) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x := by
  intro hcomp
  by_contra hbad
  have hbad' : x < (3*x+C).minFac := by omega
  have hpbound : 2*s+1 ≤ 10000 ∨ 2*s+1 ≤ 128*(2^j)^2 := by
    by_cases h : 2*s+1 ≤ 10000
    · exact Or.inl h
    · exact Or.inr (jump_chain_bad_seed_bound_sharp hc (by omega) hcomp hbad')
  obtain ⟨n,hn,hx,hnC⟩ := jump_chain_follows_sequence s j x C hs hz hc
  obtain ⟨_,hcand,_⟩ := jump_chain_basic hc
  have hsum : n+a n ≤ N := by rcases hpbound with h | h <;> omega
  have hD : 2*a n+2*n+1 = 3*x+C := by omega
  have hb := factor_bound_of_prefix n N hn hsum hprefix
  rw [hD,hx] at hb
  exact hbad (hb hcomp)
end Investigation


namespace Investigation
theorem jump_chain_safe_88 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 88) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x := by
  apply jump_chain_safe_of_prefix_sharp s j x C 56834708374596794164739757590979325764169099622168075336 hs hz hc
  · norm_num
  · calc
      192*(2^j)^2 ≤ 192*(2^88)^2 := by gcongr <;> omega
      _ ≤ 56834708374596794164739757590979325764169099622168075336 := by norm_num
  · exact CertifiedContinuation.verified_prefix

theorem main_iff_jumps_over_88 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      88 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x) := by
  rw [main_iff_jump_chains]
  constructor
  · intro h s j x C hs hz hc _
    exact h s j x C hs hz hc
  · intro h s j x C hs hz hc
    by_cases hj : j ≤ 88
    · exact jump_chain_safe_88 s j x C hs hz hc hj
    · exact h s j x C hs hz hc (by omega)
end Investigation
#print axioms Investigation.zero_lower_neighbor_composite
#print axioms Investigation.consecutive_jump_gcds_coprime
#print axioms Investigation.jump_chain_bad_seed_bound_sharp
#print axioms Investigation.jump_chain_safe_88
#print axioms Investigation.main_iff_jumps_over_88

open OMA.S_oeis_a261302
namespace Investigation
theorem stronger_hypothetical_composite_family (t : ℕ) :
    Nat.gcd (7613+9660*t) (22747+28980*t) = 23 ∧
    Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
    Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
    Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
    Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
    ¬ (22757+28980*t).Prime ∧ ¬ (37971+48300*t).Prime := by
  have hfirst : Nat.gcd (7613+9660*t) (22747+28980*t) = 23 := by
    rw [gcd_complement (7613+9660*t) (22747+28980*t) 92 3 (by omega)]
    rw [Nat.gcd_comm, show 7613+9660*t = 69+(82+105*t)*92 by omega,
      Nat.gcd_add_mul_right_right]
    norm_num
  have h := hypothetical_composite_family (18+23*t)
  have hrest : Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
      Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
      Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
      Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
      ¬ (22757+28980*t).Prime := by
    convert h using 1 <;> ring_nf
  refine ⟨hfirst, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2, ?_⟩
  intro hp
  have hdiv : 3 ∣ 37971+48300*t := ⟨12657+16100*t, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 3 hdiv with h | h <;> omega
end Investigation
#print axioms Investigation.stronger_hypothetical_composite_family
