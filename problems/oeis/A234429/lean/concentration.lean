import moments
import prime_window
import fibers

open Finset OMA.S_oeis_a234429
namespace A234429
set_option maxRecDepth 4000

lemma window_facts {t p : ℕ} (hp : p∈primeWindow t) :
    p.Prime ∧ p<10^(t+5) ∧ 10^(t+5)≤1000*p ∧ p.Coprime 10 := by
  obtain ⟨hhi,hlo⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hhi
  have hlt : 10^(t+2)<p := by
    by_contra! h
    exact hlo (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
  have he : (10:ℕ)^(t+5)=1000*10^(t+2) := by
    rw [show t+5=t+2+3 by omega,pow_add]; ring
  have h10 : 10<p := by
    have : (10:ℕ)^2≤10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcop : p.Coprime 10 := hpr.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt h10) (Nat.le_of_dvd (by decide) hd))
  refine ⟨hpr,lt_of_le_of_ne hle ?_,by omega,hcop⟩
  rintro rfl
  have hdiv : (10^(t+5)) ∣ 10 := hpr.dvd_of_dvd_pow (dvd_refl _)
  have := Nat.le_of_dvd (by decide) hdiv
  omega

lemma high_filter_size (t : ℕ) (S : Finset ℕ) :
    ((primeWindow t).filter (fun p => p^2/10^(t+5)∈S)).card ≤ 1000*S.card := by
  let N := 10^(t+5)
  have hN : 0<N := by dsimp [N]; positivity
  let H := (primeWindow t).filter (fun p => p^2/N∈S)
  have h := Finset.card_le_card_of_injOn (s := H) (t := range 1000 ×ˢ S)
    (fun p => (p%1000,p^2/N)) (by
      intro p hp
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(mem_filter.mp hp).2⟩) (by
      intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      rcases le_total p q with hle | hle
      · exact high_block_inj_le p q N (window_facts (mem_filter.mp hp).1).2.2.1 hN hle h1 h2
      · exact (high_block_inj_le q p N (window_facts (mem_filter.mp hq).1).2.2.1 hN hle
          h1.symm h2.symm).symm)
  simpa only [Finset.card_product,Finset.card_range] using h

lemma low_filter_size (t : ℕ) (S : Finset ℕ) :
    ((primeWindow t).filter (fun p => p^2%10^(t+5)∈S)).card ≤ 40*S.card := by
  let N := 10^(t+5)
  have hN : 0<N := by dsimp [N]; positivity
  let H := (primeWindow t).filter (fun p => p^2%N∈S)
  have h := Finset.card_le_card_of_injOn (s := H) (t := range 20 ×ˢ (range 2 ×ˢ S))
    (fun p => (p%20,(2*p/N,p^2%N))) (by
      intro p hp
      have hlt : p<N := (window_facts (mem_filter.mp hp).1).2.1
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_product.mpr
        ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).2 (by omega)),(mem_filter.mp hp).2⟩⟩) (by
      intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg (fun z : ℕ × (ℕ×ℕ) => z.2.1) he
      have h3 := congrArg (fun z : ℕ × (ℕ×ℕ) => z.2.2) he
      rcases le_total p q with hle | hle
      · exact low_block_inj_le p q _ hle (window_facts (mem_filter.mp hp).1).2.2.2 h1 h2 h3
      · exact (low_block_inj_le q p _ hle (window_facts (mem_filter.mp hq).1).2.2.2
          h1.symm h2.symm h3.symm).symm)
  simpa only [Finset.card_product,Finset.card_range,← Nat.mul_assoc] using h

lemma good_blocks (t T : ℕ) (hT : 400000000*(t+5)^3<T^4) :
    ∃ p∈primeWindow t, p^2/10^(t+5) ∉ badBlocks (t+5) T ∧
      p^2%10^(t+5) ∉ badBlocks (t+5) T := by
  let W := primeWindow t
  let k := t+5
  let S := badBlocks k T
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  have hPop : N ≤ 100*k*W.card := prime_window_size t
  have hW : 0<W.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hPop
    omega
  by_contra h
  push Not at h
  have hsub : W ⊆ W.filter (fun p => p^2/N∈S) ∪ W.filter (fun p => p^2%N∈S) := by
    intro p hp
    by_cases hh : p^2/N∈S
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h p hp hh⟩)
  have hcount : W.card ≤ 1040*S.card := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ 1000*S.card+40*S.card := Nat.add_le_add (high_filter_size t S) (low_filter_size t S)
    _ = _ := by ring
  have hs : S.card*T^4 ≤ 3267*k^2*N := badBlocks_bound k T
  have hcontr : W.card*T^4 ≤ W.card*(400000000*k^3) := calc
    _ ≤ (1040*S.card)*T^4 := Nat.mul_le_mul_right _ hcount
    _ = 1040*(S.card*T^4) := by ring
    _ ≤ 1040*(3267*k^2*N) := Nat.mul_le_mul_left _ hs
    _ ≤ 1040*(3267*k^2*(100*k*W.card)) := by gcongr
    _ ≤ W.card*(400000000*k^3) := by ring_nf; gcongr; decide
  exact hT.not_ge (Nat.le_of_mul_le_mul_left hcontr hW)

theorem nearby_prime_square (t T : ℕ) (hT : 400000000*(t+5)^3<T^4) :
    ∃ p : ℕ, p.Prime ∧ |(digitSum (p^2):ℤ)-9*(t+5)| < T := by
  obtain ⟨p,hw,hh,hl⟩ := good_blocks t T hT
  let k := t+5
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨hp,hpN,_,_⟩ := window_facts hw
  have hlow : p^2%N<N := Nat.mod_lt _ hN
  have hhigh : p^2/N<N := (Nat.div_lt_iff_lt_mul hN).2 (by
    change p^2 < 10^(t+5)*10^(t+5)
    simpa only [sq] using Nat.pow_lt_pow_left hpN (by decide : 2≠0))
  have small {v : ℕ} (hv : v ∉ badBlocks k T) (hvN : v<N) : |centered k v| < (T:ℤ) := by
    have he : (centered k v).natAbs<T := by
      by_contra! h
      exact hv (mem_filter.mpr ⟨mem_range.mpr hvN,h⟩)
    rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hi := abs_lt.mp (small hh hhigh)
  have lo := abs_lt.mp (small hl hlow)
  have hj := decimal_join (p^2/N) (p^2%N) k hlow
  have hrep : p^2/N*10^k+p^2%N=p^2 := (Nat.div_add_mod' _ _)
  rw [hrep] at hj
  have hj' : (digitSum (p^2):ℤ)=digitSum (p^2/N)+digitSum (p^2%N) := by exact_mod_cast hj
  refine ⟨p,hp,abs_lt.mpr ?_⟩
  change -(T:ℤ) < (digitSum (p^2):ℤ)-9*k ∧ (digitSum (p^2):ℤ)-9*k<T
  unfold centered at hi lo
  dsimp only [N,k] at hj' ⊢
  omega

end A234429
