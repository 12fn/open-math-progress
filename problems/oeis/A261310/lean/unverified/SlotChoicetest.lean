import PegSlot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure ChosenSlot (b n t p q r A D : ℕ) : Prop where
  base : b ≤ t
  finish : t+D ≤ prevJump b n n
  common : CommonSlot t p q r
  small : ∀ i ∈ events b n, t < i → i ≤ t+D → ¬p*A ∣ g i
  mid : ∀ i, t < i → i ≤ t+D → ¬q^2 ∣ X i
  top : ∀ i, t < i → i ≤ t+D → ¬r^2 ∣ X i

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem pick (ht : p*(q*r) ∣ X t) (ha : A.Coprime 10) (hav : A.Coprime (q*r))
    (hn : 2*(F+G)+1 < N) (hnq : N ≤ q) (hna : N ≤ A) :
    ∃ i < N, i ∉ shadowSlots t (p*(q*r)) p A N (pegs q r F G) ∧
      i ∉ barred t (p*(q*r)) q N F ∧ i ∉ barred t (p*(q*r)) r N G := by
  obtain ⟨⟨hp,hp'⟩,⟨_,hq⟩,_,hr⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  let M := p*(q*r)
  let B := shadowSlots t M p A N (pegs q r F G)
  let Q := barred t M q N F
  let R := barred t M r N G
  have hb : B.card ≤ F+G+1 :=
    (shadow_count t _ hp.pos (hp'.mul_left ha) rfl hav hna).trans (peg_count ..)
  have hq' : Q.card ≤ F := barred_card t F hq (show M=q*(p*r) by unfold M;ring)
    (hpq.symm.mul_right hqr) hnq
  have hr' : R.card ≤ G := barred_card t G hr (show M=r*(p*q) by unfold M;ring)
    (hpr.symm.mul_right hqr.symm) (hnq.trans f.qr.le)
  have hh : ¬range N ⊆ B ∪ (Q ∪ R) := by
    intro he
    have h1 := (card_le_card he).trans (card_union_le _ _)
    have h2 := card_union_le Q R
    rw [card_range] at h1
    omega
  obtain ⟨i,hi,hj⟩ := not_subset.mp hh
  simp only [mem_union,not_or] at hj
  exact ⟨i,mem_range.mp hi,hj⟩

theorem choose_slot (hn : 2*(F+G)+1 < N) (hnq : N ≤ q) (hna : N ≤ p^k)
    (hn' : N ≤ 2^18) (hq : D ≤ F*q) (hr : D ≤ G*r) (hd : D ≤ 2^160) :
    ∃ t, ChosenSlot b n t p q r (p^k) D := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  let M := p*(q*r)
  obtain ⟨u,hu,hu',hdv⟩ := X_root b (Nat.mul_pos hp.pos (Nat.mul_pos hq1.pos hr1.pos))
    (hp'.mul_left (hq'.mul_left hr'))
  obtain ⟨j,hj,he,h1,h2⟩ := f.pick hdv (hp'.pow_left k) ((hpq.mul_right hpr).pow_left k) hn hnq hna
  let t := u+M*j
  have ht : M ∣ X t := X_add_multiple hdv j
  have h0 : b ≤ t := hu.trans (Nat.le_add_right ..)
  have hs : CommonSlot t p q r := ⟨(dvd_mul_right _ _).trans ht,
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) p).trans ht,
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) p).trans ht⟩
  have hm := f.max_lt
  have hv : M*N ≤ 2^160 := by
    have := f.pq
    have := f.qr
    exact (Nat.mul_le_mul (Nat.mul_le_mul (show p ≤ 2^47 by omega)
      (Nat.mul_le_mul (show q ≤ 2^47 by omega) hm.le)) hn').trans (by decide)
  have htime : t+D ≤ prevJump b n n := by
    have hh := Nat.mul_le_mul_left M hj
    rw [Nat.mul_succ] at hh
    have := f.duration
    change u < b+M at hu'
    unfold t
    omega
  refine ⟨t,h0,htime,hs,?_,?_,?_⟩
  · intro i hi hi' hi'' ha
    have hl := (dvd_mul_right _ _).trans ha
    have hw := f.previous_peg hs h0 hi hi' hl (by omega : i ≤ t+F*q) (by omega : i ≤ t+G*r)
    apply he
    refine mem_filter.mpr ⟨mem_range.mpr hj,_,hw,?_⟩
    change p*p^k ∣ X (t+_)
    rw [f.peg_position hs hi hi' hl]
    exact ha.trans (Nat.gcd_dvd_right _ _)
  · intro i hi hi'
    exact no_square hq' hs.2.1 hj h1 hi (by change i ≤ t+F*q;omega)
  intro i hi hi'
  exact no_square hr' hs.2.2 hj h2 hi (by change i ≤ t+G*r;omega)
end TrioCycle
end ZeroSpacing

