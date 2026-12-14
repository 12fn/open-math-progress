import R6b
open OMA.S_oeis_a262954
namespace A262954
namespace Full
open Finset DivSum LastPair
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z X Y Z M N U V s t L : ℕ} {S T : Finset ℕ}

open SplitSieve (sf sf_spec sf_dvd)

def primeAt (r p : ℕ) := p.Prime ∧ p%8=r
def two7 (m : ℕ) := ∃ p q, primeAt 7 p ∧ primeAt 7 q ∧ p*q ∣ m
def mixed (m : ℕ) := ∃ p q r, primeAt 3 p ∧ primeAt 5 q ∧ primeAt 7 r ∧ p*q*r ∣ m
def four35 (m : ℕ) := ∃ p q r s, primeAt 3 p ∧ primeAt 5 q ∧
  primeAt 3 r ∧ primeAt 5 s ∧ p*q*(r*s) ∣ m

theorem split_three (hc : Coupled m) : two7 m ∨ mixed m ∨ four35 m := by
  obtain ⟨a,b,ha,hb,_,_,hd⟩ := hc
  rcases ha with ha|⟨p,q,hp,hq,h₁,h₂,rfl⟩ <;>
    rcases hb with hb|⟨r,s,hr,hs,h₃,h₄,rfl⟩
  · exact .inl ⟨a,b,ha,hb,hd⟩
  · exact .inr (.inl ⟨r,s,a,⟨hr,h₃⟩,⟨hs,h₄⟩,ha,by rwa [mul_comm]⟩)
  · exact .inr (.inl ⟨p,q,b,⟨hp,h₁⟩,⟨hq,h₂⟩,hb,hd⟩)
  exact .inr (.inr ⟨p,q,r,s,⟨hp,h₁⟩,⟨hq,h₂⟩,⟨hr,h₃⟩,⟨hs,h₄⟩,hd⟩)

theorem joined (hp : primeAt 3 p) (hq : primeAt 5 q) : Simple (p*q) :=
  .inr ⟨p,q,hp.1,hq.1,hp.2,hq.2,rfl⟩

theorem three_iff (hm : Squarefree m) : Coupled m ↔ two7 m ∨ mixed m ∨ four35 m := by
  refine ⟨split_three,?_⟩
  rintro (⟨p,q,hp,hq,hd⟩ | ⟨p,q,r,hp,hq,hr,hd⟩ | ⟨p,q,r,s,hp,hq,hr,hs,hd⟩)
  · exact couple hm (.inl hp) (.inl hq) hd
  · exact couple hm (joined hp hq) (.inl hr) hd
  exact couple hm (joined hp hq) (joined hr hs) hd

theorem coupled_iff_test : Coupled (core n x) ↔ testSet (value n x) ≠ ∅ := by
  rw [Ne,test_iff_allowed]
  refine ⟨?_,coupled_of_fail (core_mod n x) (core_sf n x)⟩
  rintro ⟨a,b,ha,_,_,_,hd⟩ h
  exact (no_seven_iff (core_mod n x)).mpr h a ((dvd_mul_right a b).trans hd)
    (simple_mod ha)

theorem three_exact : testSet (value n x) ≠ ∅ ↔
    two7 (core n x) ∨ mixed (core n x) ∨ four35 (core n x) :=
  coupled_iff_test.symm.trans (three_iff (core_sf n x))


def cls (m r : ℕ) := m.primeFactors.filter (fun p => p%8=r)

theorem mem_cls (hm : m ≠ 0) : p ∈ cls m r ↔ primeAt r p ∧ p ∣ m := by
  simp only [cls,mem_filter,Nat.mem_primeFactors,primeAt]
  tauto

theorem cls_le (hp : p ∈ cls m r) : p ≤ m := Nat.le_of_mem_primeFactors (mem_filter.mp hp).1

theorem cp_dvd (hp : primeAt a p) (hq : primeAt b q) (hh : a ≠ b) :
    p.Coprime q :=
  (Nat.coprime_primes hp.1 hq.1).mpr fun he =>
    hh (hp.2.symm.trans ((congrArg (·%8) he).trans hq.2))

theorem two_cls (hm : Squarefree m) :
    2 ≤ (cls m r).card ↔ ∃ p q, primeAt r p ∧ primeAt r q ∧ p*q ∣ m := by
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp h
    obtain ⟨hp,hd⟩ := (mem_cls hm.ne_zero).mp hp
    obtain ⟨hq,he⟩ := (mem_cls hm.ne_zero).mp hq
    exact ⟨p,q,hp,hq,((Nat.coprime_primes hp.1 hq.1).mpr hh).mul_dvd_of_dvd_of_dvd hd he⟩
  rintro ⟨p,q,hp,hq,hd⟩
  exact one_lt_card.mpr ⟨p,(mem_cls hm.ne_zero).mpr ⟨hp,(dvd_mul_right p q).trans hd⟩,
    q,(mem_cls hm.ne_zero).mpr ⟨hq,(dvd_mul_left q p).trans hd⟩,
    (Nat.coprime_primes hp.1 hq.1).mp (Nat.coprime_of_squarefree_mul
      (hm.squarefree_of_dvd hd))⟩

theorem four_cls (hm : Squarefree m) :
    four35 m ↔ 2 ≤ (cls m 3).card ∧ 2 ≤ (cls m 5).card := by
  rw [two_cls hm,two_cls hm]
  constructor
  · rintro ⟨p,q,r,s,hp,hq,hr,hs,hd⟩
    rw [mul_mul_mul_comm] at hd
    exact ⟨⟨p,r,hp,hr,(dvd_mul_right ..).trans hd⟩,⟨q,s,hq,hs,(dvd_mul_left ..).trans hd⟩⟩
  rintro ⟨⟨p,r,hp,hr,hd⟩,⟨q,s,hq,hs,he⟩⟩
  refine ⟨p,q,r,s,hp,hq,hr,hs,?_⟩
  rw [mul_mul_mul_comm]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hd he
  exact (Nat.Coprime.mul_right (cp_dvd hp hq (by decide)) (cp_dvd hp hs (by decide))).mul_left
    (Nat.Coprime.mul_right (cp_dvd hr hq (by decide)) (cp_dvd hr hs (by decide)))


theorem mixed_cls (hm : m ≠ 0) : mixed m ↔
    (cls m 3).Nonempty ∧ (cls m 5).Nonempty ∧ (cls m 7).Nonempty := by
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,hd⟩
    have ht := (dvd_mul_right (p*q) r).trans hd
    exact ⟨⟨p,(mem_cls hm).mpr ⟨hp,(dvd_mul_right p q).trans ht⟩⟩,
      ⟨q,(mem_cls hm).mpr ⟨hq,(dvd_mul_left q p).trans ht⟩⟩,
      ⟨r,(mem_cls hm).mpr ⟨hr,(dvd_mul_left r _).trans hd⟩⟩⟩
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩
  obtain ⟨hp,hd⟩ := (mem_cls hm).mp hp
  obtain ⟨hq,he⟩ := (mem_cls hm).mp hq
  obtain ⟨hr,hf⟩ := (mem_cls hm).mp hr
  exact ⟨p,q,r,hp,hq,hr,((cp_dvd hp hr (by decide)).mul_left (cp_dvd hq hr (by decide)))
    |>.mul_dvd_of_dvd_of_dvd ((cp_dvd hp hq (by decide)).mul_dvd_of_dvd_of_dvd hd he) hf⟩

theorem counts_iff (hm : Squarefree m) : Coupled m ↔
    2 ≤ (cls m 7).card ∨ ((cls m 3).Nonempty ∧ (cls m 5).Nonempty ∧ (cls m 7).Nonempty)
      ∨ (2 ≤ (cls m 3).card ∧ 2 ≤ (cls m 5).card) := by
  rw [three_iff hm,two7,← two_cls hm (r := 7),mixed_cls hm.ne_zero,four_cls hm]

end
end Full


end A262954
