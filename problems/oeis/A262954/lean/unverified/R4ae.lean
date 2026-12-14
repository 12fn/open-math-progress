import R4ad
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

def rightSet (n p : ℕ) := (Ioc p ((8*n+1)/p)).filter fun b =>
  Squarefree b ∧ b.primeFactors ⊆ pool p (8*n+1)

theorem right_mem (hp : 0 < p) : b ∈ rightSet n p ↔
    p < b ∧ p*b ≤ 8*n+1 ∧ Squarefree b ∧ b.primeFactors ⊆ pool p (8*n+1) := by
  rw [rightSet,mem_filter,mem_Ioc,Nat.le_div_iff_mul_le hp,mul_comm b]
  tauto

theorem small_mem : p ∈ smallPool n Z ↔ p ∈ pool Z (8*n+1) ∧ p*p ≤ 8*n+1 := by
  simp only [smallPool,mem_filter,Nat.le_sqrt]

theorem right_ne (hb : b ∈ rightSet n p) : p ∉ b.primeFactors := by
  intro h
  exact (lt_irrefl p) (mem_pool.mp ((mem_filter.mp hb).2.2 h)).2.2.2

theorem prod_id (hb : b ∈ rightSet n p) :
    modulus (insert p b.primeFactors) = p*b := by
  rw [modulus,prod_insert (right_ne hb),Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1]

theorem right_coprime (hp : p.Prime) (hb : b ∈ rightSet n p) : p.Coprime b :=
  hp.coprime_iff_not_dvd.mpr fun h => right_ne hb
    (Nat.mem_primeFactors.mpr ⟨hp,h,(mem_filter.mp hb).2.1.ne_zero⟩)

theorem pair_insert (hp : p ∈ smallPool n Z) (hb : b ∈ rightSet n p) :
    insert p b.primeFactors ∈ pairSet n Z := by
  have ht := (small_mem.mp hp).1
  obtain ⟨hpr,_,_,hz⟩ := mem_pool.mp ht
  obtain ⟨hl,hu,he,hs⟩ := (right_mem hpr.pos).mp hb
  refine pair_mem.mpr ⟨insert_subset ht ?_,(prod_id hb).le.trans hu,?_⟩
  · intro q hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (hs hq)
    exact mem_pool.mpr ⟨h₁,h₂,h₃,hz.trans h₄⟩
  rw [card_insert_of_notMem (right_ne hb)]
  have hv := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (show b ≠ 1 by
    have := hpr.two_le; omega),Nat.minFac_dvd b,he.ne_zero⟩
  exact Nat.succ_le_succ (card_pos.mpr ⟨_,hv⟩)

theorem first_le (hb : b ∈ rightSet n p) (hq : q ∈ insert p b.primeFactors) : p ≤ q := by
  rcases mem_insert.mp hq with h|h
  · exact h.ge
  exact (mem_pool.mp ((mem_filter.mp hb).2.2 h)).2.2.2.le


theorem pair_decompose (hd : d ∈ pairSet n Z) :
    ∃ p ∈ smallPool n Z, ∃ b ∈ rightSet n p, insert p b.primeFactors = d := by
  obtain ⟨hs,hu,hc⟩ := pair_mem.mp hd
  have hn := card_pos.mp (by omega : 0 < d.card)
  let p := d.min' hn
  have hp : p ∈ d := min'_mem d hn
  have hv := (erase_subset p d).trans (hs.trans (pool_sub ..))
  have ht := (mem_pool.mp (hs hp)).1
  let b := modulus (d.erase p)
  have he : b.primeFactors = d.erase p := mod_primes hv
  have ha : p*b ≤ 8*n+1 := by
    change p * (∏ q ∈ d.erase p, q) ≤ _
    rw [mul_prod_erase _ (fun x => x) hp]
    exact hu
  have hl (q : ℕ) (hq : q ∈ d.erase p) : p < q :=
    lt_of_le_of_ne (min'_le d q (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm
  have hb : p < b := by
    obtain ⟨q,hq⟩ := card_pos.mp (by rw [card_erase_of_mem hp]; omega :
      0 < (d.erase p).card)
    exact (hl q hq).trans_le (Nat.le_of_dvd (mod_val hv) (dvd_prod_of_mem (fun x => x) hq))
  refine ⟨p,small_mem.mpr ⟨hs hp,(Nat.mul_le_mul_left p hb.le).trans ha⟩,b,
    (right_mem ht.pos).mpr ⟨hb,ha,mod_sq hv,?_⟩,by rw [he,insert_erase hp]⟩
  rw [he]
  intro q hq
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_pool.mp (hs (mem_erase.mp hq).2)
  exact mem_pool.mpr ⟨h₁,h₂,h₃,hl q hq⟩

theorem pair_inj (hp : p ∈ smallPool n Z) (hb : b ∈ rightSet n p)
    (hc : c ∈ rightSet n q) (he : insert p b.primeFactors = insert q c.primeFactors) :
    p=q ∧ b=c := by
  have h₁ := first_le hb (show q ∈ insert p b.primeFactors by rw [he]; simp)
  have h₂ := first_le hc (show p ∈ insert q c.primeFactors by rw [← he]; simp)
  obtain rfl := le_antisymm h₁ h₂
  have hv := (prod_id hb).symm.trans ((congrArg modulus he).trans (prod_id hc))
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (mem_pool.mp (small_mem.mp hp).1).1.pos hv⟩


theorem pair_sum {α : Type} [AddCommMonoid α] (n Z : ℕ) (f : Finset ℕ → α) :
    ∑ d ∈ pairSet n Z, f d =
      ∑ p ∈ smallPool n Z, ∑ b ∈ rightSet n p, f (insert p b.primeFactors) := by
  symm
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun x _ => insert x.1 x.2.primeFactors) (fun x hx =>
    pair_insert (mem_sigma.mp hx).1 (mem_sigma.mp hx).2) ?_ ?_ (by intros; rfl)
  · rintro ⟨p,b⟩ hp ⟨q,c⟩ hq he
    obtain ⟨h₁,h₂⟩ := pair_inj (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
      (mem_sigma.mp hq).2 he
    change p=q at h₁
    change b=c at h₂
    subst p b
    rfl
  intro d hd
  obtain ⟨p,hp,b,hb,he⟩ := pair_decompose hd
  exact ⟨⟨p,b⟩,mem_sigma.mpr ⟨hp,hb⟩,he⟩

def twoSum (n Z H m r : ℕ) :=
  ∑ p ∈ smallPool n Z, ∑ b ∈ rightSet n p, (b.primeFactors.card:ℝ)*rowTerm n H m r (p*b)

theorem pair_identity (hz : 1 < Z) (n H m r : ℕ) :
    row H m r (delta n Z) = -twoSum n Z H m r := by
  rw [delta_row hz,pair_sum,twoSum,← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [prod_id hb,card_insert_of_notMem (right_ne hb)]
  push_cast
  ring

end
end PairCut


end A262954
