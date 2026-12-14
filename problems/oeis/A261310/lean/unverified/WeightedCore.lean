import Far
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem far_weight_bound {p : ℕ} (hp : 0 < p) : 100000 ≤ p*farWeight p := by
  have := Nat.lt_mul_div_succ (100000+p-1) hp
  rw [mul_add,mul_one] at this
  unfold farWeight;omega

def coreClass (u N p : ℕ) :=
  (survivors (smallSet 11) u 5 N).filter fun i => p ∣ u+5*i

theorem core_class_bound {H : ℕ} (u N : ℕ) {p : ℕ} (hp : p ∈ farSet H) :
    100000*231*(coreClass u N p).card ≤ 120*N*farWeight p + 100000*1737 := by
  obtain ⟨he,hp'⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := smallSet_data _ _ he
  obtain ⟨z,hz,hf⟩ := progression_residue h1.pos h2 u
  have hs : ∀ q ∈ smallSet 11, Nat.Prime q ∧ Nat.Coprime q (5*p) := by
    intro q hq
    have := (smallSet_mem.mp hq).1
    obtain ⟨ha,hb⟩ := smallSet_data _ _ hq
    exact ⟨ha,hb.mul_right ((Nat.coprime_primes ha h1).mpr (by omega))⟩
  have hv := (sieve_accuracy _ (u+5*z) _ (residueLen z p N) hs).1
  rw [survivors_residue _ u 5 N hz hf,core_data.1,core_data.2.1,core_data.2.2] at hv
  have hh : 100000*residueLen z p N ≤ N*farWeight p + 100000 := by
    apply Nat.le_of_mul_le_mul_left _ h1.pos
    linarith only [Nat.mul_le_mul_left N (far_weight_bound h1.pos),
      Nat.mul_le_mul_left 100000 (residueLen_error hz N).2]
  unfold coreClass
  linarith only [hh,hv]


theorem no_full_cover {H u N : ℕ} (hf : (farSet H).card = 167 ∧ (∑ p ∈ farSet H, farWeight p) = 93574) (hc : ∀ i < N, ∃ p ∈ smallSet H, p ∣ u+5*i) :
    N < 65536 := by
  have hs : survivors (smallSet 11) u 5 N ⊆ (farSet H).biUnion (coreClass u N) := by
    intro i hi
    obtain ⟨h1,h2⟩ := survivors_mem.mp hi
    obtain ⟨p,hp,hd⟩ := hc i h1
    have hm : 11 < p := by
      by_contra! hn
      exact h2 _ (smallSet_mem.mpr ⟨hn,(smallSet_mem.mp hp).2⟩) hd
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hm⟩,mem_filter.mpr ⟨hi,hd⟩⟩
  have hh := Nat.mul_le_mul_left (100000*231) ((card_le_card hs).trans card_biUnion_le)
  rw [mul_sum] at hh
  have hv := hh.trans (sum_le_sum (fun p hp => core_class_bound u N hp))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,hf.1,hf.2] at hv
  have hl := (sieve_accuracy _ u 5 N (smallSet_data 11)).2
  rw [core_data.1,core_data.2.1,core_data.2.2] at hl
  omega

theorem Cycle.bounded_close_gen {H b n u t : ℕ} (hf : (farSet H).card = 167 ∧ (∑ p ∈ farSet H, farWeight p) = 93574) (h : Cycle b n)
    (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n H i ∧ g i ≤ H) :
    J t < J u + 65536 := by
  obtain ⟨l,hr,_⟩ := h.full_record hu hut ht
  have hh := (h.exact_cover hr hu ht (by
    intro i hi hti hg
    obtain ⟨h1,h2⟩ := he i hi hti hg
    exact h1.exact (by omega))).2
  rw [hr.size]
  apply Nat.add_lt_add_left
  apply no_full_cover (u:=nextLevel b n u) hf
  intro j hj
  obtain ⟨p,hp,hd⟩ := hh j hj
  obtain ⟨i,h1,h2,h3,rfl⟩ := hr.mem hp
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  obtain ⟨hc,hg⟩ := he i h1 h2 h3
  exact ⟨_,smallSet_mem.mpr ⟨hg,hc.1,hx.of_dvd_left (Nat.gcd_dvd_right _ _)⟩,hd⟩

end ZeroSpacing
