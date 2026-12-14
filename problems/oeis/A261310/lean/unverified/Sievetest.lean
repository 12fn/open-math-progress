import Levels
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def smallSet (H : ℕ) := (range (H+1)).filter fun p => p.Prime ∧ p.Coprime 10
def survivors (S : Finset ℕ) (u d N : ℕ) :=
  (range N).filter fun i => ∀ p ∈ S, ¬ p ∣ u + d*i

theorem smallSet_mem {p H : ℕ} :
    p ∈ smallSet H ↔ p ≤ H ∧ p.Prime ∧ p.Coprime 10 := by
  simp only [smallSet,mem_filter,mem_range,Nat.lt_succ_iff]

theorem survivors_mem {S : Finset ℕ} {u d N i : ℕ} :
    i ∈ survivors S u d N ↔ i < N ∧ ∀ p ∈ S, ¬ p ∣ u+d*i := by
  simp only [survivors,mem_filter,mem_range]

theorem Cycle.crossing_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (H : ℕ) :
    H * (survivors (smallSet H) (6*X b+5) 5 (excessTime b n)).card + T b n ≤ X b := by
  let S := survivors (smallSet H) (6*X b+5) 5 (excessTime b n)
  have hf : Charges b S (fun _ => H) := by
    intro j hj r hr hc' hd
    by_contra! hle
    have hd' := Nat.minFac_dvd r
    have hp := Nat.minFac_prime hr.ne'
    have hm := (Nat.minFac_le (by omega : 0 < r)).trans hle
    apply (survivors_mem.mp hj).2 _ (smallSet_mem.mpr ⟨hm,hp,hc'.of_dvd_left hd'⟩)
    rw [show 6*X b+5+5*j = crossLevel b j by unfold crossLevel;omega]
    exact hd'.trans hd
  have hv := h.crossing_cost hc (filter_subset _ _) hf
  rw [sum_const,smul_eq_mul,mul_comm] at hv
  exact hv


theorem progression_residue {p d : ℕ} (hp : 0 < p) (hd : p.Coprime d) (u : ℕ) :
    ∃ z < p, ∀ i : ℕ, p ∣ u+d*i ↔ i%p=z := by
  let f := fun i => (u+d*i)%p
  have hinj {i j : ℕ} (he : f i = f j) : i%p = j%p :=
    Nat.ModEq.cancel_left_of_coprime hd
      ((Nat.ModEq.refl u).add_left_cancel (show u+d*i ≡ u+d*j [MOD p] from he))
  have him : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · apply le_of_eq
      symm
      apply card_image_of_injOn
      intro i hi j hj he
      simpa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
        using hinj he
  obtain ⟨z,hz,hf⟩ := mem_image.mp (show 0 ∈ (range p).image f by rw [him];exact mem_range.mpr hp)
  have hz' := mem_range.mp hz
  refine ⟨z,hz',fun i => ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  change f i = _ ↔ _
  rw [← hf]
  constructor
  · intro he
    exact (hinj he).trans (Nat.mod_eq_of_lt hz')
  · intro he
    have hm : i ≡ z [MOD p] := he.trans (Nat.mod_eq_of_lt hz').symm
    exact (hm.mul_left d).add_left u

def residueLen (z p N : ℕ) := (N+p-(z+1))/p

theorem residueLen_iff {j z p N : ℕ} (hz : z < p) :
    j < residueLen z p N ↔ z+p*j < N := by
  rw [residueLen,←Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.succ_mul,mul_comm j]
  omega


theorem residueLen_error {z p : ℕ} (hz : z < p) (N : ℕ) :
    N ≤ p*residueLen z p N + p ∧ p*residueLen z p N ≤ N+p := by
  have h1 := Nat.mul_div_le (N+p-(z+1)) p
  have h2 := Nat.lt_mul_div_succ (N+p-(z+1)) (show 0 < p by omega)
  rw [mul_add,mul_one] at h2
  unfold residueLen
  omega

theorem survivors_residue (S : Finset ℕ) (u d N : ℕ) {p z : ℕ}
    (hz : z < p) (hf : ∀ i, p ∣ u+d*i ↔ i%p=z) :
    (survivors S (u+d*z) (d*p) (residueLen z p N)).card =
      ((survivors S u d N).filter fun i => p ∣ u+d*i).card := by
  have hmem (j : ℕ) : j ∈ survivors S (u+d*z) (d*p) (residueLen z p N) ↔
      z+p*j ∈ survivors S u d N := by
    rw [survivors_mem,survivors_mem,residueLen_iff hz,
      show u+d*z+d*p*j = u+d*(z+p*j) by ring]
  apply card_bij (fun j _ => z+p*j)
  · intro j hj
    exact mem_filter.mpr ⟨(hmem _).mp hj,(hf _).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz])⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel he)
  · intro i hi
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    have he : z+p*(i/p)=i := by rw [← (hf i).mp hd,Nat.mod_add_div]
    exact ⟨i/p,(hmem _).mpr (he.symm ▸ hm),he⟩

theorem survivors_insert (S : Finset ℕ) (u d N : ℕ) {p : ℕ}
    (hp : 0 < p) (hd : p.Coprime d) :
    ∃ z < p, (survivors (insert p S) u d N).card +
      (survivors S (u+d*z) (d*p) (residueLen z p N)).card = (survivors S u d N).card := by
  obtain ⟨z,hz,hf⟩ := progression_residue hp hd u
  refine ⟨z,hz,?_⟩
  have he : survivors (insert p S) u d N =
      (survivors S u d N).filter fun i => ¬ p ∣ u+d*i := by
    ext i
    rw [mem_filter,survivors_mem,survivors_mem,forall_mem_insert]
    tauto
  rw [survivors_residue S u d N hz hf,he,add_comm]
  exact card_filter_add_card_filter_not (fun i => p ∣ u+d*i)

end ZeroSpacing
#check Nat.Prime.coprime_iff_not_dvd
#check Nat.Coprime.mul_right
#check Nat.coprime_primes
