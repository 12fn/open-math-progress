import V8
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def Bare (n r : ℕ) := ∀ p ≤ r^3, ¬Simple n p

theorem Bare.none (hb : Bare n r) (hw : (2*r^12)^4 ≤ n) (hi : i ∈ core n (r^12))
    (hp : p.Prime) (hl : p ≤ r^3) : ¬ p ∣ Sift.residual n i := by
  intro hd
  have ho : p ≠ 2 := by rintro rfl;unfold Sift.residual at hd;omega
  simp only [core,mem_filter,mem_range] at hi
  have hx := (phase_spec hw hi.1).1
  have hr : point n i%p ∈ blocked n p := (residue_divides hp hx).mpr hd
  refine hb p hl ⟨hp,ho,?_,_,hr⟩
  intro hm
  have ht : 8*(point n i)^4 ≡ 8*n+1 [MOD p] := by
    exact (((show point n i % p ≡ point n i [MOD p] from Nat.mod_mod ..).pow 4).mul_left 8).symm.trans
      (mem_filter.mp hr).2
  have h₁ : ¬p ∣ 8 := by
    rw [show 8 = 2^3 by decide]
    exact fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have h₂ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ((ht.dvd_iff (dvd_refl _)).mpr hm)).resolve_left h₁)
  exact hi.2 p (Nat.mem_primeFactors.mpr ⟨hp,hm,by omega⟩) h₂

theorem Bare.start (hb : Bare n r) (hw : (2*r^12)^4 ≤ n) :
    sift n 1 r (core n (r^12)) = core n (r^12) := by
  apply filter_true_of_mem
  intro i hi q hq _
  exact hb.none hw hi (mem_primes.mp hq).1
    ((mem_primes.mp hq).2.2.trans (Nat.le_self_pow (by decide) _))

theorem sevens (hw : (2*H)^4 ≤ n) (hi : i < H) (hf : ¬∃ y, P n (point n i) y)
    (he : Sift.residual n i = p*q) (hp : p.Prime) (hq : q.Prime)
    (h₁ : p%4=3) (h₂ : q%4=3) : p%8=7 ∧ q%8=7 := by
  have h₀ : Sift.residual n i % 8 = 1 := by unfold Sift.residual;omega
  rw [he,Nat.mul_mod] at h₀
  by_contra h
  have h₃ : p%8=3 ∧ q%8=3 := by
    have ht : p%8=3 ∨ p%8=7 := by omega
    rcases ht with ht|ht <;> rw [ht] at h₀ <;> omega
  obtain ⟨hx,ht⟩ := phase_spec hw hi
  obtain ⟨k,hk,hb⟩ := sf_spec (res_pos n i)
  have ha : Allowed (sf (Sift.residual n i)) 3 := by
    intro l hl hd
    have hd' : l ∣ p*q := he ▸ hd.trans (sf_dvd (res_pos n i))
    right
    rcases hl.dvd_mul.mp hd' with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hl hp).mp h]; exact h₃.1
    · rw [(Nat.prime_dvd_prime_iff_eq hl hq).mp h]; exact h₃.2
  exact hf (classify.mpr ⟨hx,⟨k,_,hk,hb,(no_seven_factor (squarefree_residue hk).2).mpr (.inl ha)⟩,
    fun t hu => (ht t hu).elim⟩)

end
end A262954.Shorten
