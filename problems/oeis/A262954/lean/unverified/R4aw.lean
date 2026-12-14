import R4av
open OMA.S_oeis_a262954
namespace A262954
namespace Explicit
open Finset Sift Bilinear LowFreq
open SplitSieve (live live_spec point padded pad_spec primes mem_primes modulus)
open RedLog (scale pool mem_pool pool_sub score model)
open A262954.Uniform (short short_mem roots)
open scoped Classical
noncomputable section
variable {p b n i j H X M q W A r m t : ℕ} {d S : Finset ℕ}

def safe (n r : ℕ) := point n r % 3 ∉ padded n 3
def clear (n H r : ℕ) := ∀ t < H, ¬∃ y, P n (point n (r+3*t)) y

theorem safe_exists (n : ℕ) : ∃ r < 3, safe n r := by
  have hp : 3 ∈ primes 3 := mem_primes.mpr ⟨Nat.prime_three,rfl,le_rfl⟩
  have hh := (pad_spec n hp).2.2
  have he : ¬range 3 ⊆ padded n 3 := by
    intro h
    have ht := card_le_card h
    rw [card_range,hh] at ht
    omega
  obtain ⟨a,ha,hu⟩ := not_subset.mp he
  obtain ⟨r,hr,h⟩ := index_residue (a:=phase n) (by decide : Nat.Coprime 3 2)
    (mem_range.mp ha)
  exact ⟨r,hr,by unfold safe point; rw [(h r).mpr (Nat.mod_eq_of_lt hr)]; exact hu⟩

theorem safe_add (hs : safe n r) (i : ℕ) : safe n (r+3*i) := by
  have he : point n (r+3*i)%3 = point n r%3 := by unfold point; omega
  rwa [safe,he]

theorem safe_live (hs : safe n i) (hi : i < H) : i ∈ live n 3 H := by
  refine live_spec.mpr ⟨hi,fun p hp => ?_⟩
  obtain ⟨_,hr,hl⟩ := mem_primes.mp hp
  rw [show p=3 by omega]
  exact hs

theorem two_lines (hf : ¬GoalAt n) (H : ℕ) : ∃ r < 3+3*H, safe n r ∧ clear n H r := by
  obtain ⟨r,hr,hs⟩ := safe_exists n
  by_cases he : clear n H r
  · exact ⟨r,by omega,hs,he⟩
  unfold clear at he
  push Not at he
  obtain ⟨i,hi,u,hu⟩ := he
  refine ⟨r+3*H,by omega,safe_add hs H,fun t _ => ?_⟩
  rintro ⟨v,hv⟩
  exact hf (ofTwo hu hv (.inl (by unfold point; omega)))


theorem fits (hn : (12*H)^4 ≤ n) : (2*(6*H))^4 ≤ n := by
  rw [← mul_assoc]
  exact hn

theorem score_zero (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (ht : t < H) : score n 3 (r+3*t) = 0 :=
  RedLog.score_miss (fits hn)
    (safe_live (safe_add hs t) (by omega : r+3*t < 6*H)) (hc t ht)

theorem smooth_three : smooth 3 3 := by
  intro p hp hd
  obtain h|h := (Nat.dvd_prime Nat.prime_three).mp hd
  · exact (hp.ne_one h).elim
  omega

def length (n : ℕ) := Nat.sqrt (Nat.sqrt n)/12

theorem length_fits (n : ℕ) : (12*length n)^4 ≤ n := by
  have h₁ : 12*length n ≤ Nat.sqrt (Nat.sqrt n) := Nat.mul_div_le ..
  rw [show 4=2*2 by decide,pow_mul]
  exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp h₁)

theorem next_length (n : ℕ) : n < (12*(length n+1))^4 := by
  rw [show 4=2*2 by decide,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
  exact Nat.lt_mul_div_succ _ (by decide : 0 < 12)

theorem length_two (hn : 1000000 < n) : 2 ≤ length n := by
  apply Nat.le_div_iff_mul_le (by decide : 0 < 12) |>.mpr
  rw [Nat.le_sqrt',Nat.le_sqrt']
  norm_num
  omega

end
end Explicit


end A262954
