import R4bs
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

theorem pressure_bound (n J : ℕ) :
    period n J ≤ 193*(J+1)^2*(bits n)^2 := by
  have he : 1 ≤ (bits n)^2 := Nat.one_le_pow _ _ (bits_pos n)
  unfold period mesh
  have hl := Nat.mul_le_mul_left (J+1) he
  nlinarith [Nat.zero_le (J^2 * bits n^2),Nat.zero_le (J * bits n^2)]

theorem charge_small (n : ℕ) :
    charge n ≤ 193*((order n:ℝ)+1)^3*(bits n:ℝ)^4 := by
  rw [charge,pressure,Nat.cast_add,Nat.cast_one]
  have he : (period n (order n):ℝ) ≤ 193*((order n:ℝ)+1)^2*(bits n:ℝ)^2 :=
    by exact_mod_cast pressure_bound n (order n)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ)≤(order n:ℝ)+1))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

def pulse (n H r J k K b Y : ℕ) :=
  (-1:ℝ)^k * ∑ A ∈ free n J k K b Y, pivot n H r A

def bounded (n J k K b Y : ℕ) := ∀ d ∈ free n J k K b Y,
  (Explicit.length n:ℝ) ≤ 128*charge n*modulus d ∧ 97*modulus d ≤ 96*(8*n+1)

theorem pulse_lower (hn : (12*Explicit.length n)^4 ≤ n) (hr : r < 3+3*Explicit.length n)
    (hy : Y ≤ 8*n+1) (hk : K ≤ J)
    (h : (Explicit.length n:ℝ)/32 ≤ charge n * pulse n (Explicit.length n) r J k K b Y)
    (hd : d ∈ free n J k K b Y) : (Explicit.length n:ℝ) ≤ 128*charge n*modulus d := by
  have hu := le_abs_self (pulse n (Explicit.length n) r J k K b Y)
  rw [pulse,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hu
  have he := h.trans (mul_le_mul_of_nonneg_left
    (hu.trans (pivot_size hn hr hy hk hd)) (charge_pos n).le)
  linarith only [he]


def Spike (n r : ℕ) :=
  let J := order n
  ∃ k ∈ Icc 1 J, ∃ K ∈ Icc 1 k, ∃ b < period n J, ∃ Y ≤ 8*n+1,
    bounded n J k K b Y ∧ (Explicit.length n:ℝ)/32 ≤
      charge n * pulse n (Explicit.length n) r J k K b Y

theorem start_upper (hc : c ∈ interval n) (ha : A ∈ starts n (order n) c B) :
    97*modulus A ≤ 96*(8*n+1) := by
  have he := (starts_mem.mp ha).2.2.2
  have hs := (cell_iff.mp he).1
  have h := mod_mono (hs.trans (filter_subset ..)) (show A ⊆ A ∪ B from subset_union_left)
  rw [← cell_fiber hc] at he
  exact (Nat.mul_le_mul_left 97 h).trans
    (main_range (start_pos n) (mem_filter.mp he).1).2

theorem surge (hn : 1000000 < n) (hm : misses n r) : Spike n r := by
  obtain ⟨c,hc,B,hB,hp⟩ := force_pivot hn hm
  have hh : 0 < Explicit.length n := by have := Explicit.length_two hn; omega
  have he : (starts n (order n) c B).Nonempty := by
    by_contra! he
    rw [sumPivot,he,sum_empty,mul_zero,mul_zero] at hp
    exact (not_le.mpr (by positivity : (0:ℝ) < Explicit.length n/32)) hp
  obtain ⟨A,hA⟩ := he
  have hb := (level_mem.mp hB).1
  have hv := starts_free hb hA
  have hx := stop_le hb
  obtain ⟨ha,hα,hk,_⟩ := (starts_desc hb).mp hA
  have ht := (key_info hc).1
  have hl : A.card ≤ order n := by omega
  rw [sumPivot,hv] at hp
  have hu := (starts_mem.mp hA).1
  refine ⟨c.1,mem_Icc.mpr ⟨key_pos hc,ht⟩,A.card,mem_Icc.mpr ⟨card_pos.mpr hα,by omega⟩,
    bin n (order n) c.1 A,bin_lt (first_mem.mpr ⟨hu,hl⟩) _,stop n B,hx,?_,hp⟩
  intro d hd
  exact ⟨pulse_lower (Explicit.length_fits n) hm.1 hx hl hp hd,
    start_upper hc (hv.symm ▸ hd)⟩

theorem forced_spike (hn : 1000000 < n) (hf : ¬GoalAt n) :
    ∃ r < 3+3*Explicit.length n, Explicit.safe n r ∧ Spike n r := by
  obtain ⟨r,hr,hs,hc⟩ := Explicit.two_lines hf (Explicit.length n)
  exact ⟨r,hr,hs,surge hn ⟨hr,hs,hc⟩⟩

end
end Moments


end A262954
