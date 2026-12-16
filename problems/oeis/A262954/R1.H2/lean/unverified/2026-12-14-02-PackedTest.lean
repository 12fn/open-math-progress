import Clear
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def cutoffWaves (c n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d with W < (if c=2 then 2 else 112)*q,
    (multiples c n d q:ℂ)*spanWave c n W q a b

theorem cut_eq (c n W d a b : ℕ) : cutoffWaves c n W d a b = sumWave c n W d a b := by
  apply sum_subset (filter_subset ..)
  intro q hq hh
  rw [mem_filter,and_iff_right hq,not_lt] at hh
  have h : ∀ i, reducedWaves c n W q i=0 := by
    split at hh
    · rename_i he;subst c
      exact short_clear (clear_two n) (odd_mem.mp hq).1 hh
    exact reduced_empty hh c n
  simp [spanWave,h]

def plain (n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d with W<2*q, (↑(multiples 1 n d q + multiples 2 n d q):ℂ)*
    ∑ i ∈ Ico a b, simpleWaves n W q i

theorem plain_eq (hn : 2≤n%8) (W d a b : ℕ) :
    plain n W d a b = sumWave 1 n W d a b + sumWave 2 n W d a b := by
  rw [sumWave,sumWave,← sum_add_distrib,plain,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  have hp := (odd_mem.mp hq).1
  by_cases h : W<2*q
  · simp only [if_pos h,spanWave,simple_shape (clear_mod hn _) hp,Complex.ofReal_add,add_mul]
  simp [if_neg h,spanWave,short_clear (clear_mod hn _) hp (not_lt.mp h)]

def packet (n d a b : ℕ) := if 2≤n%8 then plain n (grid n) d a b else
    cutoffWaves 1 n (grid n) d a b + cutoffWaves 2 n (grid n) d a b

theorem packet_eq (hw : shallow n X) (hm : d≤X) (a b : ℕ) :
    (packet n d a b).re = ∑ i ∈ Ico a b, front n i d := by
  rw [front_interval hw hm,packet,cut_eq,cut_eq]
  split
  · rw [plain_eq (by assumption)]
  rfl

def hit (n : ℕ) (u : ℝ) := ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
   targetSum n u < |(packet n d a b).re|

theorem hit_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hu : 0≤u) (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u)
    (hm : ∀ i<height n, u ≤ (model n i).re) : hit n u := by
  obtain ⟨d,hd,a,b,h₁,h₂,he⟩ := detect hn hf hu ht hm
  exact ⟨d,hd,a,b,h₁,h₂,by rw [packet_eq (shallow_of hn hf ha) (mem_Icc.mp hd).2];exact he⟩

theorem packed_test (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hu : 0≤u) (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u) :
    (∃ d ∈ transition (spanT n), partialSum (combined n) d < u/2) ∨ hit n u := by
  by_cases hh : ∃ d ∈ transition (spanT n), partialSum (combined n) d < u/2
  · exact Or.inl hh
  push Not at hh
  refine Or.inr (hit_of hn hf ha hu ht (fun i hi => ?_))
  have he := joint_bound (u:=u/2) hn hi (fun d hl hd => hh d (mem_Icc.mpr ⟨hl,hd⟩))
  linarith only [he]

end
end A262954.Wide
