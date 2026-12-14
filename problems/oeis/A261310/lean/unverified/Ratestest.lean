import Doubling
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def times (b n r : ℕ) := (events b n).filter (fun i => r ∣ g i)

namespace Cycle
variable {b n d : ℕ} (h : Cycle b n)
include h

theorem repeat_rate (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (r : ℕ) : (times b n r).card*r ≤ r+K b n*d := by
  by_cases hn : (times b n r).card = 0
  · rw [hn,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=r) id (S:=times b n r)
    (show (times b n r).card-1 < (times b n r).card by omega)
    (fun i hi j hj => spacing_dvd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp (mem_filter.mp hi).1
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp (mem_filter.mp hj).1
  simp only [id_eq,Nat.mul_sub_right_distrib,one_mul] at hg
  have hel := h.elapsed (d:=d) h1 (by omega) h5 h3 h6
    (fun x hx hxj hgg => hd x (mem_events.mpr ⟨⟨by omega,by omega⟩,hgg⟩))
  have hle : J j ≤ J i + K b n := by
    have := jmono (show b+1 ≤ i from h1)
    have := jmono h5.le
    unfold K
    omega
  have := Nat.mul_le_mul_right d hle
  rw [Nat.add_mul] at this
  omega

theorem weighted_rate {N L r w : ℕ}
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hr : 0 < r) (hw : N*L*d ≤ r*w) :
    N*L*(times b n r).card ≤ N*L + K b n*w := by
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ = N*L*((times b n r).card*r) := by ring
    _ ≤ N*L*(r+K b n*d) := Nat.mul_le_mul_left _ (h.repeat_rate hd r)
    _ = N*L*r+K b n*(N*L*d) := by ring
    _ ≤ N*L*r+K b n*(r*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _
    _ = _ := by ring


theorem rate_sum {A : ℕ → Prop} {L N : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hs : ∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) :
    N*(K b n+1) ≤ N*L*(S.card+1)+K b n*∑ r ∈ S, w r := by
  let E := S.biUnion (times b n)
  have hle := ha.bound (show b < b+1 by omega) h.lt le_rfl E (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply (hu i hv).resolve_right
    rintro ⟨r,hr,hri⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have hl : K b n+1 ≤ L*(E.card+1) := by
    unfold K
    have := jmono (show b+1 ≤ n from h.lt)
    omega
  have hf : N*L*E.card ≤ N*L*S.card+K b n*∑ r ∈ S, w r := by
    calc
      _ ≤ N*L*∑ r ∈ S, (times b n r).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ r ∈ S, N*L*(times b n r).card := mul_sum _ _ _
      _ ≤ ∑ r ∈ S, (N*L+K b n*w r) :=
        sum_le_sum fun r hr => h.weighted_rate hd (hs r hr).1 (hs r hr).2
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,Nat.mul_comm S.card]
  have hh := Nat.mul_le_mul_left N hl
  rw [← Nat.mul_assoc, Nat.mul_succ] at hh
  rw [Nat.mul_succ (N*L)]
  omega

theorem rate_bound {A : ℕ → Prop} {L N : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hs : ∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i)
    (hn : 0 < N) (hw : 2*∑ r ∈ S, w r ≤ N) :
    K b n < 2*L*(S.card+1) := by
  have ht := h.rate_sum ha hd hs hu
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  nlinarith only [ht,Nat.mul_le_mul_left (K b n) hw,hn]

end Cycle
end ZeroSpacing
#check Nat.lt_of_mul_lt_mul_left
