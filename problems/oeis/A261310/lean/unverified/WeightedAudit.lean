import Rates
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def waitSize (i : ℕ) := (g i).minFac
def clockSum (b t : ℕ) := ∑ i ∈ events b t, waitSize i

theorem clock_mono (b : ℕ) : Monotone (clockSum b) := by
  intro u v huv
  exact sum_le_sum_of_subset (filter_subset_filter _ (Ico_subset_Ico_right huv))

theorem clock_add {b i : ℕ} (hi : b < i) (hg : 1 < g i) :
    clockSum b (i+1) = clockSum b i + waitSize i := by
  have he : events b (i+1) = insert i (events b i) := by
    ext j
    rw [mem_events,mem_insert,mem_events]
    by_cases h : j = i
    · subst j; simp [hi,hg]
    · simp [h,show j < i+1 ↔ j < i by omega]
  rw [clockSum,he,sum_insert (by simp [mem_events]),add_comm]
  rfl

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem clock_time {t : ℕ} (hi : b < t) (ht : t < n) (hg : 1 < g t) :
    t-b ≤ clockSum b (t+1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨u,hu,hut,_,_,hh,hv⟩ := h.previous hi ht.le
    have hd : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    specialize hv (waitSize t) (Nat.minFac_prime hg.ne').one_lt ((Nat.minFac_dvd _).trans hd)
    rw [clock_add hi hg]
    rcases hh with rfl|⟨i,h1,h2,rfl⟩
    · omega
    have hj := ih i hut h1 (by omega) h2
    have hc := clock_mono b hut
    omega

theorem clock_repeat (r : ℕ) : (times b n r).card*r ≤ r+clockSum b n := by
  by_cases hn : (times b n r).card = 0
  · rw [hn,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=r) id (S:=times b n r)
    (show (times b n r).card-1 < (times b n r).card by omega)
    (fun i hi j hj => spacing_dvd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp (mem_filter.mp hi).1
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp (mem_filter.mp hj).1
  simp only [id_eq,Nat.mul_sub_right_distrib,one_mul] at hg
  have := (h.clock_time h4 h5 h6).trans (clock_mono b h5)
  omega


theorem block_time {A : ℕ → Prop} {L d : ℕ} {S : Finset ℕ} {u : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hu : ∀ i ∈ events b n, (A (g i) ∧ waitSize i ≤ d) ∨
      ∃ r ∈ S, r ∣ g i ∧ waitSize i ≤ u r) :
    clockSum b n ≤ d*L+∑ r ∈ S, (d*L+u r)*(times b n r).card := by
  let E := S.biUnion (times b n)
  have hle := ha.bound (show b < b+1 by omega) h.lt le_rfl E (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply And.left ((hu i hv).resolve_right ?_)
    rintro ⟨r,hr,hri,_⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have hl : K b n ≤ L*(E.card+1) := by unfold K; omega
  have hc : d*K b n ≤ d*L*(∑ r ∈ S, (times b n r).card)+d*L := by
    rw [← Nat.mul_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right card_biUnion_le _)))
  have hs (i : ℕ) (hi : i ∈ events b n) :
      waitSize i ≤ d+∑ r ∈ S, if r ∣ g i then u r else 0 := by
    rcases hu i hi with hh|⟨r,hr,hd,hv⟩
    · exact hh.2.trans (Nat.le_add_right _ _)
    apply hv.trans
    apply le_trans _ (Nat.le_add_left _ _)
    have hk := single_le_sum (f:= fun r => if r ∣ g i then u r else 0)
      (fun _ _ => Nat.zero_le _) hr
    rwa [if_pos hd] at hk
  have hv := sum_le_sum hs
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_events h.lt,sum_comm,mul_comm _ d] at hv
  have he (r) : (∑ i ∈ events b n, if r ∣ g i then u r else 0) =
      u r*(times b n r).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl
  simp_rw [he] at hv
  unfold clockSum
  simp_rw [Nat.add_mul]
  rw [sum_add_distrib,← mul_sum]
  omega


theorem block_bound {A : ℕ → Prop} {L d N : ℕ} {S : Finset ℕ} {u w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hu : ∀ i ∈ events b n, (A (g i) ∧ waitSize i ≤ d) ∨
      ∃ r ∈ S, r ∣ g i ∧ waitSize i ≤ u r)
    (hs : ∀ r ∈ S, 0 < r ∧ N*(d*L+u r) ≤ r*w r)
    (hn : 0 < N) (hw : 2*(∑ r ∈ S, w r) ≤ N) :
    clockSum b n ≤ 2*(d*L+∑ r ∈ S, (d*L+u r)) := by
  let D := clockSum b n
  let c := fun r => d*L+u r
  have ht (r) (hr : r ∈ S) :
      N*(c r*(times b n r).card) ≤ N*c r+D*w r := by
    apply Nat.le_of_mul_le_mul_right _ (hs r hr).1
    calc
      _ = N*c r*((times b n r).card*r) := by ring
      _ ≤ N*c r*(r+D) := Nat.mul_le_mul_left _ (h.clock_repeat r)
      _ = N*c r*r+D*(N*c r) := by ring
      _ ≤ N*c r*r+D*(r*w r) := Nat.add_le_add_left (Nat.mul_le_mul_left D (hs r hr).2) _
      _ = _ := by ring
  have hsum := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have hm : N*D ≤ N*(d*L+∑ r ∈ S, c r)+D*(∑ r ∈ S, w r) := by
    apply (Nat.mul_le_mul_left N (h.block_time ha hu)).trans
    rw [Nat.mul_add,Nat.mul_add N (d*L) (∑ r ∈ S, c r),Nat.add_assoc]
    exact Nat.add_le_add_left hsum _
  change D ≤ 2*(d*L+∑ r ∈ S, c r)
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [hm,Nat.mul_le_mul_left D hw]

end Cycle
end ZeroSpacing
#print axioms ZeroSpacing.clock_mono
#print axioms ZeroSpacing.clock_add
#print axioms ZeroSpacing.Cycle.clock_time
#print axioms ZeroSpacing.Cycle.clock_repeat
#print axioms ZeroSpacing.Cycle.block_time
#print axioms ZeroSpacing.Cycle.block_bound
