import Doubling
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def moreChoices : List ℕ := ([1,3,9,27,81] : List ℕ).flatMap fun x =>
  ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).flatMap fun z =>
    ([1,13,169] : List ℕ).map fun w => x*y*z*w
def moreAlpha := moreChoices.filter fun r => 1 < r

theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha := by
  obtain ⟨x,w,hx,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show r ∣ 3^4*7^2*11^2*13^2 from hd)
  obtain ⟨y,z,hy,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨a,c,ha,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp ha
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hc
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hz
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hw
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨3^i,?_,List.mem_flatMap.mpr
    ⟨7^j,?_,List.mem_flatMap.mpr ⟨11^k,?_,List.mem_map.mpr ⟨13^l,?_,rfl⟩⟩⟩⟩, by simp [hr]⟩
  · interval_cases i <;> decide
  · interval_cases j <;> decide
  · interval_cases k <;> decide
  · interval_cases l <;> decide

def four (r : ℕ) := ∀ p, Nat.Prime p → p ∣ r → p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13

theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r := by
  by_contra! hu
  apply hu.1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have h1 := hf p hp (dvd_trans (dvd_pow_self _ hz) hk)
  rcases h1 with rfl|rfl|rfl|rfl
  · have : k ≤ 4 := by
      by_contra! h
      exact hu.2.1 ((pow_dvd_pow 3 (show 5 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 3 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.1 ((pow_dvd_pow 7 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 7 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.2.1 ((pow_dvd_pow 11 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 11 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.2.2 ((pow_dvd_pow 13 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 13 this).trans (by decide)

theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r := by
  have hp := Nat.minFac_prime hr.ne'
  have hv := Nat.minFac_dvd r
  exact ⟨_,hp.one_lt,by have := hf _ hp hv; omega,hv⟩


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem four_bound (hs : prune moreAlpha 13 [] = true) : shortRuns b n four 208 := by
  let P := fun r => four r ∧ r ∣ 81162081
  have h0 : shortRuns b n P 13 := by
    intro u t hu hut ht ha
    obtain ⟨l,hw,hl,hg⟩ := h.word_between hu hut ht
    have hm := hw.pruned (a:=moreAlpha) (by
      intro r hr
      obtain ⟨i,h1,h2,h3,rfl⟩ := hg r hr
      exact more_mem h3 (ha i h1 h2 h3).2) hs
    omega
  clear hs
  let P1 := fun r => four r ∧ (r ∣ 81162081 ∨ 243 ∣ r)
  have h1 : shortRuns b n P1 26 :=
    h.extend_runs h0 (by decide : 13*13 < 243) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P2 := fun r => four r ∧ ((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r)
  have h2 : shortRuns b n P2 52 :=
    h.extend_runs h1 (by decide : 13*26 < 343) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P3 := fun r => four r ∧ (((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r) ∨ 1331 ∣ r)
  have h3 : shortRuns b n P3 104 :=
    h.extend_runs h2 (by decide : 13*52 < 1331) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  apply h.extend_runs h3 (by decide : 13*104 < 2197) (fun _ hr hh => hh.small hr)
  intro r hh
  have := hh.decompose
  unfold P3
  tauto

theorem prime_large_factor (hs : prune moreAlpha 13 [] = true)
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i := by
  have hk : 316 ≤ K b n := by
    by_contra! hl
    exact hc (prime_of_tail_bound h (by omega))
  have hv := h.four_bound hs (b+1) n (by omega) h.lt le_rfl
  clear hs
  have hn : ¬ J n < J (b+1)+208 := by unfold K at hk; omega
  have he := mt hv hn
  unfold four at he
  push Not at he
  obtain ⟨i,h1,h2,h3,p,h4,h5,h6,h7,h8,h9⟩ := he
  refine ⟨i,mem_events.mpr ⟨⟨h1,h2⟩,h3⟩,p,?_,h4,h5⟩
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hp := hx.of_dvd_left (h5.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _))
  by_contra! hh
  interval_cases p <;> contradiction

end Cycle
end ZeroSpacing


