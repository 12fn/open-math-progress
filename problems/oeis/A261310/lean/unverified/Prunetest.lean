import DigitBound
open OMA.S_oeis_a261310
namespace ZeroSpacing

def fits (r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, s::l => d % (Nat.gcd r s) == 0 && fits r (d+(s-1)) l

def prune (alphabet : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k+1, l => alphabet.all (fun r => !(fits r (r-1) l) || prune alphabet k (r::l))

namespace Word
variable {c r d k : ℕ} {l : List ℕ}

theorem fits_of_dvd (h : Word (c+10*d) l) (hc : 10 ≤ c)
    (hd : r ∣ c-10) (hp : r.Coprime 10) : fits r d l = true := by
  induction l generalizing d with
  | nil => rfl
  | cons s l ih =>
    cases h with
    | link hs hc' hd' hp' ht =>
      have h1 := Nat.gcd_dvd_left r s
      have h2 := Nat.gcd_dvd_right r s
      have hm := Nat.dvd_sub (h2.trans hd') (h1.trans hd)
      rw [show c+10*d-10-(c-10) = 10*d by omega] at hm
      have hv := (hp.of_dvd_left h1).dvd_of_dvd_mul_left hm
      rw [Nat.add_assoc,← Nat.mul_add] at ht
      simp only [fits,Bool.and_eq_true,beq_iff_eq]
      exact ⟨Nat.mod_eq_zero_of_dvd hv,ih ht⟩

theorem passes {a : List ℕ} (h : Word c l) (hl : ∀ r ∈ l, r ∈ a)
    {u w : List ℕ} (he : l = u++w) :
    prune a u.length w = false := by
  subst l
  induction u using List.reverseRecOn generalizing w with
  | nil => rfl
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at h hl
    have ht := (Word.split h).2
    have hr : r ∈ a := hl r (by simp)
    have hh := ih h hl
    cases ht with
    | link _ hc hd hp ht =>
      have hf := ht.fits_of_dvd hc hd hp
      rw [List.length_append,List.length_singleton,prune]
      apply Bool.eq_false_iff.mpr
      intro ht'
      have := List.all_eq_true.mp ht' r hr
      simp [hf,hh] at this


theorem pruned {a : List ℕ} (h : Word c l) (hl : ∀ r ∈ l, r ∈ a) (he : prune a k [] = true) :
    l.length < k := by
  by_contra! hn
  have hv := (h.cut k).1
  have hh := hv.passes (fun r hr => hl r (List.mem_of_mem_take hr))
    (u:=l.take k) (w:=[]) (by simp)
  rw [List.length_take, min_eq_left hn,he] at hh
  contradiction

end Word
def choices : List ℕ := ([1,3,9,27,81,243] : List ℕ).flatMap fun x =>
    ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).map fun z => x*y*z
def alpha := choices.filter fun r => 1 < r

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem short_alpha : prune alpha 8 [] = true := by decide +kernel


theorem in_alpha {r : ℕ} (hr : 1 < r) (hd : r ∣ 1440747) : r ∈ alpha := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show r ∣ 3^5*7^2*11^2 from hd)
  obtain ⟨z,w,hz,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hz
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hw
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hy
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨3^i,?_, List.mem_flatMap.mpr
    ⟨7^j,?_,List.mem_map.mpr ⟨11^k,?_,rfl⟩⟩⟩, by simp [hr]⟩
  · interval_cases i <;> decide
  · interval_cases j <;> decide
  · interval_cases k <;> decide

theorem Word.short_smooth {l : List ℕ} {c : ℕ} (h : Word c l)
    (hd : ∀ r ∈ l, 1 < r ∧ r ∣ 1440747) : l.length ≤ 7 :=
  h.pruned (fun r hr => in_alpha (hd r hr).1 (hd r hr).2) short_alpha

end ZeroSpacing

