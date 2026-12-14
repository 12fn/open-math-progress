import Seven4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def usesPrimes (S : Finset ℕ) (x : ℕ) := ∀ p, Nat.Prime p → p ∣ x → p ∈ S

namespace Word
variable {c r s t : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem erase_middle (h : r.Coprime s) (hr : usesPrimes S r) :
    usesPrimes (S.erase s.minFac) r := by
  intro p hp hd
  refine mem_erase.mpr ⟨?_,hr p hp hd⟩
  rintro rfl
  have := h.of_dvd_left hd
  exact hp.coprime_iff_not_dvd.mp this (Nat.minFac_dvd _)

theorem small_alphabet (h : Word c (r::s::t::l)) (hS : S.card ≤ 2)
    (hr : usesPrimes S r) (hs : usesPrimes S s) (ht : usesPrimes S t) :
    r ∣ t ∨ t ∣ r := by
  have h₁ := h.first
  have h₂ := h.next.first
  have h₃ := h.next.next.first
  have hm := erase_middle h.coprime hr
  have hn := erase_middle h.next.coprime.symm ht
  have hh := hs _ (Nat.minFac_prime h₂.ne') (Nat.minFac_dvd _)
  have hc : (S.erase s.minFac).card ≤ 1 := by rw [card_erase_of_mem hh];omega
  have hu {x : ℕ} (hx : 1 < x) (hw : usesPrimes (S.erase s.minFac) x) :
      x = r.minFac ^ x.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hp hd =>
      card_le_one.mp hc _ (hw _ hp hd) _ (hm _ (Nat.minFac_prime h₁.ne') (Nat.minFac_dvd _)))
  have aux {i j p : ℕ} (h : r = p ^ i) (he : t = p ^ j) : r ∣ t ∨ t ∣ r := by
    rw [h,he]
    exact (le_total _ _).imp (pow_dvd_pow _) (pow_dvd_pow _)
  exact aux (hu h₁ hm) (hu h₃ hn)

theorem two_comparable (h : Word c l) (hs : S.card ≤ 2)
    (ha : ∀ r ∈ l, usesPrimes S r) : comparable l := by
  induction l generalizing c with
  | nil => trivial
  | cons r l ih =>
    cases l with
    | nil => trivial
    | cons s l =>
      cases l with
      | nil => trivial
      | cons t l =>
        rw [comparable]
        exact ⟨h.small_alphabet hs (ha _ (by simp)) (ha s (by simp)) (ha t (by simp)),
          ih h.next (fun x hx => ha _ (List.mem_cons_of_mem _ hx))⟩
end Word

theorem Cycle.two_primes {b n : ℕ} (h : Cycle b n) {S : Finset ℕ}
    (hs : S.card ≤ 2) : shortRuns b n (usesPrimes S) 7 := by
  intro u t hu hut ht hf
  obtain ⟨l,hl,he⟩ := h.record hu hut ht
  have hw := h.record_word hl hu ht
  have hc : Word.comparable l := by
    apply hw.two_comparable hs
    intro r hr
    obtain ⟨i,hui,hit,hg,rfl⟩ := hl.mem hr
    exact hf _ hui hit hg
  have := hw.six (h.passes_timing hl hu ht (one_dvd _)) hc
  omega

end ZeroSpacing

