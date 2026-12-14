import PeakTime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem peak_conflict (hF : F+G+2 ≤ p) (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r)
    (hd : D < p*q) (hD : 3*r+9*q ≤ D ∨ (3*q < r ∧ 2*r+6*q ≤ D)) : False := by
  have hn := f.least_small
  have hh := hd.trans_le (by rw [sq];exact Nat.mul_le_mul_right q f.pq.le : p*q ≤ q^2)
  obtain ⟨t,hs,_,_⟩ := f.solo (k:=1) (by simpa using hF : F+G+2 ≤ p^1) (by omega) hq hr hh
  obtain ⟨l,hw,hl,he⟩ := f.timed_word hs.base hs.finish
  have hv : ∀ x ∈ l, x ≠ r → Word.pairLetters p q x := by
    intro x hx hne
    obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
    have := f.distinct_free hs hi h1 h2 hd
    unfold Word.pairLetters
    tauto
  have hp := f.primes.1.1.one_lt
  have hm := f.qr
  rcases hD with h|⟨h,h'⟩
  · have := hw.peak_total f.pq f.qr hv (hw.peak_twice hp f.pq f.qr hv)
    omega
  have := f.pq
  have := hw.peak_total f.pq f.qr hv (hw.peak_once hp f.pq f.qr (by omega) hv)
  omega

theorem first_bound : p < 25 := by
  by_contra! hp
  have := f.pq
  have := f.qr
  have hm := Nat.mul_le_mul_right q hp
  have hv : r ≤ 6*q := f.ratio_tight.resolve_right (by omega)
  by_cases hr : 3*q < r
  · exact f.peak_conflict (D:=2*r+6*q) (F:=17) (G:=3) (by omega)
      (by omega) (by omega) (by omega) (.inr ⟨hr,le_rfl⟩)
  have aux (u v : ℕ) (h1 : u+v+2 ≤ 25) (h2 : 3*r+9*q ≤ (u+1)*q)
      (h3 : 3*r+9*q ≤ (v+1)*r) : False :=
    f.peak_conflict (h1.trans hp) h2 h3 (by omega) (.inl le_rfl)
  by_cases h1 : 3*r ≤ 4*q
  · exact aux 12 11 (by decide) (by omega) (by omega)
  by_cases h2 : 3*r ≤ 5*q
  · exact aux 13 9 (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 2*q
  · exact aux 14 8 (by decide) (by omega) (by omega)
  by_cases h4 : 3*r ≤ 7*q
  · exact aux 15 7 (by decide) (by omega) (by omega)
  by_cases h5 : 3*r ≤ 8*q
  · exact aux 16 6 (by decide) (by omega) (by omega)
  exact aux 17 6 (by decide) (by omega) (by omega)
end TrioCycle
end ZeroSpacing

