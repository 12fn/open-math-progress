import PQResidue
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_table_member {q x N len i : ℕ} (h : pqTable q x N len=true)
    (hl : x ≤ i) (hu : i<x+len) : pqLine q i N=true := by
  induction len with
  | zero => omega
  | succ l ih =>
    rw [pqTable,Bool.and_eq_true] at h
    rcases (by omega : i=x+l ∨ i<x+l) with h'|h'
    · rw [h',h.1]
    exact ih h.2 h'

lemma pq_line_member {p q : ℕ} {T : ℕ → Bool} (hr : pqRemainder p q)
    (h : let x := q*(p/q)
         (T (x+1) && T (x+4) && T (x+(q-1)) && T (x+q/3) &&
         T (x+(q/3+1)) && T (x+2*q/3) && T (x+(2*q/3+1))) = true) : T p=true := by
  simp only [Bool.and_eq_true] at h
  have h1 : T (q*(p/q)+p%q)=true := by
    obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩ := h
    rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> assumption
  rwa [Nat.div_add_mod] at h1

lemma pq_exclude {p q x len : ℕ} {N : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : pqRemainder p q) (hd : (p:ℤ) ∣ N)
    (h : pqTable q x N.natAbs len=true)
    (hl : x ≤ p/q) (hu : p/q<x+len) : False := by
  have h1 := pq_line_member (T:=pqT N.natAbs) hr (pq_table_member h hl hu)
  have h2 : N.natAbs%p=0 := Nat.mod_eq_zero_of_dvd (by exact Int.natAbs_dvd_natAbs.mpr hd)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hn : p%3≠0 := fun h => (by omega : 3≠p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h))
  simp [pqT,h2,ho,hn] at h1
