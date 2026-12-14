import HarmonicTop
open Finset OMA.S_oeis_a268298
namespace A268298

theorem harmonic_pure {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (p ≡ 1 [MOD 3] ∧ (r=8 ∨ r=23)) ∨
    (p ≡ 2 [MOD 3] ∧ (Odd r ∨ r=16 ∨ r=46)) := by
  have hu : 3^(k+1) < p^r := by
    have h := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
      (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
  have ht : 27*p^(r-1) ≤ 3^(k+1) := by
    have h := Nat.mul_le_mul_left (p^(r-1)) hp'
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  rcases three_classes hp (by omega) with hc|hc
  · refine .inl ⟨hc,?_⟩
    have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    have h2 := hc.pow r
    rw [one_pow,Nat.ModEq] at h2
    by_contra! hn
    exact harmonic_top hp (by omega) ho (by decide : 0 < 1) h1 (fun _ _ => one_dvd _)
      (by omega) ht hu (by omega) (by omega) he
  refine .inr ⟨hc,?_⟩
  rcases Nat.even_or_odd r with ⟨m,hm⟩|hm
  · obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
    have h3 := ((hc.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])).pow m
    rw [one_pow,← pow_mul,two_mul,← hm,Nat.ModEq] at h3
    by_contra! hn
    exact harmonic_top hp (by omega) ho (by decide : 0 < 2) h1 h2
      (by omega) ht hu (by omega) (by omega) he
  exact .inl hm
#print axioms harmonic_pure
