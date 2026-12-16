import HarmonicForce
open Finset OMA.S_oeis_a268298
namespace A268298

theorem top_pattern {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (p ≡ 1 [MOD 3] ∧ r=23) ∨ (p ≡ 2 [MOD 3] ∧
      (r=16 ∨ r=46 ∨ r=17 ∨ ∃ w, r=3^w*47 ∨ r=3^w*51 ∨ r=3^w*133)) := by
  have hp3 : p ≠ 3 := by omega
  have hu : 3^(k+1) < p^r := by
    have h := (inner_endpoint (r:=r-2) hp hp3 (by omega) (k:=k)
      (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
  have ht : 27*p^(r-1) ≤ 3^(k+1) := by
    have h := Nat.mul_le_mul_left (p^(r-1)) hp'
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  rcases harmonic_pure hp hp' hr hl he with ⟨hc,h⟩|⟨hc,h⟩
  · rcases h with rfl|h
    · exact (cofactor_eighth hp hp3 k he).elim
    exact .inl ⟨hc,h⟩
  refine .inr ⟨hc,?_⟩
  rcases h with h|h|h
  · let N := (r-1)/2
    have hn : r=2*N+1 := by dsimp [N];obtain ⟨z,hz⟩ := h;omega
    by_cases hN : 23 ≤ N
    · obtain ⟨w,L,h1,h2,h3,h4⟩ := harmonic_length _ hN
      have hlo : 2*3^w*L ≤ r-1 := by rw [mul_assoc];omega
      have hhi : r-1<2*3^w*(L+1) := by rw [mul_assoc];omega
      have h5 := odd_harmonic_force hp hp3 ho hc h ht hu hl he h1 h2 hlo hhi
      have h6 := odd_top_length hp hp3 ho hc (by omega) ht hu hl he (by omega) h2 h5
      right;right;right
      refine ⟨w,?_⟩
      rcases h6 with h6|rfl|rfl|rfl
      · omega
      · exact .inl h5
      · exact .inr (.inl h5)
      exact .inr (.inr h5)
    have h5 := odd_top_length (w:=0) (L:=N) hp hp3 ho hc (by omega) ht hu hl he
      (by omega) (by omega) (by simpa using hn)
    exact .inr (.inr (.inl (by omega)))
  · exact .inl h
  exact .inr (.inl h)
#print axioms top_pattern
