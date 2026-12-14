import R56
namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

theorem avoids {N h z p : ℕ} {R : Finset ℕ} {c : Color} {i : Cell}
    (hp : p.Prime) (hl : 2 < p) (hy : p ≤ depth (order N)) (hi : i.1+i.2 ≤ 2*N)
    (hz : z ∈ cloud N h R c i) :
    z%p ≠ leftRoot N p i.1 c.1 ∧ z%p ≠ rightRoot N p i.2 c.2 := by
  obtain ⟨_,x,y,_,hx,hy',hx₀,hy₀,ha,hb,_⟩ := label_info hi hz
  constructor
  · intro he
    have ht := left_eq hl N i.1 c.1
    rw [← he] at ht
    have hh : i.1+1+z ≡ 2*N+rootAt p c.1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show i.1+1+z=2*N+(x+1) by omega] at hh
    have hu : x+1 ≡ rootAt p c.1 [MOD p] := Nat.ModEq.add_left_cancel' _ hh
    exact rootAt_avoid hp hl (by omega) ha
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))
  · intro he
    have ht := right_eq hl N i.2 c.2
    rw [← he] at ht
    have hh : rootAt p c.2 + z ≡ 2*N+i.2+1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show 2*N+i.2+1=y+1+z by omega] at hh
    have hu : y+1 ≡ rootAt p c.2 [MOD p] := Nat.ModEq.add_right_cancel' _ hh.symm
    exact rootAt_avoid hp hl (by omega) hb
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))

theorem roots {N h p : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 8 ≤ large (order N)) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N)
    (hp : p ∈ allowed N i j) :
    let w := (support (cloud N h R c i ∩ cloud N h R c j) p).card
    (i ≠ j → w + 3 ≤ p) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w + 4 ≤ p) := by
  intro w
  obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
  simp only [banned,mem_union,not_or] at hb
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hb
  obtain ⟨hpp,hl,hy⟩ := prime_info.mp hp
  have hl' : 2 < p := by omega
  have ht (z) (hz : z ∈ cloud N h R c i ∩ cloud N h R c j) :=
    And.intro (avoids hpp hl' hy hi (mem_inter.mp hz).1)
      (avoids hpp hl' hy hj (mem_inter.mp hz).2)
  have ha := cross_ne hk hp h₃ N c.1 c.2
  have hd := cross_ne hk hp h₄ N c.1 c.2
  have he := cross_ne hk hp h₅ N c.1 c.2
  have hf := cross_ne hk hp h₆ N c.1 c.2
  have hL := fun h => left_ne hpp hl' h₁ h N c.1
  have hR := fun h => right_ne hpp hl' h₂ h N c.2
  have l (u) : leftRoot N p u c.1 < p := Nat.mod_lt _ hpp.pos
  have r (u) : rightRoot N p u c.2 < p := Nat.mod_lt _ hpp.pos
  constructor
  · intro h
    by_cases h' : i.1 = j.1
    · have h'' : i.2 ≠ j.2 := fun he => h (Prod.ext h' he)
      exact Triple.support_three (l _) (r _) (r _) ha hd (hR h'')
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).1.2,(ht z hz).2.2⟩)
    · exact Triple.support_three (l _) (l _) (r _) (hL h') ha he
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2⟩)
  · intro u v
    exact Four.support_four (l _) (l _) (r _) (r _) (hL u) ha hd he hf (hR v)
      (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2,(ht z hz).2.2⟩)
end A239428.Grid
