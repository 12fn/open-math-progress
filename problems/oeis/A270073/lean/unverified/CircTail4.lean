import CircEight4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

theorem minimum_word (hn : 0<n) (hm : LeastMultiplier n m) :
    ¬8 ∣ m ∧ ∃ (x : Index n) (y : Index m), hit (value n x*value m y) ∧
      (∀ d : ℕ, 1<d → modQ d (value m y)≠0) ∧
      ∀ k : ℕ, 0<k → k < m → ∀ (u : Index n) (v : Index k), ¬hit (value n u*value k v) := by
  obtain ⟨x,y,ht⟩ := (double_word hn hm.positive).mp hm.rep
  have hh (p : ℕ) := primitive_tail (p:=p) hn hm (value_norm hm.positive y) ht
  refine ⟨fun h => hh (p:=2) (by decide) (vanishes ?_),x,y,ht,fun d => hh (p:=d),?_⟩
  · rw [value_norm hm.positive]; exact_mod_cast h
  intro k hk he u v h
  exact he.not_ge (hm.least k hk ((double_word hn hk).mpr ⟨u,v,h⟩))


end FourSquareRefinement.Circle
