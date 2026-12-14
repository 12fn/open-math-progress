import PencilBack
namespace FourSquareRefinement.Pencil
open Blade

theorem rational {H c k a R : ℤ} (hk : k≠0) (hh : H=det c k*a^2-R^2) :
    RNorm (det c k) H ↔ RNorm 1 H := by
  by_cases h0 : H=0
  · rw [h0]; exact iff_of_true ⟨0,0,by simp⟩ ⟨0,0,by simp⟩
  have hn : RNorm (-(det c k:ℚ)) (-1) := by
    refine ⟨(c:ℚ)/k,1/k,?_⟩
    have : (k:ℚ)≠0 := by exact_mod_cast hk
    unfold det
    push_cast
    field_simp
    ring
  have hm : RNorm (-(det c k:ℚ)) (-(H:ℚ)) := by
    refine ⟨R,a,?_⟩
    rw [hh]
    push_cast
    ring
  have ht := hn.mul hm
  rw [neg_mul_neg,one_mul] at ht
  have hd : (det c k:ℚ)≠0 := by exact_mod_cast (detPos c hk).ne'
  have hu := RNorm.switch (by exact_mod_cast h0 : (H:ℚ)≠0) hd (by decide : (-1:ℚ)≠0)
    (by simpa using ht)
  simpa using hu

theorem ofSearch {n : ℕ} {a b : ℤ} (hn : (n:ℤ)=a^2+3*b^2) (ha : a≠0)
    (hs : search a b) : Good n := by
  obtain ⟨_,_,_,_,h,hb⟩ := (searchIff ha).mp hs
  exact sphereGood hn h hb

end FourSquareRefinement.Pencil
#print axioms FourSquareRefinement.Pencil.rational
#print axioms FourSquareRefinement.Pencil.ofSearch
