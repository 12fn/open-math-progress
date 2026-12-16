import Third
import Hyper
namespace A270706
namespace Curve
open Finset
noncomputable section

theorem spacing {N X σ L : ℝ} (a b c d : Pt N X σ) (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : lattice a) (hb : lattice b) (hc : lattice c) (hd : lattice d)
    (h1 : a.x < b.x) (h2 : b.x < c.x) (h3 : c.x < d.x)
    (h4 : d.x-a.x < L) (hl : 10*L^6 ≤ X) : False := by
  have hx : 0 < X := by linarith [a.bounds]
  have hL : 0 < L := by linarith
  have hba : 0 < b.x-a.x := by linarith
  have hca : 0 < c.x-a.x := by linarith
  have hcb : 0 < c.x-b.x := by linarith
  have hda : 0 < d.x-a.x := by linarith
  have hdb : 0 < d.x-b.x := by linarith
  have hdc : 0 < d.x-c.x := by linarith
  have hh : 0 < det₃ a b c d := by unfold det₃; positivity
  have hm : det₃ a b c d < L^6 := by
    calc
      _ ≤ (d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x) := by
        unfold det₃
        gcongr <;> linarith
      _ = (d.x-a.x)^6 := by ring
      _ < L^6 := by gcongr
  obtain ⟨hp,hu⟩ := slope₃_bounds a b c d hs
  obtain ⟨z,hz⟩ := clear₃ a b c d ha hb hc hd
  have hz0 : (0:ℝ) < z := hz.symm ▸ mul_pos hh hp
  have hz1 : (1:ℝ) ≤ z := by
    have : 0 < z := by exact_mod_cast hz0
    exact_mod_cast (show 1 ≤ z by omega)
  rw [hz] at hz1
  have ht := hz1.trans (mul_le_mul_of_nonneg_left hu hh.le)
  rw [←mul_div_assoc,le_div_iff₀ hx] at ht
  linarith

def loc (σ : ℤ) (i : ℕ) := σ*((i:ℤ)+1)
def rawY (n : ℕ) (σ : ℤ) (i : ℕ) := (shift n (loc σ i)).toNat

lemma loc_shift {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (n i : ℕ) :
    shift n (loc σ i) = 8*(n:ℤ)+1-4*((i:ℤ)+1)^3*(i+1+σ) := by
  rcases hs with rfl|rfl <;> unfold loc shift <;> ring

lemma window {σ : ℤ} {n X i : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hi : i < X) :
    (4*(X:ℤ)^2)^2 < shift n (loc σ i) := by
  have ht : (i:ℤ)+1 ≤ X := by omega
  have hs' : (i:ℤ)+1+σ ≤ 2*X := by omega
  have hy : 0 ≤ (i:ℤ)+1+σ := by omega
  have h : 4*((i:ℤ)+1)^3*(i+1+σ) ≤ 4*(X:ℤ)^3*(2*X) := by gcongr
  have hn' : 3*(X:ℤ)^4 ≤ n := by exact_mod_cast hn
  rw [loc_shift hs]
  linarith

def axial (n X : ℕ) (σ : ℤ) :=
  (range X).filter fun i => (rawY n σ i).sqrt^2 = rawY n σ i

lemma lift_point {σ : ℤ} {n X i : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hi : i ∈ axial n X σ) :
    ∃ a : Pt (8*(n:ℝ)+1) X σ, a.x = (i:ℝ)+1 ∧ lattice a := by
  obtain ⟨hr,he⟩ := mem_filter.mp hi
  have hl := mem_range.mp hr
  have hw := window hs hn hl
  let v := (rawY n σ i).sqrt
  have eq : (v:ℤ)^2 = shift n (loc σ i) := by
    rw [←Nat.cast_pow,show v^2 = _ from he,rawY,Int.toNat_of_nonneg
      (le_trans (sq_nonneg _) hw.le)]
  have hmin : 4*(X:ℤ)^2 ≤ v := by nlinarith
  rw [loc_shift hs] at eq
  have er : (v:ℝ)^2 = 8*(n:ℝ)+1-4*((i:ℝ)+1)^3*(i+1+(σ:ℝ)) := by exact_mod_cast eq
  refine ⟨⟨(i:ℝ)+1,v,⟨by simp,by exact_mod_cast hl⟩,by exact_mod_cast hmin,
    by linarith⟩,rfl,⟨⟨(i:ℤ)+1,?_⟩,⟨v,?_⟩⟩⟩ <;> dsimp <;> push_cast <;> rfl

end
end Curve
end A270706
