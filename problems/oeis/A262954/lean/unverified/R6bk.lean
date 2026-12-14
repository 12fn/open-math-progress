import R6bj
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

structure Factor (n Z p : ℕ) : Prop where
  prime : p.Prime
  red : p%4=3
  large : Z < p
  two : 2 ≤ (blocked n p).card
  lo : 999*unit (8*n+1) ≤ Real.log p
  hi : Real.log p ≤ 1001*unit (8*n+1)

theorem first (g : Setup n Z Y K L) (hl : 5 ≤ L)
    (hv : 2*(50+2*surplus) ≤ width Z L) :
    (∃ p, Factor n Z p) ∨ Test 1 n Z (root n) (8*n+1) (gain K L / 2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pivot_range g hl
  have ht := le_trans (by linarith only [g.log] : 0 ≤ Real.log Z) h₁
  have hu (p) (hp : p ∈ fieldP (pivot n Z) (width Z L)) : Z < p := by
    have he := (Real.log_lt_log_iff (by exact_mod_cast (Nat.zero_lt_of_lt g.fine.1) : (0:ℝ)<Z)
      (by exact_mod_cast (inP hp).1.pos)).mp (h₁.trans_lt (inP hp).2.2.1)
    exact_mod_cast he
  rcases prime_or _ ht g.fine.1 g.posK g.posL h₄ hv n with ⟨p,hp,he⟩ | he
  · obtain ⟨h₅,h₆,h₇,h₈⟩ := inP hp
    exact Or.inl ⟨p,h₅,h₆,hu p hp,he,h₂.trans h₇.le,h₈.trans h₃⟩
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  refine Or.inr ⟨hr,?_⟩
  intro A i hi
  obtain ⟨ha,hb,hc,hd⟩ := MainWeight.ends g.small hi
  refine ⟨ha,hb,hc,hd,?_⟩
  let X := leftEnd (root n) A i
  have ht₁ := Real.log_le_log (by exact_mod_cast hr : (0:ℝ)<root n)
    (by exact_mod_cast (left_box hr hi).1 : (root n:ℝ)≤X)
  have ht₂ := Real.log_le_log (by exact_mod_cast ha : (0:ℝ)<X)
    (by exact_mod_cast hb : (X:ℝ)≤↑(4*root n:ℕ))
  have hw := g.short hl
  rw [Nat.cast_ofNat] at hw
  have hf : (5:ℕ)*(pivot n Z + width Z L) ≤ Real.log X := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₁,(log_root n).1,hw,g.log]
  have hf' : Real.log X ≤ (5:ℕ)*pivot n Z + Real.log Z := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₂,(log_root n).2,g.log]
  have hs : fieldP (pivot n Z) (width Z L) ⊆ ps Z X := by
    intro p hp
    have hh := (Real.log_le_log_iff (by exact_mod_cast (inP hp).1.pos : (0:ℝ)<p)
      (by exact_mod_cast ha : (0:ℝ)<X)).mp ((inP hp).2.2.2.trans (by
        rw [Nat.cast_ofNat] at hf;linarith only [hf,ht,width_pos g.fine.1 g.posL]))
    exact mem_ps.mpr ⟨hu p hp,by exact_mod_cast hh,(inP hp).1⟩
  have hv' := (MainWeight.root_bound g.small).trans g.big
  have h₅ := gain_bound g.posK g.fine ha g.big (hb.trans hv') g.posL hl hs
    (fun p h => ⟨(inP h).2.2.1.le,(inP h).2.2.2⟩) ht he g.cells hf hf'
  linarith only [h₅,pos_one g.posK g.fine hc g.big (hd.trans hv'),g.power]

end
end Divide

end A262954
