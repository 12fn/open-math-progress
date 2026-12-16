import Planned
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def endB (b : ℕ) := b/2+3
theorem top_half (n : ℕ) : 2*spanT n ≤ 2^endB (bits n) := by
  have h : (8*n+1).sqrt ≤ 2^(bits n/2+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul]
    exact (Nat.le_sqrt'.mp le_rfl).trans ((Majority.precision n).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hp : 0<2^(bits n/2+1) := by positivity
  rw [endB,show bits n/2+3 = (bits n/2+1)+2 by omega,pow_add,spanT]
  omega

theorem test.smaller (ht : test n Z X k s j δ u) (hx : Y≤X) (hy : 2*spanT n≤Y) :
    test n Z Y k s j δ u := by
  obtain ⟨a,b,c,_,d,e⟩ := ht
  exact ⟨a,b,c,hy,hx.trans d,e⟩

theorem LargeAt.readyHalf (g : LargeAt n w) :
    test n (Window.zone w) (2^endB (bits n)) (bits n+1) (400*w) (64*w) (slack w) (scaleUp w) := by
  apply g.ready.smaller _ (top_half n)
  have := g.linear
  have := g.wide
  exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)

def part (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem part_mem : p∈part a b ↔ (a<p ∧ p≤b) ∧ p.Prime := by
  simp only [part,mem_filter,mem_Ioc]

theorem part_primes (ha : 2≤a) (hb : b≤Q) : part a b ⊆ primesTo Q := by
  intro p hp
  obtain ⟨⟨hl,hr⟩,hh⟩ := part_mem.mp hp
  exact mem_primesTo.mpr ⟨hr.trans hb,hh,by omega⟩

theorem part_drift (ha : 2≤a) (b n : ℕ) : ∑ p ∈ part a b,stepB n p = drift (part a b) n :=
  sum_congr rfl fun _ hp => tilt_eq (part_primes ha le_rfl hp) _

theorem part_add (ha : a≤d) (hb : d≤b) (n : ℕ) :
    drift (part a b) n = drift (part a d) n + drift (part d b) n := by
  have he : part a b = part a d ∪ part d b := by
    ext p
    simp only [part_mem,mem_union]
    by_cases h : p.Prime <;> simp [h] <;> omega
  have hd : Disjoint (part a d) (part d b) := by
    rw [disjoint_left]
    intro p hp hq
    exact (part_mem.mp hq).1.1.not_ge (part_mem.mp hp).1.2
  rw [he,drift,sum_union hd,drift,drift]

end
end A262954.Window
