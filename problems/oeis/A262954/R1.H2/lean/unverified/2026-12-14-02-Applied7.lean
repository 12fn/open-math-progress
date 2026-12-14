import Control7
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
structure Profile (c n T : ℕ) where
  j : ℕ
  Y : ℕ
  u : ℝ
  ε : ℝ
  v : ℝ
  early : 0<Y
  limit : 2*(7^(4*j)*Y)<T
  positive : 0≤u
  posE : 0≤ε
  posV : 0≤v
  tail : near c n Y (2*T) u ε
  full : near c n 1 (2*T) u v

def Profile.bound (p : Profile c n T) : ℝ :=
  3*p.u/7 - 22*p.ε/3 - 16*p.v/(3*7^p.j)

theorem Profile.floor (p : Profile c n T) (g : Data n H T) (hi : i<H) (m : ℕ) :
    p.bound ≤ (avg c n H T m i).re := by
  let w := Majority.weight T m (res n i)
  let k := 4*p.j+2*T
  have ht := p.limit
  have hp := p.early
  have hy := Nat.le_mul_of_pos_left p.Y (by positivity : 0<7^(4*p.j))
  have hh : 2*T<7^(k+1) := by
    exact lt_of_le_of_lt (by unfold k;omega : 2*T≤k+1) (Nat.lt_pow_self (by decide : 1<7))
  have hf (d) (hd : d≤7^(4*p.j)*p.Y) : w d=2 := by
    unfold w
    rw [Majority.weight,if_pos (by omega)]
  have h₁ : w 1=2 := hf _ (by omega)
  have hr : res n i ≤ T^2 := by unfold res;have := g.upper;omega
  have hwn := weight_nn g.pos hr m
  have hwa := weight_anti g.pos hr m
  have he := estimate hp (by omega) hh p.posE p.posV p.tail p.full w (weight_stop _ _ _)
    (fun d _ hd => (hf d hd).trans h₁.symm) hwn hwa
  have hl : 3/14*w 1 ≤ local7 c n k w 1 := by
    have hh' := (seven_bounds n c 1 k (scaled w 1) (fun i => hwn _)
      (fun i => hwa (Nat.mul_le_mul_right 1 (Nat.pow_le_pow_right
        (by decide : 0<7) (Nat.le_succ i))))).1
    simpa only [local7,scaled,pow_zero,one_mul] using hh'
  rw [h₁] at hl he
  rw [whole_eq_avg g hi,Profile.bound]
  have hg := mul_le_mul_of_nonneg_left hl p.positive
  change p.bound ≤ whole c n (2*T) w
  unfold Profile.bound
  unfold k at hg
  rw [show 16*p.v/(3*7^p.j) = (8/3)/7^p.j*p.v*2 by ring]
  linarith only [hg,(abs_le.mp he).1]

theorem from_profile (hn : 40000000<n) (hf : ¬GoalAt n)
    (a : Profile 1 n (spanT n)) (b : Profile 2 n (spanT n)) (hu : 0≤a.bound+b.bound) :
    ∃ r<height n, locked n r ∧ measure n r (oscillatory n) ≤
      8/(↑(8*n+1:ℕ):ℝ)-length n*(a.bound+b.bound)/216 := by
  apply defeat hn hf hu
  intro i hi
  rw [model,Complex.add_re]
  exact add_le_add (a.floor (setup hn) hi _) (b.floor (setup hn) hi _)

end
end A262954.Wide
