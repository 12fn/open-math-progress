import LimitPlan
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

theorem LargeAt.tauSmall (g : LargeAt n w) :
    8*(1+n.divisors.card)*2^(20*w) < height n := by
  have hn : 0<n := (show 0<40000000 by decide).trans g.big
  have ht : 0<n.divisors.card :=
    Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  have h : 3*(8*(1+n.divisors.card)*2^(20*w)) ≤ 2^(6+20*w)*n.divisors.card := by
    rw [pow_add,← mul_assoc 3,mul_right_comm (2^6)]
    exact Nat.mul_le_mul_right _ (by omega)
  apply h.trans_lt
  apply (Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mp
  rw [mul_pow,← pow_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Mesh.tau_bound (by decide : 0<8) n))
  rw [show Mesh.tax 8 = 2^6144 by
        change ((2^3:ℕ)^8)^256 = _
        rw [← pow_mul,← pow_mul],← mul_assoc,← pow_add]
  have hq := (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : (6+20*w)*8+6144≤6200+160*w)).trans_lt g.spare
  have hh := Nat.mul_lt_mul_of_pos_right hq hn
  apply hh.trans
  rw [← sq,show (8:ℕ)=4*2 by decide,pow_mul]
  exact Nat.pow_lt_pow_left g.hgt (by decide)

theorem LargeAt.ready (g : LargeAt n w) :
    test n (Window.zone w) (2^(bits n+1)) (bits n+1) (400*w) (64*w) (slack w) (scaleUp w) := by
  have hw := g.wide
  have hl := g.linear
  have hu := seed_floor hw
  refine ⟨g.zone,g.zone_start,g.cut,g.top,le_rfl,g.budget,g.grid,by unfold laps;omega,
    lt_of_lt_of_le (by positivity) hu,g.threshold,?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),LogBound.tau]
  exact_mod_cast g.tauSmall

theorem LargeAt.force (g : LargeAt n w) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    ¬calm n (Window.zone w) (2^(bits n+1)) (slack w) ∨ burst n (64*w) (scaleUp w) :=
  drift_test g.big hf ha g.ready

end
end A262954.Window
