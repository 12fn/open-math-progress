import MaskSegments
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem drop_inner (ht : 2<T) (hd : d≤2*T) (m R : ℕ) :
    (∑ b ∈ transition T, if d≤b then plusDrop T m b R-minusDrop T m b R else 0) =
      Majority.weight T m R d := by
  have hl := start_cut ht
  have he : (transition T).filter (fun b => d≤b) = Icc (max d (start T 1)) (2*T) := by
    ext; simp [transition];omega
  rw [← sum_filter,he,sum_congr rfl (fun b hb =>
    (paired ht (le_trans (le_max_right ..) (mem_Icc.mp hb).1) m R).symm),
    mass_identity (Majority.weight T m R) (by omega),
    weight_stop m T R (2*T+1) (by omega),sub_zero]
  rcases le_total d (start T 1) with hh|hh
  · rw [max_eq_right hh,Majority.weight,Majority.weight,if_pos hl.1,if_pos (by omega)]
  rw [max_eq_left hh]

theorem drop_formula (ht : 2<T) (m R : ℕ) (f : ℕ → ℝ) :
    BoxSum.block (fun d => Majority.weight T m R d*f d) 0 (2*T) =
      ∑ b ∈ transition T, (plusDrop T m b R-minusDrop T m b R)*BoxSum.block f 0 b := by
  have he (b) (hb : b ∈ transition T) :
      BoxSum.block f 0 b = ∑ d ∈ Ioc 0 (2*T), if d≤b then f d else 0 := by
    have hh := (mem_Icc.mp hb).2
    rw [← sum_filter,show (Ioc 0 (2*T)).filter (fun d => d≤b) = Ioc 0 b by
      ext; simp only [mem_filter,mem_Ioc];omega]
    rfl
  rw [sum_congr rfl (fun b hb => congrArg (fun s => (plusDrop T m b R-minusDrop T m b R)*s)
    (he b hb))]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => by
    dsimp only
    rw [← drop_inner ht (mem_Ioc.mp hd).2, sum_mul]
    exact sum_congr rfl fun b _ => by simp only [ite_mul,zero_mul,mul_ite,mul_zero]

theorem span_big (hn : 40000000<n) : 2<spanT n := by
  have := (setup hn).upper;by_contra! hh;nlinarith

def drops (n d i : ℕ) :=
  plusDrop (spanT n) (12*bits n) d (res n i) - minusDrop (spanT n) (12*bits n) d (res n i)

theorem osc_front (hn : 40000000<n) (hi : i<height n) :
    (oscillatory n i).re = ∑ d ∈ transition (spanT n), drops n d i*front n i d := by
  rw [osc_eq hn hi]
  exact drop_formula (span_big hn) _ _ _

end
end A262954.Wide
