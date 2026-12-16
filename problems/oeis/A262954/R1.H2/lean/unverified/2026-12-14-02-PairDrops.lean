import Angles
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def dropAt (f : ℝ → ℝ) (T d R : ℕ) := f (angle T R d) - f (angle T R (d+1))

def plusDrop (T m d R : ℕ) :=
  if d=start T 1 then 2 else dropAt (roll m) T d R

def minusDrop (T m d R : ℕ) :=
  if d=start T 1 then vote m (angle T R (d+1)) else dropAt (slack m) T d R

theorem paired (ht : 2<T) (hd : start T 1 ≤ d) (m R : ℕ) :
    Majority.weight T m R d - Majority.weight T m R (d+1) =
      plusDrop T m d R - minusDrop T m d R := by
  rw [as_vote ht (show start T 1<d+1 by omega),plusDrop,minusDrop]
  split
  · rename_i h
    rw [Majority.weight,if_pos (by rw [h];exact (start_cut ht).1)]
  rw [as_vote ht (by omega)]
  unfold dropAt slack
  ring

theorem drop_mono {f g : ℝ → ℝ} (hf : Rising f g u) (ht : 2<T)
    (hd : start T 1 < d) (hu : U≤R) (hr : R≤T^2) :
    0 ≤ dropAt f T d U ∧ dropAt f T d U ≤ dropAt f T d R := by
  have hh := (angle_in ht (hu.trans hr) (show start T 1<d+1 by omega)).1
  have he := angle_anti ht (hu.trans hr) hd
  exact ⟨sub_nonneg.mpr (hf.le hh he (angle_in ht (hu.trans hr) hd).2),
    hf.diff_le hh he (angle_mono hu T _) (angle_in ht hr hd).2 (angle_gap ht hu hd)⟩

theorem plus_mono (ht : 2<T) (hd : start T 1 ≤ d) (hu : U≤R) (hr : R≤T^2) (m : ℕ) :
    0 ≤ plusDrop T m d U ∧ plusDrop T m d U ≤ plusDrop T m d R := by
  unfold plusDrop
  split
  · norm_num
  exact drop_mono (rising_roll m) ht (by omega) hu hr

theorem minus_mono (ht : 2<T) (hd : start T 1 ≤ d) (hu : U≤R) (hr : R≤T^2) (m : ℕ) :
    0 ≤ minusDrop T m d U ∧ minusDrop T m d U ≤ minusDrop T m d R := by
  unfold minusDrop
  split
  · have ha := angle_in ht (hu.trans hr) (by omega : start T 1<d+1)
    exact ⟨vote_nn ha.1 ha.2 m, vote_mono ha.1 (angle_mono hu ..)
      (angle_in ht hr (by omega : start T 1<d+1)).2 m⟩
  exact drop_mono (rising_slack m) ht (by omega) hu hr

def transition (T : ℕ) := Icc (start T 1) (2*T)

end
end A262954.Wide
