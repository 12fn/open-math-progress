import Station
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)
open Spectrum (Index freq)

def allowance (m : ℕ) (u : ℝ) := u/(512*cycles m+1)

theorem quiet.low (hg : grid n ≠ 1) (hm : m+2≤4*bits n)
    (hu : 0≤u) (hz : 2*u≤cyl n D 1 α β)
    (h : quiet n D (width n m) α β (allowance m u)) (hi : i<height n) :
    u ≤ totalAt n D (width n m) i α β := by
  obtain ⟨hw,_,_,hh⟩ := tuned hg hm
  have hw' : 0<width n m := (Wide.grid_pos n).trans hw
  have he : 32*i/(width n m:ℝ)+1 ≤ 512*(cycles m:ℝ)+1 := by
    rw [add_le_add_iff_right,div_le_iff₀ (by positivity)]
    have ht : (i:ℝ) < 16*(cycles m:ℝ)*width n m := by exact_mod_cast hi.trans hh
    linarith
  have hv : 0≤allowance m u := by unfold allowance;positivity
  have hk := (h.to_field hw' hv i).trans (mul_le_mul_of_nonneg_left he hv)
  rw [allowance,div_mul_cancel₀ _ (by positivity)] at hk
  unfold totalAt
  linarith only [hz,(abs_le.mp ((Complex.abs_re_le_norm _).trans hk)).1]

def positive (n m : ℕ) (α β u : ℝ) :=
  ∀ d ∈ transition (spanT n), 2*u ≤ cyl n d 1 α β ∧
    quiet n d (width n m) α β (allowance m u)

theorem positive.suffices (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u) (h : positive n (laps j) α β u) :
    height n*u ≤ 8*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n) := by
  apply tuned_lower hn hs hg hm hv hu hj
  intro d hd a b _ hb
  have := Wide.peak_nn (laps j)
  exact (neg_nonpos.mpr (by positivity)).trans (sum_nonneg fun i hi =>
    sub_nonneg.mpr ((h d hd).2.low hg hm hu.le (h d hd).1 ((mem_Ico.mp hi).2.trans_le hb)))

theorem stationary (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u) (hh : 8*(1+LogBound.tau n)<height n*u) :
    ∃ d ∈ transition (spanT n), cyl n d 1 α β < 2*u ∨
      ∃ z ∈ tones d (width n (laps j)),
        allowance (laps j) u < ‖sweep n d (width n (laps j)) α β (freq z)‖ := by
  by_contra! he
  have hp : positive n (laps j) α β u := fun d hd => he d hd
  have hj' := hp.suffices hn (Wide.shallow_of hn hf ha) hg hm hv hu hj
  have h : OMA.S_oeis_a262954.a n ≤ 1 := by
    by_contra! h
    exact hf ⟨fun _ => by omega, fun h' => by omega⟩
  exact hh.not_ge (hj'.trans (by gcongr;exact_mod_cast h))

end
end A262954.Window
