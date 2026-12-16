import Cyl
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

def floors (n W : ℕ) (α β u ε : ℝ) :=
  ∀ d ∈ transition (spanT n), floorSum (fun i => totalAt n d W i α β-u) (height n) ε

theorem lit_floor (hn : 40000000<n) (hs : shallow n (2*spanT n)) (he : 0≤ε)
    (hf : floors n W α β u ε) (m : ℕ) :
    floorSum (fun i => (lit n m W i α β).re-2*u) (height n) ((2+peak m)*ε) := by
  intro a b ha hb
  have hh (i) (hi : i ∈ Ico a b) :
      (lit n m W i α β).re-2*u = ∑ d ∈ transition (spanT n),
      fall n m d i * (totalAt n d W i α β-u) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,fall_sum hn]
    rw [lit_fall hn hs ((mem_Ico.mp hi).2.trans_le hb)]
  rw [sum_congr rfl hh,sum_comm]
  apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (Wide.mass_plus
    (span_big hn) (Wide.setup hn).upper m) he))
  rw [sum_mul,← sum_neg_distrib]
  exact sum_le_sum fun d hd => ((hf d hd).taper hn hd m) a b ha hb

theorem lower_a (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : m+2≤4*bits n) (hv : oriented α β)
    (he : 0≤ε) (hf : floors n (width n m) α β u ε) :
    2*length n*u ≤ budget n + 4*height n*limit n*(3/4:ℝ)^m + (2+peak m)*ε := by
  obtain ⟨hw,_,ha,_⟩ := tuned hg hm
  have hh : 2*length n*u - (2+peak m)*ε ≤
      (smear (width n m) (length n) (cycles m)
        (fun i => lit n m (width n m) i α β) 0).re := by
    apply Wide.smear_lower ((Wide.grid_pos n).trans hw)
      (by omega : 0+length n+cycles m*width n m≤height n)
    intro b hb
    have h := lit_floor hn hs he hf m b (b+length n) (by omega) hb
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul] at h
    linarith only [h]
  exact sub_le_iff_le_add.mp (hh.trans ((le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (hv.lit_bound hn hs hg hm))))

theorem tuned_lower (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u)
    (hf : floors n (width n (laps j)) α β u (height n*u/(4*(2+peak (laps j))))) :
    height n*u ≤ 8*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n) := by
  have hp := Wide.peak_nn (laps j)
  have hh := lower_a hn hs hg hm hv (by positivity) hf
  have h₁ : (2+peak (laps j))*(height n*u/(4*(2+peak (laps j)))) = height n*u/4 := by
    field_simp
  rw [h₁] at hh
  have hl : 4*height n*limit n*(3/4:ℝ)^(laps j) ≤ height n*u/4096 := by
    calc
      _ ≤ 4*height n*(2^j*u)*(3/4:ℝ)^(laps j) := by gcongr
      _ = (4*height n*u)*((2:ℝ)^j*(3/4:ℝ)^(laps j)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (laps_bound j)
        (by positivity : (0:ℝ)≤4*height n*u)).trans_eq (by ring)
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast Wide.length_large n
  unfold budget at hh
  linarith only [hh,hl,mul_le_mul_of_nonneg_right h hu.le,
    show (0:ℝ)≤height n*u by positivity]

end
end A262954.Window
