import OneSide
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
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

theorem floorSum.square (hf : floorSum f (height n) ε) (hr : r < height n) :
    floorSum (fun i => Wide.square n r i*f i) (height n) ε := by
  let z := coord 1 (height n) r
  let t := coord 1 (height n)
  let p := fun i => max 0 (z-t i)^2 + (1-z)^2
  let v := fun i => (1-z)^2 - max 0 (t i-z)^2
  have hz : 0≤z := location_nn ..
  have hz' : z≤1 := coord_upper hr
  have hl (i) (hi : i≤height n) : t i ≤ 1 := by
    rw [show t i = i/(height n:ℝ) from Wide.location n i,div_le_one (by exact_mod_cast (show 0<height n by omega))]
    exact_mod_cast hi
  have he (i) : Wide.square n r i = p i-v i := by
    change (t i-z)^2 = _
    unfold p v
    rcases le_total (t i) z with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)];ring
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)];ring
  simp_rw [he]
  rw [← one_mul ε]
  refine hf.weigh (p:=p) (v:=v) ?_ ?_ ?_
  · intro i hi
    unfold p v
    exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left ..)
      (max_le (by linarith only [hz']) (sub_le_sub (hl i hi) le_rfl)) _),
      (sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))⟩
  · intro i hi
    have h : t i ≤ t (i+1) := location_le (Nat.le_succ _) n
    exact ⟨sub_le_sub le_rfl (pow_le_pow_left₀ (le_max_left ..)
      (max_le_max le_rfl (sub_le_sub h le_rfl)) _),
      add_le_add (pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl (sub_le_sub le_rfl h)) _) le_rfl⟩
  intro i hi
  apply (add_le_add (pow_le_pow_left₀ (le_max_left ..)
    (max_le hz (sub_le_self z (location_nn n i))) 2) le_rfl).trans
  nlinarith only [hz,hz']

def fall (n m d i : ℕ) :=
  plusDrop (spanT n) m d (res n i) - minusDrop (spanT n) m d (res n i)

theorem floorSum.taper (hn : 40000000<n) (hf : floorSum f (height n) ε)
    (hd : d ∈ transition (spanT n)) (m : ℕ) :
    floorSum (fun i => fall n m d i*f i) (height n) (plusDrop (spanT n) m d (8*n+1)*ε) := by
  have ht := span_big hn
  have hh := (mem_Icc.mp hd).1
  have hr := (Wide.setup hn).upper
  have hl (i) : res n i ≤ 8*n+1 := by unfold res;omega
  refine hf.weigh (p:=fun i => plusDrop (spanT n) m d (res n i))
    (v:=fun i => minusDrop (spanT n) m d (res n i)) ?_ ?_ ?_
  · intro i hi
    refine ⟨(Wide.minus_mono ht hh (hl i) hr m).1,sub_nonneg.mp ?_⟩
    rw [← Wide.paired ht hh]
    exact sub_nonneg.mpr (Wide.weight_anti (by omega) ((hl i).trans hr) m (Nat.le_succ _))
  · intro i _
    have hu : res n (i+1) ≤ res n i := by
      have : i^4≤(i+1)^4 := Nat.pow_le_pow_left (Nat.le_succ i) 4
      unfold res;omega
    exact ⟨(Wide.minus_mono ht hh hu ((hl i).trans hr) m).2,
      (Wide.plus_mono ht hh hu ((hl i).trans hr) m).2⟩
  exact fun i _ => (Wide.plus_mono ht hh (hl i) hr m).2

end
end A262954.Window
