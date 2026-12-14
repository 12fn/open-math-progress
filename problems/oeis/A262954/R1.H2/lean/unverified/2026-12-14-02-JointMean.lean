import Envelope
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def combined (n d : ℕ) : ℝ :=
  if d%2=1 then (mean 1 n d).re + (mean 2 n d).re else 0

theorem combined_at (hd : d%2=1) (n : ℕ) :
    combined n d = (share 1 n d * (chi 1 d:ℝ) + (chi 2 d:ℝ))*(blocked n d).card/d := by
  rw [combined,if_pos hd,site_eq hd,site_eq hd,show share 2 n d=1 by simp [share]]
  ring

theorem model_eq (hn : 40000000<n) (hi : i<height n) :
    (model n i).re = partialSum
      (fun d => Majority.weight (spanT n) (12*bits n) (res n i) d * combined n d)
      (2*spanT n) := by
  have hh : (Ioc 0 (2*spanT n)).filter (fun d => d%2=1) = roughSet 2 (2*spanT n) := by
    ext d;rw [mem_filter,mem_Ioc,odd_mem];tauto
  rw [model,Complex.add_re,whole_eq_avg (setup hn) hi,whole_eq_avg (setup hn) hi]
  unfold whole partialSum combined
  simp only [mul_ite,mul_zero,← sum_filter,hh,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

theorem range_mean (ht : 2<T) (hr : R≤T^2) (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ d, start T 1 ≤ d → d ≤ 2*T → u ≤ partialSum f d) :
    2*u ≤ partialSum (fun d => Majority.weight T m R d * f d) (2*T) := by
  have hp : 0<T := by omega
  have hy := start_le (by decide : 0<1) (show 1≤2*T by omega)
  rw [Nat.div_one] at hy
  obtain ⟨b,hb,hmax⟩ := exists_max_image (Icc (start T 1) (2*T)) (partialSum f)
    (nonempty_Icc.mpr hy)
  have hh : within f (start T 1) (2*T) u (partialSum f b) :=
    fun d hl hu => ⟨h d hl hu,hmax d (mem_Icc.mpr ⟨hl,hu⟩)⟩
  have he := (weighted_within (w:=Majority.weight T m R) (start_pos ..) hy hh
    (fun i hi hi' => by simpa using first_flat hp (by decide : 0<1) m R hi hi')
    (weight_nn hp hr m) (weight_anti hp hr m)).1
  rwa [show Majority.weight T m R 1 = 2 by rw [Majority.weight,if_pos (by omega)]] at he

theorem joint_bound (hn : 40000000<n) (hi : i<height n)
    (h : ∀ d, start (spanT n) 1 ≤ d → d ≤ 2*spanT n → u ≤ partialSum (combined n) d) :
    2*u ≤ (model n i).re := by
  have hu := (setup hn).upper
  have ht : 2<spanT n := by by_contra! hh;nlinarith
  rw [model_eq hn hi]
  exact range_mean ht (by unfold res;omega) _ _ h

end
end A262954.Wide
