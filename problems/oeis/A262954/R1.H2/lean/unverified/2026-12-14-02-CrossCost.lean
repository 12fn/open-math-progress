import AvgSharp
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
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
theorem quad_second (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (x^2+y^2)^2 ≤
      4*(2*(H:ℝ)^2*har (2*H^2)^7) := by
  have ha : ∀ z ∈ LogBound.box H, normSq z ∈ Icc 0 (2*H^2) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.zero_le _,by
      unfold normSq; rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left (mem_range.mp hx).le _)
        (Nat.pow_le_pow_left (mem_range.mp hy).le _)⟩
  have hh := tau_zero_moment (k:=3) (by decide) (2*H^2)
  push_cast at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  have eq := sum_fiberwise_of_maps_to ha (fun z => LogBound.tau (normSq z)^2)
  rw [LogBound.box,sum_product] at eq
  change ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (normSq (x,y))^2 ≤ _
  rw [← eq]
  apply sum_le_sum
  intro i _
  have h : ∑ z ∈ LogBound.box H with normSq z=i, LogBound.tau (normSq z)^2 =
      ∑ _z ∈ LogBound.box H with normSq _z=i, LogBound.tau i^2 := by
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← show LogBound.box H=range H ×ˢ range H from rfl,h,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp
  · exact (mul_le_mul_of_nonneg_right (gauss_card H hi)
      (pow_nonneg (tau_pos _) 2)).trans_eq (by ring)

theorem linear_pair (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (Nat.dist x y)^2*LogBound.tau (x+y)^2 ≤
      2*(2*(H:ℝ)*har (2*H)^3)^2 := by
  let T := Icc 0 (2*H)
  let f (z : ℕ × ℕ) := (decide (z.1 ≤ z.2),Nat.dist z.1 z.2,z.1+z.2)
  let g (z : Bool × ℕ × ℕ) := LogBound.tau z.2.1^2*LogBound.tau z.2.2^2
  let W := (univ : Finset Bool) ×ˢ T ×ˢ T
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨r,s⟩ h
    simp [f,Nat.dist,Prod.ext_iff] at h
    simp only [Prod.mk.injEq]
    omega
  have hs : (LogBound.box H).image f ⊆ W := by
    intro z hz
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp hz
    simp [LogBound.box] at hh
    simp [W,T,f,Nat.dist];omega
  rw [← sum_product']
  change ∑ z ∈ LogBound.box H, g (f z) ≤ _
  rw [← sum_image hi.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => by unfold g LogBound.tau; positivity)).trans
  have he : ∑ z ∈ W,g z = 2*(∑ i ∈ T,LogBound.tau i^2)^2 := by
    rw [sum_product]
    simp only [g,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    rw [sum_product,sq (∑ i ∈ T,_),sum_mul]
    simp only [mul_sum]
  rw [he]
  have h := tau_zero_moment (k:=2) (by decide) (2*H)
  push_cast at h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) h 2) (by norm_num)

end
end A262954.Window
