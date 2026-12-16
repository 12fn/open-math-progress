import JoinCost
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
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

theorem packet_abs (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (∑ j∈range J₀.2.1, |coeffKey n D R₀ J₀ j|) ≤
      ∑ z∈packet R₀ J₀, |factorPair n D z| := by
  unfold coeffKey
  apply (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  apply sum_le_sum
  intro z hz
  obtain ⟨h₁,h₂⟩ := front_halves (hr (mem_filter.mp hz).1)
  have he := share_sum (q_front h₁) (q_front h₂) (mem_red.mp (b_front h₂)).1.le n z.1.2
  rw [← (key_eq hz).2.1,overlap]
  simp only [sharePair,abs_mul,abs_of_nonneg (share_nonneg ..),← mul_sum,he,mul_one]
  exact le_rfl

theorem front_cyl (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t)
    (ha : rootAmp n z₁.1 z₁.2 ≠ 0) :
    z₁.1 * |cyl n D z₁.1 0 1| ≤ logPrice n D*u^3 := by
  have hq := q_front h
  have hd := (odd_mem.mp (mem_fronts.mp h).1).2.1
  have hh := active_squarefree hs hq hd (mem_red.mp (b_front h)).2 ha
  exact (cyl_log hs hq hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tau_pos _) (ht.small hd) 3) (logPrice_nn ..))

theorem factor_bound (hs : shallow n D) (ht : TauCap n D u)
    (hr : R₀ ⊆ frame n D W G t) (hz : z∈packet R₀ J₀) :
    (J₀.2.1:ℝ)*J₀.1 * |factorPair n D z| ≤ logPrice n D^2*u^6 := by
  obtain ⟨⟨h₁,h₂⟩,_,ha,hb⟩ := frame_mem.mp (hr (mem_filter.mp hz).1)
  rw [← Nat.cast_mul,← key_product hz,Nat.cast_mul,factorPair,abs_mul,mul_mul_mul_comm]
  have hu := ht.nn
  have hv := logPrice_nn n D
  apply (mul_le_mul (front_cyl hs ht h₁ ha) (front_cyl hs ht h₂ hb)
    (by positivity) (by positivity)).trans_eq
  ring

theorem packet_price (hs : shallow n D) (ht : TauCap n D u) (hw : 4*G≤W)
    (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (J₀.2.1:ℝ)*J₀.1*(∑ j∈range J₀.2.1, |coeffKey n D R₀ J₀ j|) ≤ logPrice n D^2*u^7 := by
  have hu := ht.nn
  apply (mul_le_mul_of_nonneg_left (packet_abs hr J₀) (by positivity :
    0≤(J₀.2.1:ℝ)*J₀.1)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun z hz => factor_bound hs ht hr hz)).trans
  rw [sum_const,nsmul_eq_mul]
  rcases (packet R₀ J₀).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul];positivity
  have h := hr (mem_filter.mp hz).1
  obtain ⟨h₁,h₂⟩ := front_halves h
  have hl : J₀.1≤8*n+1+8*D^4+D := by
    have h' : z.1.1*z.2.1≤D*D := Nat.mul_le_mul (odd_mem.mp (mem_fronts.mp h₁).1).2.1
      (odd_mem.mp (mem_fronts.mp h₂).1).2.1
    rw [key_product hz] at h'
    have hg : 0<J₀.2.1 := by rw [← (key_eq hz).2.1];exact Nat.gcd_pos_of_pos_left _ (q_front h₁)
    have := (Nat.le_mul_of_pos_left _ hg).trans h'
    have hD := Nat.pow_le_pow_right (show 0<D by
      exact (q_front h₁).trans_le (odd_mem.mp (mem_fronts.mp h₁).1).2.1) (by decide : 2≤4)
    rw [sq] at hD
    omega
  have hc := (Nat.cast_le.mpr (packet_card hw hr J₀)).trans (ht.2 _ hl)
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  ring

end
end A262954.Window

