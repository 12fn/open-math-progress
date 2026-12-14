import Mirror
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem value_parity {t : ℕ} (ht : 1 ≤ t) : a t % 2 = t % 2 := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    by_cases ha : a t = 0
    · rw [reset ht ha];unfold X;omega
    · have hh := step ht (Nat.pos_of_ne_zero ha)
      change a (t+1)+g t=a t at hh
      have hg : ¬ 2 ∣ g t := fun he => absurd ((size_clean t).of_dvd_left he) (by decide)
      omega

theorem center_mod {j : ℕ} (hj : 1 ≤ j) (hd : 2 * a j = X j + g j) :
    g j % 4 = 3 := by
  have := value_parity hj
  unfold X at hd;omega

theorem mirror_common {i j k : ℕ} (hl : i < j) (he : j-i=k-j) :
    (g i).gcd (g k) ∣ k-j := by
  have hc := (size_clean i).of_dvd_left (Nat.gcd_dvd_left (g i) (g k))
  apply (hc.of_dvd_right (by decide : 2 ∣ 10)).dvd_of_dvd_mul_left
  rw [show 2*(k-j)=k-i by omega]
  exact size_time (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prev_drift {k : ℕ} (hb : b < k) (hn : k ≤ n) :
    drift (prevJump b n k+1) k = 0 := by
  have ht : b ≤ prevJump b n k ∧ prevJump b n k < k :=
    previousAt_bound (events b n) hb
  have hv := h.shift_candidate (by omega : b < prevJump b n k+1) ht.2 hn
  have := (h.previous_candidate hb hn).2
  omega


theorem balanced_common {i j k : ℕ} (hl : i < j) (hk : k ∈ events b n)
    (hp : prevJump b n k = j) (he : j-i=k-j) (hc : ¬ (g i).Coprime (g k)) :
    (g i).gcd (g k) = k-j ∧ (k-j).Prime ∧ k-j ∣ X j := by
  have hm := mirror_common hl he
  have ht : gapTime b n k = k-j := by rw [gapTime,←hp];rfl
  have hg := h.wait_minFac hk
  rw [ht] at hg
  have hd := Nat.gcd_dvd_right (g i) (g k)
  have hq : 2 ≤ (g i).gcd (g k) := by
    rw [Nat.coprime_iff_gcd_eq_one] at hc
    have := Nat.gcd_pos_of_pos_right (g i) (g_positive k)
    omega
  have hu := Nat.minFac_le_of_dvd hq hd
  have := Nat.le_of_dvd (by omega) hm
  have h1 : (g i).gcd (g k) = k-j := by omega
  refine ⟨h1,?_,?_⟩
  · rw [show k-j=(g k).minFac by omega]
    exact Nat.minFac_prime (mem_events.mp hk).2.ne'
  · rw [h1] at hd
    have hx := hd.trans (size_X k)
    rw [show X k = X j + 10*(k-j) by unfold X;omega] at hx
    exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hx


theorem balanced_fork {i j k : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hi : prevJump b n j = i) (hp : prevJump b n k = j)
    (he : j-i=k-j) (hd : 2 * a j = X j + g j) :
    g i * g k ∣ g j + 12*(k-j) - 2 ∨
      (k-j).Prime ∧ k-j ∣ g j - 2 ∧ k-j ∣ denom j := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hj
  obtain ⟨⟨ht,hu⟩,_⟩ := mem_events.mp hk
  have hs : b ≤ i ∧ i < j := hi ▸ (show b ≤ prevJump b n j ∧ prevJump b n j < j
    from previousAt_bound _ hl)
  have hv : j < k := hp ▸ (show prevJump b n k < k from (previousAt_bound _ ht).2)
  have hd₁ := h.prev_drift hl hr.le
  have hd₂ := h.prev_drift ht hu.le
  rw [hi] at hd₁
  rw [hp] at hd₂
  have hm := h.mirror_left hs.1 hs.2 hr.le hd
  have hw := h.mirror_right hl hv hu.le hd
  rw [he,hd₁,mirror,mul_zero,add_zero] at hm
  rw [hd₂,mirror,mul_zero,add_zero] at hw
  by_cases hc : (g i).Coprime (g k)
  · exact .inl (hc.mul_dvd_of_dvd_of_dvd hm (hw ▸ Nat.gcd_dvd_left _ _))
  obtain ⟨ha,hq,hx⟩ := h.balanced_common hs.2 hk hp he hc
  have ht' : k-j ∣ g i := ha ▸ Nat.gcd_dvd_left (g i) (g k)
  have hr' := ht'.trans hm
  rw [show g j+12*(k-j)-2=g j-2+12*(k-j) by omega] at hr'
  have hz := (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hr'
  refine .inr ⟨hq,hz,?_⟩
  rw [denom_eq] at hx
  rcases hq.dvd_mul.mp hx with hl'|hh
  · exact hl'
  · have : k-j ∣ 2 := by
      rw [show 2=g j-(g j-2) by omega]
      exact Nat.dvd_sub hh hz
    have hh' := (size_clean j).of_dvd_left hh
    have : k-j=2 := by
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      have := hq.two_le
      omega
    rw [this] at hh'
    exact absurd hh' (by decide)

end Cycle
end ZeroSpacing
