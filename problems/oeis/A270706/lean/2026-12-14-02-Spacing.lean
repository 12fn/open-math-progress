import LS
import Freq
namespace A270706
open Finset
noncomputable section

lemma freq_mem {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    ((0 < w.1 ∧ w.1 ≤ D) ∧ w.1.Coprime P) ∧
    ((0 < w.2 ∧ w.2 < w.1) ∧ w.2.Coprime w.1) :=
  ⟨mem_den.mp (mem_sigma.mp h).1,mem_num.mp (mem_sigma.mp h).2⟩

lemma num_prop {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    0 < P*w.2%w.1 ∧ P*w.2%w.1 < w.1 ∧ (P*w.2%w.1).Coprime w.1 := by
  obtain ⟨⟨⟨hq,_⟩,hc⟩,⟨ha,hb⟩,hc'⟩ := freq_mem h
  have he : (P*w.2%w.1).Coprime w.1 := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact (hc.mul_right hc'.symm).gcd_eq_one
  refine ⟨?_,Nat.mod_lt _ hq,he⟩
  by_contra! hle
  rw [Nat.eq_zero_of_le_zero hle,Nat.coprime_zero_left] at he
  omega

lemma phase_bounds {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    0 < phase P w ∧ phase P w < 1 := by
  obtain ⟨ha,hb,_⟩ := num_prop h
  have hq : (0:ℝ)<w.1 := by exact_mod_cast (freq_mem h).1.1.1
  unfold phase
  exact ⟨by positivity, (div_lt_one hq).mpr (by exact_mod_cast hb)⟩

lemma det_ne {u v : Fr} {P D : ℕ} (hu : u ∈ freqs P D) (hv : v ∈ freqs P D)
    (hne : u ≠ v) :
    (P*u.2%u.1)*v.1 ≠ (P*v.2%v.1)*u.1 := by
  intro e
  have h1 := (num_prop hu).2.2.symm
  have h2 := (num_prop hv).2.2.symm
  have ed : u.1 = v.1 := by
    apply Nat.dvd_antisymm
    · exact h1.dvd_of_dvd_mul_left ⟨_,e.trans (mul_comm ..)⟩
    · exact h2.dvd_of_dvd_mul_left ⟨_,e.symm.trans (mul_comm ..)⟩
  obtain ⟨q,a⟩ := u
  obtain ⟨r,b⟩ := v
  change q = r at ed
  subst r
  apply hne
  have he : P*a ≡ P*b [MOD q] :=
    Nat.eq_of_mul_eq_mul_right (freq_mem hu).1.1.1 e
  have hh := Nat.ModEq.cancel_left_of_coprime (freq_mem hu).1.2.gcd_eq_one he
  have hab : a = b := hh.eq_of_lt_of_lt (freq_mem hu).2.1.2 (freq_mem hv).2.1.2
  rw [hab]


lemma sep_pos {a b q r N : ℕ} (ha : 0 < a) (hb : b < r)
    (hq : 0 < q) (hr : 0 < r) (hne : a*r < b*q) (hN : q*r ≤ N) :
    1/(N:ℝ) ≤ (b:ℝ)/r - (a:ℝ)/q ∧ 1/(N:ℝ) ≤ 1-((b:ℝ)/r - (a:ℝ)/q) := by
  have hq' : (0:ℝ)<q := by positivity
  have hr' : (0:ℝ)<r := by positivity
  have e : 1/(N:ℝ) ≤ 1/((q:ℝ)*r) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hN
  have hle : (a:ℝ)*r+1 ≤ (b:ℝ)*q := by exact_mod_cast hne
  have hle' : (b:ℝ)*q+1 ≤ (q:ℝ)*r := by
    exact_mod_cast (by rw [mul_comm q r]; exact Nat.mul_lt_mul_of_pos_right hb hq :
      b*q+1 ≤ q*r)
  constructor
  · apply e.trans; field_simp; linarith
  · apply e.trans; field_simp; linarith [show 0 ≤ (a:ℝ)*r by positivity]

lemma phase_separated {u v : Fr} {P D N : ℕ} (h : D^2 ≤ N) (hu : u ∈ freqs P D)
    (hv : v ∈ freqs P D) (hne : u ≠ v) :
    1/(N:ℝ) ≤ |phase P u-phase P v| ∧ 1/(N:ℝ) ≤ 1-|phase P u-phase P v| := by
  have hN : u.1*v.1 ≤ N := by
    rw [sq] at h
    exact (Nat.mul_le_mul (freq_mem hu).1.1.2 (freq_mem hv).1.1.2).trans h
  have hu0 := (freq_mem hu).1.1.1
  have hv0 := (freq_mem hv).1.1.1
  rcases lt_or_gt_of_ne (det_ne hu hv hne) with h1|h2
  · have he := sep_pos (num_prop hu).1 (num_prop hv).2.1 hu0 hv0 h1 hN
    rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phase P v - phase P u from
      (by positivity : (0:ℝ) ≤ 1/N).trans he.1)]
    exact he
  · have he := sep_pos (num_prop hv).1 (num_prop hu).2.1 hv0 hu0 h2
      (by rwa [mul_comm] : v.1*u.1 ≤ N)
    rw [abs_of_nonneg (show 0 ≤ phase P u - phase P v from
      (by positivity : (0:ℝ) ≤ 1/N).trans he.1)]
    exact he

lemma spectral_bound {P D N : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 N)
    {J : Finset Fr} (hJ : J ⊆ freqs P D) (b : Fr → ℂ) :
    ‖∑ w ∈ J, b w * ∑ j ∈ E, wave (phase P w * j)‖^2 ≤
      (∑ w ∈ J, ‖b w‖^2) * (8*(N:ℝ)*E.card) := by
  let f := fun w => ∑ j ∈ E, wave (phase P w * j)
  have h := Auxiliary.general_large_sieve J N hN E hE (phase P)
    (fun _ hw => phase_bounds (hJ hw))
    (fun _ hu _ hv hn => phase_separated hD (hJ hu) (hJ hv) hn)
  have h0 : ‖∑ w ∈ J, b w * f w‖ ≤ ∑ w ∈ J, ‖b w‖*‖f w‖ := by
    simpa only [norm_mul] using norm_sum_le J (fun w => b w * f w)
  exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq J (fun w => ‖b w‖) (fun w => ‖f w‖)).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))

end
end A270706
