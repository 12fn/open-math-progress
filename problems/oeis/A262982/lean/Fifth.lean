import Third
import Fourth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Variance
open Products Frequencies Averages
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

noncomputable def kernel (w L : ℕ) (k : ZMod N) :=
  ∑ j ∈ Icc 1 L, (phase k (j*w) - 1)

noncomputable def coeff (t w L : ℕ) (k : ZMod N) :=
  quartic t k * binary t k * conj (kernel w L k)

lemma inversion {t n : ℕ} (hN : 18*t^4 < N) (hn : n < N) :
    ∑ k : ZMod N, quartic t k * binary t k * conj (phase k n) = N * (count t n:ℂ) := by
  simp only [full_wave,wave,sum_mul]
  rw [sum_comm, count, ← sum_boole,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [ortho ((box_value (prime_box hu)).2.trans_lt hN) hn]
  split <;> simp

lemma one_shift {n w L t : ℕ} (hN : 18*t^4 < N) (hn : n+L*w < N) :
    ∑ k : ZMod N, coeff t w L k * conj (phase k n) =
      (N:ℂ)*((∑ j ∈ Icc 1 L, (count t (n+j*w):ℂ)) - L*count t n) := by
  have he (k : ZMod N) : coeff t w L k * conj (phase k n) =
      ∑ j ∈ Icc 1 L, (quartic t k * binary t k * conj (phase k (n+j*w)) -
        quartic t k * binary t k * conj (phase k n)) := by
    simp only [coeff,kernel,map_sum,map_sub,map_one,mul_sum,sum_mul,phase_add,map_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm,mul_sub,mul_sum]
  have hc (j : ℕ) (hj : j ∈ Icc 1 L) : n+j*w < N :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_Icc.mp hj).2) _) hn
  simp only [sum_sub_distrib,inversion hN (by omega : n < N)]
  congr 1
  · exact sum_congr rfl fun j hj => inversion hN (hc j hj)
  · simp [nsmul_eq_mul];ring


lemma lower {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n+L*w < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ}
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (#S:ℝ)*(N*B) ≤ (∑ k : ZMod N, coeff t w L k * conj (wave S id k)).re := by
  simp only [wave,map_sum,mul_sum,id_eq]
  rw [sum_comm,Complex.re_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  rw [one_shift hN (hs n hn)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.re_sum]
  have hc : (count t n:ℝ) ≤ 1 := by exact_mod_cast (count_le t n).trans (hbad n hn)
  gcongr
  nlinarith [hh n hn]

theorem variance {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n+L*w < N) (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2 := by
  have h := lower hN hs hbad hh
  have h' := h.trans ((Complex.re_le_norm _).trans (norm_sum_le _ _))
  simp only [norm_mul,Complex.norm_conj] at h'
  have h'' := (pow_le_pow_left₀ (by positivity) h' 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [target_energy (N := N) (S := S) (fun n hn => lt_of_le_of_lt (by omega) (hs n hn))] at h''
  rcases eq_empty_or_nonempty S with rfl | hne
  · simp; positivity
  have := card_pos.mpr hne
  have := NeZero.pos N
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)*#S by positivity)
  convert! h'' using 1
  ring

lemma kernel_norm (w L : ℕ) (k : ZMod N) : ‖kernel w L k‖ ≤ 2*L := by
  calc
    _ ≤ ∑ _j ∈ Icc 1 L, (2:ℝ) := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun j _ => (norm_sub_le ..).trans (by simp [phase_norm]; norm_num)
    _ = _ := by simp;ring


theorem outside {t H : ℕ} (hN : 18*t^4 < N) (ht : 64*H^4 ≤ t) (hH : 0 < H) (w L : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
    ∑ k ∈ (arcs N t H)ᶜ, ‖coeff t w L k‖^2 ≤
      (2*L*δ)^2 * (N*((t:ℝ)^4 * (17+16*Real.log (2*t^2)))) := by
  obtain ⟨δ,hd,hd',hsmall⟩ := arcs_max hH ht N
  refine ⟨δ,hd,hd',?_⟩
  calc
    _ ≤ ∑ k ∈ (arcs N t H)ᶜ, (2*L*δ)^2*‖binary t k‖^2 := by
      apply sum_le_sum
      intro k hk
      rw [coeff,norm_mul,norm_mul,Complex.norm_conj,← mul_pow, mul_comm _ ‖kernel ..‖,
        ← mul_assoc]
      gcongr
      · exact kernel_norm ..
      · exact hsmall k hk
    _ ≤ ∑ k : ZMod N, (2*L*δ)^2*‖binary t k‖^2 :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum,binary_energy hN]
      gcongr
      exact energy_log t

theorem variance_local {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {N : ℕ} [NeZero N], 18*t^4 < N →
      ∀ {L : ℕ}, 64*t^3 ≤ L → L*w < t^4 → ∀ {S : Finset ℕ},
        (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
        ∀ {B : ℝ}, 0 ≤ B →
        32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+B)*Real.log t ≤ (L:ℝ)*t*((2*w).totient:ℝ)^47 →
        (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2 := by
  filter_upwards [local_mean hw,Filter.eventually_gt_atTop 1] with t ht ht'
  intro N _ hN L hL hL' S hs B hb hl
  apply variance hN (fun n hn => by have := (hs n hn).2.1;omega)
    (fun n hn => (hs n hn).2.2) hb
  intro n hn
  have h := (hs n hn).2.1
  have hu : n+L*w < (2*t)^4 := by nlinarith
  have h' := hl.trans (ht n L (hs n hn).1 hu hL)
  have hlog := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht')
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h' hlog) (by positivity)

#print axioms variance_local
