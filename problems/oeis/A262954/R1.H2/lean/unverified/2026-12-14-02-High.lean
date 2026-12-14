import Meet
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}
def picks (J i : ℕ) := (J+12)/(i-299)+1

theorem picks_bound {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ (J+18)) :
    (J+13) + 300*picks J i ≤ (i+1)*picks J i ∧ (i+1)*picks J i ≤ (2*(J+19)) := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ (J+12) hp
  have hs := Nat.mul_div_le (J+12) (i-299)
  have hv := Nat.mul_le_mul_right ((J+12)/(i-299)) h
  have hu : (i-299)*picks J i ≤ (J+12)+(i-299) := by
    unfold picks
    rw [Nat.mul_succ]
    omega
  change (J+12) < (i-299)*picks J i at hr
  have ht : 1749*picks J i ≤ J+12+1749 := by unfold picks;omega
  have hh : (i+1)*picks J i=(i-299)*picks J i + 300*picks J i := by
    rw [show i+1=i-299+300 by omega,add_mul]
  by_cases h₁ : picks J i ≤ 2
  · have := Nat.mul_le_mul_left (i+1) h₁
    omega
  · have := Nat.mul_le_mul_left (i-299) (show 3 ≤ picks J i by omega)
    omega

theorem scale_alg {K H N : ℝ} {i r : ℕ} (hk : 64 ≤ K) (hn : 0 ≤ N)
    (hh : 0 < H) (hl : (J+13)+300*r ≤ (i+1)*r) :
    K^(J+21) * (64*N*((K^(i+1))^r*K^(2*r))) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have hr : 0 < r := by by_contra! hh; simp [show r=0 by omega] at hl
  have ha : (J+22)+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have h₁ : K^(J+22)*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have hc : K^(J+21) * (64*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have ht := mul_le_mul_of_nonneg_left h₁ hn
    rw [show K^(J+22)=K*K^(J+21) from pow_succ' K _] at ht
    apply le_trans _ ht
    rw [show N * (K * K^(J+21) * (K^(i+1))^r * K^(2*r) * (K^137)^(2*r)) =
      K^(J+21) * (K*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) by ring]
    gcongr
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem sharp_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 64 ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hHN : H^4 ≤ N) (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ (J+18))
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^(J+21)*W.card ≤ N := by
  let r := picks J i
  have hk' : 0 < K := by omega
  obtain ⟨hl,hu⟩ := picks_bound hi hi'
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by nlinarith [Nat.mul_le_mul_right 12 hu])))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by nlinarith)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast (by omega : 2 ≤ K)
  let Q := min H (K^(i+1))
  have hQ : Q^(2*r) ≤ N := by
    by_cases hr : r ≤ 2
    · apply le_trans _ hHN
      exact (Nat.pow_le_pow_left (min_le_left ..) _).trans (Nat.pow_le_pow_right hh (by omega))
    have hh' : 3*(i-299) ≤ J+12+(i-299) := by
      have hz : 2 ≤ (J+12)/(i-299) := by unfold r picks at hr; omega
      have := (Nat.mul_le_mul_left (i-299) hz).trans (Nat.mul_div_le _ _)
      omega
    have hu' : (i+1)*r ≤ 2*(J+18) := by
      have h₁ : (i-299)*r ≤ (J+12)+(i-299) := by
        unfold r picks
        rw [Nat.mul_succ]
        have := Nat.mul_div_le (J+12) (i-299)
        omega
      have h₂ := Nat.mul_le_mul_right r (show 1749 ≤ i-299 by omega)
      rw [show i+1=i-299+300 by omega,add_mul]
      omega
    apply (Nat.pow_le_pow_left (min_le_right ..) _).trans
    rw [← pow_mul,mul_left_comm (i+1) 2 r]
    exact (Nat.pow_le_pow_right hk' (by omega : 2*((i+1)*r) ≤ (4*J+73))).trans hn
  have hsQ : S ⊆ Icc 1 Q := fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp (hs hd)).1,
    le_min (hs' d hd) (mem_Icc.mp (hs hd)).2⟩
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hu' := completed hn' hQ (by positivity) hm hsQ (fun d h => (hb d h).2) hv'
  have hr' := scale_alg (by exact_mod_cast hk : (64:ℝ) ≤ K)
    (by positivity : (0:ℝ) ≤ N) (by positivity : (0:ℝ) < H) hl
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^(J+21)))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc


def slots (J : ℕ) := Icc 2048 (J+18)
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q < K^(J+19)) :
    Nat.log K q ∈ slots J := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
      Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hk (show q ≠ 0 from (lt_of_lt_of_le (by positivity) hl).ne')).mpr hu)⟩

theorem slice_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^128*height q) (hq : q ∈ sliceAt K S i) :
    q ∈ Icc 1 (K^(i+1)) ∧ K^i ≤ K^128*height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk q).le
  refine ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.pow_log_le_self _ hp.ne').trans (hs _ h).2,?_⟩
  exact (height_le hp hp (dvd_pow_self _ (by decide))).trans hh


theorem slots_card {K : ℕ} (hk : (J+19) ≤ K) : (slots J).card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multibig (hj : 1000000000 ≤ J) {K H N : ℕ} {S : Finset ℕ}
    (hk : (J+19) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hHN : H^4 ≤ N) (hp : 0 < H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q < K^(J+19)) (hg : ∀ q ∈ S, q ≤ K^128*height q) (hsH : ∀ q ∈ S, q ≤ H) :
    ∃ W : Finset ℕ, K^(J+20)*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hb (i : ℕ) (hi : i ∈ slots J) : K^(J+21)*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply sharp_rare (S:=sliceAt K S i) (by omega) hx hn hHN hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => hsH _ (mem_filter.mp h).1
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨(slots J).biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (slots_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ slots J) : |band H (sliceAt K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ slots J, band H (sliceAt K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K q)
      (fun q h => slot_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ((slots J).card:ℝ) ≤ K by exact_mod_cast slots_card hk) (by positivity))
  apply le_of_eq
  field_simp



end
end A262954.LogBound
