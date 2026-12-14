import R6n
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

def slots (J : ℕ) := Icc 2048 (J+13)
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^(J+13)) :
    Nat.log K q ∈ slots J := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
      (Nat.log_mono_right hu).trans_eq (Nat.log_pow hk _)⟩

theorem slice_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^128*height q) (hq : q ∈ sliceAt K S i) :
    q ∈ Icc 1 (K^(i+1)) ∧ K^i ≤ K^128*height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk q).le
  refine ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.pow_log_le_self _ hp.ne').trans (hs _ h).2,?_⟩
  exact (height_le hp hp (dvd_pow_self _ (by decide))).trans hh


theorem slots_card {K : ℕ} (hk : (J+14) ≤ K) : (slots J).card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multibig (hj : 1000000000 ≤ J) {K H N : ℕ} {S : Finset ℕ}
    (hk : (J+14) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hh : K^(J+13) ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^(J+13)) (hg : ∀ q ∈ S, q ≤ K^128*height q) :
    ∃ W : Finset ℕ, K^(J+1)*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ slots J) : K^(J+2)*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply sharp_rare (S:=sliceAt K S i) (by omega) hx hn hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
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


theorem unweightbig {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : K^(J+18) ≤ H)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^(J+13))) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := lt_of_lt_of_le (by positivity) hh
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^(J+13)):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh' : (K:ℝ)^(J+18) ≤ H := by exact_mod_cast hh
    apply le_trans _ (mul_le_mul hh' hh' (by positivity) (by positivity))
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by omega)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith


theorem mediumbig (hj : 1000000000 ≤ J) (hh' : H ≤ K^(J+19)) {S : Finset ℕ}
    (hk : (J+14) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N) (hn' : N ≤ K^(4*J+74))
    (hh : K^(J+18) ≤ H) (hr : Mesh.har (K^(J+13)) ≤ (K:ℝ))
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^(J+13)) :
    ∃ W : Finset ℕ, K^(J+1)*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(K:ℝ)^4 := by
  have hp : 0 < K := by omega
  have hR : K^(J+13) ≤ H := (Nat.pow_le_pow_right hp (by omega : J+13 ≤ J+18)).trans hh
  have hS : S ⊆ Icc 1 (K^(J+13)) := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  obtain ⟨W,hW,h₁⟩ := multibig (S:=A) hj hk hx hn hR (fun q h => hs q (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨W,hW,?_⟩
  intro n hN hw hn
  have ht : A ⊆ Icc 1 (K^(J+13)) := (filter_subset ..).trans hS
  have ht' : B ⊆ Icc 1 (K^(J+13)) := (filter_subset ..).trans hS
  have h₂ := unweightbig (by omega : 2 ≤ K) hh hn ht (h₁ n hN hw)
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht' (fun _ h => (mem_filter.mp h).2) hr hR hh')
  have h₄ := unweightbig (by omega : 2 ≤ K) hh hn ht' h₃
  have he : Arc.part H n A + Arc.part H n B = Arc.part H n S :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add h₂ h₄).trans_eq (by ring))



end
end Loss


end A262954
