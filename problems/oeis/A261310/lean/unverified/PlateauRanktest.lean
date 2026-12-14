import PlateauCap
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
variable {t : ℕ}
theorem rank_dues {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    {K : ℕ} (hk : 0 < K)
    (hx : ∀ i ∈ S, 46 ≤ x i)
    (hu : ∀ i ∈ S, rank i ≤ K)
    (hf : ∀ i ∈ S, 744*K ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      744*K ≤ (rank j - rank i)*x i*x j) : dues S x t ≤ cap t := by
  let F := S.filter (fun i => x i ≤ t)
  have hF : F ⊆ S := filter_subset _ _
  rw [dues]
  rcases F.eq_empty_or_nonempty with he|hn
  · rw [show S.filter (fun i => x i ≤ t) = ∅ from he,sum_empty]
    exact cap_pos ht
  obtain ⟨j,hj,hv⟩ := rank_sum rank x ht hn
    (fun i hi => ⟨hx i (hF hi),(mem_filter.mp hi).2⟩)
    (fun i hi => hf i (hF hi))
    (fun i hi j hj => hp i (hF hi) j (hF hj))
  have hh := hv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu j (hF hj) :
    (rank j:ℚ) ≤ K) (by positivity))
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < K by exact_mod_cast hk)
  unfold cap
  change (K:ℚ) * (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  linarith only [hh]

structure Sparse (E : Finset ℕ) (b n N : ℕ) : Prop where
  cost : 2 * 21^N * expense E b n ≤ 20^N * X b
  long : 1200 ≤ N
  few : 3875 * E.card ≤ N^2

theorem rank_arith {N x y k K : ℕ} (hx : x ≤ N/5) (hy : y ≤ N/5)
    (hk : 3875*K ≤ N^2) (hd : N^2 ≤ (x+y)^2+5*k*x*y) :
    744*K ≤ (k+1)*x*y := by
  have hh : 25*(x+y)^2 ≤ N^2 + 125*x*y := by
    rcases le_total x y with he|he
    · have hv := Nat.pow_le_pow_left (by omega : 5*y ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_left x he,Nat.zero_le (x*y)]
    · have hv := Nat.pow_le_pow_left (by omega : 5*x ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_right y he,Nat.zero_le (x*y)]
  linarith only [hd,hk,hh,Nat.zero_le K]

variable {b n N : ℕ} {E : Finset ℕ} (h : Cycle b n) (w : Sparse E b n N)
include h w

theorem rank_initial {i x : ℕ} (hi : i ∈ bucket E (b+1) n) (hl : 46 ≤ x)
    (hu : x ≤ N/5) (he : Fine.eligible E b x i) :
    744 * E.card ≤ ignored E (i+1) * 23 * x := by
  obtain ⟨⟨hb,hn⟩,hf⟩ := mem_bucket.mp hi
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) le_rfl (by omega)
    le_rfl (show b < i from hb) hn (Or.inl rfl) he
  have hh := rank_arith (by omega) hu w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [next_ignored,if_pos hf,betweenCount]
  omega


theorem rank_pair {i j x y : ℕ} (hi : i ∈ bucket E (b+1) n) (hj : j ∈ bucket E (b+1) n)
    (hij : i < j) (hx : 46 ≤ x) (hy : 46 ≤ y) (hu : x ≤ N/5) (hv : y ≤ N/5)
    (he : Fine.eligible E b x i) (hf : Fine.eligible E b y j) :
    744 * E.card ≤ (ignored E (j+1) - ignored E (i+1)) * x * y := by
  obtain ⟨⟨hb,_⟩,_⟩ := mem_bucket.mp hi
  obtain ⟨⟨_,hn⟩,hj'⟩ := mem_bucket.mp hj
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) (by omega) (by omega)
    (by omega) hij hn (Or.inr he) hf
  have hh := rank_arith hu hv w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have := mono_ignored E (show i+1 ≤ j from hij)
  rw [next_ignored E j,if_pos hj',betweenCount];omega


theorem few_early {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (t : ℕ) (_ht : 46 ≤ t) (hu : t < 63) : dues S x t ≤ 1/46 := by
  let F := S.filter (fun i => x i ≤ t)
  have hh := Fine.ratio_small w.cost (by have := w.long;omega)
  have hp (i) (hi : i ∈ F) : b < i ∧ i < n ∧ denom i=3 := by
    obtain ⟨ha,hx⟩ := mem_filter.mp hi
    have hv := (mem_bucket.mp (hs ha)).1
    exact ⟨hv.1,hv.2,h.third_forced (hs ha) (by omega : x i ≤ 62) (he _ ha) hh⟩
  have hc : F.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hi',hd⟩ := hp i hi
    obtain ⟨hj,hj',hd'⟩ := hp j hj
    rcases lt_trichotomy i j with hu|hu|hu
    · exact (h.third_unique hi hj' hu hd hd').elim
    · exact hu
    exact (h.third_unique hj hi' hu hd' hd).elim
  change (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  apply le_trans (b:=∑ _i ∈ F, (1:ℚ)/46)
  · apply sum_le_sum
    intro i hi
    have he' : (46:ℚ) ≤ x i := by exact_mod_cast hl i (mem_filter.mp hi).1
    exact one_div_le_one_div_of_le (by norm_num) he'
  rw [sum_const,nsmul_eq_mul]
  have : (F.card:ℚ) ≤ 1 := by exact_mod_cast hc
  linarith
theorem core_bound {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ N/5)
    (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ X b * scale (x i)) :
    100 * (∑ i ∈ S, g i) < 98 * X b := by
  have hb : 0 < X b := by unfold X;omega
  have := w.long
  rcases S.eq_empty_or_nonempty with hn|hn
  · rw [hn,sum_empty];omega
  apply scaled_sum hb (by omega : 46 ≤ N/5) hl hu hg ?_ (few_early h w hs hl he)
  intro t ht _
  have hk : 0 < E.card := by
    obtain ⟨i,hi⟩ := hn
    exact card_pos.mpr ⟨i,(mem_bucket.mp (hs hi)).2⟩
  exact rank_dues (fun i => ignored E (i+1)) x ht hk hl
    (fun _ _ => card_filter_le _ _)
    (fun i hi => rank_initial h w (hs hi) (hl i hi) (hu i hi) (he i hi))
    (fun i hi j hj hij => ⟨mono_ignored E (by omega),
      rank_pair h w (hs hi) (hs hj) hij (hl i hi) (hl j hj) (hu i hi) (hu j hj)
        (he i hi) (he j hj)⟩)


end ZeroSpacing.Plateau


