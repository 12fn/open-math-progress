import RankLine
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

structure Sparse (E : Finset ℕ) (b n N : ℕ) : Prop where
  cost : 2 * 21^N * expense E b n ≤ 20^N * X b
  long : 1200 ≤ N
  few : 4350 * E.card ≤ N^2

theorem rank_arith {N x y k K : ℕ} (hx : x ≤ N/5) (hy : y ≤ N/5)
    (hk : 4350*K ≤ N^2) (hd : N^2 ≤ (x+y)^2+5*k*x*y) :
    830*K ≤ (k+1)*x*y := by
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
    830 * E.card ≤ ignored E (i+1) * 23 * x := by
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
    830 * E.card ≤ (ignored E (j+1) - ignored E (i+1)) * x * y := by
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

theorem core_bound {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ N/5)
    (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ X b * scale (x i)) :
    100 * (∑ i ∈ S, g i) < 98 * X b := by
  have hb : 0 < X b := by unfold X;omega
  have := w.long
  rcases S.eq_empty_or_nonempty with hn|hn
  · rw [hn,sum_empty];omega
  apply scaled_sum hb (by omega : 46 ≤ N/5) hl hu hg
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

end ZeroSpacing.Profile

