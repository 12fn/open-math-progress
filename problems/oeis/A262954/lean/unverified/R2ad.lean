import R2ac
open OMA.S_oeis_a262954
namespace A262954

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

def slots := Icc 2048 850000000
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^850000000) :
    Nat.log K q ∈ slots := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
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


theorem slots_card {K : ℕ} (hk : 850000001 ≤ K) : slots.card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multi6 {K H N : ℕ} {S : Finset ℕ}
    (hk : 850000001 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N)
    (hh : K^850000000 ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^850000000) (hg : ∀ q ∈ S, q ≤ K^128*height q) :
    ∃ W : Finset ℕ, K^829999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ slots) : K^830000000*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply rare6 (S:=sliceAt K S i) hk' hx hn hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨slots.biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (slots_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ slots) : |band H (sliceAt K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ slots, band H (sliceAt K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K q)
      (fun q h => slot_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (slots.card:ℝ) ≤ K by exact_mod_cast slots_card hk) (by positivity))
  apply le_of_eq
  field_simp

theorem unweight6 {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : H=K^1000000000)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^850000000)) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := by rw [hh]; positivity
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^850000000):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hh]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by decide)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith


theorem medium {K H N : ℕ} {S : Finset ℕ}
    (hk : 850000001 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N) (hn' : N ≤ K^4860000000)
    (hh : H=K^1000000000) (hr : Mesh.har (K^850000000) ≤ (K:ℝ))
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^850000000) :
    ∃ W : Finset ℕ, K^829999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(K:ℝ)^4 := by
  have hp : 0 < K := by omega
  have hR : K^850000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right hp (by decide)
  have hS : S ⊆ Icc 1 (K^850000000) := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  obtain ⟨W,hW,h₁⟩ := multi6 (S:=A) hk hx hn hR (fun q h => hs q (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨W,hW,?_⟩
  intro n hN hw hn
  have ht : A ⊆ Icc 1 (K^850000000) := (filter_subset ..).trans hS
  have ht' : B ⊆ Icc 1 (K^850000000) := (filter_subset ..).trans hS
  have h₂ := unweight6 (by omega : 2 ≤ K) hh hn ht (h₁ n hN hw)
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht' (fun _ h => (mem_filter.mp h).2) hr hR hh)
  have h₄ := unweight6 (by omega : 2 ≤ K) hh hn ht' h₃
  have he : Arc.part H n A + Arc.part H n B = Arc.part H n S :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add h₂ h₄).trans_eq (by ring))


theorem outer_alg6 {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^850000000 ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^850000000)) :
    K^830000000 * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^850000000).trans hh
  have ht : H*K ≤ H^2*(K/K^850000000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^850000000) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^830000000 * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^850000000)))) ) := by gcongr
    _ = (K^830000000*K^10*8192/K^850000000)*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^830000000*K^10)).trans
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ hk' (by decide)
    _ = _ := one_mul _

theorem outer_rare6 {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^850000000 ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^830000000*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := by rw [hh]; positivity
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^830000000)
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    rw [hh,← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by decide)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^850000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right kp (by decide)
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_alg6 (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h


theorem tail_clear6 {H K E : ℕ} {x y : ℝ} (hk : 400000001 ≤ K)
    (hh : 0 < H) (he : E ≤ K)
    (hx : |x| ≤ 6*H/(K:ℝ)^4) (hy : |y| ≤ (H:ℝ)/K^3) :
    -(H:ℝ) < 8*E*(x+y) := by
  have hp : 0 < (K:ℝ) := by positivity
  have h : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have h₀ : 1 ≤ (K:ℝ) := by linarith
  have he' : (E:ℝ) ≤ K := by exact_mod_cast he
  have ht : 6*(H:ℝ)/K^4 ≤ (H:ℝ)/K^3 := by
    field_simp
    linarith
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hy).1
  have hh' : (0:ℝ) < H := by positivity
  have h₃ : 8*(K:ℝ)*(2*(H/K^3)) < H := by
    field_simp
    nlinarith
  apply lt_of_lt_of_le (b:=8*(E:ℝ)*(-(2*(H/(K:ℝ)^3))))
  · have h₄ := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2*(H/(K:ℝ)^3))
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem collect6 {K H N : ℕ} {W V S : Finset ℕ}
    (hk : 400000001 ≤ K) (hh : H=K^1000000000) (hn : K^4850000000 ≤ N)
    (hw : K^829999999*W.card ≤ N) (hv : K^830000000*V.card ≤ N)
    (hs : ∀ n ∈ S, n ∉ W → n ∉ V → n < 2*H^4) :
    K^820000000*S.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : S ⊆ (range (2*H^4) ∪ W) ∪ V := by
    intro n h
    simp only [mem_union,mem_range]
    by_cases h₁ : n ∈ W
    · tauto
    by_cases h₂ : n ∈ V
    · tauto
    exact .inl (.inl (hs n h h₁ h₂))
  have h₁ := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_range] at h₁
  have h₂ : 4*K^820000000*(2*H^4) ≤ N := by
    rw [hh,← pow_mul,show 4*K^820000000*(2*K^(1000000000*4)) =
      8*(K^820000000*K^(1000000000*4)) by ring,← pow_add]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 8 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ : 4*K^820000000 ≤ K^829999999 := by
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₄ := h₃.trans (Nat.pow_le_pow_right hp (show 829999999 ≤ 830000000 by decide))
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hw
  have h₆ := (Nat.mul_le_mul_right _ h₄).trans hv
  linarith only [h₂,h₅,h₆,Nat.mul_le_mul_left (4*K^820000000) h₁,Nat.zero_le N]

end
end Repeat
end A262954
