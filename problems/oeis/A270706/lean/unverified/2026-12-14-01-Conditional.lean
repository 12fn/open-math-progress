import Bias
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma exact_incidence {t p j : ℕ} (ht : 1 < t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hp : p ∈ excess t (j+1) \ excess t j) (n a : ℕ) :
    (((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+eps (455-j))*volume n t*((rootsAt n p).card:ℝ)/p := by
  classical
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5,hl⟩ := excess_spec.mp ha
  have hp4 : t^40 < p := lt_of_not_ge fun h => hb (excess_spec.mpr
    ⟨h.trans (Nat.pow_le_pow_right (by omega) hj),hpi,hp5,hl⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^40), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨Sift.share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*t^(455-j) ≤ extent t := by
    rw [mul_assoc,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add,show j+1+(455-j) = 456 by omega]
  let r (i : ℕ) := survivors n (extent t) (small (t^40)) (5*p) (Nat.chineseRemainder hco a i).val
  have hr (i) : ((r i).card:ℝ) ≤ (1+eps (455-j))*volume n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a i).val _ (by positivity) (by omega) (by omega) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^40)) = volume n t/p := by
      rw [volume,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [h.1]
  have he : ((inner n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^40))) 5 a := by
    ext i
    simp only [inner,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := inner n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^40))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (inner n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
lemma selected {t j n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (a : ℕ) :
    ∑ p ∈ panel t j, charged n t a p ≤
      (allowance j * (1001/2000/100000000) + 2000/100000000) * volume n t := by
  have hpos := volume_pos ht n
  by_cases ha : active j
  · rw [allowance,if_pos ha,mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right (avg_fee ht hl hj hj' hq ha) hpos.le)
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro p hp
    rw [charged,←sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (exact_incidence ht hs hj hj' hp n a)
      (log_scale ht (by omega : j+1 ≤ 384) (mem_sdiff.mp hp).1)).trans
    exact le_of_eq (by ring)
  · apply (piece_charge ht hl hs hj hj' n a).trans
    rw [allowance,if_neg ha,Nat.cast_mul,Nat.cast_ofNat,add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

lemma total_quiet {t n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hq : quiet t n) (a : ℕ) :
    ∑ i ∈ inner n t a, charge n t i ≤ (119/100)*volume n t := by
  let f := fun i : ℕ => ∑ p ∈ excess t (i+40), charged n t a p
  have he (i : ℕ) : f (i+1)-f i = ∑ p ∈ panel t (i+40), charged n t a p := by
    have hsub : excess t (i+40) ⊆ excess t (i+1+40) := by
      intro p hp
      obtain ⟨h1,h2⟩ := excess_spec.mp hp
      exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
    exact sub_eq_of_eq_add (sum_sdiff hsub).symm
  have hh := sum_le_sum (s := range 344) fun i hi => (he i).le.trans
    (selected ht hl hs (by omega : 40 ≤ i+40) (by have := mem_range.mp hi;omega) hq a)
  have h0 : f 0 = 0 := by simp [f,excess]
  rw [sum_range_sub,h0,sub_zero,←sum_mul,sum_add_distrib,←sum_mul,←Nat.cast_sum,allowed,
    sum_const,card_range,nsmul_eq_mul] at hh
  unfold charge
  rw [sum_comm]
  apply hh.trans
  push_cast
  linarith [volume_pos ht n]

open scoped Classical in
def filtered (n t a : ℕ) := (inner n t a).filter fun i => charge n t i < 31/25

lemma retained_four {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (a : ℕ) {n : ℕ} (hq : quiet t n) : (2/1000)*volume n t ≤ (filtered n t a).card := by
  classical
  let S := inner n t a
  have h : ∑ i ∈ S \ filtered n t a, (31/25:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S \ filtered n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (total_quiet ht hl hs hq a)
  have hs' : filtered n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [inner_bulk ht hs n a,volume_pos ht n]

end
end A270706.Grid
