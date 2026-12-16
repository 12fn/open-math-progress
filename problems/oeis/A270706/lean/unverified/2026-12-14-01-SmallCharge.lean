import Payments
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

def inner (n t a : ℕ) := survivors n (extent t) (small (t^40)) 5 a
def volume (n t : ℕ) := (extent t:ℝ)/5*density n (small (t^40))
lemma volume_pos {t : ℕ} (ht : 1 < t) (n : ℕ) : 0 < volume n t := by
  rw [volume]
  exact mul_pos (by unfold extent;positivity) (density_pos (small_admissible _) _)

lemma inner_bulk {t : ℕ} (ht : 1 < t) (hs : margin t) (n a : ℕ) :
    (999/1000)*volume n t ≤ (inner n t a).card := by
  have hh := hs n (extent t) 5 a 456 (by decide) (by decide) (by decide) le_rfl (share_coprime _)
  rw [show (↑(5:ℕ):ℝ) = 5 by norm_num] at hh
  have h : bot*lo 456 ≤ 1/1000 := by norm_num [bot,Sift.unit,last.2.2]
  have h1 := hh.2.trans (mul_le_mul_of_nonneg_left h (volume_pos ht n).le)
  rw [inner,volume]
  linarith

lemma sliced_incidence {t p j : ℕ} (ht : 1 < t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hp : p ∈ excess t (j+1) \ excess t j) (n a : ℕ) :
    (((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+eps (455-j))*volume n t*4/p := by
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
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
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
  have hh := volume_pos ht n
  have hpos : 0 ≤ eps (455-j) := by have := bot_pos; unfold eps;positivity
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le



def charged (n t a p : ℕ) := ∑ i ∈ inner n t a, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0

lemma piece_charge {t j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (n a : ℕ) :
    ∑ p ∈ excess t (j+1) \ excess t j, charged n t a p ≤
      tax j * (volume n t * (4*1001/2000/100000000)) := by
  let s := excess t (j+1) \ excess t j
  have hpos := volume_pos ht n
  have heps : 0 ≤ eps (455-j) := by have := bot_pos; unfold eps; positivity
  have hf := band_fee ht (by omega : 40 ≤ j) hj' hl
  calc
    _ ≤ ∑ p ∈ s, ((1+eps (455-j))*volume n t*4)*(fee t p/p) := by
      apply sum_le_sum
      intro p hp
      rw [charged,←sum_filter,sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (sliced_incidence ht hs hj hj' hp n a)
        (log_scale ht (by omega : j+1 ≤ 384) (mem_sdiff.mp hp).1)).trans
      exact le_of_eq (by ring)
    _ ≤ (1+eps (455-j))*volume n t*4*(price j * (1001/2000)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ((1+eps (455-j))*price j) * (volume n t*(4*1001/2000)) := by ring
    _ ≤ (tax j:ℝ)/100000000 * (volume n t*(4*1001/2000)) :=
      mul_le_mul_of_nonneg_right (tax_major hj hj') (by positivity)
    _ = _ := by ring


lemma sliced_total {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t) (n a : ℕ) :
    ∑ i ∈ inner n t a, charge n t i ≤ (3200/1000)*volume n t := by
  have hh (i : ℕ) (hi : i ≤ 344) :
      ∑ p ∈ excess t (i+40), charged n t a p ≤
        (↑(∑ j ∈ range i, tax (j+40)):ℝ)*(volume n t * (4*1001/2000/100000000)) := by
    induction i with
    | zero =>
      rw [sum_range_zero,Nat.cast_zero,zero_mul]
      apply le_of_eq
      refine sum_eq_zero fun p hp => sum_eq_zero fun i hi => ?_
      have h0 : p ∈ small (t^40) := (mem_sdiff.mp hp).1
      exact if_neg ((mem_survivors.mp hi).2.2 p h0)
    | succ i ih =>
      have hsub : excess t (i+40) ⊆ excess t (i+1+40) := by
        intro p hp
        obtain ⟨h1,h2⟩ := excess_spec.mp hp
        exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
      rw [←sum_sdiff hsub,sum_range_succ,Nat.cast_add,add_mul,add_comm (_ * _) (_ * _)]
      exact add_le_add (piece_charge ht hl hs (by omega : 40 ≤ i+40) (by omega) n a) (ih (by omega))
  have he := hh 344 le_rfl
  rw [tax_sum] at he
  unfold charge
  rw [sum_comm]
  apply he.trans
  push_cast
  linarith [volume_pos ht n]

open scoped Classical in
def screened (n t a : ℕ) := (inner n t a).filter fun i => charge n t i < 81/25

lemma retained {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (n a : ℕ) : (2/1000)*volume n t ≤ (screened n t a).card := by
  classical
  let S := inner n t a
  have h : ∑ i ∈ S \ screened n t a, (81/25:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S \ screened n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (sliced_total ht hl hs n a)
  have hs' : screened n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [inner_bulk ht hs n a,volume_pos ht n]

end
end A270706.Grid
