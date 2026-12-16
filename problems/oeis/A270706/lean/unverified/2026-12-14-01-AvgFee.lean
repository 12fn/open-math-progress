import Bands
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def extent (t : ℕ) := 5*t^224
def candidates (n t a : ℕ) := survivors n (extent t) (small (t^4)) 5 a
def expected (n t : ℕ) := (extent t:ℝ)/5*density n (small (t^4))
def charge (n t i : ℕ) := ∑ p ∈ excess t 168, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0
lemma expected_pos {t : ℕ} (ht : 1 < t) (n : ℕ) : 0 < expected n t := by
  rw [expected]
  exact mul_pos (by unfold extent;positivity) (density_pos (small_admissible _) _)

lemma share_coprime (B : ℕ) : ∀ q ∈ small B, Nat.Coprime 5 q := by
  intro q hq
  obtain ⟨_,h,h5⟩ := small_spec.mp hq
  exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne

lemma bulk {t : ℕ} (ht : 1 < t) (hs : accurate (t^4)) (n a : ℕ) :
    (24/25)*expected n t ≤ (candidates n t a).card := by
  have he : 5*(t^4)^14 ≤ extent t := by
    rw [extent,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hh := hs n _ _ a (by decide) he (share_coprime _)
  rw [show (↑(5:ℕ):ℝ) = 5 by norm_num] at hh
  rw [candidates,expected]
  linarith [(abs_le.mp hh).1]

lemma incidence {t p : ℕ} (ht : 1 < t) (hs : accurate (t^4)) (hp : p ∈ excess t 168) (n a : ℕ) :
    (((candidates n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (26/25)*expected n t*4/p := by
  classical
  obtain ⟨hp1,hpi,hp5,hp4⟩ := excess_spec.mp hp
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^4), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*(t^4)^14 ≤ extent t := by
    rw [mul_assoc,←pow_mul,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add]
  let r (j : ℕ) := survivors n (extent t) (small (t^4)) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (26/25)*expected n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a j).val (by positivity) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^4)) = expected n t/p := by
      rw [expected,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2]
  have he : ((candidates n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^4))) 5 a := by
    ext i
    simp only [candidates,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := candidates n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^4))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (candidates n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((candidates n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := expected_pos ht n
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le


lemma charge_pos {t : ℕ} (ht : 1 < t) (n i : ℕ) : 0 ≤ charge n t i := by
  refine sum_nonneg fun p hp => ?_
  split
  · exact log_scale ht le_rfl hp
  · exact le_rfl

lemma charge_bound {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : accurate (t^4))
    (n a : ℕ) : ∑ i ∈ candidates n t a, charge n t i ≤ (61/10)*expected n t := by
  have hpos := expected_pos ht n
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ excess t 168, (26/25)*expected n t*4*(fee t p/p) := by
      apply sum_le_sum
      intro p hp
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_div_left_comm]
      apply le_trans (mul_le_mul_of_nonneg_right (incidence ht hs hp n a) (log_scale ht le_rfl hp))
      exact le_of_eq (by ring)
    _ ≤ (26/25)*expected n t*4*((29/10)*(101/200)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_fees ht hl) (by positivity)
    _ ≤ _ := by linarith

open scoped Classical in
def light (n t a : ℕ) := (candidates n t a).filter fun i => charge n t i < 33/5

lemma many_light {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : accurate (t^4))
    (n a : ℕ) : (3/100)*expected n t ≤ (light n t a).card := by
  classical
  let S := candidates n t a
  have h : ∑ i ∈ S \ light n t a, (33/5:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S \ light n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (charge_bound ht hl hs n a)
  have hs' : light n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [bulk ht hs n a,expected_pos ht n]

end
end A270706.Sift
