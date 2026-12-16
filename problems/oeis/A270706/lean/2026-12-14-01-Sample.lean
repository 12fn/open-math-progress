import Cutoffs
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid

lemma fine {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^138 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/600 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^138) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 83/100 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma near {B X M : ℕ} (hb : 7 ≤ B) (hm : 0 < M) (h : M*B^138 ≤ X)
    (hc : ∀ p ∈ small B,M.Coprime p) (n a : ℕ) :
    |((survivors n X (small B) M a).card:ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * (1/600) := by
  have hx := (Nat.le_mul_of_pos_right _ (by positivity : 0 < B^138)).trans h
  apply (direct_sieve n X _ B (window_small hb) M a hm hx hc).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  apply fine (window_small hb)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast h

lemma sample {H : ℕ} (ht : 100000 ≤ H) (n a : ℕ) :
    512 ≤ (track n H (bound H) a).card ∧
    599/600 * Grid.measure n H (bound H) ≤ (track n H (bound H) a).card := by
  by_cases hb : 7 ≤ bound H
  · have h0 : (↑(1:ℕ):ℝ) ≤ exp (L H) := by
      rw [Nat.cast_one];exact Real.one_le_exp (by linarith [L_min ht])
    have hh := sieve_room ht hb h0
    rw [one_mul] at hh
    refine ⟨track_full hb ((Nat.pow_le_pow_right (by omega : 0 < bound H)
      (by decide : 125 ≤ 138)).trans hh) n a,?_⟩
    have h := (abs_le.mp (near hb (by decide : 0 < 5) (Nat.mul_le_mul_left 5 hh)
      (Sift.share_coprime _) n a)).1
    norm_num only [Nat.cast_ofNat] at h
    unfold Grid.measure track
    linarith
  have he : small (bound H) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,⟨_,hi⟩,h5⟩ := small_spec.mp hp
    omega
  rw [track_empty (by omega),Grid.measure,he]
  simp only [density,prod_empty,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · omega
  · linarith [Nat.cast_nonneg (α := ℝ) H]

lemma sample_p {H p : ℕ} (ht : 100000 ≤ H) (hp : p ∈ mid H)
    (hc : ∀ q ∈ small (bound H), (5*p).Coprime q) (n a : ℕ) :
    ((survivors n (5*H) (small (bound H)) (5*p) a).card:ℝ) ≤
      (1+allowance H)*Grid.measure n H (bound H)/p := by
  obtain ⟨hpi,_,_,h1⟩ := mid_spec.mp hp
  have hp0 := hpi.1.pos
  have he : (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (bound H)) =
      Grid.measure n H (bound H)/p := by
    rw [Grid.measure,Nat.cast_mul]; norm_num;ring
  by_cases hb : 7 ≤ bound H
  · have hh := sieve_room ht hb h1
    have h := near hb (M := 5*p) (by positivity) (X := 5*H)
      (by rw [mul_assoc];exact Nat.mul_le_mul_left 5 hh) hc n a
    rw [he] at h
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right (allowance_low H)
      (div_nonneg (measure_pos ht n (bound H)).le (Nat.cast_nonneg p))]
  have he' : small (bound H) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,⟨_,hii⟩,h5⟩ := small_spec.mp hi
    omega
  rw [he']
  have hf := (abs_le.mp (empty_estimate n (5*H) (5*p) a (by positivity))).2
  have hm : Grid.measure n H (bound H) = H := by
    rw [Grid.measure,he'];simp [density]
  rw [hm,le_div_iff₀ (by positivity)]
  rw [show (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ) = (H:ℝ)/p by push_cast;field_simp] at hf
  have hv := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) p)
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at hv
  linarith [(free_room ht h1).2]


lemma incidence {H p : ℕ} (ht : 100000 ≤ H) (hp : p ∈ mid H) (n a : ℕ) :
    (((track n H (bound H) a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+allowance H)*Grid.measure n H (bound H)*4/p := by
  obtain ⟨hpi,hp4,hp5,_⟩ := mid_spec.mp hp
  have hp0 := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (bound H), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨Sift.share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  let B := bound H
  let r (j : ℕ) := survivors n (5*H) (small B) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (1+allowance H)*Grid.measure n H B/p := sample_p ht hp hc n _
  have he : ((track n H B a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (5*H) (insert p (small B)) 5 a := by
    ext i
    simp only [track,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := track n H B a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (5*H) (insert p (small B)) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (track n H B a).card :=
    survivor_partition hco hp0 ..
  have eq : ((track n H B a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := measure_pos ht n B
  have hh' := allowance_pos H
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast roots_bound hpi.1 hp5.le) (by positivity :
      0 ≤ (1+allowance H)*Grid.measure n H B)) (by positivity)

end
end A270706.Interval
