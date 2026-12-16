import Narrow
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (measure_pos track)
lemma sample_p {H b p : ℕ} (ht : 100000 ≤ H) (h : Nice H b) (hp : p ∈ band H b)
    (hc : ∀ q ∈ small b, (5*p).Coprime q) (n a : ℕ) :
    ((survivors n (5*H) (small b) (5*p) a).card:ℝ) ≤
      (1+tol H)*Grid.measure n H b/p := by
  obtain ⟨hpi,_,_,h1⟩ := band_spec.mp hp
  have hp0 := hpi.1.pos
  obtain ⟨hx,hl,hb⟩ := split_ratio ht hp0 h1
  have he : (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)*density n (small b) =
      Grid.measure n H b/p := by
    rw [Grid.measure,Nat.cast_mul]; norm_num;ring
  rcases h with ⟨_,rfl⟩|⟨hL,_,hlog,hs⟩
  · have he' : small 0 = ∅ := by ext;simp [small_spec];omega
    rw [he']
    have hf := (abs_le.mp (empty_estimate n (5*H) (5*p) a (by positivity))).2
    have hm : Grid.measure n H 0 = H := by
      rw [Grid.measure,he'];simp [density]
    rw [hm,le_div_iff₀ (by positivity)]
    rw [show (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ) = (H:ℝ)/p by push_cast;field_simp] at hf
    have hv := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) p)
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at hv
    linarith
  have hh := relative hL hlog (by positivity : 0 < 5*p) (by omega : 5*p ≤ 5*H) hc hl hs n a
  rw [he] at hh
  rw [mul_div_assoc]
  linarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right (tol_min H)
    (div_nonneg (measure_pos ht n b).le (Nat.cast_nonneg p))]

lemma incidence {H b p : ℕ} (ht : 100000 ≤ H) (good : Nice H b) (hp : p ∈ band H b) (n a : ℕ) :
    (((track n H b a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+tol H)*Grid.measure n H b*4/p := by
  obtain ⟨hpi,hp4,hp5,_⟩ := band_spec.mp hp
  have hp0 := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small b, (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨Sift.share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  let B := b
  let r (j : ℕ) := survivors n (5*H) (small B) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (1+tol H)*Grid.measure n H B/p := sample_p ht good hp hc n _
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
  have hh' := show 0 < tol H by linarith [tol_min H]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast roots_bound hpi.1 hp5.le) (by positivity :
      0 ≤ (1+tol H)*Grid.measure n H B)) (by positivity)

def mark (n H b i : ℕ) :=
  ∑ p ∈ band H b, if (p:ℤ) ∣ shift n (i+1) then price (L H) p else 0

lemma mark_pos (n H i : ℕ) : 0 ≤ mark n H b i := by
  exact sum_nonneg fun p hp => ite_nonneg (price_pos hp) le_rfl

lemma mark_total {H b : ℕ} (ht : 100000 ≤ H) (good : Nice H b) (n a : ℕ) :
    (∑ i ∈ track n H b a, mark n H b i) ≤
      (79/10)*(track n H b a).card := by
  let M := Grid.measure n H b
  let A := (1+tol H)*M*4
  have hm : 0 < M := measure_pos ht n _
  have ha : 0 < A := by have ht1 : 0 < tol H := lt_of_lt_of_le (by norm_num) (tol_min H); unfold A; positivity
  unfold mark
  rw [sum_comm]
  apply le_trans (b := A * ∑ p ∈ band H b, price (L H) p / p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (incidence ht good hp n a) (price_pos hp)).trans
    exact le_of_eq (by unfold A M;ring)
  have hB := mul_le_mul_of_nonneg_left (band_sum ht good) ha.le
  have hs : 199/200 * M ≤ (track n H b a).card := (enough ht good n a).2
  unfold A at *
  unfold tol at *
  split_ifs at * <;> linarith

lemma many {H b : ℕ} (ht : 100000 ≤ H) (good : Nice H b) (n a : ℕ) :
    2 ≤ ((track n H b a).filter fun i => mark n H b i < 8).card := by
  let s := track n H b a
  let f := fun i => mark n H b i < 8
  let bad := s.filter fun i => ¬f i
  have hi : 8*(bad.card:ℝ) ≤ (79/10)*s.card := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (mark_total ht good n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬f i) s)
      (fun _ _ _ => mark_pos ..))
    exact sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  have h1 : (512:ℝ) ≤ s.card := by exact_mod_cast (enough ht good n a).1
  have h2 : ((s.filter f).card:ℝ) + bad.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not f
  have h3 : (2:ℝ) ≤ (s.filter f).card := by linarith
  exact_mod_cast h3

end
end A270706.Selective
