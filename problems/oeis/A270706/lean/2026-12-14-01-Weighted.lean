import RatioCap
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (track)
lemma incidence {H b p : ℕ} (ht : 10000 ≤ H) (good : Good H b) (hp : p ∈ Selective.band H b) (n a : ℕ) :
    (((track n H b a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      * price (L H) p ≤ Grid.measure n H b*mult (L H)*4*w (L H) p := by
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
  have hr (j) : ((r j).card:ℝ)*price (L H) p ≤
      Grid.measure n H B/p*(mult (L H)*taper (L H) p) := base_cost ht good hp hc n _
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
  rw [eq,Nat.cast_sum,sum_mul]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul]
  have hh := mass_pos ht n B
  have hh' := mult_pos (L H)
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ((rootsAt n p).card:ℝ) ≤ 4 by exact_mod_cast roots_bound hpi.1 hp5.le)
    (by unfold taper;positivity))
  unfold w B;exact le_of_eq (by ring)

lemma mark_total {H b : ℕ} (ht : 10000 ≤ H) (good : Good H b) (n a : ℕ) :
    (∑ i ∈ track n H b a, Selective.mark n H b i) ≤
      (599/100)*(track n H b a).card := by
  let M := Grid.measure n H b
  let A := M*mult (L H)*4
  have hm : 0 < M := mass_pos ht n _
  have ha : 0 < A := by have := mult_pos (L H);unfold A;positivity
  unfold Selective.mark
  rw [sum_comm]
  apply le_trans (b := A * ∑ p ∈ Selective.band H b, w (L H) p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact Refine.incidence ht good hp n a
  have hB := mul_le_mul_of_nonneg_left (room_total ht good) ha.le
  have hs : 999/1000 * M ≤ (track n H b a).card := (lower_mass ht good n a).2
  unfold A at *
  unfold mult roomLog at *
  split_ifs at * <;> linarith

lemma many {H b : ℕ} (ht : 10000 ≤ H) (good : Good H b) (n a : ℕ) :
    2 ≤ ((track n H b a).filter fun i => Selective.mark n H b i < 6).card := by
  let s := track n H b a
  let f := fun i => Selective.mark n H b i < 6
  let bad := s.filter fun i => ¬f i
  have hi : 6*(bad.card:ℝ) ≤ (599/100)*s.card := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (Refine.mark_total ht good n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬f i) s)
      (fun _ _ _ => Selective.mark_pos ..))
    exact sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  have h1 : (900:ℝ) ≤ s.card := by exact_mod_cast (lower_mass ht good n a).1
  have h2 : ((s.filter f).card:ℝ) + bad.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not f
  have h3 : (1:ℝ) < (s.filter f).card := by linarith
  exact_mod_cast h3

end
end A270706.Refine
