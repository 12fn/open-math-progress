import Cycle
namespace A270706
namespace Moment
open Finset
noncomputable section

lemma one_solution {q : ℕ} (hq : 0 < q) (hc : q.Coprime 8) (i : ℕ) :
    ∑ n ∈ range q, (if (q:ℤ) ∣ shift n (i+1) then (1:ℝ) else 0) = 1 := by
  let f (n : ℕ) := (8*n+1)%q
  have hi : Set.InjOn f (range q : Set ℕ) := by
    intro a ha b hb he
    have hh : 8*a+1 ≡ 8*b+1 [MOD q] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (hh.add_right_cancel' 1)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have he : (range q).image f = range q := by
    apply eq_of_subset_of_card_le
    · intro a h
      obtain ⟨n,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn hi]
  have hh (n : ℕ) : (q:ℤ) ∣ shift n (i+1) ↔ G (i+1)%q = f n := by
    change _ ↔ G (i+1) ≡ 8*n+1 [MOD q]
    rw [Nat.modEq_iff_dvd]
    simp [shift,G]
  simp_rw [hh]
  have hv := sum_image (f := fun a => if G (i+1)%q = a then (1:ℝ) else 0) hi
  rw [he,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hq))] at hv
  exact hv.symm

lemma roots_centered {q : ℕ} (hq : 0 < q) (hc : q.Coprime 8) :
    avg q (fun n => ((rootsAt n q).card:ℝ)) = 1 := by
  rw [avg]
  have ht (n : ℕ) : ((rootsAt n q).card:ℝ) =
      ∑ i ∈ range q, if (q:ℤ) ∣ shift n (i+1) then (1:ℝ) else 0 := by
    simp [rootsAt]
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [one_solution hq hc]
  simp [hq.ne']

lemma avg_sub (f g : ℕ → ℝ) (q : ℕ) :
    avg q (fun n => f n-g n) = avg q f - avg q g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_mul (c : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    avg q (fun n => c*f n) = c*avg q f := by
  rw [avg,avg,←mul_sum,mul_div_assoc]

lemma zero_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => coeffMean n (p^(k+1))) = 0 := by
  have hp0 := hp.pos
  by_cases he : p = 2
  · subst p
    have h2 : 2 ∣ 2^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero k)
    have hh : chi (2^(k+1)) = 0 := by unfold chi; split_ifs <;> omega
    simp [coeffMean,hh,avg]
  have hc : p.Coprime 8 := ((Nat.coprime_primes hp Nat.prime_two).mpr he).pow_right 3
  let f (a n : ℕ) := ((rootsAt n (p^a)).card:ℝ)
  have hf (a : ℕ) : avg (p^a) (f a) = 1 := roots_centered (by positivity) (hc.pow_left _)
  have hk : avg (p^(k+1)) (f k) = 1 := (avg_dvd (roots_cycle _)
    (by positivity) (pow_dvd_pow p (by omega : k ≤ k+1))).trans (hf k)
  have ee (n : ℕ) : coeffMean n (p^(k+1)) =
      ((chi (p^(k+1)):ℝ)/(p^(k+1):ℕ)) * (f (k+1) n-f k n) := by
    rw [coeffMean,prim_step hp]
    unfold f; ring
  simp_rw [ee]
  rw [avg_mul,avg_sub,hk,hf]; ring

end
end Moment
end A270706
