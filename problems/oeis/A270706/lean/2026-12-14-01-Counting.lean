import Charge
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def C (E : Finset ℕ) (X d : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ n ∈ E, ∑ i ∈ range X, if Avoids n s i then hitShift n d (i+1) else 0

def mterm (X d : ℕ) (s : Finset ℕ) (n : ℕ) :=
  (X:ℝ)*(rootsAt n d).card /d * density n s

def M (E : Finset ℕ) (X d : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ n ∈ E, mterm X d s n

lemma C_nn (E : Finset ℕ) (X d : ℕ) (s : Finset ℕ) : 0 ≤ C E X d s := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold hitShift; split_ifs <;> simp

lemma mterm_nn {s : Finset ℕ} (hs : admissible s) (X d n : ℕ) :
    0 ≤ mterm X d s n := mul_nonneg (by positivity) (density_pos hs n).le

lemma M_nn {s : Finset ℕ} (hs : admissible s) (E : Finset ℕ) (X d : ℕ) :
    0 ≤ M E X d s := sum_nonneg fun _ _ => mterm_nn hs X d _

lemma C_step {p d : ℕ} (hc : d.Coprime p) (E : Finset ℕ) (X : ℕ) (s : Finset ℕ) :
    C E X d (insert p s) = C E X d s - C E X (d*p) s := by
  unfold C
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : Avoids n (insert p s) i ↔ ¬(p:ℤ) ∣ shift n (i+1) ∧ Avoids n s i := by simp [Avoids]
  have eh (x : ℤ) : (d:ℤ)*p ∣ x ↔ (d:ℤ) ∣ x ∧ (p:ℤ) ∣ x :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,fun h => hc.isCoprime.mul_dvd h.1 h.2⟩
  simp only [e,hitShift,Nat.cast_mul,eh]
  split_ifs <;> first | norm_num1; done | grind

def rate (n p : ℕ) : ℝ := (rootsAt n p).card / (p:ℝ)

lemma mterm_child {p d : ℕ} (hc : d.Coprime p) (X : ℕ) (s : Finset ℕ) (n : ℕ) :
    mterm X (d*p) s n = mterm X d s n * rate n p := by
  unfold mterm rate
  rw [roots_crt hc,Nat.cast_mul,Nat.cast_mul]
  ring

lemma M_step {p d : ℕ} {s : Finset ℕ} (hp : p ∉ s) (hc : d.Coprime p)
    (E : Finset ℕ) (X : ℕ) :
    M E X d (insert p s) = M E X d s - M E X (d*p) s := by
  unfold M
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mterm_child hc]
  unfold mterm rate density
  rw [prod_insert hp]
  ring

lemma M_charge {p d : ℕ} {s : Finset ℕ} (hs : admissible s)
    (hc : d.Coprime p) (hp : p.Prime) (h5 : 5 ≤ p) (E : Finset ℕ) (X : ℕ) :
    M E X (d*p) s * p ≤ M E X d s * 4 := by
  unfold M
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [mterm_child hc,mul_assoc,rate,div_mul_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast roots_bound hp h5) (mterm_nn hs X d n)

lemma base {d Q : ℕ} (hd : d ≤ Q) (E : Finset ℕ) (X : ℕ) :
    |C E X d ∅ - M E X d ∅| = charge E X Q d ∅ := by
  simp [C,M,mterm,Avoids,density,charge,hd,err,incidences,sum_sub_distrib]

lemma base5 {d Q : ℕ} (hd : d*5 ≤ Q) (hc : d.Coprime 5)
    (E : Finset ℕ) (X : ℕ) :
    |C E X d {5} - M E X d {5}| ≤ charge E X Q d {5} := by
  rw [show ({5} : Finset ℕ) = insert 5 ∅ by rfl,charge_add (notMem_empty 5),C_step hc,M_step (notMem_empty 5) hc,
    ←base hd,←base (show d ≤ Q by omega)]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

end
end A270706.Level
