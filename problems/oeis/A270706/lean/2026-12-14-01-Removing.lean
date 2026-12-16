import OddSum
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma delete {p P : ℕ} (hp : p.Prime) (hpP : ¬p ∣ P) (D : ℕ)
    (f : ℕ → ℝ) (a : ℝ) (h : ∀ q, 0 < q → f (p*q) = a*f q) :
    ∑ q ∈ denoms (p*P) D, f q =
      ∑ q ∈ denoms P D, f q - a*∑ q ∈ denoms P (D/p), f q := by
  have hs : denoms (p*P) D ⊆ denoms P D := fun q hq => ((den_prime hp P D q).mp hq).1
  have hd (q : ℕ) : q ∈ denoms P D \ denoms (p*P) D ↔ q ∈ denoms P D ∧ p ∣ q := by
    rw [Finset.mem_sdiff,den_prime hp]
    tauto
  have hc := hp.coprime_iff_not_dvd.mpr hpP
  have he (q : ℕ) : q ∈ denoms P (D/p) ↔ p*q ∈ denoms P D \ denoms (p*P) D := by
    rw [hd,mem_den,mem_den,Nat.coprime_mul_iff_left,Nat.le_div_iff_mul_le hp.pos,mul_comm q p]
    simp [Nat.mul_pos_iff_of_pos_left hp.pos]
    exact fun _ _ _ => hc
  rw [eq_sub_iff_add_eq,add_comm,←eq_sub_iff_add_eq,←sum_sdiff_eq_sub hs,mul_sum]
  apply sum_bij (fun q _ => p*q) (fun q hq => (he q).mp hq)
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp.pos hh
  · intro q hq
    obtain ⟨k,rfl⟩ := ((hd q).mp hq).2
    exact ⟨k,(he k).mpr hq,rfl⟩
  · exact fun q hq => (h q (mem_den.mp hq).1.1).symm

lemma chi_inert {p : ℕ} (hp : Inert p) : chi p = -1 := by
  obtain ⟨_,h⟩ := hp
  unfold chi
  split_ifs <;> omega

lemma delete_S {p P : ℕ} (hp : Inert p) (hpP : ¬p ∣ P) (L : ℝ) (D : ℕ) :
    S L (p*P) D = S L P D + w L p * S L P (D/p) := by
  rw [←sub_neg_eq_add,←neg_mul]
  apply delete hp.1 hpP
  intro q hq
  rw [chi_mul,chi_inert hp,w_mul L hp.1.pos hq]
  push_cast; ring

lemma delete_T {p P : ℕ} (hp : Inert p) (hpP : ¬p ∣ P) (L : ℝ) (D : ℕ) :
    T L (p*P) D = T L P D - w L p * T L P (D/p) := by
  apply delete hp.1 hpP
  intro q hq
  rw [chi_mul,chi_inert hp,w_mul L hp.1.pos hq]
  simp;ring

def U (L : ℝ) (s : Finset ℕ) := ∏ p ∈ s, (1+w L p)
def V (L : ℝ) (s : Finset ℕ) := ∏ p ∈ s, (1-w L p)
def P (s : Finset ℕ) := ∏ p ∈ s, p

lemma skip {p : ℕ} {s : Finset ℕ} (h : ∀ q ∈ s, Inert q) (hp : Inert p)
    (hn : p ∉ s) : ¬p ∣ P s := by
  intro he
  have h0 : 0 < P s := prod_pos fun i hi => (h i hi).1.pos
  apply hn
  rw [←Nat.primeFactors_prod (s := s) (fun q hq => (h q hq).1)]
  exact Nat.mem_primeFactors.mpr ⟨hp.1,he,h0.ne'⟩

lemma V_pos {L : ℝ} (hL : 0 < L) {s : Finset ℕ} (h : ∀ p ∈ s, Inert p) :
    0 < V L s := by
  apply prod_pos
  intro p hp
  have h1 := (h _ hp).1
  exact sub_pos.mpr ((w_le hL h1.pos).trans_lt
    ((div_lt_one (by exact_mod_cast h1.pos)).mpr (by exact_mod_cast h1.one_lt)))

lemma U_pos (L : ℝ) (s : Finset ℕ) : 0 < U L s :=
  prod_pos fun _ _ => add_pos_of_pos_of_nonneg zero_lt_one (w_nn ..)

end
end A270706.Interval
