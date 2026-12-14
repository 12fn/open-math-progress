import Bound
namespace A270706
open Finset Real
noncomputable section

def PP (q : ℕ) := ∃ p k : ℕ, p.Prime ∧ q = p^(k+1)

open Classical in
def heights (m : ℕ) := m.divisors.filter PP

lemma mem_heights {m q : ℕ} : q ∈ heights m ↔ (q ∣ m ∧ m ≠ 0) ∧ PP q := by
  classical
  simp [heights]

lemma top_power {m : ℕ} (hm : 1 < m) :
    ∃ p k r : ℕ, p.Prime ∧ p.Coprime r ∧ m = p^(k+1)*r ∧
      ∀ a ∈ heights m, a ≤ p^(k+1) := by
  have h0 : m ≠ 0 := by omega
  have h : m.minFac ∈ heights m :=
    mem_heights.mpr ⟨⟨Nat.minFac_dvd m,h0⟩,m.minFac,0,Nat.minFac_prime (by omega),by simp⟩
  obtain ⟨q,hq,ht⟩ := exists_max_image (heights m) id ⟨_,h⟩
  obtain ⟨⟨hd,_⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
  obtain ⟨r,hr⟩ := hd
  refine ⟨p,k,r,hp,hp.coprime_iff_not_dvd.mpr ?_,hr,ht⟩
  rintro ⟨s,hs⟩
  have hd : p^(k+1+1) ∣ m := ⟨s,by rw [hr,hs,pow_succ _ (k+1),mul_assoc]⟩
  exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self (k+1))).not_ge
    (ht _ (mem_heights.mpr ⟨⟨hd,h0⟩,p,k+1,hp,rfl⟩))

lemma div_top {p k r d : ℕ} (hp : p.Prime)
    (hd : d ∣ p^(k+1)*r) : d ∣ p^k*r ∨ ∃ u, u ∣ r ∧ p^(k+1)*u = d := by
  obtain ⟨v,hv⟩ := hd
  by_cases h : p ∣ v
  · obtain ⟨t,rfl⟩ := h
    left
    refine ⟨t,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    convert hv using 1 <;> ring
  · have he : p^(k+1) ∣ d := by
      apply ((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_right
      rw [←hv]
      exact dvd_mul_right ..
    obtain ⟨u,rfl⟩ := he
    right
    exact ⟨u,⟨v,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by rwa [←mul_assoc])⟩,rfl⟩


lemma reduce_dvd (p k r : ℕ) : p^k*r ∣ p^(k+1)*r :=
  mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _

lemma top_missing {p k r : ℕ} (hp : p.Prime) (hc : p.Coprime r) :
    ¬p^(k+1) ∣ p^k*r := by
  rw [pow_succ]
  exact fun h => hp.coprime_iff_not_dvd.mp hc
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h)

lemma top_disjoint {p k r : ℕ} (hp : p.Prime) (hc : p.Coprime r)
    {s t : Finset ℕ} (hs : s ⊆ (p^k*r).divisors) :
    Disjoint s (t.image (p^(k+1)*·)) := by
  apply disjoint_left.mpr
  intro d hd hd'
  obtain ⟨u,_,rfl⟩ := mem_image.mp hd'
  exact top_missing hp hc ((dvd_mul_right ..).trans (Nat.mem_divisors.mp (hs hd)).1)

lemma top_decomp {p k r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p^(k+1)*r).divisors = (p^k*r).divisors ∪ (r.divisors.image (p^(k+1)*·)) := by
  ext d
  have hh := hp.pos
  simp only [Nat.mem_divisors,mem_union,mem_image]
  have h0 : p^(k+1)*r ≠ 0 := by positivity
  have h1 : p^k*r ≠ 0 := by positivity
  simp only [ne_eq,h0,h1,hr.ne',not_false_eq_true,and_true]
  exact ⟨div_top hp, by
    rintro (hd|⟨u,hu,rfl⟩)
    · exact hd.trans (reduce_dvd ..)
    · exact mul_dvd_mul_left _ hu⟩

def multi (f : ℕ → ℝ) := f 1 = 1 ∧ ∀ a b : ℕ, a.Coprime b → f (a*b) = f a*f b

def mass (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ n.divisors, f d

lemma sum_branch {f : ℕ → ℝ} (hf : multi f) {p k r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) {s t : Finset ℕ}
    (hs : s ⊆ (p^k*r).divisors) (ht : t ⊆ r.divisors) :
    ∑ d ∈ s ∪ t.image (p^(k+1)*·), f d =
      (∑ d ∈ s, f d) + f (p^(k+1)) * ∑ d ∈ t, f d := by
  rw [sum_union (top_disjoint hp hc hs),sum_image (by
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h),mul_sum]
  congr 1
  exact sum_congr rfl fun d hd => hf.2 _ _ ((hc.of_dvd_right
    (Nat.mem_divisors.mp (ht hd)).1).pow_left _)

lemma mass_step {f : ℕ → ℝ} (hf : multi f) {p k r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) (hr : 0 < r) :
    mass f (p^(k+1)*r) = mass f (p^k*r) + f (p^(k+1))*mass f r := by
  unfold mass
  rw [top_decomp hp hr]
  exact sum_branch hf hp hc (Subset.refl _) (Subset.refl _)

lemma mass_pow {f : ℕ → ℝ} (hf : multi f) {p r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) (hr : 0 < r) (k : ℕ) :
    mass f (p^k*r) = mass f (p^k)*mass f r := by
  induction k with
  | zero => simp [mass,hf.1]
  | succ k ih =>
    rw [mass_step hf hp hc hr,ih]
    have hh : mass f (p^(k+1)) = mass f (p^k) + f (p^(k+1)) := by
      simp only [mass,Nat.sum_divisors_prime_pow hp,sum_range_succ]
    rw [hh,add_mul]

end
end A270706
