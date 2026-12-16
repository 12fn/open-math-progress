import RayCompare
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m a b N : ℕ} [Fact p.Prime] {B x : ℝ} {r : Multiset ℕ}

lemma clean_nat (m : ℕ) (ha : ¬ p ∣ a) : Clean p m (a:ℝ) := by
  have hp := (Fact.out : p.Prime)
  have hne : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  exact ⟨by positivity,a^m,1,fun h => ha (hp.dvd_of_dvd_pow h),hp.not_dvd_one,by simp⟩

lemma Clean.pow (h : Clean p m x) (k : ℕ) : Clean p m (x^k) := by
  induction k with
  | zero => simpa using clean_nat m (Fact.out : p.Prime).not_dvd_one
  | succ k ih => rw [pow_succ];exact ih.mul h

lemma unclean_mul (hm : 0 < m) (hx : Clean p m x) (ha : p ∣ a) : ¬ Clean p m ((a:ℝ)*x) := by
  obtain ⟨_,b,c,hb,hc,he⟩ := hx
  rintro ⟨_,d,e,hd,_,hf⟩
  have hh : p ∣ d*c := by
    have ht : d*c = a^m*b*e := by
      have hl : (d:ℝ)*c = (a:ℝ)^m*b*e := by
        rw [← hf,mul_pow,← he];ring
      exact_mod_cast hl
    rw [ht]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow ha hm.ne') _) _
  exact ((Fact.out : p.Prime).dvd_mul.mp hh).elim hd hc

lemma first_new_prime (hb : Clean p m B) (hm : 0 < m) (ha : a ∈ r)
    (hmax : ∀ i ∈ r, i ≤ a) (h0 : 0 < a) (hp : a < p) :
    (∀ i < p-a, Clean p m (rayRate r B i)) ∧ ¬ Clean p m (rayRate r B (p-a)) := by
  constructor
  · intro i hi
    have hv := counts_no_zero (p := p) (s := r) (j := i) (by
      intro e he
      have := hmax _ he; omega)
    have hn : ¬ p ∣ sigPolyVal r (i+1) := by
      simpa only [counts,Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff] using hv
    exact (clean_nat m hn).mul (hb.pow _)
  apply unclean_mul hm (hb.pow _)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [sigPolyVal,Multiset.map_cons,Multiset.prod_cons,show a+(p-a+1)-1=p by omega]
  exact dvd_mul_of_dvd_left ((Fact.out : p.Prime).dvd_choose_self h0.ne' hp) _

lemma peak_unit {r : Multiset ℕ} (h : Peak r B) :
    ∃ m N : ℕ, 0 < m ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → Clean p m B := by
  obtain ⟨i,hi⟩ := h.attains
  refine ⟨i+2,sigPolyVal r (i+1)+1,by omega,?_⟩
  intro p _ hp
  refine ⟨h.pos,1,sigPolyVal r (i+1),(Fact.out : p.Prime).not_dvd_one,?_,?_⟩
  · exact fun hd => (Nat.le_of_dvd (sigPolyVal_pos (by omega)) hd).not_gt hp
  · rw [mul_comm,Nat.cast_one]; exact hi

end
end Granvik
