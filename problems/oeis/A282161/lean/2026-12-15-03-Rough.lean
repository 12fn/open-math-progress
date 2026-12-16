import Avoid
namespace A282161.Brun
open OMA.S_oeis_a282161
def cost (z : ℕ) := 8388608*(90*z^2048)^4

lemma tight {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ n < (z+1)^8242 ∧ (z=1 ∨ cost z ≤ n) := by
  obtain ⟨z,_,hp,hmax⟩ := round_down 1 1 (by decide) (fun z => 0<z ∧ (z=1 ∨ cost z ≤ n))
    ⟨by decide,.inl rfl⟩ n (by
      rintro x ⟨-,rfl|hx⟩
      · omega
      unfold cost at hx
      have h := Nat.le_self_pow (by decide : 2048≠0) x
      have := Nat.le_self_pow (by decide : 4≠0) (90*x^2048)
      omega)
  refine ⟨z,hp.1,?_,hp.2⟩
  have hcost : n < cost (z+1) := lt_of_not_ge fun h => hmax ⟨by omega,.inr h⟩
  exact hcost.trans_le (by
    unfold cost
    rw [mul_pow,← mul_assoc,← pow_mul,show 8242=50+2048*4 by decide,pow_add]
    apply Nat.mul_le_mul_right
    exact le_trans (by decide : 8388608*90^4 ≤ 2^50)
      (Nat.pow_le_pow_left (by have := hp.1;omega) 50))

theorem preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : cost z ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k := by
  obtain ⟨t,D,ht,hm,h9,hb⟩ := bounded_shifts n
  obtain ⟨i,hi,hp⟩ := avoid hz hm n
  let c := 1+90*i
  have hc : c ≡ 1 [MOD 90] := by unfold c Nat.ModEq; omega
  have hpc : 0 < c := by unfold c; omega
  have hl : 8388608*c^4 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4)) hn
    unfold c
    omega
  let m := 5*t^4+D^2
  have he : 5*(t*c)^4+(D*c^2)^2=m*c^4 := by unfold m; ring
  have hbd : m*c^4+27*(D*c^2)^2 < 5*n := by
    rw [show m*c^4+27*(D*c^2)^2=(5*t^4+28*D^2)*c^4 by unfold m; ring]
    have he' := Nat.mul_lt_mul_of_pos_right hb (pow_pos hpc 4)
    linarith
  have hmod : m*c^4 ≡ 5*n [MOD 9] := by
    have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left m
    rw [one_pow,mul_one] at h
    exact h.trans h9
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : m*c^4 ≤ 5*n)).mp hmod
  have heq : m*c^4+9*k=5*n := by omega
  refine ⟨t*c,D*c^2,k,⟨pair_scale ht hc,by rw [he,heq],by omega,by omega⟩,?_⟩
  intro p hps hin hd
  apply hp p hps hin
  change m*c^4 ≡ 5*n [MOD p]
  rw [← heq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).symm.add_left (m*c^4)

def Rough (n k : ℕ) : Prop := ∀ p : ℕ, Inert p → p ∣ k → n < p^8242

theorem rough_test {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ t D k, Test n t D k ∧ Rough n k := by
  obtain ⟨z,hz,hu,he⟩ := tight hn
  have h : ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k := by
    by_cases h : z=1
    · obtain ⟨t,D,k,ht⟩ := available n hn
      exact ⟨t,D,k,ht,fun p hp hi => by have := inert_large hi;omega⟩
    exact preliminary (by omega : 2≤z) (he.resolve_left h)
  obtain ⟨t,D,k,ht,hk⟩ := h
  refine ⟨t,D,k,ht,fun p hp hd => hu.trans_le (Nat.pow_le_pow_left ?_ _)⟩
  exact Nat.lt_of_not_ge fun h => hk _ h hp hd

lemma length_limit {n k : ℕ} (hk : 0 < k) (hkn : k≤n) (hr : Rough n k)
    (l : List ℕ) (hi : ∀ p ∈ l, Inert p) (hd : l.prod ∣ k) : l.length < 8242 := by
  by_cases he : l=[]
  · simp [he]
  have hne : l.toFinset.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using he
  let p := l.toFinset.min' hne
  have hp : p ∈ l := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hle : ∀ i ∈ l, p ≤ i := fun i h => Finset.min'_le _ _ (List.mem_toFinset.mpr h)
  have h : n < p^8242 := hr p (hi _ hp) ((List.dvd_prod hp).trans hd)
  have hprod : p^l.length ≤ l.prod := by
    have hl := List.prod_le_prod' (l:=l) (f:=fun _ => p) (g:=id) hle
    simpa using hl
  by_contra! hlen
  exact h.not_ge ((Nat.pow_le_pow_right (hi _ hp).1.pos hlen).trans
    (hprod.trans ((Nat.le_of_dvd hk hd).trans hkn)))

def FewInert (k : ℕ) : Prop :=
  ∀ l : List ℕ, (∀ p ∈ l, Inert p) → l.prod ∣ k → l.length < 8242

theorem rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (ha : a n ≤ 1) :
    ∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k := by
  obtain ⟨t,D,k,ht,hr⟩ := rough_test hn
  refine ⟨t,D,k,ht,hr,?_,must_be_blocked hh ha ht⟩
  exact length_limit ht.2.2.2 (by have := ht.2.1; omega) hr

theorem reduce_rough (h : ∀ n : ℕ, Critical n →
    (∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply critical_iff.mpr
  intro n hc
  by_contra! ha
  exact (h n hc (rough_obstruction hc.1 hc.2.1 ha)).not_ge ha
end A282161.Brun
