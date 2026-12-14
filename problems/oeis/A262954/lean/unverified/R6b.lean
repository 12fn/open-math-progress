import R6a
open OMA.S_oeis_a262954
namespace A262954
namespace Full
open Finset DivSum LastPair
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z X Y Z M N U V s t L : ℕ} {S T : Finset ℕ}

open SplitSieve (sf sf_spec sf_dvd)
def value (n x : ℕ) := 8*(n-x^4)+1
def core (n x : ℕ) := sf (value n x)

theorem pos (n x : ℕ) : 0 < value n x := by unfold value; omega
theorem spec (n x : ℕ) : ∃ k, k^2*core n x = value n x ∧ Squarefree (core n x) :=
  sf_spec (pos n x)
theorem core_sf (n x : ℕ) : Squarefree (core n x) := by
  obtain ⟨_,_,h⟩ := spec n x
  exact h
theorem core_dvd (n x : ℕ) : core n x ∣ value n x := sf_dvd (pos n x)
theorem core_mod (n x : ℕ) : core n x%8=1 := by
  obtain ⟨k,hk,_⟩ := spec n x
  exact (squarefree_residue hk).2

def Coupled (m : ℕ) := ∃ a b : ℕ, Simple a ∧ Simple b ∧
    Nat.Coprime a b ∧ a ≤ b ∧ a*b ∣ m

theorem couple (hb : Squarefree m) (ha : Simple a) (hs : Simple b) (hd : a*b ∣ m) :
    Coupled m := by
  have hc := Nat.coprime_of_squarefree_mul (hb.squarefree_of_dvd hd)
  rcases le_total a b with hl|hl
  · exact ⟨a,b,ha,hs,hc,hl,hd⟩
  exact ⟨b,a,hs,ha,hc.symm,hl,by rwa [mul_comm]⟩

theorem coupled_of_fail (hm : m%8=1) (hb : Squarefree m)
    (hf : ¬ (Allowed m 3 ∨ Allowed m 5)) : Coupled m := by
  rw [← no_seven_factor hm] at hf
  obtain ⟨s,t,hh⟩ := not_not.mp hf
  obtain ⟨a,ha,hd⟩ := simple_factor (by omega : (8*s+7)%8=7)
  obtain ⟨b,hb',hv⟩ := simple_factor (by omega : (8*t+7)%8=7)
  apply couple hb ha hb'
  rw [hh]
  exact Nat.mul_dvd_mul hd hv

theorem test_iff_allowed (n x : ℕ) :
    testSet (value n x) = ∅ ↔ Allowed (core n x) 3 ∨ Allowed (core n x) 5 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨a,b,ha,_,_,hl,hd⟩ := coupled_of_fail (core_mod n x) (core_sf n x) hf
    have hh : a*a ≤ core n x := (Nat.mul_le_mul_left a hl).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (core_sf n x).ne_zero) hd)
    have hx : a ∈ testSet (value n x) := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hh)),ha,(dvd_mul_right a b).trans hd⟩
    simp [h] at hx
  intro h
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,hs,hd⟩ := mem_filter.mp ha
  exact (no_seven_iff (core_mod n x)).mpr h a hd (simple_mod hs)

theorem test_exact_all : (∃ y, P n x y) ↔ x^4 < n ∧ testSet (value n x) = ∅ ∧
    (∀ t : ℕ, n-x^4 = 8*t^2 → ¬SemiFive (value n x)) := by
  rw [test_iff_allowed]
  obtain ⟨k,he,hb⟩ := spec n x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hx,_,hh⟩ := classify.mp ⟨y,hy⟩
    exact ⟨hx,allowed_of_pair hy he hb,hh⟩
  rintro ⟨hx,ha,hh⟩
  exact classify.mpr ⟨hx,⟨k,_,he,hb,(no_seven_factor (core_mod n x)).mpr ha⟩,hh⟩


def passed (n : ℕ) (S : Finset ℕ) := {x ∈ S | testSet (value n x) = ∅}
def represented (n : ℕ) (S : Finset ℕ) := {x ∈ S | ∃ y, P n x y}

theorem rep_le (n : ℕ) (S : Finset ℕ) : (represented n S).card ≤ OMA.S_oeis_a262954.a n := by
  apply le_trans _ (sum_atX n (represented n S))
  conv_lhs => rw [← mul_one (represented n S).card,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => (Set.ncard_pos (atX_fin n x)).mpr (mem_filter.mp hx).2

theorem pass_cover (hh : ∀ x ∈ S, x^4 < n) : passed n S ⊆ represented n S ∪ skipped n S := by
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  by_cases he : ∃ t : ℕ, n-x^4=8*t^2
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,hh x hx,he⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,test_exact_all.mpr
    ⟨hh x hx,ht,fun t ha => (he ⟨t,ha⟩).elim⟩⟩)

theorem pass_le (hn : 0 < n) (hh : ∀ x ∈ S, x^4 < n) :
    (passed n S).card ≤ OMA.S_oeis_a262954.a n + n.divisors.card :=
  (card_le_card (pass_cover hh)).trans ((card_union_le ..).trans (Nat.add_le_add
    (rep_le n S) (skipped_bound hn S)))

theorem pass_goal (hn : 0 < n) (hh : H^4 ≤ n)
    (ha : n.divisors.card + 2 ≤ (passed n (range H)).card) : GoalAt n := by
  have h := pass_le hn (fun x hx => (Nat.pow_lt_pow_left (mem_range.mp hx)
    (by decide : 4 ≠ 0)).trans_le hh)
  exact ⟨fun _ => by omega,fun _ => by omega⟩

end
end Full


end A262954
