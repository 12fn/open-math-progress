import R4ar
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

theorem zero_raise (hp : p.Prime) (hs : p ∉ S) (hv : r p = 0)
    (ha : ∀ Y, 0 ≤ avg (coeff r S) Y) (X : ℕ) :
    avg (coeff r (insert p S)) X = avg (coeff r S) X +
      (avg (diff r S p) (X/p)+(1-sign4 p)*avg (coeff r S) (X/p))/p ∧
    0 ≤ avg (diff r S p) (X/p) :=
  ⟨(avg_diff r S p X).trans (by rw [zero_diff hp hs hv]),good_diff hp hs (.inl hv) ha _⟩

theorem two_rise (hm : 3 ≤ M) (hs : Bad r M S) (ht : r 2 = 0) :
    (∀ X, 0 ≤ avg (coeff r (insert 2 S)) X) ∧
    (∀ X, 0 < X → 1/2 ≤ avg (coeff r (insert 2 S)) X) ∧
    ∀ X, 4 ≤ X → 7/8 ≤ avg (coeff r (insert 2 S)) X := by
  have he : 2 ∉ S := fun h => (by have := (hs _ h).2.1; omega)
  have ha (Y : ℕ) : 0 ≤ avg (coeff r S) Y := by
    rcases Nat.eq_zero_or_pos Y with h|h
    · simp [h]
    exact le_trans (by norm_num) (bad_half hm hs h)
  have hd := good_diff Nat.prime_two he (.inl ht) ha
  refine ⟨fun X => by rw [avg_diff]; exact add_nonneg (ha _) (hd _),
    fun X hx => by rw [avg_diff]; exact (bad_half hm hs hx).trans (le_add_of_nonneg_right (hd _)),
    fun X hx => ?_⟩
  rw [avg_diff,zero_diff Nat.prime_two he ht X,zero_diff Nat.prime_two he ht (X/2),
    show sign4 2=0 by norm_num [sign4],Nat.cast_ofNat]
  linarith only [hd (X/2/2),bad_half hm hs (by omega : 0 < X),
    bad_half hm hs (by omega : 0 < X/2),bad_half hm hs (by omega : 0 < X/2/2)]

theorem three_rise (hm : 3 ≤ M) (hs : Bad r M S) (ht : r 2 = 0) (hu : r 3 = 0)
    (hx : 4 ≤ X) : 29/24 ≤ avg (coeff r (insert 3 (insert 2 S))) X := by
  have he : 3 ∉ insert 2 S := by
    intro h
    have hh := (hs 3 ((mem_insert.mp h).resolve_left (by decide))).2.1
    omega
  obtain ⟨h₁,h₂,h₃⟩ := two_rise hm hs ht
  obtain ⟨h₄,h₅⟩ := zero_raise Nat.prime_three he hu h₁ X
  rw [h₄,show sign4 3 = -1 by norm_num [sign4],Nat.cast_ofNat]
  linarith only [h₅,h₂ (X/3) (by omega),h₃ X hx]


theorem avg_mono (hs : ∀ Y, 0 ≤ avg (coeff r S) Y)
    (ht : ∀ p ∈ T, acceptable r p) (X : ℕ) :
    avg (coeff r S) X ≤ avg (coeff r (T ∪ S)) X := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp
  | @insert p T hp ih =>
    have hh := ih (fun q hq => ht q (mem_insert_of_mem hq))
    rw [insert_union]
    by_cases h : p ∈ T ∪ S
    · rw [insert_eq_of_mem h]; exact hh X
    obtain ⟨hpr,hv⟩ := ht p (mem_insert_self ..)
    rw [avg_diff]
    exact (hh X).trans (le_add_of_nonneg_right
      (good_diff hpr h hv (fun Y => (hs Y).trans (hh Y)) X))

theorem avg_sharp (hm : 3 ≤ M) (hr : Suitable 3 M r) (hx : 4 ≤ X) :
    29/24 ≤ avg (coeff r (ps 0 M)) X := by
  let S := (ps 0 M).filter fun p => r p = 2
  let T := insert 3 (insert 2 S)
  have h₂ : 2 ∈ ps 0 M := Straight.mem_ps.mpr ⟨by decide,by omega,Nat.prime_two⟩
  have h₃ : 3 ∈ ps 0 M := Straight.mem_ps.mpr ⟨by decide,hm,Nat.prime_three⟩
  have ht : r 2 = 0 := (hr _ h₂).resolve_right (by omega)
  have hu : r 3 = 0 := (hr _ h₃).resolve_right (by omega)
  have hs : Bad r M S := by
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    obtain ⟨_,h₁,hpr⟩ := Straight.mem_ps.mp hp
    obtain h|⟨ha,hb,_⟩ := hr p hp
    · linarith
    exact ⟨hpr,by omega,h₁,hb,hv⟩
  have h₀ : 3 ∉ insert 2 S := by
    intro h
    have hh := (hs 3 ((mem_insert.mp h).resolve_left (by decide))).2.1
    omega
  have ha (Y : ℕ) : 0 ≤ avg (coeff r T) Y := by
    have hh := (two_rise hm hs ht).1
    unfold T
    rw [avg_diff]
    exact add_nonneg (hh _) (good_diff Nat.prime_three h₀ (.inl hu) hh _)
  have hf : ∀ p ∈ ps 0 M \ T, acceptable r p := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_sdiff.mp hp
    refine ⟨(Straight.mem_ps.mp hp).2.2,?_⟩
    obtain h|⟨_,h,hv|hv⟩ := hr p hp
    · exact .inl h
    · exact .inr ⟨h,hv⟩
    exact (he (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hp,hv⟩)))).elim
  have hsub : T ⊆ ps 0 M := insert_subset h₃ (insert_subset h₂ (filter_subset ..))
  have hh := (three_rise hm hs ht hu hx).trans (avg_mono ha hf X)
  rwa [sdiff_union_of_subset hsub] at hh

end
end Uniform


end A262954
