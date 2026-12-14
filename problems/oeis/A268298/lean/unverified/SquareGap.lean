import SquareFinish
open Finset OMA.S_oeis_a268298
namespace A268298

theorem odd_square_crossing {g : ℕ} (hg : 1 < g) (ho : Odd g) (h3 : ¬3 ∣ g)
    (he : a (g^2)=1) :
    500 ≤ g ∧ ∃ d x : ℕ, d*x=g^2 ∧ 5*d>g ∧ 3*d<g ∧ 3*g<x ∧ x<5*g := by
  have h500 : 500 ≤ g := by
    by_contra! h
    have h' := square_small_test ⟨g,h⟩ hg (Nat.odd_iff.mp ho) (mt Nat.dvd_iff_mod_eq_zero.mpr h3)
    rw [coefficient_eq (by positivity) (by nlinarith : 3*g^2 ≤ (2*g)^2)] at he
    exact h' he
  refine ⟨h500,?_⟩
  by_contra hn
  have hgap (d : ℕ) (hd : d ∈ (g^2).divisors) : 5*d ≤ g ∨ g < 3*d := by
    by_contra! h
    have h1 : 3*d<g := lt_of_le_of_ne h.2 (fun hh => h3 ⟨d,hh.symm⟩)
    obtain ⟨x,hx⟩ := (Nat.mem_divisors.mp hd).1
    apply hn
    refine ⟨d,x,hx.symm,h.1,h1,?_,?_⟩
    · nlinarith [Nat.mul_lt_mul_of_pos_right h1 (by omega : 0<g)]
    nlinarith [Nat.mul_lt_mul_of_pos_right h.1 (by omega : 0<g)]
  let S := (Icc 1 (2*g)).filter (fun d => d ∣ g^2)
  have hs : S ⊆ (g^2).divisors := fun d hd => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp hd).2,by positivity⟩
  have hc : S.card ≤ 2*g := (card_filter_le _ _).trans (by rw [Nat.card_Icc];omega)
  have h1 : ({1,g} : Finset ℕ) ⊆ S := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),one_dvd _⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),dvd_pow_self _ (by decide)⟩
  have hp := sum_le_sum_of_subset (f:=fun d => (3*(g^2/d)).choose (d-1)) h1
  rw [sum_insert (by simp [hg.ne]),sum_singleton,tsub_self,Nat.choose_zero_right,
    show g^2/g=g by rw [sq,Nat.mul_div_cancel_left _ (by omega)]] at hp
  have h := square_loss_total h500 ho hgap S hs hc
  rw [square_coeff hg ho] at he
  dsimp only [S] at hp h
  omega
#print axioms odd_square_crossing
