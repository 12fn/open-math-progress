import SquareMass
open Finset OMA.S_oeis_a268298
namespace A268298

lemma square_loss_total {g : ℕ} (hg : 500 ≤ g) (ho : Odd g) 
    (hgap : ∀ d ∈ (g^2).divisors, 5*d ≤ g ∨ g < 3*d)
    (S : Finset ℕ) (hs : S ⊆ (g^2).divisors) (hc : S.card ≤ 2*g) :
    (∑ d ∈ S, sqLoss g d) < (3*g).choose (g-1) := by
  let A := S.filter (fun d => 5*d ≤ g)
  let B := S.filter (fun d => ¬ 5*d ≤ g)
  have ha := square_early_sum hg A (by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact ⟨Nat.pos_of_mem_divisors (hs hd), (Nat.mem_divisors.mp (hs hd)).1,h⟩)
  have hb := square_mid_total hg ho (B.filter (fun d => 5*d ≤ 2*g)) (by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    obtain ⟨h1,h3⟩ := mem_filter.mp h1
    exact ⟨(Nat.mem_divisors.mp (hs h1)).1,(hgap d (hs h1)).resolve_left h3,h2⟩)
  have hd := square_far_total hg (B.filter (fun d => ¬ 5*d ≤ 2*g))
    (fun d h => lt_of_not_ge (mem_filter.mp h).2)
    ((card_filter_le _ _).trans ((card_filter_le _ _).trans hc))
  have h1 := sum_filter_add_sum_filter_not S (fun d => 5*d ≤ g) (sqLoss g)
  have h2 := sum_filter_add_sum_filter_not B (fun d => 5*d ≤ 2*g) (sqLoss g)
  dsimp only [A,B] at *
  omega

lemma square_coeff {g : ℕ} (hg : 1 < g) (ho : Odd g) :
    let S := (Icc 1 (2*g)).filter (fun d => d ∣ g^2)
    a (g^2) = (↑(∑ d ∈ S, (3*(g^2/d)).choose (d-1) : ℕ):ℤ) -
      ↑(∑ d ∈ S, sqLoss g d : ℕ) := by
  dsimp only
  rw [coefficient_eq (by positivity) (by nlinarith : 3*g^2 ≤ (2*g)^2),coefficient_formula,
    Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro d _
  rw [summand]
  by_cases h : d ∣ g^2
  · rw [if_pos h,if_pos (Nat.dvd_iff_mod_eq_zero.mp h)]
    have hd := Odd.of_dvd_nat (ho.pow (n:=2)) h
    rw [exactF_eq,exactF_eq,F_odd _ hd,F_odd _ ((by decide : Odd 3).mul hd)]
    rfl
  rw [if_neg h,if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr h)]
