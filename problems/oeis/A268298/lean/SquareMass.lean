import SquareDrop
open Finset OMA.S_oeis_a268298
namespace A268298

def sqLoss (g d : ℕ) := (g^2/d).choose (3*d-1)

lemma square_early_sum {g : ℕ} (hg : 500 ≤ g) (S : Finset ℕ)
    (hs : ∀ d ∈ S, 0<d ∧ d ∣ g^2 ∧ 5*d ≤ g) :
    3*(∑ d ∈ S, sqLoss g d) < (3*g).choose (g-1) := by
  let m := 3*g/5
  have hm : 0 < m := by dsimp [m];omega
  have hm' : 8*m^2 ≤ 3*g^2 := by
    have h : 5*m ≤ 3*g := by dsimp [m];omega
    nlinarith [Nat.pow_le_pow_left h 2]
  have ht := mag_total8 hm hm'
  have hi : S.image (fun d => 3*d) ⊆ Ico 1 (m+1) := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    have := hs d hd
    rw [mem_Ico]
    dsimp [m];omega
  have h := sum_le_sum_of_subset (f:=mag (3*g^2)) hi
  rw [sum_image (by intro i _ j _ h;dsimp at h;omega),sum_Ico_succ_top hm] at h
  have he : ∑ d ∈ S, sqLoss g d = ∑ d ∈ S, mag (3*g^2) (3*d) := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨h1,h2,_⟩ := hs d hd
    exact (mag_prod (by omega : 0 < 3*d)
      (by rw [mul_assoc,Nat.mul_div_cancel' h2] : 3*g^2=3*d*(g^2/d))).symm
  rw [he]
  have h' := square_early hg
  change 9*mag (3*g^2) m < _ at h'
  linarith only [ht,h,h']

lemma square_mid_total {g : ℕ} (hg : 500 ≤ g) (ho : Odd g) (S : Finset ℕ)
    (hs : ∀ d ∈ S, d ∣ g^2 ∧ g < 3*d ∧ 5*d ≤ 2*g) :
    3*(∑ d ∈ S, sqLoss g d) < (3*g).choose (g-1) := by
  let j := fun d => (3*d-g)/2
  have he (d) (hd : d ∈ S) := square_mid_point hg ho (hs d hd).1 (hs d hd).2.1 (hs d hd).2.2
  have hi : S.image j ⊆ Ico 5 (g/10+1) := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2,_,_⟩ := he d hd
    rw [mem_Ico]
    dsimp [j];omega
  have hin : Set.InjOn j ↑S := by
    intro d hd c hc heq
    have h1 := (he d hd).2.2.1
    have h2 := (he c hc).2.2.1
    dsimp only [j] at heq
    omega
  have h := sum_le_sum_of_subset (f:=squareCurve g) hi
  rw [sum_image hin] at h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3
    ((sum_le_sum (fun d hd => (he d hd).2.2.2)).trans h)) (square_mid_sum hg)

lemma square_far_total {g : ℕ} (hg : 500 ≤ g) (S : Finset ℕ)
    (hs : ∀ d ∈ S, 2*g < 5*d) (hc : S.card ≤ 2*g) :
    3*(∑ d ∈ S, sqLoss g d) < (3*g).choose (g-1) := by
  have h (d) (hd : d ∈ S) : sqLoss g d ≤ 2^(5*g/2) := by
    have hd' := hs d hd
    have hh := wt_upper (n:=g^2/d) (k:=3*d-1) 1 1
    unfold sqLoss
    by_cases h1 : 3*d-1 ≤ g^2/d
    · specialize hh h1
      rw [one_pow,one_pow,mul_one,mul_one] at hh
      apply hh.trans
      apply Nat.pow_le_pow_right (by decide)
      have h2 := Nat.div_mul_le_self (g^2) d
      rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
      apply (Nat.mul_le_mul_left_iff (by omega : 0 < g)).mp
      nlinarith [Nat.mul_le_mul_left (g^2/d) hd'.le]
    rw [Nat.choose_eq_zero_of_lt (by omega : g^2/d < 3*d-1)]
    exact Nat.zero_le _
  have h1 := sum_le_sum h
  rw [sum_const,smul_eq_mul] at h1
  apply lt_of_le_of_lt _ (square_far_weight hg)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ hc))
