import EvenCenter
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_odd_right {p q : ℕ} (hp : 0 < p) (hq : 2*p < q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) : Odd q := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨u,hu⟩
  have hd : u ∣ q := ⟨2,by omega⟩
  have := hadj u (hd.trans (dvd_mul_left _ _)) (by omega)
  omega

theorem central_even_window {d R k : ℕ} (h3 : ¬3 ∣ 2*d*R)
    (hd : 5 ≤ d) (hl : 3^(k+1)*(2*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 2*d*R → x < R → x ≤ 2*d)
    (hprev : ∀ x : ℕ, x ∣ 2*d*R → x < 2*d → x=d ∨ 2*x ≤ d)
    (he : a (3^k*(2*d*R))=1) :
    Odd d ∧ 2*(3^(k+1)*(2*d)) < R ∧ 2*R < 5*(3^(k+1)*(2*d)) := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl' := Nat.mul_le_mul_right (2*d) ht
  have ho := central_odd_right (by omega) (by omega) hadj
  have htop (x y : ℕ) (hxy : x*y=2*d*R) (hx : 2*d<x) (hy : 2*d<4*y) :
      (x=R ∧ y=2*d) ∨ (x=2*R ∧ 2*y=2*d) := by
    have hR : R ≤ x := le_of_not_gt (fun h => hx.not_ge (hadj x ⟨y,hxy.symm⟩ h))
    have hy' : y ≤ 2*d := (Nat.mul_le_mul_left_iff (by omega : 0 < R)).mp
      ((Nat.mul_le_mul_right y hR).trans_eq (hxy.trans (mul_comm _ _)))
    rcases hy'.eq_or_lt with h|h
    · subst y
      exact Or.inl ⟨Nat.mul_right_cancel (by omega : 0 < 2*d) (hxy.trans (mul_comm _ _)),rfl⟩
    have hy'' := (hprev y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ h).resolve_right (by omega)
    subst y
    exact Or.inr ⟨Nat.mul_right_cancel (by omega : 0 < d) (by rw [hxy];ring),rfl⟩
  refine ⟨?_,?_,?_⟩
  · apply Nat.not_even_iff_odd.mp
    rintro ⟨z,hz⟩
    exact even_four_general ho (by omega) ⟨z,by omega⟩ h3 hl htop he
  · by_contra! hu
    refine even_twice_general (by omega) hd h3 hl hu ?_ he
    intro x y hxy hx hx'
    by_contra! hh
    exact (htop x y hxy hh.1 (by omega)).elim (fun h => hx h.1) (fun h => hx' h.1)
  · by_contra! hu
    obtain ⟨y,hy,hy',hjy,_⟩ := central_upper h3 (by omega) hadj hu he
    rcases hprev y hy hy' with h|h <;> omega
#print axioms central_even_window

theorem central_even_four {d R k : ℕ} (h3 : ¬3 ∣ 4*d*R)
    (hd : 0 < d) (hl : 3^(k+1)*(4*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 4*d*R → x < R → x ≤ 4*d)
    (he : a (3^k*(4*d*R))=1) :
    ∃ y : ℕ, y ∣ 4*d*R ∧ Odd y ∧ d<y ∧ y<4*d := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl' := Nat.mul_le_mul_right (4*d) ht
  have ho := central_odd_right (by omega) (by omega) hadj
  rw [show 4*d=2*(2*d) by ring] at h3 hl hadj he ⊢
  obtain ⟨x,y,hxy,hx,hy,hn⟩ := even_opposing (by omega) hl h3 he
  have hR : R ≤ x := le_of_not_gt (fun h => hx.not_ge (hadj x ⟨y,hxy.symm⟩ h))
  have hy' : y ≤ 2*(2*d) := (Nat.mul_le_mul_left_iff (by omega : 0 < R)).mp
    ((Nat.mul_le_mul_right y hR).trans_eq (hxy.trans (mul_comm _ _)))
  have hh : y ≠ 2*(2*d) := by
    intro h;subst y
    have h' := Nat.mul_right_cancel (by omega : 0 < 2*(2*d)) (hxy.trans (mul_comm _ _))
    subst x
    rw [G_swap (3^(k+1)*(2*(2*d))) _, G_swap (3^(k+1)*(2*d)) _,
      mul_left_comm (3^(k+1)) 2 (2*d),mul_left_comm (3^(k+1)) 2 d] at hn
    have h1 := even_neg (by omega : 1 < R) (by positivity : 0 < 2*(3^(k+1)*d)) (Or.inl ho)
    have h2 := even_neg (by omega : 1 < 2*R) (by positivity : 0 < 3^(k+1)*d)
      (Or.inr (by rw [mul_left_comm (3^(k+1)) 2 (2*d),mul_left_comm (3^(k+1)) 2 d] at hl;omega))
    exact (mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)).not_gt hn
  refine ⟨y,⟨x,hxy.symm.trans (mul_comm _ _)⟩,?_,by omega,by omega⟩
  have h1 := Nat.mul_le_mul_left (3^(k+1)) (show y+1 ≤ 2*(2*d) by omega)
  rw [Nat.mul_succ] at h1
  have h2 := Nat.mul_le_mul_left (3^(k+1)) (show 2*d ≤ 2*(2*d) by omega)
  have h3' := Nat.mul_le_mul_left y ht
  have h4 := Nat.mul_le_mul_right y ht
  have h5 := Nat.mul_le_mul_right (2*d) ht
  have hpar := swapped_sign_parity (by omega) (by omega) (by omega) (by omega) hn
  apply Nat.not_even_iff_odd.mp
  intro h
  exact hpar (iff_of_true (h.mul_left _) ((even_two.mul_right d).mul_left _))
#print axioms central_even_four
