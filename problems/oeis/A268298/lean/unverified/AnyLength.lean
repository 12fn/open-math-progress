import ChainCases
open Finset OMA.S_oeis_a268298
namespace A268298

lemma split_product {x y L R : ℕ} (hx : 0 < x) (he : x*y=L*R) :
    ∃ f g u v : ℕ, f*g=L ∧ u*v=R ∧ x=f*u ∧ y=g*v := by
  obtain ⟨f,u,⟨g,hg⟩,⟨v,hv⟩,h⟩ := exists_dvd_and_dvd_of_dvd_mul (show x ∣ L*R from ⟨y,he.symm⟩)
  refine ⟨f,g,u,v,hg.symm,hv.symm,h,Nat.mul_left_cancel hx ?_⟩
  rw [he,hg,hv,h];ring

theorem any_length_window {k M L R A B : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hm : L*R=M) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (he : a (3^k*M)=1) :
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i := by
  let t := 3^(k+1)
  have ht : 0 < t := by unfold t;positivity
  by_contra hh
  refine sparse hM h3 ?_ he
  intro x y hxy hx
  have hx0 : 0 < x := by omega
  have hy := Nat.pos_of_mul_pos_left (by omega : 0 < x*y)
  have hr := Nat.pos_of_mul_pos_left (by omega : 0 < L*R)
  obtain ⟨f,g,u,v,hfg,huv,hf,hg⟩ := split_product hx0 (hxy.trans hm.symm)
  have hf' := Nat.pos_of_mul_pos_right (by omega : 0 < f*u)
  have hg' := Nat.pos_of_mul_pos_right (by omega : 0 < g*v)
  have hu := Nat.pos_of_mul_pos_left (by omega : 0 < f*u)
  have hv := Nat.pos_of_mul_pos_left (by omega : 0 < g*v)
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_lengths hf' hg' hfg h
  have hxu : x ≤ B^f.primeFactorsList.length*R := hf.trans_le
    (Nat.mul_le_mul h2 ((Nat.le_mul_of_pos_right u hv).trans_eq huv))
  have hyv : y ≤ B^g.primeFactorsList.length*R := hg.trans_le
    (Nat.mul_le_mul h4 ((Nat.le_mul_of_pos_left v hu).trans_eq huv))
  have hx' := h1.trans ((Nat.le_mul_of_pos_right f hu).trans_eq hf.symm)
  have hy' := h3.trans ((Nat.le_mul_of_pos_right g hv).trans_eq hg.symm)
  change 9*min (t*y) x ^2 ≤ t*M
  rw [← hxy,show t*(x*y)=x*(t*y) by ring]
  by_contra! hn
  have hx9 : x<9*(t*y) := by
    by_contra! h'
    exact hn.not_ge (by nlinarith [Nat.mul_le_mul_right (t*y) h',
      Nat.pow_le_pow_left (min_le_left (t*y) x) 2])
  have hy9 : t*y<9*x := by
    by_contra! h'
    exact hn.not_ge (by nlinarith [Nat.mul_le_mul_right x h',
      Nat.pow_le_pow_left (min_le_right (t*y) x) 2])
  apply hh
  refine ⟨_,_,h0,?_,?_⟩
  · change _ < 9*t*R*_
    nlinarith only [hx',hx9,Nat.mul_le_mul_left t hyv]
  change t*_ < _
  nlinarith only [hy9,hxu,Nat.mul_le_mul_left t hy']
