import SquareFactors
open Finset OMA.S_oeis_a268298
namespace A268298

lemma narrow_tail {α : Type*} [DecidableEq α] {p q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hp : 640 ≤ p) (hq : 3*p < q) 
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag (3*(p*q)) (z i) : ℤ))
    (hu : ∀ i ∈ S, z i ≤ p-2) :
    (∑ i ∈ S,w i) + ↑(A p q) - ↑(B' p q) = 0 → 107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  let P := 3*(p*q)
  let R := (∑ i ∈ S,w i).natAbs
  have hs : 9*p^2 ≤ P := by dsimp [P];nlinarith
  have hh {x : ℕ} (hx : x ≤ p) : 9*x^2 ≤ P :=
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx _)).trans hs
  have h1 : R < mag P (p-1) := by
    apply lt_of_le_of_lt _ (mag_total (by omega : 0 < p-1) (hh (by omega)))
    exact small_sum_le S z w hinj hpos hmag (fun i hi => by have := hu i hi;omega)
  have h2 := mag_double (by omega : 0 < p-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),
    mag_prod (by omega : 0 < p) (show P=p*(3*q) by dsimp [P];ring)] at h2
  have h3 : 2*R ≤ A p q := by unfold A;omega
  intro he
  apply ratio_bounds hp hq
  · unfold R at h3;omega
  unfold R at h3;omega

theorem middle_narrow {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 640 ≤ p)
    (hq : 3*p < q) (hgap : ∀ x : ℕ, x ∣ p*q → x < q → x=p ∨ 6*x ≤ p) :
    a (p*q)=1 → 107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  let M := p*q
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (q,p)).erase (p,q)
  let Z := fun z : ℕ × ℕ => min (3*z.2) z.1
  let w := fun z : ℕ × ℕ => B (3*z.2) z.1
  have hM : 0 < M := by dsimp [M];nlinarith
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hpos (z : ℕ × ℕ) (hz : z ∈ S) : 0 < 3*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by decide) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub hz))⟩
  have hu (z : ℕ × ℕ) (hz : z ∈ S) : Z z ≤ p-2 := by
    have heq : z.1*z.2=p*q := (Nat.mem_divisorsAntidiagonal.mp (hsub hz)).1
    have hn := (mem_erase.mp hz).1
    have hn' := (mem_erase.mp (mem_erase.mp hz).2).1
    dsimp only [Z]
    by_cases hh : z.1 < q
    · rcases hgap z.1 ⟨z.2,heq.symm⟩ hh with h|h
      · rw [h] at heq
        exact (hn (Prod.ext h (Nat.mul_left_cancel (by omega : 0 < p) heq))).elim
      omega
    have hy : z.2 < q := by
      by_contra! h
      have := Nat.mul_le_mul (le_of_not_gt hh) h
      nlinarith
    rcases hgap z.2 ⟨z.1,heq.symm.trans (mul_comm _ _)⟩ hy with h|h
    · rw [h,mul_comm p q] at heq
      exact (hn' (Prod.ext (Nat.mul_right_cancel (by omega : 0 < p) heq) h)).elim
    omega
  have hmag (z : ℕ × ℕ) (hz : z ∈ S) : |w z| = (mag (3*(p*q)) (Z z) : ℤ) := by
    have hx : Z z ≤ p := (hu z hz).trans (by omega)
    have hxy : z.1*z.2=p*q := (Nat.mem_divisorsAntidiagonal.mp (hsub hz)).1
    exact abs_B_min (hpos z hz).1 (hpos z hz).2 (by rw [← hxy];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx 2)).trans (by nlinarith))
  have ht := narrow_tail S Z w hp hq
    ((min_inj (by omega : 0 < 3) (dvd_refl _) h3).mono hsub) (fun z hz => lt_min (hpos z hz).1
      (hpos z hz).2) hmag hu
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM.ne'⟩
  have h2 : (q,p) ∈ M.divisorsAntidiagonal.erase (1,M) := mem_erase.mpr
    ⟨by intro h;have := (Prod.mk.inj h).1;omega,Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _,hM.ne'⟩⟩
  have h3' : (p,q) ∈ (M.divisorsAntidiagonal.erase (1,M)).erase (q,p) := mem_erase.mpr
    ⟨by intro h;have := (Prod.mk.inj h).1;omega,mem_erase.mpr ⟨by intro h;have := (Prod.mk.inj h).1;omega,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hM.ne'⟩⟩⟩
  obtain ⟨hp',hq'⟩ := Nat.odd_mul.mp ho
  have h3p := (by decide : Odd 3).mul hp'
  have hlt : 3*p+1 < q := by obtain ⟨v,hv⟩ := h3p;obtain ⟨u,hu⟩ := hq';omega
  have hw1 : w (1,M) = 1 := by
    change B (3*M) 1=1
    simpa [G,sub_eq_zero,show 3*M ≠ 1 by omega] using G_unit (d:=3*M) (by omega)
  have hw2 : w (q,p) = -↑(B' p q) := by
    change B (3*p) q=_
    rw [B,F_odd q h3p,show F (3*p) q = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : 3*p<q-1)],
      zero_sub];rfl
  have hw3 : w (p,q) = ↑(A p q) := by
    change B (3*q) p=_
    rw [B,F_odd _ hp',show F p (3*q) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : p<3*q-1)],
      sub_zero];rfl
  intro he
  have hh : a M = ∑ z ∈ M.divisorsAntidiagonal, w z := by simpa [w] using paired (k:=0) hM h3
  rw [← sum_erase_add _ _ h1,← sum_erase_add _ _ h2,← sum_erase_add _ _ h3',hw1,hw2,hw3] at hh
  change a M = (∑ z ∈ S,w z) + _ + _ + _ at hh
  change a M = 1 at he
  exact ht (by omega)


