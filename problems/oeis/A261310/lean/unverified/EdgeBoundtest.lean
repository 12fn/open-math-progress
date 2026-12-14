import EdgeMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem edge_scaling {D H : ℕ} (hs : m+1 ≤ P) (hr : 0<R) (hh : H ≤ (m+1)*R)
    (hd : 2*P*D ≤ m*D + 2*P*H) : D < 2*P*R := by
  by_contra! he
  have h₁ := Nat.mul_le_mul_right D hs
  have h₂ := Nat.mul_le_mul_left (2*P) (hh.trans (Nat.mul_le_mul_right R hs))
  have h₃ := Nat.mul_le_mul_left P he
  have hp : 0 < 2*P*R := Nat.mul_pos (by omega) hr
  rw [add_mul,one_mul] at h₁
  rw [show 2*P*(P*R)=P*(2*P*R) by ring] at h₂
  rw [mul_assoc 2] at hd
  omega

theorem edge_distance (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l < 2*P*R := by
  have hu : ∑ x ∈ S, (x-1) ≤ S.card*R := by
    simpa using sum_le_sum (s:=S) (fun x hx => (Nat.sub_le x 1).trans (hb x hx))
  apply edge_scaling (H:=A.card*(∑ x ∈ S, (x-1))+R) hs hr
  · rw [add_mul,one_mul,mul_comm S.card,mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
  have hh := Nat.mul_le_mul_left (2*P) (h.paid_distance ha hl hb)
  rw [mul_add] at hh
  have := h.paid_upper hp S
  rw [mul_add (2*P) _ R]
  omega

theorem edge_count (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    l.count R ≤ A.card+1 := by
  have hh := h.edge_distance hl ha hp hs hr hb
  have hu := sum_le_sum (s:=A) (fun p h' => h.mark_single (hp p h') hh)
  rw [sum_const,smul_eq_mul,mul_one] at hu
  exact (h.registered ha R).trans (Nat.add_le_add_right hu 1)


theorem edge_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : ∀ x ∈ S, ∃ p ∈ A, p ∣ x) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hb : ∀ x ∈ S, 0 < x) :
    l.length+1 ≤ (A.card+2)^S.card := by
  induction S using Finset.strongInductionOn generalizing c l with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem _ _
      have hc := card_erase_add_one hr
      have hlen := h.edge_count hl (fun x hx => ha x (hl x hx)) hp hs (hb R hr)
        (fun x hx => le_max' _ _ hx)
      rw [←hc,pow_succ']
      have hm : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) →
          u.length+1 ≤ (A.card+2)^(S.erase R).card := by
        intro d u hw hu
        exact ih (S.erase R) (erase_ssubset hr) hw hu
          (fun x hx => ha x (mem_erase.mp hx).2)
          ((Nat.add_le_add_right (Nat.mul_le_mul_right A.card (by omega)) 1).trans hs)
          (fun x hx => hb x (mem_erase.mp hx).2)
      exact (h.divide_at hl hm).trans (Nat.mul_le_mul_right _ (by omega))
    have : l=[] := by
      by_contra hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
      exact he ⟨_,hl x hx⟩
    simp [this,Nat.one_le_pow]

end ZeroSpacing.Word

