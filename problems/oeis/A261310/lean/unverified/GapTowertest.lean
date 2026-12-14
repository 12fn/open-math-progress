import GapLength
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem short_omit {L : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) : smallOffsets A m l := by
  intro u hu hv
  have hh : ∀ x ∈ u, x ∈ S := fun x hx => (hl _ (hu.subset hx)).resolve_right (hv _ hx)
  obtain ⟨a,b,rfl⟩ := hu
  exact (hs h.split.1.split.2 hh).1

theorem ladder_length {L n : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) (hm : 0 < m)
    (hc : A.card=n+1) (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) :
    l.length+1 ≤ (10*A.card^2*m)^n*(2*L) := by
  induction n generalizing A c l with
  | zero =>
    obtain ⟨R,rfl⟩ := card_eq_one.mp hc
    have hr := ha R (mem_singleton_self _)
    rw [card_singleton] at hr
    have hh := h.max_once (R:=R) hs (by simpa [or_comm] using hl) (by omega)
    have ht := h.light_cut (R:=R) (B:=L) hl (by
      intro d u hw hu
      exact (hs hw (by simpa using hu)).2)
    rw [pow_zero,one_mul]
    exact ht.trans (Nat.mul_le_mul_right _ (by omega))
  | succ n ih =>
    have hn : A.Nonempty := card_pos.mp (by omega)
    let R := A.max' hn
    have hr : R ∈ A := max'_mem _ _
    have hh := h.top_multiplicity hr (h.short_omit hl hs) ha (fun x hx => le_max' _ _ hx) hm
    have hk := card_erase_add_one hr
    have hv := Nat.pow_le_pow_left (show (A.erase R).card ≤ A.card by omega) 2
    rw [pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ hh)
    apply h.light_cut hl
    intro d u hw hu
    exact (ih hw hu (by omega) (fun x hx =>
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hv)).trans (ha _ (mem_erase.mp hx).2))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)) _))

theorem short_by_count {k H : ℕ} (hk : 0<k) (hh : 0<H)
    (hs : ∀ x ∈ S, x ≤ H)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    shortLight S (k*H) (k+1) := by
  intro d w hw hu
  have ht := hb hw hu
  refine ⟨?_,by omega⟩
  apply (gap_displacement (u:=w) (R:=H) (fun x hx => hs x (hu x hx))).trans_lt
  exact (Nat.mul_le_mul_right _ ht).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)

end ZeroSpacing.Word

