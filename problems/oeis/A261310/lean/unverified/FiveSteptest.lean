import PeakLength
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem gap_displacement (hu : ∀ x ∈ u, x ≤ R) : distance u ≤ u.length*(R-1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [distance_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)))
      (Nat.sub_le_sub_right (hu x (by simp)) 1)

theorem gap_offsets {k : ℕ} (h : Word c l) (hk : 0<k) (hr : 0<R)
    (hu : ∀ x ∈ l, x ∉ A → x ∈ S) (hs : ∀ x ∈ S, x ≤ R)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    smallOffsets A (k*R) l := by
  intro w hw hh
  have hv : ∀ x ∈ w, x ∈ S := fun x hx => hu x (hw.subset hx) (hh x hx)
  obtain ⟨a,b,rfl⟩ := hw
  have ht := hb h.split.1.split.2 hv
  apply (gap_displacement (u:=w) (R:=R) (fun x hx => hs x (hv x hx))).trans_lt
  exact (Nat.mul_le_mul_right _ ht).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)

theorem take_min (hc : A.card=m+1) :
    ∃ x B, x ∈ A ∧ B.card=m ∧ B=A.erase x ∧ (∀ z ∈ A, x ≤ z) := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' hn
  have hx : x ∈ A := min'_mem _ _
  exact ⟨x,A.erase x,hx,by rw [card_erase_of_mem hx,hc];omega,rfl,fun z hz => min'_le _ _ hz⟩

theorem force_min (h : Word c l) (hd : 2^78*R < distance l) (hr : 0<R)
    (ho : smallOffsets A m l) (hp : 0 < m) (hm : m ≤ 2^32)
    (hc : 0 < A.card) (ha : A.card ≤ 5)
    (hu : ∀ x ∈ A, p ≤ x) (hb : ∀ x ∈ A, x ≤ R) :
    p ≤ 40*A.card^2*m := by
  by_contra! hn
  have hq : m ≤ p := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0<40*A.card^2)).trans hn.le
  have hh := h.segment_separation hp ho (fun x hx => ⟨hu x hx,hb x hx⟩) hq hn.le
  have hv := Nat.mul_le_mul_right R
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha 2)) hm)
  have := Nat.le_mul_of_pos_right m hr
  have := Nat.mul_le_mul_right R hm
  omega
end ZeroSpacing.Word


