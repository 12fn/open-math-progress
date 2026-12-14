import DenseCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def marked (x p c : ℕ) : Prop :=
  10 ≤ c ∧ x ∣ c-10 ∧ p ∣ c+10*(x-2) ∧ Nat.Coprime x p ∧ Nat.Coprime (x*p) 10

instance (x p c : ℕ) : Decidable (marked x p c) := by unfold marked;infer_instance

theorem marked_head (h : Word c (x::y::l)) (hp : p ∣ y) : marked x p c := by
  obtain ⟨hc,hx,ht,_⟩ := Trio.incoming h
  obtain ⟨_,hy,hu,_⟩ := Trio.incoming h.next
  have := h.first
  refine ⟨hc,hx,?_,h.coprime.of_dvd_right hp,ht.mul_left (hu.of_dvd_left hp)⟩
  rw [show c+10*(x-1)-10=c+10*(x-2) by omega] at hy
  exact hp.trans hy

theorem mark_gap (h : marked x p c) (h' : marked x p (c+10*d))
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p) ≤ d := by
  obtain ⟨hc,hx,hp,hu,hv⟩ := h
  have h1 := Nat.dvd_sub h'.2.1 hx
  rw [show c+10*d-10-(c-10)=10*d by omega] at h1
  have h2 := Nat.dvd_sub h'.2.2.1 hp
  rw [show c+10*d+10*(x-2)-(c+10*(x-2))=10*d by omega] at h2
  have ht := hv.dvd_of_dvd_mul_left (hu.mul_dvd_of_dvd_of_dvd h1 h2)
  exact Nat.le_of_dvd hd ((hv.of_dvd_right (by decide : 2 ∣ 10)).symm.mul_dvd_of_dvd_of_dvd he ht)

def visits (x p : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | c, z::l => (if marked x p c then 1 else 0) + visits x p (c+10*(z-1)) l

theorem step_even (h : Word c (z::l)) : 2 ∣ z-1 := by
  have := h.first_odd
  omega

theorem from_anchor (h : Word c l) (hm : marked x p r) (hc : c=r+10*d)
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p)*visits x p c l ≤ d+distance l := by
  induction l generalizing r d c with
  | nil => simp [visits]
  | cons z l ih =>
    rw [visits,distance_cons]
    have hz := h.first
    split
    next hf =>
      have hv := mark_gap hm (by rwa [←hc]) he hd
      have hh := ih h.next hf (d:=z-1) rfl h.step_even (by omega)
      rw [Nat.mul_add,Nat.mul_one];omega
    next =>
      rw [zero_add]
      exact (ih h.next hm (d:=d+(z-1)) (by omega) (dvd_add he h.step_even)
        (by omega)).trans (by omega)


theorem mark_sum (h : Word c l) (x p : ℕ) :
    2*(x*p)*visits x p c l ≤ distance l+2*(x*p) := by
  induction l generalizing c with
  | nil => simp [visits]
  | cons z l ih =>
    rw [visits,distance_cons]
    split
    next hf =>
      have hz := h.first
      have hh := h.next.from_anchor hf (d:=z-1) rfl h.step_even (by omega)
      rw [Nat.mul_add,Nat.mul_one];omega
    next =>
      rw [zero_add]
      have := ih h.next
      omega

theorem lower_charge {a b j k : ℕ} (hab : a ≤ b) (hj : b*j ≤ k+b) :
    a*j ≤ k+a := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.mul_succ] at hj ⊢
    have := Nat.mul_le_mul_right j hab
    omega

theorem mark_charge (h : Word c l) (x : ℕ) (hp : P ≤ p) :
    2*P*((x-1)*visits x p c l) ≤ distance l+2*P*(x-1) := by
  rw [←mul_assoc]
  apply lower_charge _ (h.mark_sum x p)
  rw [mul_assoc,mul_comm P]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hp)

theorem mark_single (h : Word c l) (hp : P ≤ p) (hd : distance l < 2*P*x) :
    visits x p c l ≤ 1 := by
  by_contra! hh
  have hv : 2*P*x ≤ 2*(x*p) := by
    rw [mul_assoc,mul_comm P]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
  have := (Nat.mul_le_mul_left _ (show 2 ≤ visits x p c l by omega)).trans (h.mark_sum x p)
  omega

end ZeroSpacing.Word
