import LossCases
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {x y z k : ℕ}

theorem loss_mod (hh : 11*X i + 10*x = C i +110*g i +10*y) :
    x ≡ y [MOD g i] := by
  have hx : g i ∣ 11*X i := dvd_mul_of_dvd_right (size_X _) _
  have hc : g i ∣ C i +110*g i :=
    dvd_add (jump_coords.mp (dvd_refl _)).2 (dvd_mul_left _ _)
  apply Nat.ModEq.cancel_left_of_coprime (size_clean i)
  calc
    10*x ≡ 11*X i + 10*x [MOD g i] := by
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hx]
    _ = C i +110*g i +10*y := hh
    _ ≡ 10*y [MOD g i] := by
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hc]

namespace Cycle
variable (h : Cycle b n)
include h

theorem loss_valid (hi : i ∈ events b n) (he : g i=gapTime b n i+e) : lossFit e (g i) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have := gapPos hi
  refine ⟨by omega,size_clean _,?_⟩
  intro hd
  have := h.gap_window hl hn.le 3 (by decide) (hd.trans (jump_coords.mp (dvd_refl _)).2)
  omega

theorem loss_move (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hv : prevJump b n j=i) (he : g j=gapTime b n j+e) :
    X j +10*e=X i+10*g j ∧ C j+10*g i=C i+10 ∧ (g j).Coprime (g i) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hn'⟩,_⟩ := mem_events.mp hj
  have hd := (h.previous_candidate hl' hn'.le).2
  rw [hv] at hd
  have hh : i<j := hv ▸ (show prevJump b n j < j from (previousAt_bound _ hl').2)
  refine ⟨?_,?_,h.neighbors_coprime hi hd⟩
  · change g j=j-prevJump b n j+e at he
    unfold X;omega
  have := h.advance hl hn
  unfold C X at hd ⊢
  omega


theorem loss_reset (hi : i ∈ events b n) (hv : prevJump b n i=b)
    (he : g i=gapTime b n i+e) :
    X i+10*e=X b+10*g i ∧ C i=11*X b+10 ∧ g i ∣ 1+11*e := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have hd := (h.previous_candidate hl hn.le).2
  rw [hv] at hd
  have h1 : X i+10*e=X b+10*g i := by
    change g i=i-prevJump b n i+e at he
    unfold X;omega
  have h2 : C i=11*X b+10 := by
    rw [←hd,C,reset h.pos h.start];unfold X;omega
  have h3 := loss_mod (i:=i) (x:=1+11*e) (y:=0) (by omega)
  exact ⟨h1,h2,Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h3)⟩


theorem loss_double (hi : i ∈ events b n) (hj : j ∈ events b n)
    (ha : prevJump b n i=b) (hb : prevJump b n j=i)
    (he : g i=gapTime b n i+e) (hf : g j=gapTime b n j+e) :
    1+11*e=6*g i ∧ 11 ∣ C j ∧ g j ≤ e+11 := by
  obtain ⟨hxi,hci,hm⟩ := h.loss_reset hi ha he
  obtain ⟨hxj,hcj,hco⟩ := h.loss_move hi hj hb hf
  have hv := (loss_mod (i:=j) (x:=2*(1+11*e)) (y:=12*g i) (by omega)).symm
  have h6 := loss_six (mem_events.mp hi).2 (mem_events.mp hj).2
    (h.loss_valid hi he).1 (h.loss_valid hj hf).1 (size_clean _) (size_clean _) hco hm hv
  have h11 : 11 ∣ C j := by omega
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hw := h.gap_window hl hn.le _ (by decide : 1<11) h11
  exact ⟨h6,h11,by omega⟩

theorem loss_triple (hi : i ∈ events b n) (hj : j ∈ events b n) (hk : k ∈ events b n)
    (ha : prevJump b n i=b) (hb : prevJump b n j=i) (hc : prevJump b n k=j)
    (he : g i=gapTime b n i+e) (hf : g j=gapTime b n j+e) (hg : g k=gapTime b n k+e) :
    3 ∣ X b := by
  obtain ⟨hxi,hci,hm⟩ := h.loss_reset hi ha he
  obtain ⟨hxj,hcj,hco⟩ := h.loss_move hi hj hb hf
  obtain ⟨hxk,hck,_⟩ := h.loss_move hj hk hc hg
  obtain ⟨h6,_,h11⟩ := h.loss_double hi hj ha hb he hf
  have hx := h.loss_valid hi he
  have hy := h.loss_valid hj hf
  have hz := h.loss_valid hk hg
  have hj' := hy.1
  have hv := loss_mod (i:=k) (x:=1+11*e) (y:=12*g j) (by omega)
  obtain ⟨hd,ht⟩ := loss_classify hx hy hz hco h6 h11
    ((Nat.modEq_iff_dvd' (by omega)).mp hv)
  have := hd.trans (size_X _)
  have := hx.1
  have := hz.1
  omega

end Cycle
end ZeroSpacing

