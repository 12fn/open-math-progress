import GapE
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def firsts (Q p : ℕ) : Finset ℕ :=
  ((Finset.range Q).sigma (choices Q p)).image fun vb => vb.1 + Q*vb.2

theorem firsts_card (Q p : ℕ) : (firsts Q p).card =
    ∑ v ∈ Finset.range Q, (choices Q p v).card := by
  rw [firsts,Finset.card_image_of_injOn,Finset.card_sigma]
  rintro ⟨v,b⟩ hv ⟨x,y⟩ hx e
  have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hv).1
  have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  change v + Q*b = x + Q*y at e
  have eq := congrArg (fun i => i%Q) e
  change (v+Q*b)%Q = (x+Q*y)%Q at eq
  change v < Q at h1
  change x < Q at h2
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at eq
  subst x
  have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_left_cancel e)
  subst y
  rfl

theorem firsts_many (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q) :
    4*Q + 2*(36*Q-p) ≤ (firsts Q p).card := by
  rw [firsts_card]
  have h1 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 4)
    (g:=fun v => (choices Q p v).card) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).1
  have h2 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 76)
    (g:=fun v => (choices Q p v).card + (2*p+v)/Q) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).2
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h1 h2
  rw [Finset.sum_add_distrib,sum_div hq] at h2
  omega

theorem cell_in (hq : 0 < Q) (b v : ℕ) (h : live (b+v/Q)) :
    ∃ r : Rows Q, E r = v + Q*b := by
  obtain ⟨u,hu⟩ := obtain_cell h
  refine ⟨(u,⟨v%Q,Nat.mod_lt _ hq⟩),?_⟩
  change index u * Q + v%Q = _
  rw [hu,Nat.add_mul,Nat.mul_comm b,Nat.mul_comm (v/Q)]
  have := Nat.mod_add_div v Q
  omega

theorem firsts_mem (hq : 0 < Q) (hp : 31*Q ≤ p) {x : ℕ} (hx : x ∈ firsts Q p) :
    x < p ∧ (∃ r : Rows Q, E r = x) ∧ (∃ r : Rows Q, E r = x+p) ∧
      (∃ r : Rows Q, E r = x+2*p) := by
  obtain ⟨⟨v,b⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hb⟩ := Finset.mem_sigma.mp h
  have hv' := Finset.mem_range.mp hv
  obtain ⟨hl,h₀,h₁,h₂⟩ := (choice_eq hv').mp hb
  change b < 30 at hl
  change v < Q at hv'
  dsimp
  refine ⟨?_,cell_in hq b v (by rwa [Nat.div_eq_of_lt hv',add_zero]),?_,?_⟩
  · have := Nat.mul_le_mul_left Q (show b ≤ 29 by omega)
    omega
  · rw [show v+Q*b+p = (p+v)+Q*b by omega]
    exact cell_in hq b _ h₁
  · rw [show v+Q*b+2*p = (2*p+v)+Q*b by omega]
    exact cell_in hq b _ h₂

end
end OMA.A274721.Gap
