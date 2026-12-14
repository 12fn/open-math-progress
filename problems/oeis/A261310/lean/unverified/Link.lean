import Rare
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem slope_link {g r k l m s δ : ℕ} (hs : 0 < s) (hδ : 0 < δ)
    (hx : k*g + 10*δ = l*r) (hv : m*g+1 = s*r+δ) :
    0 < m*l-k*s ∧
    (k+10*m)*δ = k+(m*l-k*s)*r ∧
    (l+10*s)*δ = l+(m*l-k*s)*g := by
  have hz : k*s*g + l*δ + 10*s*δ = m*l*g + l := by
    linarith only [congrArg (s * ·) hx,congrArg (l * ·) hv]
  have hlt : k*s < m*l := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g)
    have := Nat.le_mul_of_pos_right l hδ
    have hp : 0 < 10*s*δ := by positivity
    omega
  have hh := Nat.sub_add_cancel hlt.le
  exact ⟨Nat.sub_pos_of_lt hlt,by
    linarith only [congrArg (m * ·) hx,congrArg (k * ·) hv,congrArg (· * r) hh],
    by linarith only [hz,congrArg (· * g) hh]⟩


namespace Cycle
variable {b n i j : ℕ} (h : Cycle b n)
include h

theorem neighbors_coprime (hi : i ∈ events b n) (he : C (i+1) = C j) :
    (g j).Coprime (g i) := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hi
  have hc := h.shift_single hl hr
  rw [he] at hc
  apply Nat.coprime_of_dvd
  intro p hp hh hv
  have h1 := hh.trans (jump_coords.mp (dvd_refl (g j))).2
  have h2 := hv.trans (jump_coords.mp (dvd_refl (g i))).2
  have h3 : p ∣ C i+10 := by
    rw [show C i+10=C j+10*g i by have := h.pos_g hl hr; omega]
    exact dvd_add h1 (dvd_mul_of_dvd_right hv _)
  have h4 := (x_coprime i).of_dvd_left (hv.trans (Nat.gcd_dvd_right _ _))
  exact hp.ne_one (h4.eq_one_of_dvd ((Nat.dvd_add_iff_right h2).mpr h3))

theorem link_determinant {k m l s : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i < j) (he : C (i+1) = C j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j) :
    0 < m*l-k*s ∧
    (k+10*m)*(j-i) = k+(m*l-k*s)*g j ∧
    (l+10*s)*(j-i) = l+(m*l-k*s)*g i ∧
    Nat.gcd ((k+10*m)*(j-i)-k) ((l+10*s)*(j-i)-l) = m*l-k*s := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have hp : 0 < s := Nat.pos_of_ne_zero fun h0 => h.mid j hb hn (by rw [hs,h0,zero_mul])
  have hx : k*g i+10*(j-i)=l*g j := by rw [←hk,←hl];unfold X;omega
  have hv : m*g i+1=s*g j+(j-i) := by rw [←hm,←hs];unfold C X at he;omega
  obtain ⟨h1,h2,h3⟩ := slope_link hp (Nat.sub_pos_of_lt hij) hx hv
  refine ⟨h1,h2,h3,?_⟩
  rw [h2,h3,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_left,
    (h.neighbors_coprime hi he).gcd_eq_one,mul_one]

theorem linked_high {k m l s A : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i < j) (he : C (i+1) = C j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j)
    (hA : A*(j-i) ≤ g j) : (m*l-k*s)*A < k+10*m := by
  have h1 := (h.link_determinant hi hj hij he hk hm hl hs).2.1
  have h2 : 0 < k := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at hk
    unfold X at hk;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=j-i)
  rw [mul_assoc,h1]
  exact (Nat.mul_le_mul_left _ hA).trans_lt (by omega)

end Cycle
end ZeroSpacing
