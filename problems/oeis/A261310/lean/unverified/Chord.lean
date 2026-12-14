import Link
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem chord_link {g r k l m s δ u : ℕ} (hs : 0 < s) (hδ : 0 < δ)
    (hx : k*g + 10*δ = l*r) (hv : m*g+1 = s*r+δ+u) :
    0 < m*l-k*s ∧
    (k+10*m)*δ+k*u = k+(m*l-k*s)*r ∧
    (l+10*s)*δ+l*u = l+(m*l-k*s)*g := by
  have hz : k*s*g + l*δ + 10*s*δ + l*u = m*l*g + l := by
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


theorem Cycle.chord_bound {b n i j k m l s : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i < j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j) :
    0 < m*l-k*s ∧ (m*l-k*s)*g j ≤ (k+10*m)*(j-i+drift (i+1) j) := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have hp : 0 < s := Nat.pos_of_ne_zero fun h0 => h.mid j hb hn (by rw [hs,h0,zero_mul])
  have hx : k*g i+10*(j-i)=l*g j := by rw [←hk,←hl];unfold X;omega
  have hu := (mem_events.mp hi).1.1
  have he := h.shift_candidate (by omega : b < i+1) hij hn.le
  have hv : m*g i+1=s*g j+(j-i)+drift (i+1) j := by rw [←hm,←hs];unfold C X at he;omega
  obtain ⟨h1,h2,_⟩ := chord_link hp (Nat.sub_pos_of_lt hij) hx hv
  exact ⟨h1,by linarith only [h2,Nat.zero_le k,Nat.zero_le (m*drift (i+1) j)]⟩

end ZeroSpacing
