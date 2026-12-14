import salvage
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum
variable {m p : ℕ} {a b u v : ℤ}

noncomputable def delta (m : ℕ) : ℤ := (oriented m).ncard - sigma 1 m

theorem residue (hm : m%8 = 1) (he : a^2+b^2 = m) :
    (a%2=1 ∧ b%4=0) ∨ (b%2=1 ∧ a%4=0) := by
  have hs (t : ℤ) : t^2%8 = 0 ∧ t%4 = 0 ∨ t^2%8 = 1 ∧ t%2 = 1 ∨
      t^2%8 = 4 ∧ t%4 = 2 := by
    rw [sq,Int.mul_emod]
    have h8 : t%8 < 8 := Int.emod_lt_of_pos _ (by decide)
    have h0 : 0 ≤ t%8 := Int.emod_nonneg _ (by decide)
    generalize hk : t%8=k at *
    interval_cases k <;> norm_num <;> omega
  have := hs a
  have := hs b
  omega

theorem odd_times_four (ha : a%2=1) (hb : b%4=0) : a*b%8=b%8 := by
  have h : (a-1)*b=8*( (a/2)*(b/4) ) := by
    rw [show a-1=2*(a/2) by omega]
    have e : b=4*(b/4) := by omega
    linear_combination 2*(a/2)*e
  rw [sub_mul,one_mul] at h
  omega

theorem four_times_four (ha : a%4=0) (hb : b%4=0) : a*b%8=0 := by
  rw [show a=4*(a/4) by omega,show b=4*(b/4) by omega]
  rw [show 4*(a/4)*(4*(b/4))=8*(2*(a/4)*(b/4)) by ring]
  omega

theorem odd_times_odd (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
  rw [Int.mul_emod,ha,hb]; decide

theorem bright_act (hp : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) {z : Pt} (hz : z ∈ reps 1 m) :
    bright (act 1 a b z) ↔ (bright (a,b) ↔ bright z) := by
  rcases z with ⟨u,v⟩
  change u^2+↑(1:ℕ)*v^2=(m:ℤ) at hz
  simp only [bright,act,Nat.cast_one,one_mul] at *
  rcases residue hp he with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
    rcases residue hm hz with ⟨hu,hv⟩|⟨hv,hu⟩
  · have := odd_times_odd ha hu
    have := four_times_four hb hv
    have := odd_times_four ha hv
    have := odd_times_four hu hb
    rw [mul_comm b u]
    omega
  · have := odd_times_odd ha hv
    have := four_times_four hb hu
    have := odd_times_four ha hu
    have := odd_times_four hv hb
    rw [mul_comm b v]
    omega
  · have := odd_times_odd hb hu
    have := four_times_four ha hv
    have := odd_times_four hu ha
    have := odd_times_four hb hv
    rw [mul_comm a u]
    omega
  · have := odd_times_odd hb hv
    have := four_times_four ha hu
    have := odd_times_four hv ha
    have := odd_times_four hb hu
    rw [mul_comm a v]
    omega

end A262954.Twist
