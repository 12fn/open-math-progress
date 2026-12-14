import PQTable
open Finset OMA.S_oeis_a268298
namespace A268298

def pqRemainder (p q : ℕ) : Prop :=
  p%q=1 ∨ p%q=4 ∨ p%q=q-1 ∨ p%q=q/3 ∨ p%q=q/3+1 ∨ p%q=2*q/3 ∨ p%q=2*q/3+1

lemma pq_remainder {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) : pqRemainder p q := by
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp)
  have h0 := pq_three_free hp hq hq5 hqp
  by_contra hn
  unfold pqRemainder at hn
  have hm := Nat.mod_lt p hq.pos
  have hp1 : ¬q ∣ p-1 := by
    intro h
    have h' := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h).symm
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<q)] at h'
    omega
  have hp2 : ¬q ∣ p+1 := by
    intro h
    have hh : q ∣ p%q+1 := by
      rw [← Nat.mod_add_div p q,add_right_comm,Nat.dvd_add_left (dvd_mul_right q (p/q))] at h
      exact h
    have := Nat.le_of_dvd (by omega : 0<p%q+1) hh
    omega
  have h31 : ¬q ∣ 3*p-1 := by
    intro h
    have h' : 3*(p%q) ≡ 1 [MOD q] :=
      ((Nat.mod_modEq p q).mul_left 3).trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 3*p)).mpr h).symm
    have h2 := Nat.mod_add_div (3*(p%q)) q
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<q)] at h'
    rw [h'] at h2
    have h3 : 3*(p%q)/q ≤ 2 := by
      have h4 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega : 3*(p%q)<3*q)
      omega
    generalize 3*(p%q)/q = z at h2 h3
    interval_cases z <;> omega
  have h32 : ¬q ∣ 3*p+1 := by
    intro h
    have h' : q ∣ 3*(p%q)+1 := ((Nat.mod_modEq p q).mul_left 3 |>.add_right 1).dvd_iff
      (dvd_refl _) |>.mpr h
    obtain ⟨z,hz⟩ := h'
    have hz' : z ≤ 2 := by
      by_contra! hh
      nlinarith
    interval_cases z <;> omega
  have h := even_general (k:=0) hq hc hp.pos h0 (by decide : 0 < 1) (by
    intro f hf
    rcases hp.eq_one_or_self_of_dvd f (Nat.mem_divisors.mp hf).1 with rfl|rfl
    · exact ⟨.inl rfl,.inr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by simp;omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by simp;omega)⟩⟩
    simp only [avoids,Nat.zero_add,pow_one]
    exact ⟨.inr ⟨hp1,hp2⟩,.inr ⟨h31,h32⟩⟩) (by simpa using he)
  have hd := dvd_mul_of_dvd_right h (2:ℤ)
  rw [pow_one,central_prime hp (by omega),neg_mul,neg_mul,dvd_neg] at hd
  have hd' : q ∣ p*(p-4)*(p+1) := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 4 ≤ p)]
    push_cast
    exact hd
  have h4 := (hq.dvd_or_dvd ((hq.dvd_or_dvd hd').resolve_right hp2)).resolve_left
    (fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have h' := ((Nat.modEq_iff_dvd' (by omega : 4 ≤ p)).mpr h4).symm
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 4<q)] at h'
  omega
