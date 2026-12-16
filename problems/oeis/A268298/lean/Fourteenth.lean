import ShiftSquare
open Finset OMA.S_oeis_a268298
namespace A268298

lemma lower_twelve {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : 3^(k+1)<p^12) (hl : 2*p^12<3*3^(k+1)) : a (3^k*p^14) ≠ 1 := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  have h6 : p^6 < 3^(k+1) := by
    have := Nat.pow_le_pow_right hp.pos (by decide : 7 ≤ 12)
    rw [pow_succ p 6] at this
    have := Nat.mul_le_mul_left (p^6) hp'
    omega
  apply period_null (w:=1) (j:=6) hp (by omega) ho (by decide) h1 h2 rfl (by decide) h6
  · intro i hi hir
    rcases (by omega : i=12 ∨ 13 ≤ i) with rfl|hi'
    · exact .inr ⟨rfl,null_at_square (by omega) ho hc (by decide : 0 < 12) ht hl⟩
    exact .inl (band_late (b:=12) (m:=1) (by omega) ho hto (by omega) hi' hir (.inr ht))
  intro i hi hir hd hn
  have : i=3 ∨ i=9 := by omega
  exact band_early (b:=12) (m:=1) (by omega) ho hto hl (by omega)

theorem cofactor_fourteenth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^14) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,hm,hb,hu,hl⟩ := even_refined_four (s:=7) hp hp3 (by decide) he
  have ht : 3^(k+1) < p^14 := (inner_endpoint (r:=12) hp hp3 (by omega) he).1
  rcases three_classes hp hp3 with hc|hc
  · apply one_period_band (w:=2) (m:=m) hp (by omega) hc (by omega) hl hu
      (by omega) (by omega) (by omega)
    rw [← hm];exact he
  have h3 : 3^(k+1) ≠ p^12 := by
    intro h
    have h' : 3 ∣ p^12 := h ▸ dvd_pow_self _ (by omega : k+1 ≠ 0)
    have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h')
    omega
  rcases (by omega : b=12 ∨ b=14) with rfl|rfl
  · rcases lt_or_gt_of_ne h3 with h|h
    · exact lower_twelve hp (by omega) hc h hl he
    apply weight_top_twelve hp (by omega) hc h ht _ he
    have h' := pure_band (m:=1) hp (by omega) (by decide) (by decide) hl hu he
    have h11 := Nat.mul_le_mul_left (p^11) hp'
    rw [← pow_succ,show 11+1=12 by rfl] at h11
    rw [pow_succ 3] at h
    norm_num only [Nat.reduceSub] at h'
    rw [pow_succ 3] at h'
    have := pow_pos hp.pos 11
    omega
  have h12 := Nat.pow_le_pow_right hp.pos (by decide : 13 ≤ 14)
  rw [pow_succ p 12] at h12
  have := Nat.mul_le_mul_left (p^12) hp'
  rw [pow_succ 3] at hl
  exact weight_top_twelve hp (by omega) hc (by rw [pow_succ 3];omega) ht (.inl (by omega)) he
#print axioms cofactor_fourteenth
