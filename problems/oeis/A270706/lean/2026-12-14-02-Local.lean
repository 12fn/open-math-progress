import Pairs

namespace A270706
open OMA.S_oeis_a270706

def selector (n M : ℕ) : ℤ := 1 - (8*(n:ℤ)+1)^M.factorial

lemma selector_unit {n M p : ℕ} (hm : 0 < M) (hp : p.Prime) (hd : p ∣ M) :
    ¬ (p:ℤ) ∣ shift n (selector n M) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold shift selector
  push_cast
  by_cases h : (8*(n:ZMod p)+1) = 0
  · have h8 : (8:ZMod p) ≠ 0 := fun e => by simp [e] at h
    rw [h, zero_pow (Nat.factorial_ne_zero _)]
    rw [show (0:ZMod p) - 4*(1-0)^3*(1-0+1) = -8 by ring]
    exact neg_ne_zero.mpr h8
  · have he : (8*(n:ZMod p)+1)^M.factorial = 1 := by
      have hle := Nat.le_of_dvd hm hd
      have hpl := hp.two_le
      obtain ⟨k,ek⟩ := Nat.dvd_factorial (show 0 < p-1 by omega) (show p-1 ≤ M by omega)
      rw [ek,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow]
    simpa [he] using h

lemma positive_lift (x : ℤ) {M : ℕ} (hm : 0 < M) :
    ∃ a : ℕ, 0 < a ∧ a ≤ M ∧ (a:ℤ) ≡ x [ZMOD (M:ℤ)] := by
  have hm' : 0 < (M:ℤ) := by omega
  let t := (x-1) % M + 1
  have hlo := Int.emod_nonneg (x-1) hm'.ne'
  have hhi := Int.emod_lt_of_pos (x-1) hm'
  have h1 : 0 < t := by unfold t; omega
  have h2 : t ≤ M := by unfold t; omega
  refine ⟨t.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg h1.le]
  exact (show (x-1) % M ≡ x-1 [ZMOD (M:ℤ)] from
    Int.emod_emod ..).add (Int.ModEq.refl 1) |>.trans (by simp)


lemma shift_congr {n : ℕ} {x y M : ℤ} (he : x ≡ y [ZMOD M]) :
    shift n x ≡ shift n y [ZMOD M] :=
  (Int.ModEq.refl _).sub (((Int.ModEq.refl 4).mul (he.pow 3)).mul (he.add (Int.ModEq.refl 1)))

lemma norm_residue (n H : ℕ) (hh : 0 < H) :
    ∃ a b x : ℕ, 0 < a ∧ a ≤ 8*H ∧ 0 < b ∧ b < 8*H ∧ 0 < x ∧ x ≤ 8*H ∧
      (a:ℤ)^2+2*(b:ℤ)^2 ≡ shift n x [ZMOD ((8*H:ℕ):ℤ)] := by
  let M := 8*H
  have hm : 0 < M := by dsimp [M]; omega
  obtain ⟨x,hx,hxm,ex⟩ := positive_lift (selector n M) hm
  obtain ⟨r,_,_,er⟩ := positive_lift (shift n (selector n M)) hm
  have hc : r.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hd hpM
    apply selector_unit hm hp hpM (n := n)
    apply (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpM) er).dvd_iff.mp
    exact Int.natCast_dvd_natCast.mpr hd
  obtain ⟨p,_,hp,ep⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hm.ne' hc
  have ep' : (p:ℤ) ≡ shift n x [ZMOD (M:ℤ)] :=
    (Int.natCast_modEq_iff.mpr ep).trans (er.trans (shift_congr ex.symm))
  have h8 : p % 8 = 1 := by
    have e := Int.ModEq.of_dvd (show (8:ℤ) ∣ M by dsimp [M]; simp) ep'
    unfold Int.ModEq at e
    rw [shift_mod] at e
    omega
  obtain ⟨u,v,_,_,euv⟩ := prime_norm hp (Or.inl h8)
  obtain ⟨a,ha,ham,ea⟩ := positive_lift u hm
  obtain ⟨b,hb,hbm,eb⟩ := positive_lift v hm
  have el : (a:ℤ)^2+2*(b:ℤ)^2 ≡ shift n x [ZMOD (M:ℤ)] :=
    ((ea.pow 2).add ((Int.ModEq.refl 2).mul (eb.pow 2))).trans (by rwa [←euv])
  rcases hbm.eq_or_lt with h|h
  · subst b
    refine ⟨a,4*H,x,ha,ham,by omega,by omega,hx,hxm,?_⟩
    refine Int.ModEq.trans ?_ el
    apply Int.modEq_of_dvd
    refine ⟨12*H,?_⟩
    unfold M; push_cast; ring
  · exact ⟨a,b,x,ha,ham,hb,h,hx,hxm,el⟩


lemma rotate_twice {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hdiv : ¬ s ∣ b) (ho : a%2 = 1) :
    Many ((1+2*s^2)^2*(a^2+2*b^2)) := by
  let Q : ℤ := 1+2*(s:ℤ)^2
  let C : ℤ := 2*(s:ℤ)^2-1
  let D : ℤ := 2*s
  have ap : (0:ℤ) < a := by omega
  have bp : (0:ℤ) < b := by omega
  have sp : (0:ℤ) < s := by omega
  have cp : 0 < C := by dsimp [C]; nlinarith
  have dp : 0 < D := by dsimp [D]; positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  have ne : C*a-2*D*b ≠ 0 := by
    unfold C D
    intro e
    have : (a:ℤ) = 2*((s:ℤ)^2*a-2*s*b) := by linarith
    omega
  refine ⟨Q*a,Q*b,|C*a-2*D*b|,C*b+D*a, by positivity, by positivity,
    abs_pos.mpr ne,by positivity,?_,?_,?_⟩
  · unfold Q; push_cast; ring
  · rw [sq_abs]; unfold C D; push_cast; ring
  · intro e
    rcases le_total 0 (C*a-2*D*b) with h|h
    · rw [abs_of_nonneg h] at e
      unfold Q C D at e
      nlinarith [mul_pos sp bp]
    · rw [abs_of_nonpos h] at e
      unfold Q C D at e
      have eq : (s:ℤ)*a = b := by
        apply mul_left_cancel₀ sp.ne'
        linarith
      exact hdiv ⟨a,by exact_mod_cast eq.symm⟩

end A270706
