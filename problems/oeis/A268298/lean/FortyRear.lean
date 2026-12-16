import FortyFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma forty_rear {p j W n t : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (ht : Odd t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ)*↑((p^n+1).choose t))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 : F (p^n) t*((p:ℤ)^n+1)=(t:ℤ)*↑((p^n+1).choose t) := by
    have h := Nat.add_one_mul_choose_eq (p^n) (t-1)
    rw [Nat.sub_add_cancel ht.pos] at h
    rw [F_odd _ ht,← Nat.cast_pow,mul_comm _ ((↑(p^n:ℕ):ℤ)+1),
      ← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h,Nat.cast_mul,mul_comm]
  have h2 := ((tall_last hp hn hW hw hd).mul_right (↑((p^n+1).choose t):ℤ)).mul_left' (c:=(t:ℤ))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),← mul_assoc,h1]
  convert! h2 using 1 <;> ring

lemma forty_residue {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac)
    (h3 : ¬3 ∣ M) (hl : 2*M<3*3^(k+1)) (ht : 3^(k+1)<M)
    (he : a (3^k*M)=1) :
    ∃ u : Fin 6, (M+1).choose (3^(k+1)) ≡ stepResidue u.val [MOD 243] := by
  have hg := forty_gap hM hp h3 hl ht he
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h.le
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4 b] at hb
  let e := M+1-3^(k+1)
  have h1 : e < 6*3^b := by
    have h : 3^(k+1)=3^b*81 := by rw [hb,pow_add];rfl
    unfold e;omega
  have h2 := forty_step (t:=3^(k+1)) (by rw [hb]) h1
  rw [← Nat.choose_symm_add,show 3^(k+1)+e=M+1 from Nat.add_sub_of_le (by omega)] at h2
  exact ⟨⟨_,(Nat.div_lt_iff_lt_mul (by positivity)).mpr h1⟩,h2⟩
#print axioms forty_rear
#print axioms forty_residue
