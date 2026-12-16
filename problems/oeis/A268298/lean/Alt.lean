import HighPower
open Finset OMA.S_oeis_a268298
namespace A268298

lemma alt_many {d b m p : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ d+1)
    {i : ℕ} (hi : i < p^b) :
    (-1 : ℤ)^i * ↑(d.choose i) ≡ 1 [ZMOD (p:ℤ)^(m+1)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : (↑((d+1).choose (i+1)) : ℤ) ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      suffices p^(m+1) ∣ (d+1).choose (i+1) by exact_mod_cast this
      refine prime_split_aux hp b m (i+1) _ (Nat.not_dvd_of_pos_of_lt (by omega) hi) ?_
      rw [mul_comm,← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _
    rw [Nat.choose_succ_succ', Nat.cast_add] at hh
    have ha := hh.mul_left ((-1 : ℤ)^i)
    rw [mul_add, mul_zero] at ha
    rw [pow_succ (-1:ℤ), mul_neg_one, neg_mul]
    apply Int.ModEq.trans _ (ih (by omega))
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact Int.modEq_zero_iff_dvd.mp ha

lemma cube_side {k g y : ℕ} (hy : 1 < y) (h : y ≤ 3^k) (hg : 0 < g) :
    ∃ z : ℤ, z ≡ 1 [ZMOD 9] ∧
      F (3^(k+1)*g) y * ((y:ℤ)-1) = -(↑(3^(k+1) : ℕ)*g*z) := by
  have hd : 0 < 3^(k+1)*g := by positivity
  refine ⟨_,alt_many (d:=3^(k+1)*g-1) (b:=k) (m:=1) (i:=y-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel hd];exact dvd_mul_right _ _) (by omega),?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ y),F_mul hd hy,Nat.cast_mul,Nat.cast_one]

lemma cube_end {k M : ℕ} (h : 3^(k+1) ≤ M+1) (h' : M+1 < 2*3^(k+1)) :
    ∃ u : ℤ, u ≡ 1 [ZMOD 3] ∧ F M (3^(k+1)) * ((M:ℤ)+1) = ↑(3^(k+1) : ℕ)*u := by
  have hv := (lucas_plus_power Nat.prime_three (by decide) 1 (M+1) (k+1)).neg
  have hd : (M+1)/3^(k+1)=1 := Nat.div_eq_of_lt_le (by simpa) h'
  rw [hd,one_mul,show -F 1 (1+1) = 1 by decide] at hv
  refine ⟨_,hv,?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (by positivity),mul_neg]
#print axioms cube_side
#print axioms cube_end

def cubeExpr (p x y u : ℤ) : ℤ :=
  (p^2*(p+1)*x+p*y)*(p^2-p+1)+(p-1)*u

lemma cube_identity {p t A B C x y u : ℤ} (ht : t ≠ 0)
    (hx : A*(p-1)= -(t*p^2*x)) (hy : B*(p^2-1)= -(t*p*y))
    (hu : C*(p^3+1)=t*u) (he : A+B=C) : cubeExpr p x y u=0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,cubeExpr]
  linear_combination (p+1)*(p^2-p+1)*hx + (p^2-p+1)*hy - (p-1)*hu -
    (p-1)*(p^3+1)*he

lemma cube_digit {p x y u : ℤ} (hx : x ≡ 1 [ZMOD 9]) (hy : y ≡ 1 [ZMOD 9])
    (hu : u ≡ 1 [ZMOD 3]) (he : cubeExpr p x y u=0) : p ≡ 7 [ZMOD 9] := by
  have h1 : cubeExpr p x y u ≡ cubeExpr (p%9) 1 1 (u%9) [ZMOD 9] := by
    have h : p ≡ p%9 [ZMOD 9] := by simp [Int.ModEq]
    have v : u ≡ u%9 [ZMOD 9] := by simp [Int.ModEq]
    have hr : (1:ℤ) ≡ 1 [ZMOD 9] := Int.ModEq.refl _
    exact ((((h.pow 2).mul (h.add hr)).mul hx).add (h.mul hy)).mul
      (((h.pow 2).sub h).add hr) |>.add ((h.sub hr).mul v)
  rw [he] at h1
  have h2 : u%9 ≡ 1 [ZMOD 3] := by
    apply Int.ModEq.trans _ hu
    exact (show u%9 ≡ u [ZMOD 9] by simp [Int.ModEq]).of_dvd (by decide)
  have hh : ∀ a b : Fin 9, (b.val:ℤ) ≡ 1 [ZMOD 3] →
      (0:ℤ) ≡ cubeExpr a.val 1 1 b.val [ZMOD 9] → (a.val:ℤ) = 7 := by decide +kernel
  have h3 := hh ⟨(p%9).toNat,by omega⟩ ⟨(u%9).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg p (by decide : (9:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg u (by decide : (9:ℤ) ≠ 0))] at h3
  exact h3 h2 h1
#print axioms cube_digit

theorem cofactor_cube_digit {k p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) : p ≡ 7 [MOD 9] := by
  have hp2 : p ≠ 2 := by intro h;subst p;exact cofactor_power_two k 2 he
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨n,hn⟩ := hp.odd_of_ne_two hp2
    omega
  have hp0 := hp.pos
  have ht : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  have hk : p^2 ≤ 3^k := by
    rw [pow_succ 3 k] at ht
    nlinarith [Nat.mul_le_mul_left (p^2) hp5]
  have ht1 : p^2+1 < 3^(k+1) := by rw [pow_succ];nlinarith
  have hpp : p ≤ p^2 := by nlinarith
  have hpp' : 1 < p^2 := by omega
  obtain ⟨hlt,hinner⟩ := inner_endpoint (r:=1) hp hp3 hp2 he
  change 3^(k+1) < p^3 at hlt
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul] at hinner
  have hg1 : p+1 < 3^(k+1)*p^2 := lt_of_lt_of_le (by omega : p+1 < 3^(k+1))
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hg2 := ht1.trans_le (Nat.le_mul_of_pos_right (3^(k+1)) hp0)
  rw [G_F hp.one_lt hg1,G_F hpp' hg2] at hinner
  obtain ⟨x,hx,ex⟩ := cube_side hp.one_lt (hpp.trans hk) (by positivity : 0 < p^2)
  obtain ⟨y,hy,ey⟩ := cube_side hpp' hk hp0
  obtain ⟨u,hu,eu⟩ := cube_end (M:=p^3) (k:=k) (by omega) (by omega)
  rw [Nat.cast_pow p] at ex ey eu
  have h := cube_digit hx hy hu (cube_identity (p:=(p:ℤ)) (by positivity : (↑(3^(k+1):ℕ):ℤ) ≠ 0)
    ex ey eu hinner)
  exact_mod_cast (show (p:ℤ)%9=7%9 from h)
#print axioms cofactor_cube_digit
