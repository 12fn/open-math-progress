import Long1197
open Finset OMA.S_oeis_a268298
namespace A268298

lemma three_lift_diff {x y : ℤ} {d : ℕ} (hd : 0 < d)
    (h : x ≡ y [ZMOD (3:ℤ)^d]) : x^3 ≡ y^3 [ZMOD (3:ℤ)^(d+1)] := by
  have h1 : (3:ℤ) ∣ y-x := (h.of_dvd (dvd_pow_self _ hd.ne')).dvd
  have h2 : (3:ℤ) ∣ y^2+y*x+x^2 := by
    obtain ⟨v,hv⟩ := h1
    rw [show y=3*v+x by omega]
    exact ⟨3*v^2+3*v*x+x^2,by ring⟩
  rw [Int.modEq_iff_dvd,pow_succ,show y^3-x^3=(y-x)*(y^2+y*x+x^2) by ring]
  exact mul_dvd_mul h.dvd h2

lemma three_power_diff {x y : ℤ} {d i a : ℕ} (hd : 0 < d)
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hi : 3^a ∣ i) :
    x^i ≡ y^i [ZMOD (3:ℤ)^(d+a)] := by
  induction a generalizing i with
  | zero => exact h.pow i
  | succ a ih =>
    rw [pow_succ'] at hi
    obtain ⟨v,rfl⟩ := hi
    rw [mul_assoc 3, mul_comm 3, pow_mul x _ 3,pow_mul y _ 3]
    exact three_lift_diff (d:=d+a) (by omega) (ih (i:=3^a*v) (dvd_mul_right _ _))

lemma geom_triple_diff {x y : ℤ} {d : ℕ}
    (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3])
    (h : x ≡ y [ZMOD (3:ℤ)^d]) :
    (3:ℤ) ∣ 1+x+x^2 ∧ 1+x+x^2 ≡ 1+y+y^2 [ZMOD (3:ℤ)^(d+1)] := by
  constructor
  · exact ((hx.add_left 1).add (hx.pow 2)).dvd_iff.mpr (by decide)
  have hh : (3:ℤ) ∣ 1+x+y := ((hx.add_left 1).add hy).dvd_iff.mpr (by decide)
  rw [Int.modEq_iff_dvd,pow_succ 3,show 1+y+y^2-(1+x+x^2)=(y-x)*(1+x+y) by ring]
  exact mul_dvd_mul h.dvd hh

lemma geom_lift {x y : ℤ} {m b d : ℕ} (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3])
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hm : 3^b ∣ m) :
    (3:ℤ)^b ∣ (∑ i ∈ range m, x^i) ∧
    (∑ i ∈ range m, x^i) ≡ ∑ i ∈ range m, y^i [ZMOD (3:ℤ)^(d+b)] := by
  induction b generalizing m with
  | zero =>
    exact ⟨by simp,Int.ModEq.sum fun i _ => h.pow i⟩
  | succ b ih =>
    rw [pow_succ'] at hm
    obtain ⟨v,rfl⟩ := hm
    let n := 3^b*v
    obtain ⟨hd,he⟩ := ih (m:=n) (dvd_mul_right _ _)
    have hx' : x^n ≡ 1 [ZMOD 3] := by simpa using hx.pow n
    have hy' : y^n ≡ 1 [ZMOD 3] := by simpa using hy.pow n
    obtain ⟨h1,h2⟩ := geom_triple_diff hx' hy' (h.pow n)
    have h3 := (geom_triple_diff hy' hx' (h.symm.pow n)).1
    rw [mul_assoc 3,geom_three,geom_three, mul_comm 2 n, pow_mul x n 2,pow_mul y n 2]
    constructor
    · rw [pow_succ 3]
      exact mul_dvd_mul hd h1
    apply Int.ModEq.trans (b:=(∑ i ∈ range n, x^i)*(1+y^n+(y^n)^2))
    · rw [Int.modEq_iff_dvd,← mul_sub,show d+b.succ=b+(d+1) by omega,pow_add 3 b]
      exact mul_dvd_mul hd h2.dvd
    rw [Int.modEq_iff_dvd,← sub_mul,show d+b.succ=d+b+1 by omega,pow_succ 3]
    exact mul_dvd_mul he.dvd h3
#print axioms geom_lift
