import ThirdBlock
open Finset OMA.S_oeis_a268298
namespace A268298

lemma cube_mod_nine {x : ℤ} (hx : x ≡ 1 [ZMOD 3]) :
    x^3 ≡ 1 [ZMOD 9] ∧ x^2+x+1 ≡ 3 [ZMOD 9] := by
  obtain ⟨z,hz⟩ := hx.symm.dvd
  rw [show x=1+3*z by omega]
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-(z+3*z^2+3*z^3),by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(z+z^2),by ring⟩

lemma geom_mod_nine {x : ℤ} {n : ℕ} (hx : x ≡ 1 [ZMOD 3])
    (hn : x ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n [ZMOD 9] := by
  rcases hn with h|⟨l,rfl⟩
  · simpa using (Int.ModEq.sum (s:=range n) (fun i _ => h.pow i))
  obtain ⟨h,h'⟩ := cube_mod_nine hx
  induction l with
  | zero => simp
  | succ l ih =>
    rw [mul_add,mul_one,sum_range_add]
    have hs : (∑ i ∈ range 3, x^(3*l+i)) ≡ 3 [ZMOD 9] := by
      simp only [pow_add,← mul_sum,pow_mul]
      have hh := (h.pow l).mul h'
      rw [one_pow,one_mul] at hh
      simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using hh
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ih.add hs

lemma geom_weight {x : ℤ} {n : ℕ} (hx : x ≡ 1 [ZMOD 3])
    (hn : x ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n*x [ZMOD 9] := by
  apply (geom_mod_nine hx hn).trans
  rcases hn with h|⟨l,rfl⟩
  · simpa using (h.symm.mul_left (n:ℤ))
  obtain ⟨z,hz⟩ := hx.symm.dvd
  rw [Int.modEq_iff_dvd,show x=1+3*z by omega]
  push_cast
  exact ⟨l*z,by ring⟩
