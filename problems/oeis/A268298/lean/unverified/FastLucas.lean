import FiveResidue
open Finset OMA.S_oeis_a268298
namespace A268298

def lucasC (l : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, i => shortC n i
  | fuel+1, n, i => shortC (n%l) (i%l) * lucasC l fuel (n/l) (i/l)

lemma lucasC_mod {l : ℕ} (hl : l.Prime) (fuel n i : ℕ) :
    (↑(n.choose i) : ℤ) ≡ ↑(lucasC l fuel n i) [ZMOD (l:ℤ)] := by
  have : Fact l.Prime := ⟨hl⟩
  induction fuel generalizing n i with
  | zero => rw [lucasC,← choose_short]
  | succ f ih =>
    apply (Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=i) (p:=l)).trans
    rw [lucasC,← choose_short,Nat.cast_mul]
    exact (ih _ _).mul_left _

def lucasF (l d e : ℕ) : ℤ :=
  (-1:ℤ)^((e-1)%2) * ↑(lucasC l 15 d (e-1))

lemma lucasF_mod {l : ℕ} (hl : l.Prime) (d e : ℕ) :
    F d e ≡ lucasF l d e [ZMOD (l:ℤ)] := by
  have h : (-1:ℤ)^(e-1) = (-1:ℤ)^((e-1)%2) := by
    rcases Nat.even_or_odd (e-1) with he|he
    · rw [he.neg_one_pow,Nat.even_iff.mp he,pow_zero]
    rw [he.neg_one_pow,Nat.odd_iff.mp he,pow_one]
  rw [F,lucasF,h]
  exact (lucasC_mod hl _ _ _).mul_left _

def lucasG (l d e : ℕ) : ℤ :=
  lucasF l d e - lucasF l e d - (if e=1 then 1 else 0) + (if d=1 then 1 else 0)

lemma lucasG_mod {l : ℕ} (hl : l.Prime) (d e : ℕ) :
    G d e ≡ lucasG l d e [ZMOD (l:ℤ)] :=
  (((lucasF_mod hl d e).sub (lucasF_mod hl e d)).sub (Int.ModEq.refl _)).add (Int.ModEq.refl _)

def lucasPure (l p r t : ℕ) : ℤ :=
  (∑ j ∈ range (r+1), lucasG l (t*p^(r-j+1)) (1*p^(j+1))) - lucasF l (p^(r+2)) t

theorem lucasPure_zero {p k r l : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hl : l.Prime) (he : a (3^k*p^(r+2))=1) :
    lucasPure l p r (3^(k+1)) % (l:ℤ) = 0 := by
  have hx := (inner_endpoint hp hp3 hp2 he).2
  have h : inner p r (3^(k+1)) 1 - F (p^(r+2)) (3^(k+1)) ≡
      lucasPure l p r (3^(k+1)) [ZMOD (l:ℤ)] :=
    (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _)).sub (lucasF_mod hl _ _)
  rw [hx,sub_self] at h
  simpa only [Int.ModEq,Int.zero_emod] using h.symm
#print axioms lucasPure_zero

lemma fifth_checks : lucasPure 31 7 3 (3^6) % 31 ≠ 0 ∧
    lucasPure 31 7 3 (3^7) % 31 ≠ 0 ∧ lucasPure 31 11 3 (3^9) % 31 ≠ 0 ∧
    lucasPure 31 109 3 (3^13) % 31 ≠ 0 := by decide +kernel
#print axioms fifth_checks
