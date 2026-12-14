import OddResult
open Finset OMA.S_oeis_a268298
namespace A268298

def partialH (p z : ℕ) : ℤ := ∑ i ∈ range z, inverseRepr p (i+1)

lemma lucas_degree_one {p n : ℕ} (hp : p.Prime) :
    (↑(n.choose p):ℤ) ≡ ↑(n/p) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=p) (p:=p)
  simpa [Nat.div_self hp.pos] using hh

lemma partial_step {p A z : ℕ} (hp : p.Prime) (hz : z+1 < p) :
    (↑((A*p+z).choose (p-1)):ℤ) ≡ (p:ℤ)*(A*inverseRepr p (z+1)) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have h2 : (A*p+z).choose (p-1)*(A*p+z+1) = (A*p+z+1).choose p*p := by
    rw [mul_comm _ (A*p+z+1),Nat.add_one_mul_choose_eq,Nat.sub_add_cancel hp0]
  have h3 := (lucas_degree_one (n:=A*p+z+1) hp)
  rw [add_assoc,mul_comm A p,Nat.mul_add_div hp0,Nat.div_eq_of_lt hz,add_zero] at h3
  have h4 := (lucas_degree_one (n:=A*p+z) hp)
  rw [mul_comm A p,Nat.mul_add_div hp0,Nat.div_eq_of_lt (by omega : z < p),add_zero] at h4
  have hd : (↑((A*p+z).choose (p-1)):ℤ) ≡ 0 [ZMOD (p:ℤ)] := by
    rw [mul_comm A p]
    have h := h3.sub h4
    have hv := Nat.choose_succ_succ (p*A+z) (p-1)
    simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel hp0] at hv
    rw [← add_assoc,hv,Nat.cast_add] at h
    simpa using h
  have hh := congrArg (fun n : ℕ => (n:ℤ)) h2
  push_cast at hh
  rw [mul_comm (p:ℕ) A] at h3
  apply cancel_digit hp (Nat.not_dvd_of_pos_of_lt (by omega) hz)
    (c:=↑((A*p+z+1).choose p)-A*↑((A*p+z).choose (p-1)))
  · push_cast
    linear_combination hh
  simpa [add_assoc] using h3.sub (hd.mul_left (A:ℤ))

lemma choose_harm {p A z : ℕ} (hp : p.Prime) (hz : z < p) :
    (↑((A*p+z).choose p):ℤ) ≡ A+(p:ℤ)*(A*partialH p z) [ZMOD (p:ℤ)^2] := by
  induction z with
  | zero =>
    have h := choose_twodigit hp A 1
    simpa [partialH] using h
  | succ z ih =>
    have h := (ih (by omega)).add (partial_step (A:=A) hp hz)
    have hv := Nat.choose_succ_succ (A*p+z) (p-1)
    simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos] at hv
    rw [← add_assoc,hv,Nat.cast_add,partialH,sum_range_succ]
    unfold partialH at h
    convert! h using 1 <;> ring
#print axioms choose_harm
