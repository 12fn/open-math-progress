import Mathlib
namespace OddSomos
def P (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*P (k-1) - 4*P (k-2) + if k%2=0 then -P (k/2) else P (k/2)
termination_by k

def testA : ℕ → ℤ
  | 0 => 0
  | i+1 => 4 * testA i - 6 + 2*(1-((i+1:ℕ):ℤ))*P (i+1)


private def row5 (k : ℕ) : ZMod 5 :=
  [2,2,3,2,0,4,1,4,3,1,4,1,1,3,2,3,4,0,0,0][k%20]?.getD 0

private def H (k : ℕ) : ZMod 5 :=
  if k = 0 then 1 else if k = 1 then 4 else
  if k%2 = 0 then row5 k - H (k/2) else row5 k - 3*H (k/2) - H (k/2-1)
termination_by k

private lemma H_even (i : ℕ) (hi : 1 ≤ i) : H (2*i) = row5 (2*i)-H i := by
  rw [H,if_neg (by omega),if_neg (by omega),if_pos (by omega),show 2*i/2=i by omega]

private lemma H_odd (i : ℕ) (hi : 1 ≤ i) :
    H (2*i+1) = row5 (2*i+1)-3*H i-H (i-1) := by
  rw [H,if_neg (by omega),if_neg (by omega),if_neg (by omega),show (2*i+1)/2=i by omega]

private def filter5 (v : ℕ → ZMod 5) (i : ℕ) :=
  v (i+6)-4*v (i+5)+2*v (i+4)+8*v (i+3)-7*v (i+2)-4*v (i+1)+4*v i

private lemma row_filter (i : ℕ) : filter5 row5 i = 0 := by
  have r : ∀ t : Fin 20, filter5 row5 t.val = 0 := by decide +kernel
  have e := r ⟨i%20,by omega⟩
  dsimp only [filter5,row5] at e ⊢
  simpa only [Nat.mod_add_mod, Nat.mod_mod] using e

private lemma H_decimate (i : ℕ) (hi : 1 ≤ i) :
    filter5 H (2*i) = -(H (i+3)-2*H (i+1)+H (i-1)) ∧
    filter5 H (2*i+1) = H (i+3)-2*H (i+1)+H (i-1) := by
  have e := row_filter (2*i)
  have f := row_filter (2*i+1)
  unfold filter5 at *
  simp only [Nat.add_assoc] at f ⊢
  norm_num at f ⊢
  rw [show 2*i+7=2*(i+3)+1 by omega, show 2*i+6=2*(i+3) by omega,
    show 2*i+5=2*(i+2)+1 by omega, show 2*i+4=2*(i+2) by omega,
    show 2*i+3=2*(i+1)+1 by omega, show 2*i+2=2*(i+1) by omega]
  simp only [H_even _ (by omega : 1 ≤ i+3),H_even _ (by omega : 1 ≤ i+2),
    H_even _ (by omega : 1 ≤ i+1), H_even _ hi, H_odd _ hi,
    H_odd _ (by omega : 1 ≤ i+3),H_odd _ (by omega : 1 ≤ i+2),H_odd _ (by omega : 1 ≤ i+1)]
  grind

private def extract5 (n : ℕ) := H (n+4)-2*H (n+2)+H n

private lemma P5 (j : ℕ) : (P (j+4) : ZMod 5) = extract5 j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases sm : j < 4
    · interval_cases j <;> decide +kernel
    rw [P, if_neg (by omega), show j+4-1 = j-1+4 by omega,
      show j+4-2 = j-2+4 by omega,show (j+4)/2 = (j/2-2)+4 by omega]
    have t := H_decimate (j/2-1) (by omega)
    by_cases ev : (j+4)%2=0
    · rw [if_pos ev]
      push_cast
      rw [ih (j-1) (by omega), ih (j-2) (by omega), ih (j/2-2) (by omega)]
      have e := t.1
      rw [show 2*(j/2-1) = j-2 by omega] at e
      unfold filter5 at e
      unfold extract5
      grind
    rw [if_neg ev]
    push_cast
    rw [ih (j-1) (by omega), ih (j-2) (by omega), ih (j/2-2) (by omega)]
    have e := t.2
    rw [show 2*(j/2-1)+1 = j-2 by omega] at e
    unfold filter5 at e
    unfold extract5
    grind

private def read5 (k : ℕ) : ZMod 5 :=
  let c : ZMod 5 := 2-2*k
  2-4*(-1)^k+c*H k-(c+2)*H (k-1)+(4-c)*H (k-2)+(c-2)*H (k-3)

private lemma A5 (j : ℕ) : (testA (j+4) : ZMod 5) = read5 (j+4) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show j.succ+4 = j+4+1 by omega, testA]
    push_cast
    rw [ih,show j+4+1 = j+1+4 by omega,P5]
    unfold read5 extract5
    rw [show j+1+4 = j+4+1 by omega, pow_succ]
    push_cast
    grind


private abbrev State5 := ℕ × ZMod 5 × ZMod 5 × ZMod 5
private def st (n : ℕ) : State5 := (n%20,H (n-1),H (n-2),H (n-3))
private def advance (s : State5) : State5 :=
  let (j,a,b,c) := s
  let m := 2*j+20
  (m%20,row5 (m-1)-3*a-b,row5 (m-2)-a,row5 (m-3)-3*b-c)

private lemma st_step (n : ℕ) (hn : 4 ≤ n) : st (2*n) = advance (st n) := by
  unfold st advance
  dsimp only
  rw [show 2*n-1 = 2*(n-1)+1 by omega,H_odd _ (by omega),
    show 2*n-2=2*(n-1) by omega,H_even _ (by omega),
    show 2*n-3=2*(n-2)+1 by omega,H_odd _ (by omega)]
  unfold row5
  rw [show (2*(n-1)+1)%20=(2*(n%20)+20-1)%20 by omega,
      show (2*(n-1))%20=(2*(n%20)+20-2)%20 by omega,
      show (2*(n-2)+1)%20=(2*(n%20)+20-3)%20 by omega,
      show (2*n)%20=(2*(n%20)+20)%20 by omega]
  rfl

private def cycle5 (s : State5) : Prop :=
  s = (16,2,4,4) ∨ s = (16,1,1,4) ∨ s = (16,3,3,2)

private lemma st_cycle (r : ℕ) : cycle5 (st (16^(r+1))) := by
  induction r with
  | zero =>
    left
    decide +kernel
  | succ r ih =>
    let n := 16^(r+1)
    have hn : 4 ≤ n := by unfold n; rw [pow_succ]; have : 0 < 16^r := (by positivity); omega
    rw [pow_succ (16:ℕ) (r+1), show n*16 = 2*(2*(2*(2*n))) by omega,
      st_step _ (by omega),st_step _ (by omega),st_step _ (by omega),st_step _ hn]
    change cycle5 (st n) at ih
    rcases ih with e|e|e <;> rw [e] <;> unfold cycle5 <;> decide +kernel

theorem sixteen_minus_one {h r : ℕ} (he : h+1 = 16^(r+1)) (hh : 4 ≤ h)
    (ha : (h:ℤ) ∣ testA h) : False := by
  have e := st_cycle r
  rw [← he] at e
  have p : ∀ s : State5, cycle5 s → s.1 = 16 ∧
      1 + 2*s.2.1 - 4*s.2.2.1 + 2*s.2.2.2 ≠ 0 := by
    intro s hs
    rcases hs with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨a,b⟩ := p _ e
  simp only [st,Nat.add_sub_cancel,show h+1-2=h-1 by omega,show h+1-3=h-2 by omega] at a b
  have hm : 5 ∣ h := by omega
  have hv : (testA h : ZMod 5) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact dvd_trans (by exact_mod_cast hm) ha
  have u := A5 (h-4)
  rw [show h-4+4=h by omega] at u
  have ho : Odd h := ⟨h/2,by omega⟩
  unfold read5 at u
  rw [hv,(ZMod.natCast_eq_zero_iff h 5).mpr hm,ho.neg_one_pow] at u
  apply b
  grind

#print axioms sixteen_minus_one
