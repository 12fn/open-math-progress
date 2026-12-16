import Mathlib
def rep (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
def sieve (M : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 =>
    let d := j+2
    sieve M j ||| (rep d (M/d) <<< (2*d))
def bit (s j : ℕ) : ℕ := Nat.land (Nat.shiftRight s j) 1
def cut (s b h : ℕ) := (s >>> b) % (1 <<< h)
noncomputable def sweep (p q r l v : ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive:=fun _ => ℕ × ℕ) (v,0) (fun j a =>
    let f := Nat.sub (Nat.add a.1 (bit p j.succ)) (bit q (Nat.mul 2 j).succ)
    (f, Nat.lor a.2 (Nat.shiftLeft (Nat.sub 1 (bit r (Nat.sub f l))) j))) n
noncomputable def block (s h b v : ℕ) :=
  let l := v-h
  sweep (cut s b (h+1)) (cut s (2*b) (2*h+1)) (cut s l (2*h+1)) l v h
noncomputable def many (s h b v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v,0)
  | j+1 =>
    let a := many s h b v j
    let c := block s h (b+j*h) a.1
    (c.1, a.2 ||| (c.2 <<< (j*h)))
def sqB : ℕ → ℕ
  | 0 => 0
  | k+1 => sqB k ||| (1 <<< ((k+1)*(k+1)))

noncomputable def rows (X s Q : ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (1,X <<< 1,0) (fun j a =>
    let f := Nat.sub (Nat.add a.1 (bit s (j+2))) (bit s (2*j+3))
    let y := Nat.shiftLeft X (j+2)
    (f, if bit Q f == 1 then
      (Nat.lor a.2.1 y, Nat.lor a.2.2 (Nat.land a.2.1 y)) else a.2)) n

noncomputable def Pmask (M k h j : ℕ) :=
  (many (sieve M k) h 1 1 j).2 <<< 2

noncomputable def full (M k h j : ℕ) :=
  (rows (Pmask M k h j) (sieve 80000 282) (sqB 200) 39999).2.2
set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem huge : ((full 2000010 1414 1000 1000 >>> 21) % (1 <<< 999980)) = (1 <<< 999980) - 1 := by
  decide +kernel
