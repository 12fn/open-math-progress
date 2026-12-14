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
noncomputable def compute (n : ℕ) := many (sieve 2000010 1414) 1000 1 1 n
set_option maxRecDepth 2000000
set_option maxHeartbeats 100000000
example : (compute 1000).2 % 32 = 20 := by decide +kernel
