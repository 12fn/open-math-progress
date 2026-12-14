import Mathlib
def rep (d k : ℕ) := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)
def sieve (M : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 =>
    let d := j+2
    sieve M j ||| (rep d (M/d) <<< (2*d))
def bit (s j : ℕ) : ℕ := (s >>> j) &&& 1
def cut (s b h : ℕ) := (s >>> b) % (1 <<< h)
def sweep (p q r l v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v,0)
  | j+1 =>
    let a := sweep p q r l v j
    let f := a.1 + bit p (j+1) - bit q (2*j+1)
    (f, if bit r (f-l) == 0 then a.2 ||| (1 <<< j) else a.2)
def block (s h b v : ℕ) :=
  let l := v-h
  sweep (cut s b (h+1)) (cut s (2*b) (2*h+1)) (cut s l (2*h+1)) l v h
def many (s h b v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v,0)
  | j+1 =>
    let a := many s h b v j
    let c := block s h (b+j*h) a.1
    (c.1, a.2 ||| (c.2 <<< (j*h)))
def compute (n : ℕ) := many (sieve 2000000 1414) 1000 1 1 n
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
#eval (compute 100).1
example : (compute 100).2 % 32 = 8 := by decide +kernel
