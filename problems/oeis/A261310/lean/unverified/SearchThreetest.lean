import FiniteTrio
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

def sizesAt (p q r d : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | k+1, v => 1 :: [p,q,r].flatMap (fun a =>
    if d ≤ a ∧ v%a=0 then (sizesAt p q r d k (v/a)).map (a*·) else [])

def agrees (x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, y::l => d % (x.gcd y) == 1 % (x.gcd y) && agrees x (d+(y-1)) l

def possible (p q r : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, u, l => [p,q,r].any fun a =>
    let v := nextOffset a u
    (sizesAt p q r (v-u) 6 v).any fun x =>
      1 < x && agrees x 0 l && possible p q r k v (x::l)

def test (p q r : ℕ) := possible p q r 8 0 []
end Route
end ZeroSpacing
open ZeroSpacing.Route
#eval test 11 13 31
set_option maxHeartbeats 8000000
set_option profiler true in
example : test 11 13 31 = false := by decide +kernel
example : test 3 7 11 = false := by decide +kernel
#check List.mem_flatMap
#check List.any_eq_true
#check Nat.div_dvd_div_left
#check Nat.div_dvd_div_right
#check Nat.dvd_div_of_mul_dvd
#check Nat.div_lt_iff_lt_mul
#check Nat.mul_div_cancel'
#check Nat.ModEq.cancel_left_of_coprime
