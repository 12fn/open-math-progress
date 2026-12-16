import Finite
namespace A270706
namespace Pack

def R : ℕ := 4294967296
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (32*(f (i+2^k)-f i)))
def Qm (i : ℕ) := (i+1)^3*i/2
def Qp (i : ℕ) := (i+1)^3*(i+2)/2
def Ys (i : ℕ) := (i+1)^2
def Zs (i : ℕ) := i*(i+1)/2
def packed := (enc Qm 0 5 + (enc Qp 0 5 <<< 32)) *
  ((enc Ys 0 12 <<< 32)*enc Zs 0 12)
def ones (n : ℕ) := ((1 <<< (32*n))-1)/(R-1)
def checkBits (n : ℕ) :=
  let mask := ones n * (R/2)
  (((packed + ones n * (R/2-2)) ||| ((1 <<< (32*2097152))-1)) &&& mask) == mask

set_option maxHeartbeats 5000000 in
example : checkBits 8388608 = true := by decide +kernel
end Pack
end A270706
