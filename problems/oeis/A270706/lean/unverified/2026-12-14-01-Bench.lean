import Base
namespace A270706.Compact
open Pack (Qm Qp Ys Zs Idx val triple triple_rep triple_inj)
def R : ℕ := 512
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (9*(f (i+2^k)-f i)))
def packed := (enc Qm 0 5 + (enc Qp 0 5 <<< 9)) *
  ((enc Ys 0 13 <<< 9)*(enc Zs 0 13 + (enc Zs 8192 12 <<< (9*Zs 8192))))
def ones (n : ℕ) := ((1 <<< (9*n))-1)/(R-1)
def spread (P : ℕ) :=
  let a := P >>> 1
  let b := a ||| a >>> 1
  let c := b ||| b >>> 2
  c ||| c >>> 4
def mask (H : ℕ) := ((1 <<< (36*H))-1)/68719476735*511
def col (P H : ℕ) := (P &&& mask H) % 68719476735
def audit (P H : ℕ) :=
  col P H + col (P >>> 9) H + col (P >>> 18) H + col (P >>> 27) H
def check (P N lo : ℕ) :=
  (((spread P ||| ((1 <<< (9*lo))-1)) &&& ones N) == ones N)
end A270706.Compact
namespace A270706.Compact
set_option maxHeartbeats 20000000
lemma certify : audit packed 36000000 = 6442450944 := by decide +kernel
lemma cover : check packed 67108864 8388608 = true := by decide +kernel
end A270706.Compact
