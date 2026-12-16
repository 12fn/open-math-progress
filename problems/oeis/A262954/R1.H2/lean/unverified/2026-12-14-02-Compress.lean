import Point
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

def coeff (A i : ℕ) := A / 2^(7*i) % 2^7

def stripe (K A j : ℕ) := (A >>> (7*j)) &&& ((2^7-1)*unitSum 28 K)

def checksum (K A : ℕ) :=
  stripe K A 0 % (2^28-1) + stripe K A 1 % (2^28-1) +
  stripe K A 2 % (2^28-1) + stripe K A 3 % (2^28-1)

def binary (Y Z H : ℕ) :=
  series 7 tri Y (Nat.log 2 Y+1) *
    (series 7 quad Z (Nat.log 2 Z+1) + series 7 plus H (Nat.log 2 H+1))

def join6 (A : ℕ) :=
  let V := (A >>> 1) ||| (A >>> 2)
  let B := V ||| (V >>> 2)
  B ||| (V >>> 4)

def present (U A : ℕ) := (A ||| join6 A) &&& unitSum 7 U

def validate (L U X A : ℕ) :=
  let V := series 7 fourth X (Nat.log 2 X+1) * present U A
  let mask := unitSum 7 U-unitSum 7 L
  (join6 V &&& mask) = mask

end
end A262954.Pack
