import Cached
open OpenMath.A299896 OpenMath.A299896.Quick OpenMath.A299896.BarData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FoldNormalized
def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
 match n with
 | 0 => f 0
 | n+1 => f (n+1)
def withInt {α : Type} (n : ℤ) (f : ℤ → α) : α :=
 match n with
 | .ofNat a => withNat a fun x => f (.ofNat x)
 | .negSucc a => withNat a fun x => f (.negSucc x)
def withVec {α : Type} (p : Vec) (f : Vec → α) : α :=
 withInt p.1 fun x => withInt p.2.1 fun y => withInt p.2.2 fun z => f (x,y,z)
theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by cases n <;> rfl
theorem withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : withInt n f = f n := by cases n <;> simp [withInt, withNat_eq]
theorem withVec_eq {α : Type} (p : Vec) (f : Vec → α) : withVec p f = f p := by simp [withVec, withInt_eq]
def rowFast (p : Vec) : ℕ × ℕ :=
 let (b,c,_) := Quick.localFold p
 withVec b fun b => withNat c fun c =>
 let code := FastBarTable.anchorCode b
 (c+(code >>> 9), FastBarTable.offsets (code%512))
theorem rowFast_eq (p : Vec) : rowFast p = row p := by
 simp only [rowFast, withVec_eq, withNat_eq, row]
def forceRow (p : Vec) := withVec p rowFast
def star (p : Vec) := #[forceRow p, forceRow (p+(-1, 0, 0)), forceRow (p+(-1, 0, 1)), forceRow (p+(-1, 1, 0)), forceRow (p+(-1, 1, 1)), forceRow (p+(0, -1, 0)), forceRow (p+(0, 0, -1)), forceRow (p+(0, 0, 1)), forceRow (p+(0, 1, 0)), forceRow (p+(1, -1, -1)), forceRow (p+(1, -1, 0)), forceRow (p+(1, 0, -1)), forceRow (p+(1, 0, 0))]
def check (p : Vec) : Bool :=
  let b := star p
  let a := b[0]!
  (val 0 a == 1 + min (min (val 1 a) (val 2 a)) (min (val 3 a) (val 4 a))) &&
  (val 1 a == 1 + min (min (val 0 a) (val 2 a)) (min (val 5 a) (val 6 a))) &&
  (val 2 a == 1 + min (min (val 0 a) (val 1 a)) (min (val 7 a) (val 8 a))) &&
  (val 3 a == 1 + min (min (val 0 a) (val 9 a)) (min (val 10 a) (val 11 a))) &&
  (if p=0 then val 4 a == 0 else (val 4 a == 1 + min (min (val 0 a) (val 6 a)) (min (val 8 a) (val 12 a)))) &&
  (val 5 a == 1 + min (min (val 1 a) (val 13 a)) (min (val 14 a) (val 15 a))) &&
  (val 6 a == 1 + min (min (val 1 a) (val 4 a)) (min (val 8 a) (val 16 a))) &&
  (val 7 a == 1 + min (min (val 2 a) (val 17 a)) (min (val 18 a) (val 19 a))) &&
  (val 8 a == 1 + min (min (val 2 a) (val 4 a)) (min (val 6 a) (val 20 a))) &&
  (val 9 a == 1 + min (min (val 3 a) (val 10 a)) (min (val 21 a) (val 22 a))) &&
  (val 10 a == 1 + min (min (val 3 a) (val 9 a)) (min (val 23 a) (val 24 a))) &&
  (val 11 a == 1 + min (min (val 3 a) (val 22 a)) (min (val 24 a) (val 25 a))) &&
  (val 12 a == 1 + min (min (val 4 a) (val 26 a)) (min (val 27 a) (val 28 a))) &&
  (val 13 a == 1 + min (min (val 5 a) (val 29 a)) (min (val 30 a) (val 31 a))) &&
  (val 14 a == 1 + min (min (val 5 a) (val 15 a)) (min (val 29 a) (val 32 a))) &&
  (val 15 a == 1 + min (min (val 5 a) (val 14 a)) (min (val 30 a) (val 33 a))) &&
  (val 16 a == 1 + min (min (val 6 a) (val 34 a)) (min (val 35 a) (val 36 a))) &&
  (val 17 a == 1 + min (min (val 7 a) (val 18 a)) (min (val 37 a) (val 38 a))) &&
  (val 18 a == 1 + min (min (val 7 a) (val 17 a)) (min (val 39 a) (val 40 a))) &&
  (val 19 a == 1 + min (min (val 7 a) (val 38 a)) (min (val 40 a) (val 41 a))) &&
  (val 20 a == 1 + min (min (val 8 a) (val 42 a)) (min (val 43 a) (val 44 a))) &&
  (val 21 a == 1 + min (min (val 9 a) (val 32 a)) (min (val 43 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 22 a == 1 + min (min (val 9 a) (val 11 a)) (min (val 24 a) (val 38 (b[8]!)))) &&
  (val 23 a == 1 + min (min (val 10 a) (val 34 (b[7]!))) (min (val 35 (b[7]!)) (val 39 a))) &&
  (val 24 a == 1 + min (min (val 10 a) (val 11 a)) (min (val 22 a) (val 30 (b[4]!)))) &&
  (val 25 a == 1 + min (min (val 11 a) (val 31 (b[4]!))) (min (val 41 (b[8]!)) (val 45 a))) &&
  (val 26 a == 1 + min (min (val 12 a) (val 27 a)) (min (val 33 (b[3]!)) (val 35 a))) &&
  (val 27 a == 1 + min (min (val 12 a) (val 26 a)) (min (val 37 (b[3]!)) (val 43 a))) &&
  (val 28 a == 1 + min (min (val 12 a) (val 33 (b[3]!))) (min (val 37 (b[3]!)) (val 45 a))) &&
  (val 29 a == 1 + min (min (val 13 a) (val 14 a)) (min (val 30 a) (val 40 (b[11]!)))) &&
  (val 30 a == 1 + min (min (val 13 a) (val 15 a)) (min (val 24 (b[9]!)) (val 29 a))) &&
  (val 31 a == 1 + min (min (val 13 a) (val 25 (b[9]!))) (min (val 41 (b[11]!)) (val 46 a))) &&
  (val 32 a == 1 + min (min (val 14 a) (val 21 a)) (min (val 42 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 33 a == 1 + min (min (val 15 a) (val 26 (b[10]!))) (min (val 28 (b[10]!)) (val 37 a))) &&
  (val 34 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 39 (b[6]!)) (val 46 a))) &&
  (val 35 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 26 a) (val 36 a))) &&
  (val 36 a == 1 + min (min (val 16 a) (val 35 a)) (min (val 39 (b[6]!)) (val 42 a))) &&
  (val 37 a == 1 + min (min (val 17 a) (val 27 (b[10]!))) (min (val 28 (b[10]!)) (val 33 a))) &&
  (val 38 a == 1 + min (min (val 17 a) (val 19 a)) (min (val 22 (b[5]!)) (val 40 a))) &&
  (val 39 a == 1 + min (min (val 18 a) (val 23 a)) (min (val 34 (b[7]!)) (val 36 (b[7]!)))) &&
  (val 40 a == 1 + min (min (val 18 a) (val 19 a)) (min (val 29 (b[2]!)) (val 38 a))) &&
  (val 41 a == 1 + min (min (val 19 a) (val 25 (b[5]!))) (min (val 31 (b[2]!)) (val 47 a))) &&
  (val 42 a == 1 + min (min (val 20 a) (val 32 (b[1]!))) (min (val 36 a) (val 43 a))) &&
  (val 43 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 27 a) (val 42 a))) &&
  (val 44 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 32 (b[1]!)) (val 47 a))) &&
  (val 45 a == 1 + min (min (val 25 a) (val 28 a)) (min (val 46 (b[4]!)) (val 47 (b[8]!)))) &&
  (val 46 a == 1 + min (min (val 31 a) (val 34 a)) (min (val 45 (b[9]!)) (val 47 (b[11]!)))) &&
  (val 47 a == 1 + min (min (val 41 a) (val 44 a)) (min (val 45 (b[5]!)) (val 46 (b[2]!))))

theorem check_eq (p : Vec) : check p = Quick.check p := by
 simp only [check, Quick.check, star, Quick.star, forceRow, withVec_eq, rowFast_eq]
end FoldNormalized
