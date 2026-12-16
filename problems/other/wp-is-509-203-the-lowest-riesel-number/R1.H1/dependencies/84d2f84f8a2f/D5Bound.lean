import D5Prime
namespace RieselBatch

def smallLength (k n : ℕ) := (7*n/(40*bitsFor k)).sqrt + 1

def largeLength (k n : ℕ) := (5*smallLength k n+6)/7

def digitDepth (k n : ℕ) :=
  let b := bitsFor k
  let t := max (5*(32+b*(2*smallLength k n+3))/7) (10+b*(2*largeLength k n+3))
  (n+t)/4+1-2

def digitFits (k n : ℕ) : Bool :=
  let r := digitDepth k n + 2
  let L := smallLength k n
  let R := largeLength k n
  let b := bitsFor k
  let t := 4*r-n
  let v := n-3*r
  decide (3*r≤n ∧ n<4*r ∧ 2*t≤v ∧ k%2=1 ∧ k≤2^b ∧ b+2<t ∧
    L≤1024 ∧ R+2≤1024 ∧ 5*(32+b*(2*L+3))<7*t ∧ 2*b*L+v<t*L ∧
    10+b*(2*R+3)<t ∧ 5*(2*b*R+v)<7*t*R)

theorem digit_sizes (k n : ℕ) (h : digitFits k n = true) :
    let r := digitDepth k n + 2
    let L := smallLength k n
    let R := largeLength k n
    let t := 4*r-n
    let v := n-3*r
    3*r ≤ n ∧ n < 4*r ∧ 4*k < 2^t ∧ Nat.Coprime (2^t) k ∧
      (2^t)^2 ∣ 2^v ∧ (4*L^3*k^(2*L+3))^5 < (2^t)^7 ∧
      k^(2*L)*2^v < (2^t)^L ∧ (R+2)*k^(2*R+3)<2^t ∧
      (k^(2*R)*2^v)^5 < (2^t)^(7*R) := by
  let b := bitsFor k
  let L := smallLength k n
  let R := largeLength k n
  let r := digitDepth k n + 2
  let t := 4*r-n
  let v := n-3*r
  simp only [digitFits,decide_eq_true_eq] at h
  obtain ⟨h3,h4,hd,ho,hk,ht,hL,hR,hs,hl,hq,hw⟩ := h
  refine ⟨h3,h4,?_,(Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left t,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ 2^2 * 2^b := Nat.mul_le_mul_left 4 hk
      _ < 2^t := by rw [← pow_add, add_comm 2 b]; exact Nat.pow_lt_pow_right (by decide) ht
  · rw [← pow_mul, mul_comm _ 2]
    exact pow_dvd_pow 2 hd
  · have h32 : 4*L^3 ≤ 2^32 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL 3)
    calc
      _ ≤ (2^32*(2^b)^(2*L+3))^5 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul h32 (Nat.pow_le_pow_left hk _)) _
      _ < (2^t)^7 := by
        rw [← pow_mul,← pow_add,← pow_mul,← pow_mul]
        apply Nat.pow_lt_pow_right (by decide)
        rw [mul_comm _ 5,mul_comm t]
        exact hs
  · calc
      _ ≤ (2^b)^(2*L) * 2^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
      _ < (2^t)^L := by
        rw [← pow_mul,← pow_add,← pow_mul,← mul_assoc, mul_comm b 2]
        exact Nat.pow_lt_pow_right (by decide) hl
  · calc
      _ ≤ 2^10*(2^b)^(2*R+3) := Nat.mul_le_mul hR (Nat.pow_le_pow_left hk _)
      _ < 2^t := by rw [← pow_mul,← pow_add]; exact Nat.pow_lt_pow_right (by decide) hq
  · calc
      _ ≤ ((2^b)^(2*R)*2^v)^5 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)) _
      _ < (2^t)^(7*R) := by
        rw [← pow_mul,← pow_add,← pow_mul,← pow_mul]
        apply Nat.pow_lt_pow_right (by decide)
        rw [mul_comm _ 5,← mul_assoc b,mul_comm b 2,← mul_assoc t,mul_comm t]
        exact hw

end RieselBatch
#print axioms RieselBatch.digit_sizes
