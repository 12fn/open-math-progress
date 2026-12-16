import D5First
namespace RieselBatch

theorem second_digit_bounds {k T b j E a c v : ℕ} (hk : 0<k) (ht : 0<T)
    (hb : 0<b) (hj : 0<j) (hv : 0<v)
    (hs : SmallDigit k T E b j)
    (h : k*a+c=T*b*v) (hg : c*a+T*v^2=k*(E*b)) :
    2*(k*v)<T ∧ 2*j^3*b^3*min a c<T := by
  have he : T*v^2 ≤ k*(E*b) := by omega
  have he' : c*a ≤ k*(E*b) := by omega
  constructor
  · by_contra! hn
    apply (not_le_of_gt hs)
    calc
      T^2 ≤ (2*(k*v))^2 := Nat.pow_le_pow_left hn 2
      _ = 4*k^2*v^2 := by ring
      _ ≤ 4*k^2*(k*(E*b)) := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ ht).trans he)
      _ = 4*1*k^3*E*b := by ring
      _ ≤ 4*j^3*k^3*E*b^3 := by
        have h1 : 1 ≤ j^3 := Nat.succ_le_of_lt (by positivity)
        have h2 : b ≤ b^3 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 3)
        gcongr
  · let d := min a c
    have aux : T*d ≤ 2*k^2*E := by
      apply Nat.le_of_mul_le_mul_right _ hb
      calc
        T*d*b = T*b*d := by ring
        _ ≤ T*b*v*d := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv)
        _ = k*a*d+c*d := by rw [← h,add_mul]
        _ ≤ k*a*c+c*a := Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
          (Nat.mul_le_mul_left _ (min_le_left _ _))
        _ = (k+1)*(c*a) := by ring
        _ ≤ 2*k*(k*(E*b)) := Nat.mul_le_mul (by omega) he'
        _ = _ := by ring
    by_contra! hn
    apply (not_le_of_gt hs)
    calc
      T^2 = T*T := by rw [sq]
      _ ≤ T*(2*j^3*b^3*d) := Nat.mul_le_mul_left _ hn
      _ = 2*j^3*b^3*(T*d) := by ring
      _ ≤ 2*j^3*b^3*(2*k^2*E) := Nat.mul_le_mul_left _ aux
      _ = 4*j^3*k^2*E*b^3 := by ring
      _ ≤ 4*j^3*k^3*E*b^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hk (by decide))))

end RieselBatch
#print axioms RieselBatch.second_digit_bounds
