import Legendre
namespace QuaternionBalance

theorem sorted_three_squares {m : ℕ} (hr : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
    ∃ b c d : ℕ, d ≤ c ∧ c ≤ b ∧ m=b^2+c^2+d^2 := by
  obtain ⟨x,y,z,he⟩ := hr
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨z,y,x,hxy,hyz,by nlinarith only [he]⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨y,z,x,hxz,hzy,by nlinarith only [he]⟩
      · exact ⟨y,x,z,hzx,hxy,by nlinarith only [he]⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨z,x,y,hyx,hxz,by nlinarith only [he]⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨x,z,y,hyz,hzx,by nlinarith only [he]⟩
      · exact ⟨x,y,z,hzy,hyx,he⟩

theorem exists_long_quaternion (L : ℕ) (hL : 62500 ≤ L) (hodd : Odd L) :
    ∃ a b c d : ℕ, d ≤ c ∧ c ≤ b ∧ a^2+b^2+c^2+d^2=L ∧
      (23/25:ℝ)*Real.sqrt L ≤ a ∧ (a:ℝ) ≤ (116/125:ℝ)*Real.sqrt L := by
  have hL0 : 0 ≤ (L:ℝ) := by positivity
  have hs := Real.sqrt_nonneg (L:ℝ)
  have hs2 := Real.sq_sqrt hL0
  have hs250 : (250:ℝ) ≤ Real.sqrt L := by
    have hL' : (62500:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  let δ : ℕ := if L%4=1 then 0 else 1
  have hδ : δ=0 ∨ δ=1 := by dsimp [δ]; split <;> simp
  have hδ1 : (δ:ℝ) ≤ 1 := by rcases hδ with h | h <;> simp [h]
  let u : ℝ := ((23/25:ℝ)*Real.sqrt L-δ)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let a : ℕ := 2*Nat.ceil u+δ
  have hlo := Nat.le_ceil u
  have hhi := Nat.ceil_lt_add_one hu
  have hal : (23/25:ℝ)*Real.sqrt L ≤ a := by dsimp [a,u] at *; push_cast; linarith
  have hau : (a:ℝ) ≤ (116/125:ℝ)*Real.sqrt L := by dsimp [a,u] at *; push_cast; linarith
  have ha0 : 0 ≤ (a:ℝ) := by positivity
  have halt : (a:ℝ) < Real.sqrt L := by linarith
  have ha2 : a^2 < L := by
    have : (a:ℝ)^2 < (L:ℝ) := by nlinarith
    exact_mod_cast this
  have hLmod : L%4=1 ∨ L%4=3 := by have := Nat.odd_iff.mp hodd; omega
  have ha_mod : a%2=δ := by dsimp [a]; rcases hδ with h | h <;> omega
  have hrem : (L-a^2)%4=1 ∨ (L-a^2)%4=2 := by
    have ht : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
    have he := Nat.mod_add_div a 4
    rcases hLmod with hLmod | hLmod
    · have hδ0 : δ=0 := by simp [δ,hLmod]
      have hm : a^2%4=0 := by
        rcases ht with ht | ht | ht | ht <;> norm_num [Nat.pow_mod,ht] <;> omega
      omega
    · have hδ0 : δ=1 := by simp [δ,hLmod]
      have hm : a^2%4=1 := by
        rcases ht with ht | ht | ht | ht <;> norm_num [Nat.pow_mod,ht] <;> omega
      omega
  obtain ⟨b,c,d,hd,hc,he⟩ := sorted_three_squares
    (ThreeSquares.primitive (n:=L-a^2) (by omega) (by omega))
  refine ⟨a,b,c,d,hd,hc,?_,hal,hau⟩
  omega

end QuaternionBalance
