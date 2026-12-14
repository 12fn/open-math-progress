import QuaternionCover
import QuaternionLarge
import SmallMultiplier
namespace QuaternionBalance

def smallCores : List ℕ := [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]

theorem exceptional_core_prime_lift (m : ℕ) (hm : m ∈ smallCores)
    (p : ℕ) (hp : p.Prime) (h2 : p≠2) (hg : 1258 < m*p^2) :
    ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ m*p^2=x^2+y^2+z^2 ∧
      148*(x-z)^2  ≤  81*(m*p^2) := by
  by_cases hsmall : p<62500
  · have hmA : m ∈ SmallMultiplier.cores := by simpa [smallCores,SmallMultiplier.cores] using hm
    obtain ⟨j,hj,hje⟩ := Array.mem_iff_getElem.mp hmA
    have hj18 : j<18 := by simpa [SmallMultiplier.cores] using hj
    have hget : SmallMultiplier.cores[j]! = m := by rw [getElem!_pos SmallMultiplier.cores j hj,hje]
    have hg' : 1258<SmallMultiplier.cores[j]!*p^2 := by rw [hget]; exact hg
    obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := SmallMultiplier.narrow_small_prime ⟨j,hj18⟩ hp h2 hsmall hg'
    change x^2+y^2+z^2=SmallMultiplier.cores[j]!*p^2 at he
    change 148*(x-z)^2  ≤  81*(SmallMultiplier.cores[j]!*p^2) at hw
    rw [hget] at he hw
    exact ⟨x,y,z,hzy,hyx,he.symm,hw⟩
  · have h4 : ¬4 ∣ m := by simp [smallCores] at hm; omega
    have h8 : m%8≠7 := by simp [smallCores] at hm; omega
    have hr := ThreeSquares.primitive h4 h8
    exact large_odd_square_narrow normalized_balancing p m (by omega) (hp.odd_of_ne_two h2) hr

end QuaternionBalance
#print axioms QuaternionBalance.exceptional_core_prime_lift
