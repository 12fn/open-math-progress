import V10
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def first (n r : ℕ) := 16*r^48 ≤ n ∧ n < 16*(r+1)^48

theorem locate : ∃ Y J, ∀ n ≥ J, ∃ r, Ready Y r ∧ 100000 ≤ r ∧ Mesh.tax 50 ≤ r ∧
    first n r ∧ (2*r^12)^4 ≤ n ∧ 8*n+1 ≤ r^49 := by
  obtain ⟨Y,Z,h⟩ := Linear.eventual
  let L := 2^55+100000+Z+Mesh.tax 50
  refine ⟨Y,16*L^48,fun n hn => ?_⟩
  obtain ⟨r,hr,hl,hu⟩ := greedy_step (fun t => 16*t^48)
    (fun t => (Nat.le_self_pow (by decide : 48 ≠ 0) t).trans (by omega)) hn
  change 16*r^48 ≤ n at hl
  change n < 16*(r+1)^48 at hu
  clear hn
  unfold L at hr
  refine ⟨r,h r (by omega),by omega,by omega,⟨hl,hu⟩,?_,?_⟩
  · rw [mul_pow,← pow_mul];exact hl
  have h₀ : 8*n+1 ≤ 128*(2*r)^48 := by
    have ht := hu.trans_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) 48))
    omega
  rw [mul_pow,← mul_assoc] at h₀
  rw [pow_succ' r 48]
  exact h₀.trans (Nat.mul_le_mul_right _ (by omega))

def crowded (n r : ℕ) :=
    (Bare n r ∧ Excess n 1 r (core n (r^12))) ∨
    ∃ p ≤ r^3, Simple n p ∧ ∃ a m, Strip n r p a m ∧ Excess n p r (line a m (r^3))

theorem shorten : ∃ J, ∀ n ≥ J, ¬GoalAt n → ∃ r, first n r ∧
    (r^23)^48 ≤ n^23 ∧ (crowded n r ∨ Rare n r) := by
  obtain ⟨Y,J,h⟩ := locate
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨r,hy,hr,ht,h₀,hw,hm⟩ := h n hn
  refine ⟨r,h₀,?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ((show r^48 ≤ 16*r^48 by omega).trans h₀.1) 23
  by_cases hb : Bare n r
  · exact (hb.force hw hm hy hr ht hf).imp_left fun h => .inl ⟨hb,h⟩
  unfold Bare at hb
  push Not at hb
  obtain ⟨p,hp,hs⟩ := hb
  obtain ⟨a,m,g⟩ := hs.build (by omega) hp hw
  exact .inl (.inr ⟨p,hp,hs,a,m,g,g.force hw hm hy (by omega) hf⟩)

#print axioms shorten

end
end A262954.Shorten
