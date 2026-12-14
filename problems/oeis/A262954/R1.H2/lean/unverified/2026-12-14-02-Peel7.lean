import Seven
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}

def reducedSet (X : ℕ) := (roughSet 2 X).filter fun e => ¬7∣e

theorem odd_iff {d : ℕ} : Rough 2 d ↔ d%2=1 := by
  refine ⟨Straight.rough_odd le_rfl,fun hd p hp h => ?_⟩
  have h₂ := hp.two_le
  by_contra! hh
  have : p=2 := by omega
  subst p
  omega

theorem odd_mem : d ∈ roughSet 2 X ↔ 0<d ∧ d≤X ∧ d%2=1 := by
  rw [mem_rough,odd_iff]

theorem reduced_mem : d ∈ reducedSet X ↔ 0<d ∧ d≤X ∧ d%2=1 ∧ ¬7∣d := by
  rw [reducedSet,mem_filter,odd_mem]
  tauto

theorem odd_product (hd : d%2=1) (he : e%2=1) : (d*e)%2=1 := by
  rw [Nat.mul_mod,hd,he]

theorem seven_odd (k : ℕ) : 7^k%2=1 :=
  Nat.odd_iff.mp ((show Odd (7:ℕ) by decide).pow)

theorem peel_step (f : ℕ → ℝ) (hs : ∀ d, X<d → f d=0) :
    ∑ d ∈ roughSet 2 X,f d =
      (∑ d ∈ reducedSet X, f d) + ∑ d ∈ roughSet 2 X,f (7*d) := by
  have he : ∑ d ∈ roughSet 2 X with 7∣d,f d =
      ∑ d ∈ roughSet 2 X with 7*d≤X,f (7*d) := by
    symm
    apply sum_bij (fun d _ => 7*d)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      obtain ⟨hp,hu,ho⟩ := odd_mem.mp hd
      exact mem_filter.mpr ⟨odd_mem.mpr ⟨by omega,hl,odd_product (by decide) ho⟩,dvd_mul_right ..⟩
    · intro d hd e he h
      omega
    · intro d hd
      obtain ⟨ha,e,rfl⟩ := mem_filter.mp hd
      obtain ⟨hp,hu,ho⟩ := odd_mem.mp ha
      exact ⟨e,mem_filter.mpr ⟨odd_mem.mpr ⟨by omega,by omega,by omega⟩,hu⟩,rfl⟩
    · intro d _;rfl
  rw [← sum_filter_add_sum_filter_not (roughSet 2 X) (fun d => 7∣d) f,he,add_comm]
  congr 1
  exact sum_subset (filter_subset ..) fun d hd h => hs _ (lt_of_not_ge
    (fun hh => h (mem_filter.mpr ⟨hd,hh⟩)))

theorem peel_all (f : ℕ → ℝ) (hs : ∀ d, X<d → f d=0) (hk : X<7^k) :
    (∑ d ∈ roughSet 2 X,f d) = ∑ e ∈ reducedSet X, ∑ j ∈ range k,f (7^j*e) := by
  induction k generalizing f X with
  | zero =>
    have hh : X=0 := by simpa using hk
    simp [hh,roughSet]
  | succ k ih =>
    have hd : X/7 < 7^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at hk
    rw [peel_step f hs]
    have ht : (∑ d ∈ roughSet 2 X,f (7*d)) =
        ∑ d ∈ roughSet 2 (X/7),f (7*d) := by
      symm
      apply sum_subset
      · intro d h
        obtain ⟨hp,hl,ho⟩ := odd_mem.mp h
        exact odd_mem.mpr ⟨hp,by omega,ho⟩
      · intro d h hh
        obtain ⟨hp,hl,ho⟩ := odd_mem.mp h
        exact hs _ (by rw [odd_mem] at hh;omega)
    rw [ht,ih (fun d => f (7*d)) (fun d h => hs _ (by omega)) hd]
    simp_rw [sum_range_succ' (n:=k),pow_zero,one_mul,pow_succ',mul_assoc]
    rw [sum_add_distrib,add_comm]
    congr 1
    apply sum_subset
    · intro d h
      obtain ⟨hp,hl,ho,hv⟩ := reduced_mem.mp h
      exact reduced_mem.mpr ⟨hp,by omega,ho,hv⟩
    · intro d h hh
      obtain ⟨hp,hl,ho,hv⟩ := reduced_mem.mp h
      rw [reduced_mem] at hh
      apply sum_eq_zero
      intro j hj
      apply hs
      have ha : d≤7^j*d := Nat.le_mul_of_pos_left _ (by positivity)
      omega

end
end A262954.Wide
