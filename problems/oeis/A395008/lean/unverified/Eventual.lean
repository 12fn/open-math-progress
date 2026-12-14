
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
theorem tail_scaling_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ K : ℕ, 0 < K ∧ Record K ∧ ∀ k, 4*K ≤ k →
      (Record k ↔ ∃ m, K ≤ m ∧ Record m ∧ k=4*m) := by
  let t := B
  have ht : B < (4:ℕ)^t := Nat.lt_pow_self (by decide : 1 < (4:ℕ))
  let K := 4^t
  have hK : 0 < K := by positivity
  have hBK : B<K := ht
  have hbase : ∀ i, i≤B → width i < width K := by
    intro i hi
    have hs := width_sq_le i
    have hKsq : (width K)^2=K := by
      dsimp [K]
      rw [width_power_four]
      rw [← pow_mul,show t*2=2*t by omega,pow_mul]
      norm_num
    nlinarith
  refine ⟨K,hK,power_four_record t,?_⟩
  intro k hk
  constructor
  · intro hr
    have hd : 4∣k := by
      by_contra hd
      exact hfree k (by omega) hd hr
    obtain ⟨m,rfl⟩ := hd
    exact ⟨m,by omega,record_four_imp_record m (by omega) hr,rfl⟩
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have hKm : width K ≤ width m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hl K hK hlt)
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i≤B
      · have hb := hbase i hsmall
        omega
      by_cases hdiv : 4∣i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have hh := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have hh := ih j hjr hj (by omega)
        omega



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
open Finset
theorem count_tail_scaled {p : ℕ → Prop} [DecidablePred p]
    (K : ℕ) (h : ∀ k, 4*K ≤ k → (p k ↔ ∃ j, K ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : K ≤ m) :
    Nat.count p (4 * m) + Nat.count p K = Nat.count p m + Nat.count p (4*K) := by
  let mid := (range m).filter fun j => K ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range (4*K)).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < (4*K)
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range K).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range (4*K)).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range K).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p (4*K) + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p K + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega


theorem eventual_period_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ h N : ℕ, 0 < h ∧ ∀ n, N ≤ n → a (n+h)=4*a n := by
  obtain ⟨K,hK,hrK,hscale⟩ := tail_scaling_from_finite_cores hfree
  let p : ℕ → Prop := fun k => k∈recordsThrough k
  letI : DecidablePred p := fun k => inferInstanceAs (Decidable (k∈recordsThrough k))
  have hstrict : Nat.count p K < Nat.count p (4*K) :=
    Nat.count_strict_mono hrK (by omega)
  let h := Nat.count p (4*K)-Nat.count p K
  refine ⟨h,Nat.count p K+1,by dsimp [h]; omega,?_⟩
  intro n hn
  let m := Nat.nth p (n-1)
  have hm : p m := Nat.nth_mem_of_infinite infinitely_many_records _
  have hcm : Nat.count p m=n-1 := Nat.count_nth_of_infinite infinitely_many_records _
  have hKm : K ≤ m := by
    by_contra! hsmall
    have hs := Nat.count_strict_mono hm hsmall
    rw [hcm] at hs
    omega
  have h4m : p (4*m) := (hscale (4*m) (by omega)).mpr ⟨m,hKm,hm,rfl⟩
  have hcount := count_tail_scaled (p:=p) K hscale m hKm
  rw [hcm] at hcount
  have hindex : Nat.count p (4*m)=n+h-1 := by dsimp [h]; omega
  have hi := Nat.nth_count (p:=p) h4m
  rw [hindex] at hi
  change Nat.nth p (n+h-1)=4*Nat.nth p (n-1)
  exact hi

end ThreeSquareSpread
