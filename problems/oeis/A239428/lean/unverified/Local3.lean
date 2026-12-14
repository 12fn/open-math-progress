import Local2
namespace A239428.Sift
open Nat hiding log
open Finset Real

def support (A : Finset ℕ) (p : ℕ) := A.image (· % p)
noncomputable def cost (T A : Finset ℕ) (p : ℕ) : ℝ :=
  v T p * (support A p).card / ((p:ℝ) - (support A p).card)
noncomputable def test (T A : Finset ℕ) (p i : ℕ) : ℝ :=
  if i ∈ support A p then v T p else -cost T A p

theorem cost_bounds {T A : Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
    (hh : if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    (support A p).card < p ∧ 0 ≤ cost T A p ∧ cost T A p ≤ 1 := by
  have hlt : (support A p).card < p := by split at hh <;> omega
  have he : 0 < (p:ℝ) - (support A p).card := sub_pos.mpr (by exact_mod_cast hlt)
  have hv := (v_bounds T hp).1
  unfold cost
  refine ⟨hlt,by positivity, (div_le_one he).mpr ?_⟩
  unfold v
  split <;> rename_i h
  · rw [if_pos h] at hh
    have h' : (2:ℝ)*(support A p).card ≤ p := by exact_mod_cast hh
    linarith
  · rw [if_neg h] at hh
    have h' : ((support A p).card:ℝ)+2 ≤ p := by exact_mod_cast hh
    have hh₅ : (5:ℝ) ≤ p := by exact_mod_cast hp
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem test_zero {T A : Finset ℕ} {p : ℕ} (hp : (support A p).card < p) :
    (∑ i ∈ range p, test T A p i) = 0 := by
  have hs : support A p ⊆ range p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hh : ∀ i, test T A p i =
      (if i ∈ support A p then v T p + cost T A p else 0) - cost T A p := by
    intro i
    unfold test
    split <;> ring
  simp_rw [hh]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hn : (0:ℝ) < p - ((support A p).card:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  unfold cost
  field_simp
  ring

theorem admissible {T A : Finset ℕ} {K Y : ℕ} (hk : 8 ≤ K)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    Tests T (primes K Y) (test T A) := by
  have hp : ∀ p ∈ primes K Y, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hb (p) (h : p ∈ primes K Y) (i : ℕ) :
      -1 ≤ test T A p i ∧ test T A p i ≤ v T p := by
    obtain ⟨_,hl,hu⟩ := cost_bounds (hp p h) (ha p h)
    have hv := (v_bounds T (hp p h)).1
    unfold test
    split <;> constructor <;> linarith
  have hz (p) (h : p ∈ primes K Y) := test_zero (T := T) (cost_bounds (hp p h) (ha p h)).1
  refine ⟨fun p h => (prime_info.mp h).1,fun p h => (v_bounds T (hp p h)).1,?_,hz,?_⟩
  · intro p h i _
    exact abs_le.mpr ⟨(hb p h i).1,(hb p h i).2.trans (v_bounds T (hp p h)).2⟩
  · intro p h
    calc
      _ ≤ ∑ i ∈ range p, ((v T p-1)*test T A p i + v T p) := by
        apply sum_le_sum
        intro i _
        obtain ⟨hl,hu⟩ := hb p h i
        nlinarith
      _ = _ := by rw [sum_add_distrib,← mul_sum,hz p h,sum_const,card_range,nsmul_eq_mul]; ring

noncomputable def gain (K : ℕ) (T : Finset ℕ) :=
  (3/2:ℝ)^T.card * ∏ p ∈ K.primesLE, euler p

theorem bound {T A : Finset ℕ} {K Y X : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hx : Y^40 ≤ X)
    (hs : A ⊆ range X)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    A.card * (gain K T * log Y ^ 2) ≤ 4*X := by
  have hb := sieve_bound (admissible hk ha) (by omega : 1 ≤ Y) hx hs (by
    intro x h p _
    exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  unfold gain
  linarith only [hb,mul_le_mul_of_nonneg_left (retained hk hy ht hm)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift
