import R18
namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

def population (N : ℕ) := good N (3*N)
def targets (N : ℕ) :=
  (Ioc (2*N) (6*N)).filter fun n => N ≤ 4096*(order N)^4*a n

theorem enough :
    ∀ᶠ N : ℕ in atTop, N ≤ 8*(order N)^2*(enters N).card := by
  filter_upwards [enter_many,eventually_gt_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hm hn hk
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hh := Real.log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ ↑(2^(order N+1) : ℕ) by exact_mod_cast he.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add_one] at hh
  have hl : (1:ℝ) ≤ order N := by exact_mod_cast hk
  have hu : log N ≤ 2*(order N:ℝ) := by
    linarith only [hh,hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (order N:ℝ)+1 by positivity)]
  have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hu 2
  have hs : (N:ℝ) ≤ 8*(order N:ℝ)^2*(enters N).card := by
    linarith only [hm,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (enters N).card)]
  exact_mod_cast hs

theorem enters_sub (N : ℕ) : enters N ⊆ population N := by
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,by have := mem_Ioc.mp hx;omega⟩,hg⟩

def fiber (A : Finset ℕ) (n : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 + z.2 = n

theorem sum_pairs {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) :
    A.card^2 = ∑ n ∈ Ioc (2*N) (6*N), (fiber A n).card := by
  have ht : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ A) ↑(Ioc (2*N) (6*N)) := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    have h₁ := mem_Ioc.mp (mem_filter.mp (hs hx)).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (hs hy)).1
    change x+y ∈ Ioc (2*N) (6*N)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [sq,← card_product,card_eq_sum_card_fiberwise ht]
  rfl

theorem upper {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) (n : ℕ) :
    (fiber A n).card ≤ 2*a n := by
  apply le_trans _ (fiber_le N (3*N) n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,hs hy⟩,he⟩

theorem many_pairs {A : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : A ⊆ population N)
    (hc : N ≤ 16*(order N)^2*A.card) :
    A.card^2 ≤ 2*∑ n ∈ targets N, (fiber A n).card := by
  let B := 4096*(order N)^4
  have hb : 0 < B := by
    have ht : 0 < order N := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hc
      simp at hc
      omega
    unfold B
    positivity
  let I := Ioc (2*N) (6*N)
  have hu : B*A.card^2 ≤ B*(∑ n ∈ targets N, (fiber A n).card)+4*N*(2*N) := by
    rw [sum_pairs hs,mul_sum,targets,sum_filter,mul_sum]
    have hl : (I.card:ℕ)=4*N := by rw [Nat.card_Ioc];omega
    have hx : 4*N*(2*N) = ∑ _ ∈ I, 2*N := by rw [sum_const,smul_eq_mul,hl]
    rw [hx,← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split
    · omega
    · rename_i h
      have hm := Nat.mul_le_mul_left B (upper hs n)
      rw [mul_zero,zero_add]
      change ¬ N ≤ B*a n at h
      linarith
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold B at *
  have hh := Nat.pow_le_pow_left hc 2
  linarith only [hu,hh]
end A239428.Frequency
