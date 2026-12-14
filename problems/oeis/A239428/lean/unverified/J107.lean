import J106
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

theorem score_mass (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X) (hr : R ≤ X)
    (hw : H ≤ R) (hu : 0 < R) (hm : 2^130*M*H ≤ R)
    (hc : X ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^127*(scores f N H R X M).card := by
  have h : (cells N H 0).card*R*H ≤
      (scores f N H R X M).card*(3*R)+3*X*(M*H) := by
    apply (Nat.mul_le_mul_right _ (count_windows hf hn hx hr)).trans
    have he : 3*X=(Ioc 0 (3*X)).card := by simp
    rw [sum_mul]
    conv => rhs;rhs;lhs;rw [he]
    rw [← smul_eq_mul (Ioc 0 (3*X)).card,← sum_const,
      ← smul_eq_mul (scores f N H R X M).card,← sum_const,scores,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split
    · exact (covered_cap hf hw t).trans (Nat.le_add_right ..)
    · rename_i ht
      rw [zero_add]
      exact Nat.mul_le_mul_right _ (le_of_not_ge ht)
  apply le_of_mul_le_mul_right _ hu
  linarith only [h,Nat.mul_le_mul_right R hc,Nat.mul_le_mul_right X hm,Nat.zero_le (X*R)]

theorem lift_window (hf : Select f H N) (hn : 0 < N) (hx : 2*N ≤ X)
    (hx' : 0 < X) (ha : x ∈ long X R) (t : ℕ) :
    (covered f N H R t).card ≤ a (x+t) := by
  obtain ⟨hp,_,hg,_⟩ := enter_info hx' (mem_sdiff.mp ha).1
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hj,hl,hu⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂,h₃,_⟩ := enter_info hn (hf j hj).1
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),h₃,?_⟩
    rwa [show x+t-f j = x+(t-f j) by omega,stays hx' ha _ (by omega)]
  exact fun _ hi _ hj => hf.inj (mem_filter.mp hi).1 (mem_filter.mp hj).1

theorem push_scores {g : ℕ → ℕ} {W : ℕ} (hf : Select f W n)
    (hg : Select g H N) (hn : 0 < n) (hu : 2*n ≤ N) (hx : X ≤ N)
    (hv : 2*N+3*H ≤ 3*X) (hh : 0 < H) :
    (tall g N H k).card*(scores f n W (k^3) H M).card ≤
      (goodTotals X M).card*5 := by
  rw [← card_product]
  conv => rhs;rhs;rw [← card_range 5]
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (g p.1+p.2,(g p.1+p.2)/H+1-p.1))
  · rintro ⟨j,t⟩ h
    obtain ⟨hj,ht⟩ := mem_product.mp h
    obtain ⟨hj,hl⟩ := mem_filter.mp hj
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    have hs := hm.trans (lift_window hf hn hu (by omega) hl _)
    have he := mem_Ioc.mp ht
    have hd := (hg _ hj).2.2
    obtain ⟨ha,hb,_⟩ := enter_info (by omega) (hg _ hj).1
    dsimp only at he hd ha hb hs
    have h₀ : (g j+t)/H < j+4 := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [add_mul];omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp;omega),hs⟩,
      mem_range.mpr (by dsimp;omega)⟩
  · rintro ⟨j,t⟩ h ⟨i,u⟩ h' he
    have ha : (j-1)*H < g j := (hg _ (mem_filter.mp (mem_product.mp h).1).1).2.1
    have hb : (i-1)*H < g i := (hg _ (mem_filter.mp (mem_product.mp h').1).1).2.1
    have hl : j-1 ≤ (g j+t)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    have hr : i-1 ≤ (g i+u)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    simp only [Prod.mk.injEq] at he
    have ht := he.2
    rw [he.1] at hl ht
    have : i=j := by omega
    subst i
    exact Prod.ext rfl (by dsimp;omega)

end
end A239428.Thin
