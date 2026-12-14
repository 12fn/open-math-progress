import Tau
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem gauss_even (n : ℕ) : g 1 (2*n) ≤ g 1 n := by
  have hs : reps 1 (2*n) ⊆ act 1 1 1 '' reps 1 n := by
    rintro ⟨a,b⟩ h
    change a^2 + ↑(1:ℕ)*b^2 = ↑(2*n) at h
    push_cast at h
    rw [one_mul] at h
    have hp (t : ℤ) : t^2%2=t%2 := by
      rw [sq,Int.mul_emod]
      have : t%2=0 ∨ t%2=1 := by omega
      rcases this with ht|ht <;> rw [ht] <;> decide
    have := hp a
    have := hp b
    obtain ⟨u,hu⟩ : (2:ℤ) ∣ a+b := by omega
    obtain ⟨v,hv⟩ : (2:ℤ) ∣ b-a := by omega
    have ha : a = u-v := by omega
    have hb : b = u+v := by omega
    refine ⟨(u,v),?_,?_⟩
    · change u^2+↑(1:ℕ)*v^2=↑n
      rw [ha,hb] at h
      norm_num
      linarith
    · simp [act,ha,hb]
  have hi : Function.Injective (act 1 1 1) := act_inj (p:=2) (by decide) (by norm_num)
  have hc := Set.ncard_le_ncard hs ((reps_fin (by decide) _).image _)
  rwa [Set.ncard_image_of_injective _ hi] at hc

theorem gauss_bound (hn : 0<n) : (g 1 n : ℝ) ≤ 4*tau n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨d,rfl⟩ := he
      have h := ih d (by omega) (by omega)
      have ht : tau d ≤ tau (2*d) := Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_left ..)))
      exact (Nat.cast_le.mpr (gauss_even d)).trans (h.trans (by gcongr))
    have h := formula (.inl rfl) (show n%2=1 by omega)
    have hs : sigma 1 n ≤ n.divisors.card := by
      apply le_trans (b:=∑ _ ∈ n.divisors, (1:ℤ))
      · apply sum_le_sum; intro i _
        unfold chi; split <;> norm_num
      · simp
    unfold tau
    exact_mod_cast (show (g 1 n : ℤ) ≤ 4*n.divisors.card by simp at h; omega)

def box (H : ℕ) := range H ×ˢ range H
def normSq (z : ℕ × ℕ) := z.1^2+z.2^2

theorem gauss_card (H : ℕ) (hn : 0<n) :
    ((#{z ∈ box H | normSq z = n}):ℝ) ≤ 4*tau n := by
  apply le_trans _ (gauss_bound hn)
  apply Nat.cast_le.mpr
  let f (z : ℕ × ℕ) := ((z.1:ℤ),(z.2:ℤ))
  have hi : Function.Injective f := by
    intro z w h
    simpa [f,Prod.ext_iff] using h
  have hs : f '' ↑{z ∈ box H | normSq z=n} ⊆ reps 1 n := by
    rintro _ ⟨z,h,rfl⟩
    have he : z.1^2+z.2^2=n := (mem_filter.mp h).2
    simp [reps,quad,f,← he]
  have h := Set.ncard_le_ncard hs (reps_fin (by decide) _)
  rwa [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset] at h

theorem quad_avg (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, tau (x^2+y^2)^3 ≤
      4*(2*(H:ℝ)^2*har (2*H^2)^16) := by
  have ha : ∀ z ∈ box H, normSq z ∈ Icc 0 (2*H^2) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.zero_le _,by
      unfold normSq; rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left (mem_range.mp hx).le _)
        (Nat.pow_le_pow_left (mem_range.mp hy).le _)⟩
  have hh := tau_moment (2*H^2) (k:=4) (by decide)
  push_cast at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  have eq := sum_fiberwise_of_maps_to ha (fun z => tau (normSq z)^3)
  rw [box,sum_product] at eq
  change ∑ x ∈ range H, ∑ y ∈ range H, tau (normSq (x,y))^3 ≤ _
  rw [← eq]
  apply sum_le_sum
  intro i _
  have h : ∑ z ∈ box H with normSq z=i, tau (normSq z)^3 =
      ∑ _z ∈ box H with normSq _z=i, tau i^3 := by
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← show box H=range H ×ˢ range H from rfl,h,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp
  · exact (mul_le_mul_of_nonneg_right (gauss_card H hi)
      (pow_nonneg (tau_pos _) 3)).trans_eq (by ring)

end
end A262954.LogBound
