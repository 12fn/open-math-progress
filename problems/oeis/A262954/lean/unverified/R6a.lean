import salvage
open OMA.S_oeis_a262954
namespace A262954
namespace Full
open Finset DivSum LastPair
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z X Y Z M N U V s t L : ℕ} {S T : Finset ℕ}

theorem twice_image (m : ℕ) : reps 2 (2*m) = act 2 0 1 '' reps 2 m := by
  ext ⟨u,v⟩
  constructor
  · intro h
    change u^2+(2:ℕ)*v^2 = (↑(2*m:ℕ):ℤ) at h
    push_cast at h
    obtain ⟨w,hw⟩ := (Int.even_pow.mp (show Even (u^2) from Int.even_iff.mpr (by omega))).1
    subst u
    refine ⟨(v,-w),?_,?_⟩
    · change v^2+(2:ℕ)*(-w)^2 = (m:ℤ)
      push_cast
      linarith
    · simp [act];ring
  · rintro ⟨a,ha,e⟩
    change quad 2 a = (m:ℤ) at ha
    rw [← e]
    change quad 2 (act 2 0 1 a) = (↑(2*m:ℕ):ℤ)
    rw [quad_act,ha];norm_num

theorem twice_g (m : ℕ) : g 2 (2*m) = g 2 m := by
  rw [g,g,twice_image,Set.ncard_image_of_injective _ (act_inj (by decide : 0 < 2)
    (by norm_num : (0:ℤ)^2 + (2:ℕ)*(1:ℤ)^2 = (↑(2:ℕ):ℤ)))]

theorem g_le (hn : 0 < n) : g 2 n ≤ 2*n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%2=1
    · have ht : sigma 2 n ≤ n.divisors.card := by
        calc
          _ ≤ ∑ _ ∈ n.divisors, (1:ℤ) := sum_le_sum fun d _ => by unfold chi; split <;> norm_num
          _ = _ := by simp
      have := twice_sigma h
      omega
    obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : n%2=0)
    rw [twice_g]
    exact (ih m (by omega) (by omega)).trans (Nat.mul_le_mul_left 2
      (card_le_card (Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_left m 2))))


def skipped (n : ℕ) (S : Finset ℕ) := {x ∈ S | x^4 < n ∧ ∃ t, n-x^4 = 8*t^2}

theorem skipped_cost (n : ℕ) (S : Finset ℕ) : 2*(skipped n S).card ≤ g 2 n := by
  have ex (x : ℕ) (hx : x ∈ skipped n S) : ∃ t : ℕ, 0 < t ∧ n = x^4+8*t^2 := by
    obtain ⟨_,hl,t,he⟩ := mem_filter.mp hx
    refine ⟨t,Nat.pos_of_ne_zero ?_,by omega⟩
    rintro rfl
    norm_num at he
    omega
  choose! t ht he using ex
  let f : Bool × ℕ → Pt := fun z => ((z.2:ℤ)^2, if z.1 then 2*t z.2 else -2*t z.2)
  let T := (univ : Finset Bool) ×ˢ skipped n S
  have hf : ∀ a ∈ (T : Set (Bool × ℕ)), f a ∈ reps 2 n := by
    rintro ⟨c,x⟩ ha
    have hx : x ∈ skipped n S := (mem_product.mp ha).2
    have hh : (n:ℤ) = x^4+8*(t x:ℤ)^2 := by exact_mod_cast he x hx
    change quad 2 (f (c,x)) = (n:ℤ)
    cases c <;> simp [f,quad,hh] <;> ring
  have hin : Set.InjOn f T := by
    rintro ⟨c,x⟩ hx ⟨b,y⟩ hy h
    have h₁ : (x:ℤ)^2 = (y:ℤ)^2 := congrArg Prod.fst h
    have he' : x = y := Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast h₁)
    subst y
    have hp := ht x (mem_product.mp hx).2
    cases c <;> cases b <;> simp [f] at h ⊢ <;> omega
  have hh := Set.ncard_le_ncard_of_injOn f hf hin (reps_fin (by decide : 0 < 2) n)
  rw [Set.ncard_coe_finset,card_product] at hh
  simpa [g] using hh

theorem skipped_bound (hn : 0 < n) (S : Finset ℕ) :
    (skipped n S).card ≤ n.divisors.card := by
  have := skipped_cost n S
  have := g_le hn
  omega

theorem skipped_pow (hn : 0 < n) (S : Finset ℕ) (hk : 0 < k) :
    (skipped n S).card^k ≤ Mesh.tax k*n :=
  (Nat.pow_le_pow_left (skipped_bound hn S) k).trans (Mesh.tau_bound hk n)

end
end Full


end A262954
