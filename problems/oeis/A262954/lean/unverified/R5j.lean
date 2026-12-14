import R5i
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
variable {r₁ r₂ E₁ E₂ : ℝ}

def dir (h : Bool) (t : ℝ) := if h then t else -t

theorem dir_sub (h : Bool) (x y : ℝ) : dir h (x-y) = dir h x + dir (!h) y := by
  cases h <;> simp [dir] <;> ring

theorem dir_sum (h : Bool) (S : Finset ℕ) (f : ℕ → ℝ) :
    dir h (∑ r ∈ S, f r) = ∑ r ∈ S, dir h (f r) := by
  cases h <;> simp [dir]

theorem dir_weight (h : Bool) (x y : ℝ) : dir h (x*y) = x*dir h y := by
  cases h <;> simp [dir]

structure Pattern where
  f : ℕ → ℕ → ℝ
  nn : ∀ p ∈ primes p, ∀ j < p, 0 ≤ f p j
  le : ∀ p ∈ primes p, ∀ j < p, f p j ≤ 1
  total : ∀ p ∈ primes p, ∑ j ∈ range p, f p j = 2

variable {F : Pattern}

theorem self_prime (hp : p ∈ primes N) : p ∈ primes p :=
  mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.1,le_rfl⟩

def pass (F : Pattern) (N x : ℕ) : ℝ := ∏ p ∈ primes N, (1-F.f p (x%p))

theorem pass_nn (F : Pattern) (N x : ℕ) : 0 ≤ pass F N x :=
  prod_nonneg fun p hp => sub_nonneg.mpr (F.le p (self_prime hp) _
    (Nat.mod_lt x (mem_primes.mp hp).1.pos))

def count (F : Pattern) (N a k H : ℕ) := ∑ i ∈ range H, pass F N (a+k*i)

def Control (h : Bool) (F : Pattern) (N : ℕ) (r E : ℝ) :=
  ∀ (a k H : ℕ), (∀ q ∈ primes N, q.Coprime k) →
    ∀ T : ℝ, 0 ≤ T → |(H:ℝ)-T| ≤ 2 →
      dir h (count F N a k H - T/B N) ≤ T*r+E

theorem count_nn (F : Pattern) (N a k H : ℕ) : 0 ≤ count F N a k H := by
  exact sum_nonneg fun _ _ => pass_nn ..

theorem Control.weaken (hh : Control h F N r₁ E₁) (hr : r₁ ≤ r₂) (he : E₁ ≤ E₂) :
    Control h F N r₂ E₂ := fun a k H hk T ht ht' =>
  (hh a k H hk T ht ht').trans (add_le_add (mul_le_mul_of_nonneg_left hr ht) he)

theorem Control.trivial (F : Pattern) (N : ℕ) (he : 0 ≤ E₁) : Control false F N (1/B N) E₁ := by
  intro a k H _ T _ _
  rw [dir,if_neg (by decide : ¬ false = true),← mul_div_assoc,mul_one]
  linarith only [count_nn F N a k H,he]

theorem Control.min (hh : Control h F N r₁ E₁) (hg : Control h F N r₂ E₁) :
    Control h F N (min r₁ r₂) E₁ := by
  rcases le_total r₁ r₂ with hr|hr
  · rwa [min_eq_left hr]
  rwa [min_eq_right hr]

theorem Control.same (hp : primes p = primes N) (hh : Control h F N r₁ E₁) :
    Control h F p r₁ E₁ := by
  simpa only [Control,count,pass,B,hp] using hh

theorem control_zero (h : Bool) (F : Pattern) : Control h F 0 0 2 := by
  intro a k H hk T ht ht'
  have hz : primes 0 = ∅ := by simp [primes]
  have hb : B 0 = 1 := by rw [B_prod,hz,prod_empty]
  cases h <;> simp only [count,pass,hz,prod_empty,
    sum_const,card_range,nsmul_eq_mul,mul_one,hb,div_one,dir,mul_zero,zero_add] <;>
    norm_num <;> linarith [(abs_le.mp ht').1,(abs_le.mp ht').2]

theorem length_round (hp : p ∈ primes p) (ht : |(H:ℝ)-t| ≤ 2) :
    |(len p H j:ℝ) - t/p| ≤ 2 := by
  have h₁ : (2:ℝ) ≤ p := by exact_mod_cast (mem_primes.mp hp).1.two_le
  have h₂ : |(H:ℝ)/p-t/p| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < p),
      div_le_iff₀ (by linarith : (0:ℝ) < p),one_mul]
    exact ht.trans h₁
  exact (abs_sub_le _ ((H:ℝ)/p) _).trans (by
    linarith only [len_real (H:=H) (r:=j) (mem_primes.mp hp).1.pos,h₂])


theorem primes_hit (hp : N+1 ∈ primes (N+1)) :
    primes (N+1) = insert (N+1) (primes N) := by
  ext p
  simp only [mem_insert,mem_primes]
  obtain ⟨ha,hb,_⟩ := mem_primes.mp hp
  grind

theorem primes_none (hp : N+1 ∉ primes (N+1)) : primes (N+1) = primes N := by
  exact Subset.antisymm (fun p h => mem_primes.mpr
    ⟨(mem_primes.mp h).1,(mem_primes.mp h).2.1,
      by have := (mem_primes.mp h).2.2; by_contra! hl; have he : p = N+1 := by omega
         subst p; exact hp h⟩)
    (primes_mono (Nat.le_succ _))

theorem before (hp : p ∈ primes p) (hn : N < p) (hq : q ∈ primes N) :
    q.Coprime p :=
  (Nat.coprime_primes (mem_primes.mp hq).1 (mem_primes.mp hp).1).mpr
    ((mem_primes.mp hq).2.2.trans_lt hn).ne

theorem B_hit (hp : N+1 ∈ primes (N+1)) :
    B (N+1) = (1+odds (N+1))*B N := by
  have he : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  rw [B_prod,primes_hit hp,prod_insert he,B_prod]

theorem B_skip (hp : N+1 ∉ primes (N+1)) : B (N+1) = B N := by
  rw [B_prod,primes_none hp,B_prod]

theorem B_succ (N : ℕ) : B N ≤ B (N+1) := by
  by_cases hp : N+1 ∈ primes (N+1)
  · rw [B_hit hp]
    exact le_mul_of_one_le_left (B_pos _).le (by linarith [odds_pos hp])
  exact (B_skip hp).ge

theorem invB_hit (hp : N+1 ∈ primes (N+1)) :
    (B (N+1))⁻¹ = (1-g (N+1)) * (B N)⁻¹ := by
  rw [B_hit hp,mul_inv]
  have he : (1+odds (N+1))⁻¹ = 1-g (N+1) := by
    apply inv_eq_of_mul_eq_one_right
    linarith only [g_mul_odds hp]
  rw [he]

def removed (F : Pattern) (N p a k H r : ℕ) :=
  ∑ i ∈ range H with (a+k*i)%p=r, pass F N (a+k*i)


theorem count_hit (hp : N+1 ∈ primes (N+1)) (F : Pattern) (a k H : ℕ) :
    count F (N+1) a k H = count F N a k H -
      ∑ r ∈ range (N+1), F.f (N+1) r * removed F N (N+1) a k H r := by
  simp only [removed,sum_filter,mul_sum]
  rw [sum_comm]
  unfold count
  rw [← sum_sub_distrib]
  have hn : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_range,Nat.mod_lt _ (Nat.succ_pos N),if_true,
    pass,primes_hit hp,prod_insert hn]
  ring

theorem delta_hit (hp : N+1 ∈ primes (N+1)) (F : Pattern) (a k H : ℕ) (t : ℝ) :
    count F (N+1) a k H - t/B (N+1) =
      count F N a k H - t/B N - ∑ r ∈ range (N+1), F.f (N+1) r *
        (removed F N (N+1) a k H r - t/((N+1:ℕ):ℝ)/B N) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,F.total _ hp]
  rw [count_hit hp,div_eq_mul_inv t (B (N+1)),invB_hit hp,g]
  ring

end
end Linear



end A262954
