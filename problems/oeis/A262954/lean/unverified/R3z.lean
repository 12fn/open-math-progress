import R3y
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def modulus (d : Finset ℕ) := ∏ p ∈ d, p

theorem mod_pos (h : d ⊆ primes N) : 0 < modulus d :=
  prod_pos fun _ hp => (mem_primes.mp (h hp)).1.pos

theorem mod_mono (he : e ⊆ primes N) (h : d ⊆ e) : modulus d ≤ modulus e :=
  Nat.le_of_dvd (mod_pos he) (prod_dvd_prod_of_subset _ _ _ h)

def RowsOn (H m : ℕ) (f : ℕ → ℝ) (T : ℝ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Coprime m) ∧ ∀ s ⊆ S, Rows H (modulus s*m) f T

theorem RowsOn.down (h : RowsOn H m f T (insert p S)) :
    RowsOn H m f T S :=
  ⟨fun q hq => h.1 q (mem_insert_of_mem hq),fun s hs => h.2 s (hs.trans (subset_insert ..))⟩

theorem RowsOn.extend (h : RowsOn H m f T (insert p S)) (hs : S ⊆ primes N)
    (hp : p ∈ primes N) (ha : p ∉ S) : RowsOn H (p*m) f T S := by
  refine ⟨fun q hq => (coprime_set hs hp ha q hq).mul_right (h.down.1 q hq),?_⟩
  intro s ht
  have hl : p ∉ s := fun h => ha (ht h)
  have he := h.2 (insert p s) (insert_subset_insert p ht)
  rwa [modulus,prod_insert hl,mul_comm p,mul_assoc] at he

def price (d e : Finset ℕ) := (2:ℝ)^d.card * 2^e.card * mass (d ∪ e)

theorem price_pos (hs : S ⊆ primes N) (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    0 < price d e := by
  have := mpos (N:=N) (s:=d ∪ e) (mem_powerset.mpr
    ((union_subset (mem_powerset.mp hd) (mem_powerset.mp he)).trans hs))
  unfold price; positivity

theorem price_comm (d e : Finset ℕ) : price d e = price e d := by
  rw [price,price,union_comm,mul_comm ((2:ℝ)^d.card)]

theorem price_left (hd : p ∉ d) (he : p ∉ e) :
    price (insert p d) e = 2*odds p*price d e := by
  have ha : p ∉ d ∪ e := by simp [hd,he]
  rw [price,price,card_insert_of_notMem hd,insert_union,mass,mass,prod_insert ha,pow_succ]
  ring

theorem price_both (hd : p ∉ d) (he : p ∉ e) :
    price (insert p d) (insert p e) = 4*odds p*price d e := by
  have ha : p ∉ d ∪ e := by simp [hd,he]
  have hi : insert p d ∪ insert p e = insert p (d ∪ e) := by ext; simp
  rw [price,price,card_insert_of_notMem hd,card_insert_of_notMem he,hi,
    mass,mass,prod_insert ha,pow_succ,pow_succ]
  ring


theorem rows_pair (n : ℕ) (ht : 0 ≤ T) (hs : S ⊆ primes N)
    (h : RowsOn H m f T S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    Rows H m (fun i => Yd n d (point n i) * Yd n e (point n i) * f i) (price d e*T) := by
  induction S using Finset.induction_on generalizing d e m with
  | empty =>
    simp at hd he
    subst d e
    simpa [Yd,price,mass,modulus] using h.2 ∅ (empty_subset _)
  | @insert p S ha ih =>
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hs
    have hm := h.1 p (mem_insert_self ..)
    have hb := h.extend hs hp ha
    have hn (t : Finset ℕ) (ht : t ∈ S.powerset) : p ∉ t :=
      fun h => ha (mem_powerset.mp ht h)
    simp only [powerset_insert,mem_union,mem_image] at hd he
    rcases hd with hd|⟨d,hd,rfl⟩ <;> rcases he with he|⟨e,he,rfl⟩
    · exact ih hs h.down hd he
    · rw [price_comm,price_left (hn e he) (hn d hd),mul_assoc (2*odds p)]
      simp only [mul_comm (Yd n d _),Yd_insert (hn e he)]
      simpa only [mul_assoc] using row_single hp hm
        (ih hs h.down he hd) (ih hs hb he hd) n
    · rw [price_left (hn d hd) (hn e he),mul_assoc (2*odds p)]
      simp only [Yd_insert (hn d hd)]
      simpa only [mul_assoc] using row_single hp hm
        (ih hs h.down hd he) (ih hs hb hd he) n
    · rw [price_both (hn d hd) (hn e he),mul_assoc (4*odds p)]
      have hi (x : ℕ) : Yd n (insert p d) x * Yd n (insert p e) x =
          Y n p x^2 * (Yd n d x * Yd n e x) := by
        rw [Yd_insert (hn d hd),Yd_insert (hn e he)]
        ring
      simp only [hi]
      simpa only [mul_assoc] using row_double hp hm
        (ih hs h.down hd he) (ih hs hb hd he) (mul_nonneg (price_pos hs hd he).le ht) n


theorem price_product (S : Finset ℕ) :
    (∑ d ∈ S.powerset, ∑ e ∈ S.powerset, price d e) =
    ∏ p ∈ S, (1+8*odds p) := by
  induction S using Finset.induction_on with
  | empty => simp [price,mass]
  | @insert p S hp ih =>
    rw [prod_insert hp,← ih,sum_powerset_insert hp,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e he => ?_
    have h₁ : p ∉ d := fun h => hp (mem_powerset.mp hd h)
    have h₂ : p ∉ e := fun h => hp (mem_powerset.mp he h)
    rw [price_comm d (insert p e),price_left h₂ h₁,price_comm e d,price_left h₁ h₂,
      price_both h₁ h₂]
    ring

theorem price_sum (N : ℕ) :
    (∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, price d e) ≤ B N ^ 8 := by
  rw [price_product,B_prod,← prod_pow]
  refine prod_le_prod (fun p hp => by linarith [odds_pos hp]) fun p hp => ?_
  simpa using one_add_mul_le_pow (show -2 ≤ odds p by linarith [odds_pos hp]) 8

theorem height_log (hd : d ⊆ primes N) : height d = Real.log (modulus d) := by
  rw [modulus,Nat.cast_prod,Real.log_prod (fun p hp =>
    by exact_mod_cast (mem_primes.mp (hd hp)).1.ne_zero)]
  rfl

theorem support_le (hn : 0 < N) (hd : d ∈ (primes N).powerset)
    (he : e ∈ (primes N).powerset) (h : W N d * W N e ≠ 0) :
    modulus (d ∪ e) ≤ N^7 := by
  have h₁ : height d ≤ U N := le_of_not_gt fun hx => h (by rw [W_zero hx,zero_mul])
  have h₂ : height e ≤ U N := le_of_not_gt fun hx => h (by rw [W_zero hx,mul_zero])
  have hs := mem_powerset.mp hd
  have ht := mem_powerset.mp he
  have hl : height (d ∪ e) ≤ 7*Real.log N := by
    have heq : height (d ∪ e) + height (d ∩ e) = height d + height e := sum_union_inter ..
    have hi := hpos (N:=N) (mem_powerset.mpr (show d ∩ e ⊆ primes N from inter_subset_left.trans hs))
    unfold U at h₁ h₂
    linarith only [heq,hi,h₁,h₂]
  have hu := union_subset hs ht
  have hv : Real.log (modulus (d ∪ e)) ≤ Real.log (N^7:ℕ) := by
    rw [← height_log hu,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact hl
  have hp : 0 < ((modulus (d ∪ e)):ℝ) := by exact_mod_cast mod_pos hu
  exact_mod_cast (Real.log_le_log_iff hp (by positivity)).mp hv

end
end SplitSieve

end A262954
