import ShortCore
namespace A239428.Gaps
open OMA.S_oeis_a239428 Nat Filter Finset

theorem tot_mul_le (d : ℕ) : ∀ a : ℕ, totient (d*a) ≤ d * totient a := by
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro a
    by_cases h : p ∣ a
    · exact (totient_mul_of_prime_of_dvd hp h).le
    · rw [totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul m n hm hn =>
    intro a
    rw [mul_assoc, mul_assoc]
    exact (hm _).trans (Nat.mul_le_mul_left _ (hn a))

theorem small_totient (C : ℕ) : ∃ A : ℕ, 0 < A ∧ C * A.totient ≤ A := by
  obtain ⟨M,hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (C : ℝ))).exists
  let A := M.factorial
  have ha : 0 < A := Nat.factorial_pos _
  refine ⟨A,ha,?_⟩
  have h : (C : ℝ) * A.totient ≤ A := calc
    _ ≤ (∑ i ∈ range M, 1 / ((i : ℝ)+1)) * A.totient :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ ≤ ∑ i ∈ range M, (↑(totient (A/(i+1))) : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hd : i+1 ∣ A := dvd_factorial (by omega) (mem_range.mp hi)
      have hh := tot_mul_le (i+1) (A/(i+1))
      rw [Nat.mul_div_cancel' hd] at hh
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hh
    _ = ∑ i ∈ Icc 1 M, (↑(totient (A/i)) : ℝ) := by
      apply sum_bij (fun i _ => i+1)
      · intro i hi; exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
      · intro i _ j _ hij; omega
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
      · intro i hi; rfl
    _ ≤ ∑ i ∈ A.divisors, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact Nat.mem_divisors.mpr ⟨dvd_factorial hl hu, ha.ne'⟩
      · intros; positivity
    _ = A := by rw [← Nat.cast_sum, Nat.sum_div_divisors, sum_totient]
  exact_mod_cast h

theorem short_rise {r A C n k : ℕ} (ha : 0 < A) (hn : A ≤ 2*(n-k))
    (hφ : 4*C*A.totient ≤ A) (hr : 2*A.totient ≤ r) (hk : k ≤ C*r)
    (hkn : k ≤ n) : intervalCount n ≤ intervalCount (n-k) + r := by
  have hp := primeCounting_add_le ha.ne' hn (2*k)
  rw [show 2*(n-k)+2*k=2*n by omega] at hp
  have hs : A.totient * (2*k/A+1) ≤ r := by
    have h₁ := Nat.mul_le_mul_left A.totient (Nat.mul_div_le (2*k) A)
    have h₂ := Nat.mul_le_mul_left (2*A.totient) hk
    have h₃ := Nat.mul_le_mul_right r hφ
    have h₄ := Nat.mul_le_mul_left A hr
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [h₁,h₂,h₃,h₄]
  have hm := monotone_primeCounting (Nat.sub_le n k)
  unfold intervalCount
  omega

/-- A restriction on the size of the smaller summand which would suffice for
    the eventual version of Legendre's conjecture. -/
theorem small_witness_implies_prime_between_squares (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C * (intervalCount n).sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨A,hA,hφ⟩ := small_totient (4*C)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop A,
    eventually_ge_atTop (2*A.totient), eventually_gt_atTop 0] with r hn ha hr hr0
  obtain ⟨n,hsize,he,hfirst⟩ := first_hit (r^2 + 2*r)
  obtain ⟨k,hk,hsmall⟩ := hN n (by omega)
  obtain ⟨hm,_,hp⟩ := mem_filter.mp hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hm
  have hs : (intervalCount n).sqrt ≤ r := by
    have := Nat.sqrt_le (intervalCount n)
    nlinarith
  have hu := hsmall.trans (Nat.mul_le_mul_left C hs)
  have hf := hfirst (n-k) (by omega)
  have hl := short_rise hA (by omega : A ≤ 2*(n-k)) hφ hr hu (by omega)
  exact ⟨intervalCount (n-k),hp,by omega,by nlinarith⟩
end A239428.Gaps
namespace A239428.Residues
open OMA.S_oeis_a239428 Nat Finset

def bucket (S : Finset ℕ) (q a : ℕ) := S.filter fun x => x%q=a
def popular (S : Finset ℕ) (q a : ℕ) : Prop := S.card ≤ 4*q*(bucket S q a).card

instance (S : Finset ℕ) (q a : ℕ) : Decidable (popular S q a) := by
  unfold popular
  infer_instance

def back (q r a : ℕ) := (r+q-a)%q

theorem back_add {q r a : ℕ} (hr : r < q) (ha : a < q) :
    (a + back q r a)%q = r := by
  rw [back, Nat.add_mod_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem back_back {q r a : ℕ} (hr : r < q) (ha : a < q) :
    back q r (back q r a) = a := by
  have hb := Nat.mod_lt (r+q-a) (show 0 < q by omega)
  have h₁ := back_add hr (show back q r a < q from hb)
  have h₂ := back_add hr ha
  rw [add_comm a] at h₂
  have hh : back q r a + back q r (back q r a) ≡ back q r a + a [MOD q] :=
    h₁.trans h₂.symm
  exact (Nat.ModEq.add_left_cancel' _ hh).eq_of_lt_of_lt (Nat.mod_lt _ (by omega)) ha

def indicator (S : Finset ℕ) (q a : ℕ) : ℤ := if popular S q a then 1 else 0

def weight (S : Finset ℕ) (q r a : ℕ) : ℤ :=
  indicator S q a - indicator S q (back q r a)

theorem weight_bound (S : Finset ℕ) (q r a : ℕ) :
    -1 ≤ weight S q r a ∧ weight S q r a ≤ 1 := by
  unfold weight indicator
  split_ifs <;> omega

theorem weight_zero (S : Finset ℕ) {q r : ℕ} (hr : r < q) :
    ∑ a ∈ range q, weight S q r a = 0 := by
  simp only [weight, sum_sub_distrib, sub_eq_zero]
  refine sum_bij' (fun a _ => back q r a) (fun a _ => back q r a)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun _ h => back_back hr (mem_range.mp h))
    (fun _ h => back_back hr (mem_range.mp h)) ?_
  intro a ha
  rw [back_back hr (mem_range.mp ha)]

theorem unpopular_bound (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    4 * (S.filter fun x => ¬popular S q (x%q)).card ≤ S.card := by
  let U := (range q).filter fun a => ¬popular S q a
  have he : (S.filter fun x => ¬popular S q (x%q)).card =
      ∑ a ∈ U, (bucket S q a).card := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr (fun x _ => by simp [U,Nat.mod_lt x hq])
  rw [he]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ∑ a ∈ U, 4*q*(bucket S q a).card := by rw [← mul_sum]; ring
    _ ≤ ∑ _a ∈ U, S.card := by
      apply sum_le_sum
      intro a ha
      exact (lt_of_not_ge (mem_filter.mp ha).2).le
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_range _))

def misses (S : Finset ℕ) (q r : ℕ) : Prop :=
  ∀ a < q, popular S q a → ¬popular S q (back q r a)

theorem weight_large {S : Finset ℕ} {q r : ℕ} (hq : 0 < q) (h : misses S q r) :
    (S.card:ℤ) ≤ 2 * ∑ x ∈ S, weight S q r (x%q) := by
  have ht : (∑ x ∈ S, ((1:ℤ) - 2*(if ¬popular S q (x%q) then 1 else 0))) ≤
      ∑ x ∈ S, weight S q r (x%q) := by
    apply sum_le_sum
    intro x _
    by_cases hx : popular S q (x%q)
    · simp [weight,indicator,hx,h _ (Nat.mod_lt _ hq) hx]
    · simpa [hx] using (weight_bound S q r (x%q)).1
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] at ht
  have hu := unpopular_bound S hq
  omega

theorem crt_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {f g : ℕ → ℤ} (hf : ∑ a ∈ range p, f a = 0) :
    ∑ x ∈ range (p*q), f (x%p) * g (x%q) = 0 := by
  have he : (∑ z ∈ range p ×ˢ range q, f z.1 * g z.2) = 0 := by
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul, hf, zero_mul]
  rw [← he]
  apply sum_bij (fun x _ => (x%p,x%q))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  · intro x hx y hy he
    have hh : x ≡ y [MOD p*q] := (modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hh.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    let z := Nat.chineseRemainder hc a b
    have h₁ : z.val%p=a%p := z.property.1
    have h₂ : z.val%q=b%q := z.property.2
    refine ⟨z.val%(p*q),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    simp only [mod_mod_of_dvd _ (dvd_mul_right p q), mod_mod_of_dvd _ (dvd_mul_left q p),
      h₁,h₂,Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)]
  · exact fun _ _ => rfl

theorem period_bound {d : ℕ} (hd : 0 < d) (f : ℕ → ℤ)
    (hz : ∑ i ∈ range d, f i = 0) (hs : ∀ i, f (d+i) = f i) (hf : ∀ i, f i ≤ 1) :
    ∀ n, ∑ i ∈ range n, f i ≤ (d : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h := sum_le_card_nsmul (range n) f 1 (fun i _ => hf i)
      rw [card_range, nsmul_eq_mul, mul_one] at h
      exact h.trans (by exact_mod_cast hn.le)
    · rw [← Nat.add_sub_of_le hn, sum_range_add, hz, zero_add]
      simp only [hs]
      exact ih (n-d) (by omega)

theorem pair_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {f g : ℕ → ℤ} (hf : ∑ a ∈ range p, f a = 0)
    (hf' : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (hg' : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (n : ℕ) :
    ∑ x ∈ range n, f (x%p) * g (x%q) ≤ (↑(p*q : ℕ) : ℤ) := by
  apply period_bound (by positivity) _ (crt_zero hp hq hc hf)
  · intro i
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod_left]
  · intro i
    have ha := hf' (i%p)
    have hb := hg' (i%q)
    nlinarith

theorem energy {Q : Finset ℕ} {B N : ℕ} {w : ℕ → ℕ → ℤ}
    (hd : ∀ q ∈ Q, ∀ x, -1 ≤ w q x ∧ w q x ≤ 1)
    (ho : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p →
      (∑ x ∈ range N, w q x * w p x) ≤ (B:ℤ)^2) :
    (∑ x ∈ range N, (∑ q ∈ Q, w q x)^2) ≤
      Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2) := by
  calc
    _ = ∑ q ∈ Q, ∑ p ∈ Q, ∑ x ∈ range N, w q x * w p x := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ q ∈ Q, ∑ p ∈ Q, ((if q = p then (N:ℤ) else 0) + (B:ℤ)^2) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro p hp
      by_cases he : q = p
      · subst p
        rw [if_pos rfl]
        have hh : (∑ x ∈ range N, w q x * w q x) ≤ ∑ _x ∈ range N, (1:ℤ) := by
          apply sum_le_sum
          intro x _
          have ht := hd q hq x
          nlinarith
        simpa using hh.trans (le_add_of_nonneg_right (sq_nonneg (B:ℤ)))
      · rw [if_neg he,zero_add]
        exact ho _ hq _ hp he
    _ = _ := by
      trans ∑ _q ∈ Q, ((N:ℤ)+Q.card*(B:ℤ)^2)
      · apply sum_congr rfl
        intro q hq
        simp [sum_add_distrib,hq]
      · simp

theorem cs_bound {S Q : Finset ℕ} {B N : ℕ} {w : ℕ → ℕ → ℤ}
    (hS : S ⊆ range N)
    (hl : ∀ q ∈ Q, (S.card:ℤ) ≤ 2*∑ x ∈ S, w q x)
    (he : (∑ x ∈ range N, (∑ q ∈ Q, w q x)^2) ≤
      Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2)) :
    (Q.card*S.card)^2 ≤ 4*S.card*(Q.card*(N+Q.card*B^2)) := by
  let W := fun x => ∑ q ∈ Q, w q x
  have ht : (Q.card:ℤ)*S.card ≤ 2*∑ x ∈ S, W x := by
    have hh := sum_le_sum hl
    rw [sum_const, nsmul_eq_mul, ← mul_sum,sum_comm] at hh
    exact hh
  have hr : (∑ x ∈ S, W x)^2 ≤ (S.card:ℤ)* ∑ x ∈ S, W x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) W
  have he' : (∑ x ∈ S, W x^2) ≤ Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2) :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans he
  have hh : ((Q.card:ℤ)*S.card)^2 ≤ 4*S.card*(Q.card*((N:ℤ)+Q.card*(B:ℤ)^2)) := by
    have ha := pow_le_pow_left₀ (by positivity) ht 2
    nlinarith only [ha,hr,mul_le_mul_of_nonneg_left he' (Int.natCast_nonneg S.card)]
  exact_mod_cast hh

theorem few_missing {S Q : Finset ℕ} {B N : ℕ}
    (hS : S ⊆ range N) (hB : 8 * B^2 ≤ S.card)
    (hq : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, misses S q r)
    (hc : (Q : Set ℕ).Pairwise Nat.Coprime) :
    Q.card * S.card ≤ 8*N := by
  have hx : ∀ q, ∃ r, q ∈ Q → r < q ∧ misses S q r := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨r,hr,hm⟩ := (hq q h).2
      exact ⟨r,fun _ => ⟨hr,hm⟩⟩
    · exact ⟨0, by tauto⟩
  choose r hr using hx
  let w := fun q x => weight S q (r q) (x%q)
  have hd : ∀ q ∈ Q, ∀ x, -1 ≤ w q x ∧ w q x ≤ 1 :=
    fun _ _ _ => weight_bound .. 
  have ho : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p →
      (∑ x ∈ range N, w q x * w p x) ≤ (B:ℤ)^2 := by
    intro q hq' p hp he
    have hrq := (hr q hq').1
    have hrp := (hr p hp).1
    refine (pair_bound (show 0 < q by omega) (show 0 < p by omega) (hc hq' hp he)
      (weight_zero S hrq) (weight_bound S q (r q)) (weight_bound S p (r p)) N).trans ?_
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hq q hq').1 (hq p hp).1
  have hl : ∀ q ∈ Q, (S.card:ℤ) ≤ 2*∑ x ∈ S, w q x := by
    intro q h
    obtain ⟨h₁,h₂⟩ := hr q h
    exact weight_large (by omega) h₂
  have hu := cs_bound hS hl (energy hd ho)
  rcases Nat.eq_zero_or_pos (Q.card*S.card) with h | h
  · omega
  have ht : Q.card*S.card ≤ 4*(N+Q.card*B^2) := by
    apply le_of_mul_le_mul_left _ h
    nlinarith only [hu]
  nlinarith only [ht,Nat.mul_le_mul_left Q.card hB]

def classSums (b u q r : ℕ) := (Ioc (2*b) (2*u)).filter fun n => n%q=r

theorem class_size {b u q r : ℕ} (_hq : 0 < q) (hu : q ≤ u) :
    q*(classSums b u q r).card ≤ 3*u := by
  have hh : (classSums b u q r).card ≤ (range (2*u/q+1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/q)
    · intro n hn
      have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁))
    · intro n hn m hm he
      have h₁ : n%q = r := (mem_filter.mp hn).2
      have h₂ : m%q = r := (mem_filter.mp hm).2
      change n/q=m/q at he
      exact (Nat.mod_add_div n q).symm.trans (by rw [he,h₁,← h₂,Nat.mod_add_div])
  rw [card_range] at hh
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (2*u) q
  omega

theorem bucket_sum {b u q r t v : ℕ} (he : (t+v)%q = r) :
    (bucket (good b u) q t).card * (bucket (good b u) q v).card ≤
      ∑ n ∈ classSums b u q r, 2*a n := by
  let P := bucket (good b u) q t ×ˢ bucket (good b u) q v
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑P ↑(classSums b u q r) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp hy).1
    change x+y ∈ classSums b u q r
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,?_⟩
    rw [Nat.add_mod,hx',hy',he]
  rw [← card_product,card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  refine le_trans ?_ (fiber_le b u n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩,he⟩

theorem missing_of_small {b u q r M : ℕ} (hr : r < q) (hu : q ≤ u)
    (hs : 96*M*q*u < (good b u).card^2) (hm : ∀ n ∈ classSums b u q r, a n ≤ M) :
    misses (good b u) q r := by
  intro t ht h₁ h₂
  let I := classSums b u q r
  have hc := class_size (b := b) (r := r) (by omega : 0 < q) hu
  have hsum : (∑ n ∈ I, 2*a n) ≤ I.card * (2*M) := by
    simpa using sum_le_card_nsmul I (fun n => 2*a n) (2*M)
      (fun n hn => Nat.mul_le_mul_left _ (hm n hn))
  apply hs.not_ge
  unfold popular at h₁ h₂
  calc
    _ ≤ (4*q*(bucket (good b u) q t).card) *
        (4*q*(bucket (good b u) q (back q r t)).card) := by rw [sq]; exact Nat.mul_le_mul h₁ h₂
    _ = 16*q^2*((bucket (good b u) q t).card *
        (bucket (good b u) q (back q r t)).card) := by ring
    _ ≤ 16*q^2*(I.card*(2*M)) :=
      Nat.mul_le_mul_left _ ((bucket_sum (back_add hr ht)).trans hsum)
    _ = (32*M*q)*(q*I.card) := by ring
    _ ≤ (32*M*q)*(3*u) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem exceptional {b u B M : ℕ} {Q : Finset ℕ}
    (hB : 8*B^2 ≤ (good b u).card) (hu : B ≤ u)
    (hs : 96*M*B*u < (good b u).card^2) (hc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hQ : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, ∀ n ∈ classSums b u q r, a n ≤ M) :
    Q.card * (good b u).card ≤ 8*(u+1) := by
  apply few_missing (B := B) _ hB _ hc
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hx).1).2)
  · intro q hq
    obtain ⟨h, r, hr, hm⟩ := hQ q hq
    refine ⟨h,r,hr,missing_of_small hr (h.trans hu) ?_ hm⟩
    exact lt_of_le_of_lt (by gcongr) hs

theorem dyadic_exceptions {j b B M : ℕ} {Q : Finset ℕ} (hj : 16 ≤ j)
    (hb : 512*b = 2^(2*j))
    (hB : 128*(2*j)^2*B^2 ≤ 2^(2*j))
    (hM : 12288*(2*j)^4*M*B < 2^(2*j))
    (hc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hQ : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, ∀ n ∈ classSums b (256*b) q r, a n ≤ M) :
    Q.card ≤ 128*(2*j)^2 := by
  let D := 16*(2*j)^2
  let s := (good b (256*b)).card
  have hd : 0 < D := by unfold D; positivity
  have hs : 512*b ≤ D*s := dyadic_mass hj hb
  have hp : 0 < 512*b := by rw [hb]; positivity
  rw [← hb] at hB hM
  have h₁ : 8*B^2 ≤ s := by
    apply le_of_mul_le_mul_left _ hd
    unfold D
    apply le_trans _ hs
    linarith only [hB]
  have h₂ : B ≤ 256*b := by
    have hh : s ≤ 256*b := by
      have he : s ≤ (Ioc b (256*b)).card := card_filter_le ..
      rw [Nat.card_Ioc] at he
      omega
    exact (show B ≤ 8*B^2 by nlinarith).trans (h₁.trans hh)
  have h₃ : 96*M*B*(256*b) < s^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D^2))
    calc
      _ = (12288*(2*j)^4*M*B)*(512*b) := by unfold D; ring
      _ < (512*b)*(512*b) := Nat.mul_lt_mul_of_pos_right hM hp
      _ ≤ (D*s)*(D*s) := Nat.mul_le_mul hs hs
      _ = _ := by ring
  have he : Q.card * s ≤ 8*(256*b+1) := exceptional h₁ h₂ h₃ hc hQ
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ Q.card*(D*s) := Nat.mul_le_mul_left _ hs
    _ = D*(Q.card*s) := by ring
    _ ≤ D*(8*(512*b)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold D; ring
end A239428.Residues
