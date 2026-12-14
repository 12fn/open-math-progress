import R2c
open OMA.S_oeis_a262954
namespace A262954

namespace Local
open Finset Sift ArithmeticFunction
noncomputable section


open Wave

def partialSum (f : ℕ → ℚ) (p k : ℕ) := ∑ i ∈ range (k+1), f (p^i)

structure Weight where
  val : ℕ → ℚ
  unit : val 1 = 1
  mul : ∀ {r s : ℕ}, r.Coprime s → val (r*s) = val r * val s
  lower : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
    1/5 ≤ partialSum val p k ∧ 1-4/(p:ℚ) ≤ partialSum val p k
  minor : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ partialSum val p k
  major : ∀ {p : ℕ}, p.Prime → 32 ≤ p → ∀ T : ℕ,
    ∑ k ∈ range T, (2:ℚ)^(k+1) * |val (p^(k+1))| ≤ 1024/p

def pack (S : Finset ℕ) (K : ℕ → ℕ) := ∏ p ∈ S, p^(K p)
def mass (n : Weight) (S : Finset ℕ) (K : ℕ → ℕ) := ∏ p ∈ S, partialSum n.val p (K p)
def heavy (n : Weight) (d : ℕ) := (2:ℚ)^(cardFactors d) * |n.val d|

theorem heavy_nonneg (n : Weight) (d : ℕ) : 0 ≤ heavy n d := by unfold heavy; positivity

theorem pack_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) :
    0 < pack S K := prod_pos fun p h => pow_pos (hs p h).pos _

theorem pack_coprime {S T : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (hh : Disjoint S T) (K : ℕ → ℕ) : (pack S K).Coprime (pack T K) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs p hp) (ht q hq)).mpr
    (by rintro rfl; exact disjoint_left.mp hh hp hq))

theorem pack_bound {S : Finset ℕ} {B d : ℕ} {K : ℕ → ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ B) (hd : d ∈ (pack S K).divisors) :
    d ≤ B^(cardFactors d) := by
  obtain ⟨hd,he⟩ := Nat.mem_divisors.mp hd
  have ht := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero he)
  have hb (p : ℕ) (hp : p ∈ d.primeFactorsList) : p ≤ B := by
    obtain ⟨hp,hp'⟩ := (Nat.mem_primeFactorsList ht.ne').mp hp
    by_contra! hl
    have hc : p.Coprime (pack S K) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (hs q hq).1).mpr
        (ne_of_gt ((hs q hq).2.trans_lt hl))).pow_right _
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans hp' hd)
  have h := List.prod_le_pow_card d.primeFactorsList B hb
  rwa [Nat.prod_primeFactorsList ht.ne'] at h

theorem divisors_mass {f : ℕ → ℚ} (h₁ : f 1 = 1)
    (hf : ∀ x y, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x * f y)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) :
    ∑ d ∈ (pack S K).divisors, f d =
      ∏ p ∈ S, ∑ i ∈ range (K p+1), f (p^i) := by
  induction S using Finset.induction_on with
  | empty => simp [pack,h₁]
  | @insert p S hp ih =>
    have ht := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
    have hpr := hs p (mem_insert_self ..)
    have he : (p^(K p)).Coprime (pack S K) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr (ht q hq)).mpr
        (by rintro rfl; contradiction))
    have hh : pack (insert p S) K = p^(K p) * pack S K := prod_insert hp
    rw [hh,divisor_product he,prod_insert hp,← ih ht,← Nat.sum_divisors_prime_pow hpr,sum_mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    obtain ⟨hx,hx'⟩ := Nat.mem_divisors.mp hx
    obtain ⟨hy,hy'⟩ := Nat.mem_divisors.mp hy
    exact hf _ _ (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hx'))
      (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hy')) (Nat.Coprime.of_dvd hx hy he)


theorem sum_b {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, n.val d = mass n S K :=
  divisors_mass (n.unit) (fun _ _ _ _ hc => n.mul hc) hs K

theorem mass_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    0 < mass n S K :=
  prod_pos fun p hp => lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/5) (n.lower (hs p hp) _).1

theorem sum_heavy {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, heavy n d =
    ∏ p ∈ S, ∑ i ∈ range (K p+1), heavy n (p^i) := by
  apply divisors_mass _ _ hs
  · simp [heavy,cardFactors_apply,n.unit]
  · intro x y hx hy hc
    rw [heavy,heavy,heavy,n.mul hc,cardFactors_mul hx.ne' hy.ne',abs_mul,pow_add]
    ring

theorem heavy_prime {p : ℕ} (hp : p.Prime) (hb : 32 ≤ p) (n : Weight) (k : ℕ) :
    ∑ i ∈ range (k+1), heavy n (p^i) ≤ (1+2048/(p:ℚ))*partialSum n.val p k := by
  rw [sum_range_succ']
  have he : heavy n (p^0) = 1 := by simp [heavy,cardFactors_apply,n.unit]
  rw [he]
  simp_rw [heavy,cardFactors_apply_prime_pow hp]
  have h₁ := weighted_sum hp hn.val k
  have h₂ := (n.lower hp k).2
  have hp' : (32:ℚ) ≤ p := by exact_mod_cast hb
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ) ≤ 1+2048/p))
  apply le_trans (add_le_add_left h₁ 1)
  field_simp
  linarith

theorem band_cost {B : ℕ} {S : Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) :
    ∏ p ∈ S, (1+2048/(p:ℚ)) ≤ 2^12999 := by
  let N := B^2
  let x : ℚ := 1+1/N
  have hn : 0 < N := by unfold N; positivity
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have h (p : ℕ) (hp : p ∈ S) : 1+2048/(p:ℚ) ≤ x^(20*(B^2/p+1)*103) := by
    have hp' := (hs p hp).1.pos
    have he := weight_single hn hp' (k := 4) (by decide)
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) he 103)
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < (5:ℚ)*4/p by positivity]) _)
    push_cast
    field_simp; norm_num
  apply le_trans (prod_le_prod (fun _ _ => by positivity) h)
  rw [prod_pow_eq_pow_sum,← sum_mul]
  apply le_trans (pow_le_pow_right₀ hx (Nat.mul_le_mul_right _ (band_sum hb hs)))
  rw [mul_comm 60, mul_assoc, pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) (exp_le_four hn) (60*103))
  rw [show (4:ℚ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by decide)


set_option exponentiation.threshold 70000
theorem heavy_cost {B : ℕ} {S : Finset ℕ} (hb : 32 ≤ B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, heavy n d ≤ 2^13000 * mass n S K := by
  have hv (p : ℕ) (hp : p ∈ S) := (hs p hp).1
  rw [sum_heavy hv]
  have ha := prod_le_prod (fun p (_ : p ∈ S) => sum_nonneg fun i (_ : i ∈ range (K p+1)) =>
    heavy_nonneg n (p^i)) (fun p hp => heavy_prime (hv p hp) (hb.trans (hs p hp).2.1.le) n (K p))
  rw [prod_mul_distrib] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right ((band_cost (by omega) hs).trans
    (pow_le_pow_right₀ (by norm_num) (by decide : 12999 ≤ 13000))) (mass_pos hv K n).le)

def combine (r t : ℕ) (T : ℕ → Finset ℕ) :=
  ((r.divisors ×ˢ t.divisors).filter (fun z => z.2 ∈ T z.1)).image
    (fun z => z.1*z.2)

theorem mem_combine {r t d : ℕ} {T : ℕ → Finset ℕ} :
    d ∈ combine r t T ↔ ∃ x ∈ r.divisors, ∃ y ∈ t.divisors, y ∈ T x ∧ x*y = d := by
  simp only [combine,mem_image,mem_filter,mem_product,Prod.exists]
  grind

theorem combine_b {r t : ℕ} (hc : r.Coprime t) {T : ℕ → Finset ℕ}
    (ht : ∀ x ∈ r.divisors, T x ⊆ t.divisors) (n : Weight) :
    ∑ d ∈ combine r t T, n.val d =
      ∑ x ∈ r.divisors, n.val x * ∑ y ∈ T x, n.val y := by
  unfold combine
  rw [sum_image (hc.mul_injOn_divisors.mono (coe_subset.mpr (filter_subset ..))),
    sum_filter,sum_product]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ht x hx),mul_sum]
  refine sum_congr rfl fun y hy => ?_
  exact n.mul (Nat.Coprime.of_dvd (Nat.mem_divisors.mp hx).1
    (Nat.mem_divisors.mp (ht x hx hy)).1 hc)


theorem combine_error {B : ℕ} {U V : Finset ℕ} {K : ℕ → ℕ}
    (hb : 32 ≤ B) (hu : ∀ p ∈ U, p.Prime ∧ B < p ∧ p ≤ B^2)
    (hv : ∀ p ∈ V, p.Prime) (hc : (pack U K).Coprime (pack V K))
    {T : ℕ → Finset ℕ} (ht : ∀ x ∈ (pack U K).divisors, T x ⊆ (pack V K).divisors)
    (n : Weight) (s : ℕ)
    (he : ∀ x ∈ (pack U K).divisors,
      2^(13000+s)*|(∑ y ∈ T x, n.val y) - mass n V K| ≤ 2^(cardFactors x)*mass n V K) :
    2^s * |(∑ d ∈ combine (pack U K) (pack V K) T, n.val d) - mass n U K*mass n V K| ≤
      mass n U K*mass n V K := by
  have hU := fun p (hp : p ∈ U) => (hu p hp).1
  have hV := (mass_pos hv K n).le
  rw [combine_b hc ht,← sum_b hU,sum_mul,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^13000)
  rw [← mul_assoc,← pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right (heavy_cost hb hu K n) hV
  rw [← sum_mul,sum_b hU,mul_sum,← mul_assoc]
  apply le_trans _ h₁
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [abs_mul,heavy]
  rw [mul_left_comm,mul_comm _ |n.val x|,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)

def Fits (S : Finset ℕ) (K : ℕ → ℕ) (A Z L s : ℕ) (t : Finset ℕ) :=
  t ⊆ (pack S K).divisors ∧
  (∀ d ∈ (pack S K).divisors, d ≤ A → d ∈ t) ∧
  (∀ d ∈ t, d ≤ max 1 A * Z^256 * L^(65000+3*s)) ∧
  ∀ n : Weight, 2^s * |(∑ d ∈ t, n.val d) - mass n S K| ≤ mass n S K


theorem fits_size {x y A Z B s : ℕ} (hb : 1 ≤ B) (hx : x ≤ A ∨ x ≤ (B^2)^(13000+s))
    (hy : y ≤ max 1 (A/x) * Z^256 * B^(65000+3*(13000+s))) :
    x*y ≤ max 1 A * Z^256 * (B^2)^(65000+3*s) := by
  have he : x * max 1 (A/x) ≤ max 1 A * (B^2)^(13000+s) := by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le x),mul_one]
    have hh : A ≤ max 1 A * (B^2)^(13000+s) := (le_max_right _ _).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    exact max_le (hx.elim (fun h => h.trans hh)
      (fun h => h.trans (Nat.le_mul_of_pos_left _ (by positivity))))
      ((Nat.mul_div_le A x).trans hh)
  apply le_trans (Nat.mul_le_mul_left x hy)
  rw [← mul_assoc,← mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
  rw [mul_right_comm (max 1 A),mul_assoc, ← pow_mul, ← pow_mul,← pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hb (by omega)

theorem fits_base {Z L : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} (hz : 1 ≤ Z) (hl : 1 ≤ L)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ L ∧ p^(K p) ≤ Z) (hb : L ≤ 256) (A s : ℕ) :
    Fits S K A Z L s (pack S K).divisors := by
  have hp := fun p (h : p ∈ S) => (hs p h).1
  refine ⟨Subset.rfl,fun _ h _ => h,?_,?_⟩
  · intro d hd
    have hc : S.card ≤ 256 := by
      apply le_trans (card_le_card (show S ⊆ Icc 1 256 from
        fun p h => mem_Icc.mpr ⟨(hp p h).pos,(hs p h).2.1.trans hb⟩))
      simp
    have hm : pack S K ≤ ∏ _p ∈ S, Z :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.2)
    rw [prod_const] at hm
    exact (Nat.le_of_dvd (pack_pos hp K) (Nat.mem_divisors.mp hd).1).trans
      ((hm.trans (Nat.pow_le_pow_right hz hc)).trans
       ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · intro n
    rw [sum_b hp,sub_self,abs_zero,mul_zero]
    exact (mass_pos hp K n).le


open scoped Pointwise in
theorem fits_step {Z B : ℕ} {U V : Finset ℕ} {K : ℕ → ℕ}
    (hb : 32 ≤ B) (hu : ∀ p ∈ U, p.Prime ∧ B < p ∧ p ≤ B^2)
    (hv : ∀ p ∈ V, p.Prime) (hc : Disjoint U V)
    (A s : ℕ) {F : ℕ → Finset ℕ} (hf : ∀ x, Fits V K (A/x) Z B (13000+s) (F x)) :
    ∃ t, Fits (U ∪ V) K A Z (B^2) s t := by
  let T (x : ℕ) := if x ≤ A ∨ x ≤ (B^2)^(13000+s) then F x else ∅
  have hp := fun p (h : p ∈ U) => (hu p h).1
  have ht (x : ℕ) (_ : x ∈ (pack U K).divisors) : T x ⊆ (pack V K).divisors := by
    unfold T
    split
    · exact (hf x).1
    · exact empty_subset _
  have hprod : pack (U ∪ V) K = pack U K * pack V K := prod_union hc
  refine ⟨combine (pack U K) (pack V K) T,?_,?_,?_,?_⟩
  · intro d hd
    rw [hprod,Nat.divisors_mul]
    obtain ⟨x,hx,y,hy,_,he⟩ := mem_combine.mp hd
    exact mem_mul.mpr ⟨x,hx,y,hy,he⟩
  · intro d hd h
    rw [hprod,Nat.divisors_mul] at hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hd
    have hx' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 (pack_pos hp K)
    have hy' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (pack_pos hv K)
    refine mem_combine.mpr ⟨x,hx,y,hy,?_,rfl⟩
    unfold T
    rw [if_pos (.inl ((Nat.le_mul_of_pos_right _ hy').trans h))]
    exact (hf x).2.1 y hy ((Nat.le_div_iff_mul_le hx').mpr (by rwa [mul_comm]))
  · intro d hd
    obtain ⟨x,hx,y,hy,he,rfl⟩ := mem_combine.mp hd
    unfold T at he
    split at he
    · rename_i h
      exact fits_size (by omega) h ((hf x).2.2.1 _ he)
    · simp at he
  · intro n
    rw [show mass n (U ∪ V) K = mass n U K * mass n V K from prod_union hc]
    apply combine_error hb hu hv (pack_coprime hp hv hc K) ht
    intro x hx
    unfold T
    split
    · exact ((hf x).2.2.2 n).trans
        (le_mul_of_one_le_left (mass_pos hv K n).le (one_le_pow₀ (by norm_num)))
    · rename_i h
      have hl : 13000+s ≤ cardFactors x := by
        by_contra! hlt
        exact h (.inr ((pack_bound (fun p hp => ⟨(hu p hp).1,(hu p hp).2.2⟩) hx).trans
          (Nat.pow_le_pow_right (by positivity) hlt.le)))
      rw [sum_empty,zero_sub,abs_neg,abs_of_pos (mass_pos hv K n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (mass_pos hv K n).le


theorem fits_exists {Z : ℕ} (hz : 1 ≤ Z) (j : ℕ) {S : Finset ℕ} {K : ℕ → ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z) (A s : ℕ) :
    ∃ t, Fits S K A Z (cutoff j) s t := by
  induction j generalizing S A s with
  | zero => exact ⟨_,fits_base hz (cutoff_le 0).le hs (by decide) A s⟩
  | succ j ih =>
    by_cases hb : 32 ≤ cutoff j
    · rw [cutoff_succ] at hs ⊢
      let V := {p ∈ S | p ≤ cutoff j}
      have ht : V ⊆ S := filter_subset ..
      have hv (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
        ⟨(hs p (ht hp)).1,(mem_filter.mp hp).2,(hs p (ht hp)).2.2⟩
      have hu (p : ℕ) (hp : p ∈ S \ V) : p.Prime ∧ cutoff j < p ∧ p ≤ cutoff j^2 := by
        obtain ⟨hp,he⟩ := mem_sdiff.mp hp
        exact ⟨(hs p hp).1,lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hp,h⟩)),(hs p hp).2.1⟩
      choose F hf using fun x => ih hv (A/x) (13000+s)
      have he := fits_step hb hu (fun p h => (hv p h).1) sdiff_disjoint A s hf
      rwa [sdiff_union_of_subset ht] at he
    · have hl : cutoff (j+1) ≤ 256 := by
        rw [cutoff_succ]
        have h : 2^j < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2^(2^j) < 2^5 from lt_of_not_ge hb)
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 2^j ≤ 4 by omega)) 2
      exact ⟨_,fits_base hz (cutoff_le _).le hs hl A s⟩

open Wave

def allP (Z : ℕ) := {p ∈ Icc 1 Z | p.Prime}

theorem mem_allP {p Z : ℕ} : p ∈ allP Z ↔ p.Prime ∧ p ≤ Z :=
  ⟨fun h => ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩,
    fun ⟨hp,h⟩ => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h⟩,hp⟩⟩

theorem pack_full {d Z : ℕ} (hd : 0 < d) (hz : d ≤ Z) :
    d ∈ (pack (allP Z) (fun p => Nat.log p Z)).divisors := by
  let K := fun p => Nat.log p Z
  have hs := fun p (hp : p ∈ allP Z) => (mem_allP.mp hp).1
  have hm := pack_pos hs K
  have h : d.primeFactors ⊆ allP Z := by
    intro p hp
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_allP.mpr ⟨hp,(Nat.le_of_dvd hd hp').trans hz⟩
  refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => p^(K p)) h)
  have he : d = ∏ p ∈ d.primeFactors, p^d.factorization p :=
    (Nat.prod_factorization_pow_eq_self hd.ne').symm
  conv_lhs => rw [he]
  apply prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p (Nat.le_log_of_pow_le (Nat.mem_primeFactors.mp hp).1.one_lt
    ((Nat.le_of_dvd hd (Nat.ordProj_dvd d p)).trans hz))

theorem factor_loss {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ factor n p k := by
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.pos
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ hp',one_mul]
    exact_mod_cast (by unfold loss; split <;> omega : loss p ≤ p)
  by_cases h₂ : p = 2
  · subst p
    have h (i : ℕ) : factor n 2 i = 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [factor_succ,ih]
        have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
        simp [b,he]
    simp [loss,h]
  by_cases h₃ : p = 3
  · subst p
    cases k with
    | zero => norm_num [loss]
    | succ k =>
      have ht := split_factor hp h₂ (by decide) n k
      have hr : 0 ≤ ratio n 3 (k+1) := by unfold ratio; positivity
      norm_num [loss] at *
      linarith
  have he : loss p = 4 := by
    have := hp.eq_two_or_odd.resolve_left h₂
    have := hp.two_le
    rw [loss,if_neg h₂]
    omega
  rw [he]
  exact_mod_cast (factor_lower hp n k).2


theorem mass_lower (j : ℕ) (n : Weight) (K : ℕ → ℕ) :
    1 ≤ 2^(120*j) * mass n (allP (cutoff j)) K := by
  let S := allP (cutoff j)
  have hs (p : ℕ) (hp : p ∈ S.erase 2) :
      Valid residueSet p ∧ p ≠ 2 ∧ p ≤ cutoff j := by
    obtain ⟨h₂,hp⟩ := mem_erase.mp hp
    obtain ⟨hp,hl⟩ := mem_allP.mp hp
    refine ⟨⟨hp,?_,?_,?_⟩,h₂,hl⟩
    · simp [residueSet,loss,h₂]
    · simp only [residueSet,card_range,loss,if_neg h₂]
      have := hp.two_le
      omega
    · intro t ht
      have ht' := mem_range.mp ht
      unfold loss at ht'
      split at ht' <;> omega
  have h := density_lower j hs
  have he : Sift.density residueSet (S.erase 2) = Sift.density residueSet S := by
    unfold Sift.density
    by_cases ht : 2 ∈ S
    · conv_rhs => rw [← mul_prod_erase _ _ ht]
      simp [residueSet,loss]
    · rw [erase_eq_of_notMem ht]
  rw [he] at h
  apply le_trans h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Sift.density mass
  simp only [residueSet,card_range]
  exact prod_le_prod (fun p hp => (n.minor (mem_allP.mp hp).1 (K p)).1)
    (fun p hp => (n.minor (mem_allP.mp hp).1 (K p)).2)

theorem weights_positive (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : Weight, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, n.val d := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have hz : 1 ≤ Z := (cutoff_le j).le
  have hs (p : ℕ) (hp : p ∈ allP Z) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2,Nat.pow_log_le_self _ (by omega)⟩
  obtain ⟨t,ht,hf,hl,he⟩ := fits_exists hz j hs Z 1
  refine ⟨t,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_Icc.mp hd
    exact hf d (pack_full hd h) h
  · intro d hd
    have hh := hl d hd
    rw [max_eq_right hz,← pow_succ',← pow_add] at hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (ht hd),hh⟩
  · intro n
    have h₁ := he n
    rw [pow_one] at h₁
    have h₂ := neg_le_abs ((∑ d ∈ t, n.val d)-mass n (allP Z) K)
    rw [pow_succ,mul_assoc]
    exact (mass_lower j n K).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


def primitiveWeight (n : ℕ) : Weight where
  val := b n
  unit := b_one n
  mul h := b_mul h n
  lower hp := factor_lower hp n
  minor hp := factor_loss hp n
  major hp hb := weighted_sum hp hb n

theorem short_positive (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, b n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  exact ⟨t,ht,hs,fun n => h (primitiveWeight n)⟩

end
end Local

end A262954
