import Cut
import Collision
namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

lemma roots_one (n : ℕ) : (rootsAt n 1).card = 1 := by simp [rootsAt]

lemma roots_crt {a b : ℕ} (hc : a.Coprime b) (n : ℕ) :
    (rootsAt n (a*b)).card = (rootsAt n a).card*(rootsAt n b).card := by
  by_cases ha : a = 0
  · simp [ha,rootsAt]
  by_cases hb : b = 0
  · simp [hb,rootsAt]
  rw [←card_product]
  refine card_bij (fun x _ => (x%a,x%b)) ?_ ?_ ?_
  · intro x hx
    have hh := (mem_filter.mp hx).2
    rw [Nat.cast_mul] at hh
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      (same_residue (Nat.mod_modEq x a)).mpr ((dvd_mul_right ..).trans hh)⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      (same_residue (Nat.mod_modEq x b)).mpr ((dvd_mul_left ..).trans hh)⟩⟩
  · intro x hx y hy hxy
    have hh : x ≡ y [MOD a*b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hh.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    let z := Nat.chineseRemainder hc i j
    obtain ⟨h1,h2⟩ := z.property
    have hd : ((a*b:ℕ):ℤ) ∣ shift n ((z.val:ℤ)+1) := by
      rw [Int.natCast_mul]
      have hci : IsCoprime (a:ℤ) b := hc.isCoprime
      exact hci.mul_dvd ((same_residue h1).mpr hi'') ((same_residue h2).mpr hj'')
    refine ⟨z.val,mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hc i j ha hb),hd⟩,?_⟩
    exact Prod.ext ((@Eq.trans ℕ _ _ _ h1) (Nat.mod_eq_of_lt (mem_range.mp hi')))
      ((@Eq.trans ℕ _ _ _ h2) (Nat.mod_eq_of_lt (mem_range.mp hj')))

def rootAF (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => (rootsAt n q).card,by simp [rootsAt]⟩

def primitiveAF (n : ℕ) : ArithmeticFunction ℝ := rootAF n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

lemma rootAF_mult (n : ℕ) : (rootAF n).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change ((rootsAt n 1).card:ℝ) = 1
    rw [roots_one,Nat.cast_one]
  · intro a b hc
    change ((rootsAt n (a*b)).card:ℝ) = _ * _
    rw [roots_crt hc,Nat.cast_mul]
    rfl

lemma prim_mult (n : ℕ) : (primitiveAF n).IsMultiplicative :=
  (rootAF_mult n).mul isMultiplicative_moebius.intCast

lemma prim_sum (n q : ℕ) : ∑ d ∈ q.divisors, primitiveAF n d = (rootsAt n q).card := by
  rw [←coe_mul_zeta_apply,primitiveAF,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
  rfl

def coeffMean (n q : ℕ) : ℝ := (chi q:ℝ)*primitiveAF n q/q

lemma coeffMean_mult (n : ℕ) : multi (coeffMean n) := by
  constructor
  · simp [coeffMean,(prim_mult n).1,chi]
  · intro a b hc
    unfold coeffMean
    rw [(prim_mult n).2 hc,chi_mul]
    push_cast
    ring


lemma prim_step {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    primitiveAF n (p^(k+1)) = (rootsAt n (p^(k+1))).card - ((rootsAt n (p^k)).card:ℝ) := by
  have h := prim_sum n (p^(k+1))
  have e := prim_sum n (p^k)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at e
  linarith

def prob (n p k : ℕ) : ℝ := ((rootsAt n (p^k)).card:ℝ)/(p:ℝ)^k

lemma prob_zero (n p : ℕ) : prob n p 0 = 1 := by simp [prob,roots_one]

lemma prob_nonneg (n p k : ℕ) : 0 ≤ prob n p k := by unfold prob;positivity

lemma roots_lift {q p : ℕ} (hq : 0 < q) (n : ℕ) :
    (rootsAt n (q*p)).card ≤ (rootsAt n q).card*p := by
  refine le_trans (card_le_card_of_injOn (s := rootsAt n (q*p))
    (t := rootsAt n q ×ˢ range p) (fun x => (x%q,x/q)) ?_ ?_) ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    rw [Nat.cast_mul] at h2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hq),
      (same_residue (Nat.mod_modEq x q)).mpr ((dvd_mul_right ..).trans h2)⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm];exact mem_range.mp h1))⟩
  · intro a _ b _ e
    have hh := Prod.mk.inj e
    have h := Nat.div_add_mod a q
    rw [hh.1,hh.2,Nat.div_add_mod] at h
    exact h.symm
  · rw [card_product,card_range]

lemma prob_mono {p : ℕ} (hp : 0 < p) (n : ℕ) : Antitone (prob n p) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold prob
  rw [pow_succ,pow_succ',←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast roots_lift (p := p) (pow_pos hp k) n


lemma chi_pow (p k : ℕ) : (chi (p^k):ℝ) = (chi p:ℝ)^k := by
  induction k with
  | zero => simp [chi]
  | succ k ih => rw [pow_succ,chi_mul,Int.cast_mul,ih,pow_succ]

lemma mean_step {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    coeffMean n (p^(k+1)) =
      (chi p:ℝ)^(k+1)*(prob n p (k+1) - prob n p k / p) := by
  unfold coeffMean prob
  rw [chi_pow,prim_step hp,Nat.cast_pow,div_div,pow_succ (p:ℝ)]
  ring

def localTerm (n p k : ℕ) : ℝ := (chi p:ℝ)^k*prob n p k
def localSum (n p k : ℕ) := ∑ i ∈ range k, localTerm n p i

lemma local_formula {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    mass (coeffMean n) (p^k) = localSum n p (k+1) - (chi p:ℝ)/p*localSum n p k := by
  unfold mass
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [localSum,localTerm,prob_zero,(coeffMean_mult n).1]
  | succ k ih =>
    rw [sum_range_succ,ih,mean_step hp]
    unfold localSum
    rw [sum_range_succ _ (k+1),sum_range_succ _ k]
    unfold localTerm
    rw [pow_succ (chi p:ℝ)]
    ring


lemma alt_bound {t : ℕ → ℝ} (ht : Antitone t) (hn : ∀ i, 0 ≤ t i) (l : ℕ) :
    0 ≤ ∑ i ∈ range l, (-1:ℝ)^i*t i := by
  induction l using Nat.strong_induction_on generalizing t with
  | h l ih =>
    match l with
    | 0 => simp
    | 1 => simpa using hn 0
    | k+2 =>
      rw [sum_range_succ',sum_range_succ']
      simp only [pow_succ,mul_neg_one,neg_neg,pow_zero,one_mul,neg_mul]
      have h := ih k (by omega) (t := fun i => t (i+1+1))
        (fun i j h => ht (by omega)) (fun i => hn _)
      linarith [ht (Nat.zero_le 1)]


lemma local_split {p : ℕ} (hp : p.Prime) (hs : Split p) (n k : ℕ) :
    1/8 ≤ mass (coeffMean n) (p^(k+1)) := by
  have he : (chi p:ℝ) = 1 := by rw [show chi p = 1 from if_pos hs]; norm_num
  have h0 (i : ℕ) : 0 ≤ localTerm n p i := by
    simpa [localTerm,he] using prob_nonneg n p i
  have hh : 1 ≤ localSum n p (k+1) := by
    unfold localSum
    rw [sum_range_succ']
    have e : localTerm n p 0 = 1 := by simp [localTerm,prob_zero]
    rw [e]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => h0 _)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  rw [local_formula hp,he]
  have hx : localSum n p (k+1+1) = localSum n p (k+1) + localTerm n p (k+1) :=
    sum_range_succ .. 
  rw [hx]
  nlinarith [h0 (k+1)]

lemma local_inert {p : ℕ} (hp : Inert p) (n k : ℕ) :
    1/8 ≤ mass (coeffMean n) (p^(k+1)) := by
  have h5 : 5 ≤ p := by have := hp.2;omega
  have h1 : (5:ℝ) ≤ p := by exact_mod_cast h5
  have he : (chi p:ℝ) = -1 := by
    have h : chi p = -1 := by unfold chi; have := hp.2; split_ifs <;> omega
    rw [h];norm_num
  have h0 (j : ℕ) : 0 ≤ localSum n p j := by
    simpa only [localSum,localTerm,he] using alt_bound (prob_mono hp.1.pos n) (prob_nonneg n p) j
  have h2 : prob n p 1 ≤ 4/5 := by
    have h3 : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound (n := n) hp.1 h5
    simp only [prob,pow_one]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    linarith
  have hh : 1/8 ≤ localSum n p (k+1+1) := by
    unfold localSum
    rw [sum_range_succ',sum_range_succ']
    simp only [localTerm,he,pow_succ,mul_neg_one,neg_neg,pow_zero,one_mul,neg_mul,prob_zero]
    have h := alt_bound (t := fun i => prob n p (i+1+1))
      (fun i j h => prob_mono hp.1.pos n (by omega)) (fun i => prob_nonneg _ _ _) k
    linarith
  rw [local_formula hp.1,he]
  have hn : (-1:ℝ)/p*localSum n p (k+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (h0 (k+1))
  linarith

lemma mean_local {q : ℕ} (hq : PP q) (n : ℕ) : 1/8 ≤ mass (coeffMean n) q := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  by_cases h2 : p = 2
  · subst p
    rw [local_formula hp]
    have he : (chi 2:ℝ) = 0 := by norm_num [chi]
    simp [he,localSum,sum_range_succ',localTerm,prob_zero]
    norm_num
  by_cases hs : Split p
  · exact local_split hp hs n k
  · have hodd := hp.eq_two_or_odd.resolve_left h2
    exact local_inert ⟨hp,by unfold Split at hs;omega⟩ n k


end
end A270706
#print axioms A270706.mean_local
