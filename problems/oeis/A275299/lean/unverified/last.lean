import PowerBase
namespace A275299
open OMA.S_oeis_a275299
def admissibleFactor (m : ℕ) : Prop :=
  ∃ h s : ℕ, m = h^2*s ∧ ∀ p : ℕ, p.Prime → p ∣ s → (p = 2 ∨ split8 p)

theorem normRep_admissible {m : ℕ} (h : admissibleFactor m) : normRep m := by
  obtain ⟨b,s,rfl,hs⟩ := h
  apply normRep_mul ⟨b,0,by simp⟩
  induction s using induction_on_primes with
  | zero => exact ⟨0,0,by decide⟩
  | one => exact ⟨1,0,by decide⟩
  | prime_mul p n hp ih =>
    apply normRep_mul _ (ih fun q hq h => hs q hq (dvd_mul_of_dvd_right h _))
    rcases hs p hp (dvd_mul_right _ _) with rfl|h
    · exact ⟨0,1,by decide⟩
    · exact normRep_prime hp h

theorem split_prime_both {p : ℕ} (hp : p.Prime) (h : split8 p) :
    ∃ a b : ℕ, p = a^2+2*b^2 ∧ 1 ≤ a ∧ 1 ≤ b := by
  obtain ⟨a,b,he⟩ := normRep_prime hp h
  refine ⟨a,b,he,?_,?_⟩
  · unfold split8 at h
    by_contra! hn
    have ha : a = 0 := by omega
    rw [ha] at he
    omega
  · by_contra! hn
    have hb : b = 0 := by omega
    rw [hb] at he
    simp only [sq,mul_zero,add_zero] at he
    rcases hp.eq_one_or_self_of_dvd a ⟨a,he⟩ with h₁|h₁
    · exact hp.ne_one (by simpa [h₁] using he)
    · have h₂ := hp.two_le
      nlinarith

theorem norm_cofactor {m p d : ℕ} (hp : p.Prime) (hs : split8 p)
    (h : admissibleFactor m) (hd : d^2 ≤ m) :
    ∃ u w : ℕ, d ≤ u ∧ p*m = u^2+2*w^2 := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_prime_both hp hs
  obtain ⟨c,e,rfl⟩ := normRep_admissible h
  refine ⟨a*c+2*b*e,((a:ℤ)*e-b*c).natAbs,?_,?_⟩
  · apply le_trans (b := c+2*e) (by nlinarith)
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ha)
      (Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right 2 hb))
  · zify
    rw [sq_abs]
    ring

def cofactorTest (d m : ℕ) : Prop :=
  d^2 ≤ m ∧ (IsSquare m ∨ (d ≤ 1 ∧ admissibleFactor m) ∨
    ∃ p r : ℕ, p.Prime ∧ split8 p ∧ m = p*r ∧ d^2 ≤ r ∧ admissibleFactor r)

def usable (n t d : ℕ) : Prop :=
  shift t d ≤ 2*n ∧ cofactorTest d (2*n-shift t d)

theorem usable_valid {n t d : ℕ} (h : usable n t d) :
    ∃ u w, valid n (t^2+d) d u w := by
  obtain ⟨hl,hd,h⟩ := h
  have he : 2*n = 2*(t^2+d)^3+d^2+(2*n-shift t d) := by unfold shift at *; omega
  rcases h with ⟨u,h⟩|⟨hd',hs⟩|⟨p,r,hp,hs,h,hr,hm⟩
  · rw [h] at he hd
    exact ⟨u,0,⟨t,rfl⟩,by nlinarith,by nlinarith⟩
  · obtain ⟨u,w,h⟩ := normRep_admissible hs
    rw [h] at he
    refine ⟨u,w,⟨t,rfl⟩,?_,by omega⟩
    by_contra! h₁
    have h₂ : d = 1 := by omega
    have h₃ : u = 0 := by omega
    rw [h₂,h₃] at he
    omega
  · obtain ⟨u,w,h₀,h₁⟩ := norm_cofactor hp hs hm hr
    rw [h,h₁] at he
    exact ⟨u,w,⟨t,rfl⟩,h₀,by omega⟩

theorem two_usable {n t d T D : ℕ} (h : usable n t d) (h' : usable n T D)
    (hne : t ≠ T ∨ d ≠ D) : 1 < a n := by
  obtain ⟨u,w,hu⟩ := usable_valid h
  obtain ⟨v,z,hv⟩ := usable_valid h'
  apply two_of_valid hu hv
  by_cases he : d = D
  · subst D
    exact Or.inl fun heq => (hne.resolve_right (not_not.mpr rfl))
      ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (Nat.add_right_cancel heq))
  · exact Or.inr (Or.inl he)


open ArithmeticFunction Finset

def oddBlock (m p : ℕ) : Prop := p ∈ m.primeFactors ∧ chi p = -1 ∧ Odd (m.factorization p)

theorem chi_factor {m p : ℕ} (hp : p ∈ m.primeFactors) :
    chi (p^m.factorization p) = -1 ↔ oddBlock m p := by
  rw [chi_pow,oddBlock,and_iff_right hp]
  constructor
  · intro h
    by_cases hn : chi p = -1
    · refine ⟨hn,?_⟩
      rcases Nat.even_or_odd (m.factorization p) with he|ho
      · rw [hn,he.neg_one_pow] at h
        omega
      exact ho
    have h₀ : 0 ≤ chi p := by
      rw [chi_value] at hn ⊢
      split_ifs at * <;> omega
    have := pow_nonneg h₀ (m.factorization p)
    omega
  · rintro ⟨he,ho⟩
    rw [he,ho.neg_one_pow]

theorem score_prime_pos {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hn : ¬(chi p = -1 ∧ Odd e)) : 0 < score (p^e) := by
  by_cases he : chi p = -1
  · have hh := (Nat.even_or_odd e).resolve_right (fun h => hn ⟨he,h⟩)
    rw [score_inert hp he,if_pos hh]
    decide
  have h₀ : 0 ≤ chi p := by
    rw [chi_value] at he ⊢
    split_ifs at * <;> omega
  rw [score,Nat.sum_divisors_prime_pow hp]
  simp_rw [chi_pow]
  apply sum_pos' (fun i _ => pow_nonneg h₀ i)
  exact ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem odd_pair {m : ℕ} (hm : split8 m) (hz : score m = 0) :
    ∃ p q, oddBlock m p ∧ oddBlock m q ∧ p ≠ q := by
  have hm₀ : m ≠ 0 := by unfold split8 at hm; omega
  have hchi : chi.IsMultiplicative := ⟨rfl,fun {_ _} _ => chi_mul ..⟩
  have hscore := hchi.mul (isMultiplicative_zeta.natCast (R := ℤ))
  have he : score m = ∏ p ∈ m.primeFactors, score (p^m.factorization p) := by
    simpa only [Finsupp.prod,Nat.support_factorization,coe_mul_zeta_apply,score] using
      hscore.multiplicative_factorization _ hm₀
  rw [he,prod_eq_zero_iff] at hz
  obtain ⟨p,hp,hz⟩ := hz
  have h₀ : oddBlock m p := by
    refine ⟨hp,?_⟩
    by_contra hn
    exact (score_prime_pos (Nat.prime_of_mem_primeFactors hp) hn).ne' hz
  have he' : (∏ p ∈ m.primeFactors, chi (p^m.factorization p)) = 1 := by
    simpa only [Finsupp.prod,Nat.support_factorization,chi_split hm] using
      (hchi.multiplicative_factorization _ hm₀).symm
  rw [← mul_prod_erase _ _ hp,(chi_factor hp).mpr h₀] at he'
  by_contra! h
  have hnn : 0 ≤ ∏ q ∈ m.primeFactors.erase p, chi (q^m.factorization q) := by
    apply prod_nonneg
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hn : chi (q^m.factorization q) ≠ -1 :=
      fun he => hne (h p q h₀ ((chi_factor hq).mp he)).symm
    rw [chi_value] at hn ⊢
    split_ifs at * <;> omega
  linarith


theorem prime_cost {p K P : ℕ} (hp : p.Prime) (h₀ : 4 ≤ P) (h₁ : P < p) (hK : P ≤ K)
    (n t b : ℕ) : P*(badSets (forbidden n t b) K p).card ≤ 6*K := by
  have hc : (badSets (forbidden n t b) K p).card ≤
      ((forbidden n t b p) ×ˢ range (K/P+1)).card := by
    apply card_le_card_of_injOn (fun k => (k%p,k/p))
    · intro k hk
      obtain ⟨hk,he⟩ := mem_filter.mp hk
      apply mem_product.mpr
      refine ⟨he,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
      apply (Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr
      exact (Nat.mul_le_mul_left (k/p) h₁.le).trans
        ((Nat.div_mul_le_self _ _).trans (mem_range.mp hk).le)
    · intro k _ l _ h
      simp only [Prod.mk.injEq] at h
      calc
        k = _ := (Nat.div_add_mod k p).symm
        _ = l := by rw [h.1,h.2,Nat.div_add_mod]
  rw [card_product,card_range] at hc
  have h := hc.trans (Nat.mul_le_mul_right _ (forbidden_card n t b hp (by omega)))
  apply (Nat.mul_le_mul_left _ h).trans
  linarith [Nat.mul_div_le K P]

theorem prime_event {p n t b k m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (he : 2*n = shift t (b+216*k)+9*m) : k%p ∈ forbidden n t b p := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
  have hd' : b+216*k ≡ b+216*(k%p) [MOD p] :=
    ((show k ≡ k%p [MOD p] from (Nat.mod_mod _ _).symm).mul_left 216).add_left b
  have hzero : 9*m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)
  rw [he]
  simpa only [Nat.add_zero] using (shift_mod t hd').add hzero

theorem free_index {j n t b K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (B : Finset ℕ) (hb : ∀ p ∈ B, Nat.Prime p ∧ level j < p)
    (hc : 12*(B.card:ℝ) < level j * floorWt j) :
    ∃ k ∈ allowed j n t b K, ∀ p ∈ B, k%p ∉ forbidden n t b p := by
  let U := badSets (forbidden n t b) K
  let S := allowed j n t b K
  have hK : level j ≤ K := (Nat.le_self_pow (by decide : 1600 ≠ 0) _).trans hk
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h₀ : level j * (B.biUnion U).card ≤ B.card * (6*K) := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p h
    exact prime_cost (hb p h).1 hl (hb p h).2 hK _ _ _
  by_contra! h
  have hsub : S ⊆ B.biUnion U := by
    intro k he
    obtain ⟨p,hp,hpk⟩ := h k he
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨(mem_filter.mp he).1,hpk⟩⟩
  have h₁ : (level j:ℝ)*S.card ≤ B.card * (6*(K:ℝ)) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hsub)).trans h₀
  have h₂ := mul_le_mul_of_nonneg_left (allowed_lower hk n t b)
    (Nat.cast_nonneg (α := ℝ) (level j))
  have h₃ := mul_lt_mul_of_pos_right hc hK'
  unfold S at h₁
  linarith only [h₁,h₂,h₃]


abbrev obstruction := ℕ × ℕ × ℕ

def usedPrimes (F : Finset obstruction) : Finset ℕ := F.biUnion (fun v => {v.2.1,v.2.2})

def obstructs (j n t b K : ℕ) (v : obstruction) : Prop :=
  v.1 ∈ allowed j n t b K ∧ v.2.1 ≠ v.2.2 ∧
    oddBlock (residual n t (b+216*v.1)) v.2.1 ∧ oddBlock (residual n t (b+216*v.1)) v.2.2

theorem family_matching {j n t b K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (hf : family n t b K) (s : ℕ) (hs : 24*(s:ℝ) ≤ level j * floorWt j) :
    ∃ F : Finset obstruction, F.card = s ∧ (F.image Prod.fst).card = s ∧
      (usedPrimes F).card = 2*s ∧ ∀ v ∈ F, obstructs j n t b K v := by
  have hbig {k p : ℕ} (ha : k ∈ allowed j n t b K)
      (hb : oddBlock (residual n t (b+216*k)) p) : Nat.Prime p ∧ level j < p := by
    obtain ⟨he,h₈,h₃,_⟩ := hf k (mem_filter.mp ha).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hb.1
    refine ⟨hp,lt_of_not_ge fun h => ?_⟩
    exact hp.ne_one (((allowed_coprime ha he h₈ h₃).of_dvd_left (hp.dvd_factorial.mpr h)).eq_one_of_dvd hd)
  induction s with
  | zero => exact ⟨∅,by simp [usedPrimes]⟩
  | succ s ih =>
    push_cast at hs
    obtain ⟨F,hf₀,hf₁,hf₂,hf₃⟩ := ih (by linarith)
    have hb : ∀ p ∈ usedPrimes F, Nat.Prime p ∧ level j < p := by
      intro p h
      obtain ⟨v,hv,hp⟩ := mem_biUnion.mp h
      obtain ⟨ha,_,h₁,h₂⟩ := hf₃ v hv
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact hbig ha h₁
      · exact hbig ha h₂
    have hc : 12*((usedPrimes F).card:ℝ) < level j*floorWt j := by
      rw [hf₂]; push_cast; linarith
    obtain ⟨k,ha,hfree⟩ := free_index (n := n) (t := t) (b := b) hl hk _ hb hc
    obtain ⟨he,h₈,h₃,hz⟩ := hf k (mem_filter.mp ha).1
    have hnew {p : ℕ} (hp : oddBlock (residual n t (b+216*k)) p) : p ∉ usedPrimes F := by
      intro hm
      exact hfree p hm (prime_event (hb p hm).1 (Nat.dvd_of_mem_primeFactors hp.1) he)
    obtain ⟨p,q,hp,hq,hne⟩ := odd_pair h₈ hz
    have h₁ : k ∉ F.image Prod.fst := by
      intro hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      exact hnew (hf₃ v hv).2.2.1 (mem_biUnion.mpr ⟨v,hv,mem_insert_self ..⟩)
    have h₂ : (k,p,q) ∉ F := fun h => h₁ (mem_image_of_mem Prod.fst h)
    refine ⟨insert (k,p,q) F,by rw [card_insert_of_notMem h₂,hf₀],
      by rw [image_insert,card_insert_of_notMem h₁,hf₁],?_,?_⟩
    · have hu : usedPrimes (insert (k,p,q) F) = insert p (insert q (usedPrimes F)) := by
        simp [usedPrimes]
      rw [hu,card_insert_of_notMem (by simp [hne,hnew hp]),card_insert_of_notMem (hnew hq),hf₂]
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl|hm
      · exact ⟨ha,hne,hp,hq⟩
      · exact hf₃ v hm

theorem many_obstructions {j n K : ℕ} (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (hn : threshold (K+1) ≤ n) (ha : a n ≤ 1) (s : ℕ) (hs : 24*(s:ℝ) ≤ level j * floorWt j) :
    ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧
    ∃ F : Finset obstruction, F.card = s ∧ (F.image Prod.fst).card = s ∧
      (usedPrimes F).card = 2*s ∧ ∀ v ∈ F, obstructs j n t b K v := by
  obtain ⟨t,b,ht,hb,h⟩ := score_family ha hn
  have hf : family n t b K := fun k hk => h k (mem_range.mp hk).le
  exact ⟨t,b,ht,hb,family_matching hl hk hf s hs⟩


theorem obstruction_budget {j : ℕ} (h : 16000 ≤ j) :
    24*(level j:ℝ) ≤ (level (j+1):ℝ) * floorWt (j+1) := by
  have h₀ : 156*(j+1+1)+5 ≤ 2^j := by linarith [scale_large h]
  rw [level_succ,Nat.cast_pow,sq,mul_comm 24,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold floorWt
  rw [div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  unfold level
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (show (24:ℝ) ≤ 2^5 by norm_num) (by positivity))
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) h₀

theorem threshold_large {P : ℕ} (hp : 3 ≤ P) :
    threshold ((P^2)^1600+1) ≤ P^10000 := by
  let V := (P^2)^1600
  have h₀ : 1 ≤ V := Nat.pow_pos (pow_pos (by omega) _)
  have h₁ : 216*(V+1)+4 ≤ 440*V := by omega
  have h₂ : 8*(440*V)^2 ≤ (440*V)^3 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_le_mul_right _ (by omega)
  change threshold (V+1) ≤ _
  calc
    _ ≤ (440*V)^3 + 8*(440*V)^2 := by unfold threshold; gcongr
    _ ≤ 2*(440*V)^3 := by omega
    _ = 2*440^3*V^3 := by ring
    _ ≤ P^20*V^3 := Nat.mul_le_mul_right _ (le_trans (by decide : 2*440^3 ≤ 3^20)
        (Nat.pow_le_pow_left hp _))
    _ = P^9620 := by unfold V; rw [← pow_mul,← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem obstruction_power :
    ∀ᶠ n in Filter.atTop, a n ≤ 1 →
      ∃ j t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧
      ∃ F : Finset obstruction, n < F.card^20000 ∧ (F.image Prod.fst).card = F.card ∧
        (usedPrimes F).card = 2*F.card ∧
        ∀ v ∈ F, obstructs (j+1) n t b ((level (j+1))^1600) v := by
  filter_upwards [Filter.eventually_ge_atTop (level 16000 ^ 10000)] with n hn
  intro ha
  obtain ⟨j,hj,hlo,hhi⟩ := between_levels (by decide : 0 < 10000) hn
  have hp := level_big hj
  have hl : 4 ≤ level (j+1) := by rw [level_succ]; nlinarith
  have he : threshold ((level (j+1))^1600+1) ≤ n := by
    rw [level_succ]
    exact (threshold_large hp).trans hlo
  obtain ⟨t,b,ht,hb,F,hF,hi,hu,hv⟩ := many_obstructions hl le_rfl he ha _ (obstruction_budget hj)
  exact ⟨j,t,b,ht,hb,F,by rw [hF]; exact hhi,hi.trans hF.symm,by rw [hF]; exact hu,hv⟩



open Finset

theorem fixed_family_possible {q : ℕ} (hq : 0 < q) (r K N : ℕ) :
    ∃ n ≥ N, n ≡ r [MOD q] ∧ 1 < a n ∧
      ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧ family n t b K := by
  let B := 216*(K+1)+4
  obtain ⟨Q,R,hQ,h⟩ := exclude_shifts hq r (2*B^3+B^2+1)
  obtain ⟨n,hn,hnR,ha⟩ := progression Q R (max N (threshold (K+1))) hQ
  obtain ⟨hr,hex⟩ := h n hnR
  obtain ⟨t,b,ht,hb,hinit⟩ := initial_shift_bounded n
  refine ⟨n,(le_max_left _ _).trans hn,hr,ha,t,b,ht,hb,?_⟩
  intro k hk m
  have hk' := mem_range.mp hk
  let d := b + 216*k
  have hd : d ≤ B := by dsimp [d,B]; omega
  have hx : t^2+d ≤ B := by dsimp [d,B]; rcases ht with rfl|rfl <;> omega
  have hu : shift t d ≤ 2*B^3+B^2 := by
    unfold shift
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3))
      (Nat.pow_le_pow_left hd 2)
  have hK : B^3 + 8*B^2 ≤ n := (le_max_right _ _).trans hn
  have hdb : d ≡ b [MOD 216] := by simp [d,Nat.ModEq,Nat.add_mod]
  obtain ⟨m',hm,hs,h₃⟩ := hinit d hdb (by omega)
  have e : m = m' := by change residual n t d = m'; unfold residual; omega
  rw [e]
  refine ⟨hm,hs,h₃,?_⟩
  by_contra hs'
  obtain ⟨x,y,hxy⟩ := (score_spec m').2 hs'
  apply hex (shift t d) (by omega) (3*x) (3*y)
  rw [hm,hxy]
  ring

theorem fixed_matching_possible {q j K : ℕ} (hq : 0 < q) (r N : ℕ)
    (hl : 4 ≤ level j) (hk : level j^1600 ≤ K)
    (s : ℕ) (hs : 24*(s:ℝ) ≤ level j * floorWt j) :
    ∃ n ≥ N, n ≡ r [MOD q] ∧ 1 < a n ∧
    ∃ t b : ℕ, (t = 0 ∨ t = 2) ∧ b < 216 ∧ family n t b K ∧
    ∃ F : Finset obstruction, F.card = s ∧ (F.image Prod.fst).card = s ∧
      (usedPrimes F).card = 2*s ∧ ∀ v ∈ F, obstructs j n t b K v := by
  obtain ⟨n,hn,hr,ha,t,b,ht,hb,hf⟩ := fixed_family_possible hq r K N
  exact ⟨n,hn,hr,ha,t,b,ht,hb,hf,family_matching hl hk hf s hs⟩
end A275299
