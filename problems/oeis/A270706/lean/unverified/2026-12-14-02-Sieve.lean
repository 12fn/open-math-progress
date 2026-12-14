import Arithmetic

namespace A270706
open Finset

lemma progression_card (X M a : ℕ) (hM : 0 < M) :
    ((range X).filter fun i => i ≡ a [MOD M]).card =
      X/M + if a%M < X%M then 1 else 0 := by
  have ha := Nat.mod_lt a hM
  have hx := Nat.mod_lt X hM
  have hd := Nat.div_add_mod X M
  have ax := Nat.zero_le (a%M)
  have xx := Nat.zero_le (X%M)
  symm
  refine (card_range _).symm.trans ?_
  apply card_bij (fun j _ => M*j+a%M)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter,mem_range]
    refine ⟨?_,Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq a M)⟩
    split at hj
    · nlinarith [Nat.mul_le_mul_left M (show j ≤ X/M by omega)]
    · nlinarith [Nat.mul_le_mul_left M (show j+1 ≤ X/M by omega)]
  · intro j _ k _ e
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel e)
  · intro i hi
    rw [mem_filter,mem_range] at hi
    have hi' : i%M = a%M := hi.2
    have ei : M*(i/M)+a%M = i := by rw [← hi', Nat.div_add_mod]
    refine ⟨i/M,mem_range.mpr ?_,ei⟩
    have lt := hi.1
    split
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left M h]
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left M (show X/M ≤ i/M by omega)]


def admissible (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime ∧ 5 ≤ p

def Avoids (n : ℕ) (s : Finset ℕ) (i : ℕ) : Prop :=
  ∀ p ∈ s, ¬ (p : ℤ) ∣ shift n (i+1)

open scoped Classical in
noncomputable def survivors (n X : ℕ) (s : Finset ℕ) (M a : ℕ) : Finset ℕ :=
  (range X).filter fun i => i ≡ a [MOD M] ∧ Avoids n s i

lemma mem_survivors {n X M a i : ℕ} {s : Finset ℕ} :
    i ∈ survivors n X s M a ↔ i < X ∧ i ≡ a [MOD M] ∧ Avoids n s i := by
  classical
  simp [survivors]

lemma empty_estimate (n X M a : ℕ) (hM : 0 < M) :
    |((survivors n X ∅ M a).card : ℝ) - (X:ℝ)/M| ≤ 1 := by
  have e : survivors n X ∅ M a = (range X).filter fun i => i ≡ a [MOD M] := by
    ext i
    simp [mem_survivors,Avoids]
  rw [e, progression_card X M a hM]
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : (M:ℝ)*(X/M:ℕ)+(X%M:ℕ)=X := by exact_mod_cast Nat.div_add_mod X M
  have hx : ((X%M:ℕ):ℝ) < M := by exact_mod_cast Nat.mod_lt X hM
  have h0 : (0:ℝ) ≤ (X%M:ℕ) := by positivity
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> linarith


def rootsAt (n p : ℕ) : Finset ℕ :=
  (range p).filter fun i => (p:ℤ) ∣ shift n (i+1)

lemma same_residue {n p i j : ℕ} (e : i ≡ j [MOD p]) :
    (p:ℤ) ∣ shift n (i+1) ↔ (p:ℤ) ∣ shift n (j+1) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold shift
  push_cast
  rw [(ZMod.natCast_eq_natCast_iff i j p).mpr e]

lemma roots_bound {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (rootsAt n p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := Polynomial.C (8*(n : ZMod p)+1) -
    Polynomial.C 4 * (Polynomial.X^3 * (Polynomial.X + Polynomial.C 1))
  have evalf (t : ZMod p) : f.eval t = 8*(n : ZMod p)+1-4*t^3*(t+1) := by
    simp [f,mul_assoc]
  have hf : f ≠ 0 := by
    intro e
    have h0 := evalf 0
    have h1 := evalf 1
    rw [e,Polynomial.eval_zero] at h0 h1
    have h8 : ((8:ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h1 - h0
    have hd := (ZMod.natCast_eq_zero_iff 8 p).mp h8
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have deg : f.natDegree ≤ 4 := by
    unfold f
    refine (Polynomial.natDegree_sub_le ..).trans (max_le (by rw [Polynomial.natDegree_C]; decide) ?_)
    refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_add_C]
  refine le_trans ?_ (f.roots.toFinset_card_le.trans (f.card_roots'.trans deg))
  apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p)+1)
  · intro i hi
    obtain ⟨_,h⟩ := mem_filter.mp hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    unfold shift at h
    push_cast at h
    change _ ∈ f.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, evalf]
    exact h
  · intro i hi j hj eq
    have h := (ZMod.natCast_eq_natCast_iff i j p).mp (add_right_cancel eq)
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h


lemma crt_iff {M p i a j : ℕ} (hc : M.Coprime p) :
    i ≡ (Nat.chineseRemainder hc a j).val [MOD M*p] ↔
      i ≡ a [MOD M] ∧ i ≡ j [MOD p] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  obtain ⟨e,f⟩ := (Nat.chineseRemainder hc a j).property
  exact ⟨fun h => ⟨h.1.trans e,h.2.trans f⟩,fun h => ⟨h.1.trans e.symm,h.2.trans f.symm⟩⟩

lemma survivor_partition {M p : ℕ} (hc : M.Coprime p) (hp : 0 < p)
    (n X a : ℕ) (s : Finset ℕ) :
    (survivors n X (insert p s) M a).card +
    ∑ j ∈ rootsAt n p, (survivors n X s (M*p) (Nat.chineseRemainder hc a j).val).card =
      (survivors n X s M a).card := by
  let W := survivors n X s M a
  let V := fun j => survivors n X s (M*p) (Nat.chineseRemainder hc a j).val
  have memV (i j : ℕ) : i ∈ V j ↔ i ∈ W ∧ i ≡ j [MOD p] := by
    simp only [V,W,mem_survivors,crt_iff]
    tauto
  have memR (j : ℕ) (hj : j ∈ rootsAt n p) : j < p :=
    mem_range.mp (mem_filter.mp hj).1
  have hdis : (↑(rootsAt n p) : Set ℕ).PairwiseDisjoint V := by
    intro j hj k hk ne
    refine Finset.disjoint_left.mpr fun i hij hik => ne ?_
    have h := ((memV i j).mp hij).2.symm.trans ((memV i k).mp hik).2
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (memR j hj),Nat.mod_eq_of_lt (memR k hk)] at h
  have hv : (rootsAt n p).biUnion V =
      W.filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    ext i
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨j,hj,hv⟩
      obtain ⟨h1,h2⟩ := (memV i j).mp hv
      exact ⟨h1,(same_residue h2).mpr (mem_filter.mp hj).2⟩
    · rintro ⟨hi,hd⟩
      exact ⟨i%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hp),
        (same_residue (Nat.mod_modEq i p)).mpr hd⟩,(memV i (i%p)).mpr
        ⟨hi,(Nat.mod_modEq i p).symm⟩⟩
  have hw : survivors n X (insert p s) M a =
      W.filter (fun i : ℕ => ¬ (p:ℤ) ∣ shift n (i+1)) := by
    ext i
    simp only [W,mem_filter,mem_survivors,Avoids,Finset.forall_mem_insert]
    tauto
  rw [hw, ← card_biUnion hdis,hv,add_comm]
  exact card_filter_add_card_filter_not _ 


noncomputable def density (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - ((rootsAt n p).card : ℝ)/p)

lemma sieve_estimate (n X : ℕ) (s : Finset ℕ) (hs : admissible s)
    (M a : ℕ) (hM : 0 < M) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤ 5^s.card := by
  induction s using Finset.induction_on generalizing M a with
  | empty => simpa [density] using empty_estimate n X M a hM
  | @insert p s hps ih =>
    obtain ⟨hp,hp5⟩ := hs p (mem_insert_self ..)
    have hco := hc p (mem_insert_self ..)
    have hss : admissible s := fun q hq => hs q (mem_insert_of_mem hq)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hss q hq).1).mpr (by rintro rfl; contradiction)⟩
    let V := fun j => survivors n X s (M*p) (Nat.chineseRemainder hco a j).val
    let e := fun j => ((V j).card : ℝ) - (X:ℝ)/(M*p:ℕ) * density n s
    have he : |∑ j ∈ rootsAt n p, e j| ≤ 4*5^s.card := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _j ∈ rootsAt n p, (5 : ℝ)^s.card :=
          sum_le_sum fun j _ => ih hss _ _ (Nat.mul_pos hM hp.pos) hcp
        _ = ((rootsAt n p).card : ℝ)*5^s.card := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 4*5^s.card := mul_le_mul_of_nonneg_right
          (by exact_mod_cast roots_bound hp hp5) (by positivity)
    have eq : ((survivors n X (insert p s) M a).card : ℝ) +
        ∑ j ∈ rootsAt n p, ((V j).card : ℝ) = (survivors n X s M a).card := by
      exact_mod_cast survivor_partition hco hp.pos n X a s
    have hd : density n (insert p s) =
        (1-((rootsAt n p).card:ℝ)/p)*density n s := prod_insert hps
    have e1 := ih hss M a hM hcc
    rw [card_insert_of_notMem hps,pow_succ,hd]
    rw [show ((survivors n X (insert p s) M a).card : ℝ) -
        (X:ℝ)/M*((1-((rootsAt n p).card:ℝ)/p)*density n s) =
        (((survivors n X s M a).card : ℝ) - (X:ℝ)/M*density n s)
          - ∑ j ∈ rootsAt n p, e j by
      unfold e
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←eq,Nat.cast_mul,←div_div]
      ring]
    exact (abs_sub ..).trans (by linarith)

end A270706
