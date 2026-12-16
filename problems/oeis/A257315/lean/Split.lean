import Logarithm
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t K : ℕ}

def CleanClose (l : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^2 < Y ∧ Y^l ≤ q^(2*l+2) ∧ q ∣ Y ∧ (Y-32).Prime ∧ ClearTo A q Y

def HighRatio (l : ℕ) : Prop :=
  ∀ D b k : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^(2*l+2) < Y^l ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k

def Abundant (l : ℕ) : Prop :=
  ∀ D b k d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^(2*l+2) < Y^l ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k ∧ (Nat.log 2 q)^d < (allSet q Y).card

lemma high_abundant (hl : 1 ≤ l) (hr : HighRatio l) (hno : ¬SparseProgressions l) :
    Abundant l := by
  unfold SparseProgressions at hno
  push Not at hno
  intro D b k d
  obtain ⟨M,c,hm⟩ := hno 1 d
  obtain ⟨A,ha,hA,q,hq,hq',hp,Y,hx,hy,hd,hp',hcl,hrat⟩ :=
    hr (max D M) (max b c) k
  have haq := (Nat.le_self_pow (pow_pos hl 3).ne' _).trans_lt hq
  have hc (r : ℕ) (hr : r ≤ max b c) : ClearTo r q Y := by
    rintro p hpp hd hle ⟨s,hs,hsr,hsd⟩
    exact hcl p hpp hd hle ⟨s,hs,hsr.trans hr,hsd⟩
  refine ⟨A,by omega,hA,q,hq,hq',hp,Y,hx,hy,hd,hp',hc _ (le_max_left _ _),hrat,?_⟩
  simpa using hm q (by omega) hp Y hx hy hd hp' (hc _ (le_max_right _ _))

lemma smallSet_empty_iff : (smallSet A q Y).card = 0 ↔ ClearTo A q Y := by
  classical
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h p hpp hd hle hsm
    apply h (p+32)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hd,
      by simpa using hpp,hsm⟩
  intro h m hm
  obtain ⟨hr,hd,hp,hsm⟩ := Finset.mem_filter.mp hm
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have := hp.two_le
  have he : m-32+32 = m := by omega
  exact h _ hp (by rwa [he]) (by rwa [he]) (by rwa [he])


lemma split_at_power (h : ¬Perm) (hl : 2 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) :
    CleanClose l ∨ Abundant l ∨ SparseProgressions l := by
  by_cases hn : SparseProgressions l
  · exact Or.inr (Or.inr hn)
  by_cases hh : HighRatio l
  · exact Or.inr (Or.inl (high_abundant (by omega) hh hn))
  by_cases he : CleanClose l
  · exact Or.inl he
  unfold CleanClose at he
  unfold HighRatio at hh
  push Not at he hh
  obtain ⟨D,h1⟩ := he
  obtain ⟨E,b,K,h2⟩ := hh
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let T := max 35 (max M (max B (max D E)))
  have ht : 35 ≤ T := le_max_left _ _
  have hc' (n : ℕ) (hn : T ≤ n) := hc n (by unfold T at hn; omega)
  have hcount (A : ℕ) (ha : T ≤ A) (i q : ℕ) (hs : Shared q i)
      (hw : A^(l^3) < q) (hq : q ≤ A^(l^(l+5))) (_ : q^2 < a (i+1))
      (hhi : q^(2*l+2) < a (i+1)^l) :
      (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card := by
    have hqa := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hw
    have hle := (hc' q (ha.trans hqa.le)).2 i hs.1 q hs.2.1 hs.2.2.1 le_rfl
    unfold T at ha
    exact le_of_not_gt (h2 A (by omega) (by omega) q hw hq hs.2.1 _ hhi hle hs.2.2.2
      (sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)))
      (clear_departure hM hs.1 hs.2.1 hs.2.2.1 (by omega)))
  apply False.elim
  apply hn
  refine RatioBound.sparse (B := T) (K := K) ⟨hl,ht,hc',?_,hcount⟩ h
  intro A ha i q hs hw hq hbig
  by_contra! hz
  have hz' := Nat.eq_zero_of_le_zero hz
  have hp := sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  rcases le_or_gt (a (i+1)^l) (q^(2*l+2)) with hlow|hhigh
  · unfold T at ha
    exact h1 A (by omega) (by omega) q hw hq hs.2.1 _ hbig hlow hs.2.2.2 hp
      (smallSet_empty_iff.mp hz')
  have hle := hcount A ha i q hs hw hq hbig hhigh
  have hall : 0 < (allSet q (a (i+1))).card :=
    Finset.card_pos.mpr ⟨a (i+1),Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hs.2.2.2,hp⟩⟩
  rw [hz',mul_zero] at hle
  omega


theorem arithmetic_split (h : ¬Perm) :
    ∃ L ≥ 2, ∀ l ≥ L, CleanClose l ∨ Abundant l ∨ SparseProgressions l := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨L+1,by omega,?_⟩
  intro l hl
  apply split_at_power (B := max 35 B) h (by omega)
  intro n hn
  obtain ⟨h1,h2⟩ := hB n (by omega)
  have hle : n^L ≤ n^l := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩

#print axioms arithmetic_split

