import SpikeArithmetic
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}

def factorWords (P : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | n+1 => ((insert 1 P) ×ˢ factorWords P n).image (fun z => z.1*z.2)

lemma factor_one (P : Finset ℕ) (n : ℕ) : 1 ∈ factorWords P n := by
  induction n with
  | zero => simp [factorWords]
  | succ n ih =>
    rw [factorWords]
    exact Finset.mem_image.mpr ⟨(1,1),Finset.mem_product.mpr
      ⟨Finset.mem_insert_self _ _,ih⟩,one_mul _⟩

lemma factor_size (P : Finset ℕ) (n : ℕ) : (factorWords P n).card ≤ (P.card+1)^n := by
  induction n with
  | zero => simp [factorWords]
  | succ n ih =>
    rw [factorWords,pow_succ']
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_insert_le _ _) ih

lemma word_of_bound (P : Finset ℕ) (hp : 0 < p) (hl : 0 < l) (hc : 0 < c)
    (hbig : ∀ s : ℕ, s.Prime → s ∣ c → s ∈ P ∧ p < s^l)
    (he : c^l ≤ p^e) : c ∈ factorWords P e := by
  induction e generalizing c with
  | zero =>
    rw [pow_zero] at he
    have hle : c ≤ 1 := (Nat.le_self_pow hl.ne' _).trans he
    rw [show c = 1 by omega]
    exact factor_one _ _
  | succ n ih =>
    by_cases h1 : c = 1
    · rw [h1]; exact factor_one _ _
    have hq := Nat.minFac_prime h1
    have hh := hbig _ hq (Nat.minFac_dvd _)
    obtain ⟨t,ht⟩ := Nat.minFac_dvd c
    have ht0 : 0 < t := by
      by_contra! hle
      rw [show t = 0 by omega,mul_zero] at ht
      omega
    have hpow : t^l ≤ p^n := by
      conv_lhs at he => rw [ht,mul_pow]
      rw [pow_succ'] at he
      exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hh.2.le).trans he) hp
    have htw := ih ht0 (fun s hs hd =>
      hbig s hs (hd.trans (show t ∣ c by exact ht.symm ▸ dvd_mul_left _ _))) hpow
    rw [factorWords]
    exact Finset.mem_image.mpr ⟨(c.minFac,t),Finset.mem_product.mpr
      ⟨Finset.mem_insert_of_mem hh.1,htw⟩,ht.symm⟩

#print axioms word_of_bound


lemma RootReach.avoid (hr : RootReach b p) (hb : 35 ≤ b) (hh : RootHit p c)
    (hs : s.Prime) (hd : s ∣ c) : b < s ∧ Odd s := by
  have hge := hh.2.2.two_le
  have he : p*c-32+32 = p*c := by omega
  have hle : (p*c-32+32)^2 ≤ p^3 := by
    rw [he,mul_pow,pow_succ p 2]
    exact Nat.mul_le_mul_left _ hh.2.1
  have hgt : b < s := by
    by_contra! hlt
    exact hr.2.2 _ hh.2.2 (by rw [he]; exact dvd_mul_right _ _) hle
      ⟨s,hs,hlt,by rw [he]; exact hd.trans (dvd_mul_left _ _)⟩
  exact ⟨hgt,hs.odd_of_ne_two (by omega)⟩

def MissingSmall (b n m s : ℕ) : Prop :=
  ∀ z : ℕ, z.Prime → s ∣ z+32 → Small b (z+32) → m^n < (z+32)^(n+1)

lemma odd_large_factor {L : ℕ} (hm : ∀ x ≥ 35, Majorizes 3 x (x^L))
    (hr : RootReach b p) (hb : 35 ≤ b) (hn : 2 ≤ n)
    (hh : RootHit p c) (hno : ¬RootRegular b n p c)
    (hs : s.Prime) (hd : s ∣ c) :
    b < s ∧ Odd s ∧ p < s^(2*L) ∧ s^2 ≤ p ∧ MissingSmall b n (p*c) s ∧
      ∀ z : ℕ, z.Prime → s ∣ z+32 → Small b (z+32) → s^(3*n) < (z+32)^(n+1) := by
  obtain ⟨hbs,ho⟩ := hr.avoid hb hh hs hd
  have hmiss : MissingSmall b n (p*c) s := by
    intro z hz hd' hsm
    exact lt_of_not_ge (fun hle => hno ⟨hh,s,hs,hd,z,hz,hd',hsm,hle⟩)
  have hc := hh.1
  have hsc := Nat.le_of_dvd (by omega) hd
  have hsq := (Nat.pow_le_pow_left hsc 2).trans hh.2.1
  have hp := hr.1.pos
  refine ⟨hbs,ho,?_,hsq,hmiss,?_⟩
  · by_contra! hle
    apply (hm s (by omega)).2 s le_rfl hs ho
    intro z hz hd' hl hsm
    have hsm' : Small b (z+32) := by
      obtain ⟨t,ht,htb,htd⟩ := hsm
      exact ⟨t,ht,by omega,htd⟩
    apply (hmiss z hz hd' hsm').not_ge
    have hs' := Nat.pow_le_pow_left hl (n+1)
    apply hs'.trans
    rw [← pow_mul]
    calc
      _ ≤ s^(2*L*n) := Nat.pow_le_pow_right hs.pos (by nlinarith)
      _ = (s^(2*L))^n := pow_mul _ _ _
      _ ≤ (p*c)^n := Nat.pow_le_pow_left (hle.trans (Nat.le_mul_of_pos_right _ (by omega))) _
  intro z hz hd' hsm
  have hh' : s^3 ≤ p*c := by rw [pow_succ]; exact Nat.mul_le_mul hsq hsc
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hh' _).trans_lt (hmiss z hz hd' hsm)


def RareFactor (b n L p s : ℕ) : Prop :=
  s.Prime ∧ b < s ∧ Odd s ∧ p < s^(2*L) ∧ s^2 ≤ p ∧
  (∃ c, RootHit p c ∧ s ∣ c ∧ MissingSmall b n (p*c) s) ∧
  ∀ z : ℕ, z.Prime → s ∣ z+32 → Small b (z+32) → s^(3*n) < (z+32)^(n+1)

lemma collect_rare {L : ℕ} (hL : 1 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L))
    (hr : RootReach b p) (hb : 35 ≤ b) (hn : 2 ≤ n) :
    ∃ E : Finset ℕ, (∀ s ∈ E, RareFactor b n L p s) ∧
      (rootHits p).card ≤ (regularHits b n p).card + (E.card+1)^L := by
  classical
  let T := rootHits p \ regularHits b n p
  let E := T.biUnion Nat.primeFactors
  have hf (c : ℕ) (hc : c ∈ T) (s : ℕ) (hs : s.Prime) (hd : s ∣ c) :
      RareFactor b n L p s := by
    obtain ⟨hc,hnc⟩ := Finset.mem_sdiff.mp hc
    have hh := mem_rootHits.mp hc
    obtain ⟨hbs,ho,hl,hsq,hmiss,hg⟩ := odd_large_factor hm hr hb hn hh
      (fun he => hnc (mem_regularHits.mpr he)) hs hd
    exact ⟨hs,hbs,ho,hl,hsq,⟨c,hh,hd,hmiss⟩,hg⟩
  refine ⟨E,?_,?_⟩
  · intro s hs
    obtain ⟨c,hc,hsc⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hsc
    exact hf c hc s hpr hd
  have hsub : rootHits p ⊆ regularHits b n p ∪ factorWords E L := by
    intro c hc
    by_cases hreg : c ∈ regularHits b n p
    · exact Finset.mem_union_left _ hreg
    have hct : c ∈ T := Finset.mem_sdiff.mpr ⟨hc,hreg⟩
    have hh := mem_rootHits.mp hc
    have hc' := hh.1
    apply Finset.mem_union_right
    apply word_of_bound E hr.1.pos (by omega : 0 < 2*L) (by omega)
    · intro s hs hd
      exact ⟨Finset.mem_biUnion.mpr ⟨c,hct,Nat.mem_primeFactors.mpr ⟨hs,hd,by omega⟩⟩,
        (hf c hct s hs hd).2.2.2.1⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left hh.2.1 _
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (factor_size E L) _))

theorem root_distribution (hn : ¬Perm) :
    ∃ l ≥ 2, ∃ L ≥ 1, ∀ n ≥ 2, ∃ K ≥ 1, ∀ b ≥ 35, ∀ M, ∃ p > M,
      RootReach b p ∧ ∃ S E : Finset ℕ, RootFan l b p S ∧
        (∀ s ∈ E, RareFactor b n L p s) ∧
        (rootHits p).card ≤ K * (S.card+1) + (E.card+1)^L := by
  obtain ⟨l,hl,h⟩ := root_fan_obstruction hn
  obtain ⟨L,hL,hm⟩ := polynomial_majorant
  refine ⟨l,hl,L,hL,fun n hn => ?_⟩
  obtain ⟨K,hK,h'⟩ := h n hn
  refine ⟨K,hK,fun b hb M => ?_⟩
  obtain ⟨p,hp,hr,S,hS,hh⟩ := h' b M
  obtain ⟨E,he,hct⟩ := collect_rare hL hm hr hb hn
  exact ⟨p,hp,hr,S,E,hS,he,hct.trans (Nat.add_le_add hh le_rfl)⟩

#print axioms root_distribution

