import ActiveLink
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def Lone (l m t p c : ℕ) (T : Finset ℕ) : Prop :=
  Tested m t p c ∧ EvenFactors m t p c ∧ c ∉ factorWords T (4*l^2)

structure CommonPattern (l m t b p : ℕ) (T : Finset ℕ) : Prop where
  prime : p.Prime
  gap : GapThrough b p t m
  factors : ∀ c, Tested m t p c → ∀ s : ℕ, s.Prime → s ∣ c →
    p < s^(4*l) ∧ (2*(t+2:ℝ)*lg s ≤ m*lg (p*c) → s ∈ T) ∧
      ∀ z : ℕ, z.Prime → s ∣ z+32 → Small b (z+32) →
        (p*c)^(t+1) < (z+32)^(2*(t+2))
  exceptional : ∀ c, Lone l m t p c T → (p-32).Prime ∧ ∃ s ∈ T, s ∣ c
  unique : ∀ c d, Lone l m t p c T → Lone l m t p d T → c = d

lemma Retained.to_word (h : Retained l m t p) (hr : Regime l B) (hb : B^(4*l) < p)
    (T : Finset ℕ) (ht : ∀ s, LinkFactor l m t p s → s ∈ T)
    (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p*c)
    (hf : EvenFactors m t p c) (hne : a (i+1) ≠ p) :
    c ∈ factorWords T (4*l^2) := by
  have hl := hr.1
  have h2 := hc.1
  apply word_of_bound _ h.prime.pos (by omega : 0 < 4*l) (by omega)
  · intro s hs hd
    have ha := h.all_links hr hb hc hi he hf hne hs hd
    exact ⟨ht s ha,ha.1⟩
  have hv := (Nat.le_mul_of_pos_left c h.prime.pos).trans
    (hc.bound (by have := h.size; omega) h.ceil h.prime)
  exact (Nat.pow_le_pow_left hv _).trans
    (by rw [← pow_mul,show l*(4*l) = 4*l^2 by ring])

lemma Retained.pattern (h : Retained l m t p) (hr : Regime l B)
    (hb : B^(4*l) < p) (hs : Sealed b D) (hd : D < p) (h3 : a 3 < p)
    (T : Finset ℕ) (ht : ∀ s, LinkFactor l m t p s → s ∈ T) :
    CommonPattern l m t b p T := by
  have hl := hr.1
  have hm : 1 ≤ m := by have := h.size; omega
  have hp := hs.1.trans_lt hd
  have ex (c : ℕ) (hc : Lone l m t p c T) :
      ∃ i ≥ 4, a i = p*c ∧ a (i+1) = p := by
    obtain ⟨i,hi,he⟩ := h.current.use hm hc.1 hp h3
    exact ⟨i,hi,he,Classical.byContradiction fun hne => hc.2.2 (h.to_word hr hb T ht hc.1 hi he hc.2.1 hne)⟩
  refine ⟨h.prime,h.current.gap hs hd hm,?_,?_,?_⟩
  · intro c hc s hs' hd'
    obtain ⟨i,hi,he⟩ := h.current.use hm hc hp h3
    exact ⟨(h.factor_range hr hb hc hi he hs' hd').1,
      fun hh => ht s (h.partial hr hb hc hi he hs' hd' hh),
      fun z hz hdz hsm => h.gap hc hi he hs hd hs' hd' hz hdz hsm⟩
  · intro c hc
    obtain ⟨i,hi,he,hnext⟩ := ex c hc
    obtain ⟨hpp,s,hsd,hlink⟩ := h.entered hr hb hc.1 hi he hc.2.1 hnext
    exact ⟨hpp,s,ht _ hlink,hsd⟩
  intro c d hc hd'
  obtain ⟨i,hi,he,hnext⟩ := ex c hc
  obtain ⟨j,hj,he',hnext'⟩ := ex d hd'
  have hij := Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i))
    (Set.mem_Ici.mpr (Nat.succ_pos j)) (hnext.trans hnext'.symm))
  apply Nat.eq_of_mul_eq_mul_left h.prime.pos
  rw [← he,← he',hij]

#print axioms Retained.pattern


def CommonGroups (l m t : ℕ) : Prop :=
  ∃ K, ∀ b M A : ℕ, ∃ X ≥ A, ∃ P T : Finset ℕ, M < P.card ∧ T.card ≤ K ∧
    (∀ s ∈ T, X < s^(4*l) ∧ s ≤ X^(2*l) ∧ s.Prime ∧ GapThrough b s (t+1) m) ∧
    ∀ p ∈ P, X < p ∧ p ≤ X^2 ∧ CommonPattern l m t b p T

lemma common_activity (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hf : 2*m ≤ t+1) (ht : t ≤ l*m) (hcap : ∀ J, capCount J ≤ C)
    (h : ¬Scattered m t) (hs : Scattered m (t+1)) :
    CommonGroups l m t := by
  classical
  have hl := hr.1
  obtain ⟨K,U,hbound⟩ := hs.window (4*l) (2*l)
  refine ⟨K,fun b M A => ?_⟩
  obtain ⟨D,hD⟩ := seal_exists hnp b
  let V := max A (max U (max (B^(4*l)) (max (a 3) (D^(4*l)))))
  obtain ⟨X,hX,P,hP,hp⟩ := clear_collection hnp hl (by omega) ht hcap h M V
  unfold V at hX
  let T := (Finset.range (X^(2*l)+1)).filter (fun s => X < s^(4*l) ∧ ActiveAt m (t+1) s)
  have hT (s : ℕ) (hs : s ∈ T) : X < s^(4*l) ∧ s ≤ X^(2*l) ∧ ActiveAt m (t+1) s := by
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hs
    exact ⟨h2,Nat.le_of_lt_succ (Finset.mem_range.mp h1),h3⟩
  refine ⟨X,by omega,P,T,hP,hbound _ (by omega) _ hT,?_,?_⟩
  · intro s hts
    obtain ⟨hlo,hhi,hact⟩ := hT s hts
    have hlt : D < s := lt_of_not_ge fun hle => hlo.not_ge
      ((Nat.pow_le_pow_left hle _).trans (by omega))
    exact ⟨hlo,hhi,hact.1,hact.gap hD hlt (by omega)⟩
  intro p hp'
  obtain ⟨hlo,hhi,ha,hgood⟩ := hp p hp'
  have hd := Nat.le_self_pow (by omega : 4*l ≠ 0) D
  have hret : Retained l m t p := ⟨ha.1,ha,hgood,ht,hf,hm⟩
  refine ⟨hlo,hhi,hret.pattern hr (by omega) hD (by omega) (by omega) T ?_⟩
  intro s hs'
  obtain ⟨h1,h2,h3⟩ := hs'
  have hle := h2.trans ((Nat.pow_le_pow_left hhi l).trans_eq (pow_mul X 2 l).symm)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hlo.trans h1,h3⟩

theorem arithmetic_profiles (hnp : ¬Perm) :
    ∃ l ≥ 2, PackedPeaks l ∨ UniformRareHigh l ∨
      ∀ m ≥ l, ∃ t, 2*m ≤ t+1 ∧ t ≤ l*m ∧ CommonGroups l m t := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,?_⟩
  by_cases h : IncreasingPeaks
  · exact Or.inl (h.packed hnp hr)
  unfold IncreasingPeaks at h
  push Not at h
  obtain ⟨C,hcap⟩ := h
  refine Or.inr (or_iff_not_imp_left.mpr (fun hno m hm => ?_))
  have hns : ¬Scattered m (2*m-1) := by
    intro hs
    obtain ⟨K,D,hlow⟩ := scattered_low hr.1 hm hs
    exact hno (hlow.uniform hnp hr hm hcap)
  obtain ⟨t,hf,ht,hns,hs⟩ := maximal_activity hr hm hns
  exact ⟨t,hf,ht,common_activity hnp hr hm hf ht hcap hns hs⟩

#print axioms arithmetic_profiles
