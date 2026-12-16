import FirstReturn
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def ExitPrime (l Y p : ℕ) : Prop := ∃ i, Exit (Y^l) i ∧ Shared p i

lemma ExitPrime.active (h : ExitPrime l Y p) : Participates p := by
  obtain ⟨i,_,hs⟩ := h
  exact ⟨i,hs⟩

lemma ExitPrime.range (h : ExitPrime l Y p) (hr : Regime l B) (hy : B ≤ Y) :
    Y < p ∧ p ≤ Y^l := by
  obtain ⟨i,he,hs⟩ := h
  obtain ⟨h1,h2,_⟩ := exit_product (hr.2.2.1 _ hy).2 he hs
  exact ⟨h1,h2⟩

lemma exit_family (l Y : ℕ) : ∃ P : Finset ℕ, P.card = exitNumber l Y ∧
    ∀ p ∈ P, ExitPrime l Y p := by
  classical
  let := Fintype.ofFinite (Exits (Y^l))
  let f (x : Exits (Y^l)) := joint x.val
  have hf (x : Exits (Y^l)) : Shared (f x) x.val := joint_spec x.property.1
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (exit_unique x.property y.property (hf x) (by rw [he]; exact hf y))
  refine ⟨Finset.univ.image f,?_,fun p hp => ?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,exitNumber,Nat.card_eq_fintype_card]
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨x.val,x.property,hf x⟩

structure ExitWitness (l b Y p : ℕ) : Prop where
  prime : p.Prime
  lo : Y < p
  hi : p ≤ Y^l
  pair : ∃ v w : ℕ, (v-32).Prime ∧ (w-32).Prime ∧ v ≠ w ∧ p ∣ v ∧ p*Y < v ∧
    v ≤ p^l ∧ Y^l < w ∧ w ≤ p^l ∧ ClearTo b p v ∧
    (∃ r : ℕ, r.Prime ∧ r ∣ v ∧ r ∣ w) ∧
    ∀ s : ℕ, s.Prime → s ∣ v → Y < s ∧ w ≤ s^l ∧ ClearTo b s w

lemma ExitPrime.witness (h : ExitPrime l Y p) (hr : Regime l B) (hy : B ≤ Y)
    (hs : Sealed b D) (hd : D ≤ Y) : ExitWitness l b Y p := by
  obtain ⟨i,he,hp⟩ := h
  have hi := he.1
  have hc := (hr.2.2.1 _ hy).2
  obtain ⟨hlo,hhi,hv⟩ := exit_product hc he hp
  have hb := (hr.2.2.1 p (hy.trans hlo.le)).2
  have ha := (a_odd_and_ge_35 hi).2
  have hh := (a_odd_and_ge_35 (Nat.le_succ_of_le hi)).2
  have hh' := hd.trans_lt hlo
  have h1 := hh'.trans_le (Nat.le_of_dvd (by omega : 0 < a i) hp.2.2.1)
  have h2 := hh'.trans_le (Nat.le_of_dvd
    ((by decide : 0 < 35).trans_le hh) hp.2.2.2)
  obtain ⟨r,hg⟩ := has_shared (i+1) (by omega)
  refine ⟨hp.2.1,hlo,hhi,a (i+1),a (i+2),sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos (i+1))),
    a_ne_of_lt (Nat.succ_pos i) (Nat.lt_succ_self _),hp.2.2.2,hv,
    hb _ hi _ hp.2.1 hp.2.2.1 le_rfl,he.2.2.2,
    hb _ hg.1 _ hp.2.1 hp.2.2.2 le_rfl,hs.2 _ hi h1 _ hp.2.1 hp.2.2.1,
    ⟨r,hg.2⟩,fun s hsp hsd => ?_⟩
  have hgt : Y < s := lt_of_not_ge fun hle =>
    he.2.2.2.not_ge (hc _ hg.1 _ hsp hsd hle)
  exact ⟨hgt,(hr.2.2.1 s (hy.trans hgt.le)).2 _ hg.1 _ hsp hsd le_rfl,
    hs.2 _ hg.1 h2 _ hsp hsd⟩

#print axioms ExitPrime.witness

def BaseMinimum (l X : ℕ) : Prop :=
  ∀ Y ≥ X, exitNumber l X ≤ exitNumber l Y

lemma base_minimum (l M : ℕ) : ∃ X ≥ M, BaseMinimum l X := by
  let S := {k | ∃ X ≥ M, exitNumber l X = k}
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  obtain ⟨X,hx,he⟩ := hs
  exact ⟨X,hx,fun Y hy => he.le.trans
    (Nat.sInf_le (show exitNumber l Y ∈ S from ⟨Y,hx.trans hy,rfl⟩))⟩

lemma Hit.desert_of_not (he : p ≤ X^e) (hne : e ≠ 0) (h : ¬Hit X p) : Desert e p := by
  intro c hc hcp hpr
  exact h (Hit.iff_prime.mpr ⟨c,(Nat.pow_le_pow_iff_left hne).mp (hcp.trans he),hc,hpr⟩)

lemma BaseMinimum.good (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X)
    (hy : X^l ≤ Y) : ∃ p, ExitPrime l Y p ∧ ¬ Hit X p := by
  have hl := hr.1
  have hle := (Nat.le_self_pow (by omega : l ≠ 0) X).trans hy
  obtain ⟨P,hP,hp⟩ := exit_family l Y
  by_contra! hn
  apply (early_count hr hx P ?_).not_ge (by rw [hP]; exact h _ hle)
  exact fun p hpt => ⟨hy.trans_lt ((hp p hpt).range hr (hx.trans hle)).1,
    (hp p hpt).active,hn p (hp p hpt)⟩

#print axioms BaseMinimum.good

lemma early_exceptions (hr : Regime l B) (hx : B ≤ X) :
    ∃ R : Finset ℕ, R.card < exitNumber l X ∧ ∀ r, r ∈ R ↔ EarlyHit l X r := by
  have hf : {r | EarlyHit l X r}.Finite := by
    by_contra hn
    obtain ⟨P,hP,he⟩ := Set.Infinite.exists_subset_card_eq hn (exitNumber l X)
    exact (early_count hr hx P (fun _ h => hP h)).ne he
  have hm (r : ℕ) : r ∈ hf.toFinset ↔ EarlyHit l X r := hf.mem_toFinset
  exact ⟨hf.toFinset,early_count hr hx _ (fun r h => (hm r).mp h),hm⟩

lemma BaseMinimum.families (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) :
    ∃ R : Finset ℕ, (∀ r, r ∈ R ↔ EarlyHit l X r) ∧
      ∀ Y ≥ X^l, ∃ P : Finset ℕ, R.card < P.card ∧ exitNumber l X ≤ P.card ∧
        ∀ p ∈ P, ExitWitness l b Y p ∧ ExitPrime l Y p ∧ (Hit X p ↔ p ∈ R) := by
  have hl := hr.1
  obtain ⟨R,hR,hm⟩ := early_exceptions hr hx
  refine ⟨R,hm,fun Y hy => ?_⟩
  have hle := (Nat.le_self_pow (by omega : l ≠ 0) X).trans hy
  obtain ⟨P,hP,hp⟩ := exit_family l Y
  have hl' := (h Y hle).trans_eq hP.symm
  refine ⟨P,hR.trans_le hl',hl',fun p hpt => ?_⟩
  have he := hp p hpt
  have hw := he.witness hr (hx.trans hle) hs (hd.trans hle)
  exact ⟨hw,he,fun hh => (hm p).mpr ⟨hy.trans_lt hw.lo,he.active,hh⟩,
    fun hh => ((hm p).mp hh).2.2⟩

lemma BaseMinimum.many (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) :
    ∃ P : Finset ℕ, exitNumber l X < P.card ∧ ∀ p ∈ P,
      X^l < p ∧ p ≤ X^(l^3) ∧ Desert (l^3) p ∧
      ∃ Y, ExitPrime l Y p ∧ ExitWitness l b Y p := by
  classical
  have hl := hr.1
  have hlo := hr.2.1.trans hx
  obtain ⟨R,hR,hF⟩ := h.families hr hx hs hd
  obtain ⟨S,hS,hS',hs'⟩ := hF _ le_rfl
  have hv := Nat.le_self_pow (by omega : l ≠ 0) (X^l)
  obtain ⟨T,hT,hT',ht⟩ := hF _ hv
  have hdis : Disjoint S T := Finset.disjoint_left.mpr (fun p hp hpt =>
    (ht p hpt).1.lo.not_ge (hs' p hp).1.hi)
  have hcard := Finset.card_union_of_disjoint hdis
  have hlower := Finset.le_card_sdiff (t := S ∪ T) (s := R)
  refine ⟨(S ∪ T) \ R,by omega,fun p hp => ?_⟩
  obtain ⟨hp,hnot⟩ := Finset.mem_sdiff.mp hp
  have hex : X^l < p ∧ p ≤ ((X^l)^l)^l ∧ ¬ Hit X p ∧
      ∃ Y, ExitPrime l Y p ∧ ExitWitness l b Y p := by
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨hw,he,hm⟩ := hs' p hp
      exact ⟨hw.lo,hw.hi.trans (Nat.le_self_pow (by omega) _),mt hm.mp hnot,_,he,hw⟩
    obtain ⟨hw,he,hm⟩ := ht p hp
    exact ⟨hv.trans_lt hw.lo,hw.hi,mt hm.mp hnot,_,he,hw⟩
  obtain ⟨hlo',hhi,hno,hf⟩ := hex
  rw [← pow_mul,← pow_mul,show l*(l*l) = l^3 by ring] at hhi
  exact ⟨hlo',hhi,Hit.desert_of_not hhi (by positivity) hno,hf⟩

#print axioms BaseMinimum.many
