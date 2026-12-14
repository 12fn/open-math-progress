import PeakSizes
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

open scoped Classical in
noncomputable def activeSet (m t X : ℕ) :=
  (Finset.range (X+1)).filter (ActiveAt m t)

lemma mem_active : p ∈ activeSet m t X ↔ p ≤ X ∧ ActiveAt m t p := by
  classical
  rw [activeSet,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

noncomputable def activeCount (m t X : ℕ) := (activeSet m t X).card

lemma beyond_limit (hr : Regime l B) (h : l*m < t) :
    Few (activeCount m t) := by
  apply (Few.const B).smaller
  intro X _
  apply le_trans _ (Finset.card_range B).le
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_range.mpr (lt_of_not_ge fun hle =>
    h.not_ge ((mem_active.mp hp).2.limited hr hle))

lemma last_power_activity (hr : Regime l B) (h : ¬Few (activeCount m (2*m-1))) :
    ∃ t, 2*m ≤ t+1 ∧ t ≤ l*m ∧ ¬Few (activeCount m t) ∧ Few (activeCount m (t+1)) := by
  let S := {t : ℕ | ¬Few (activeCount m t)}
  have hb : BddAbove S :=
    ⟨l*m,fun _ ht => le_of_not_gt (fun hh => ht (beyond_limit hr hh))⟩
  have hs : sSup S ∈ S := Nat.sSup_mem (show S.Nonempty from ⟨_,h⟩) hb
  have ht := le_csSup hb (show 2*m-1 ∈ S from h)
  refine ⟨sSup S,by omega,le_of_not_gt (fun h => hs (beyond_limit hr h)),hs,?_⟩
  by_contra hno
  exact Nat.not_succ_le_self _ (le_csSup hb (show sSup S+1 ∈ S from hno))

lemma pool_from_activity (hm : 1 ≤ m) (hx : X^2 ≤ Y) :
    (nearPool l m X).card ≤ activeCount m (2*m-1) Y := by
  apply Finset.card_le_card
  intro s hs
  obtain ⟨⟨hp,i,hi,hd,hy⟩,_,hhi⟩ := mem_nearPool.mp hs
  refine mem_active.mpr ⟨hhi.trans hx,hp,i,hi,hd,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact hy

noncomputable def lowTally (l m X : ℕ) :=
  activeCount m (2*m-1) (X^(2*highWidth l))
noncomputable def lowDepth (l m X : ℕ) := 4*m + 9*(lowTally l m X+1)
noncomputable def lowPeaks (l X : ℕ) := peakSize (X^(3*highWidth l))
noncomputable def lowLimit (l m X : ℕ) :=
  wideLimit l (lowDepth l m X) (lowTally l m X) (lowPeaks l X) + 1

lemma low_estimates (hl : 2 ≤ l) (ha : Few (activeCount m (2*m-1)))
    (hp : Few peakSize) : Few (lowDepth l m) ∧ Few (lowLimit l m) := by
  have hw : 0 < highWidth l := by unfold highWidth; positivity
  have ht : Few (lowTally l m) := ha.compose_power (by omega)
  have hc : Few (lowPeaks l) := hp.compose_power (by omega)
  have hn : Few (lowDepth l m) :=
    (Few.const _).add ((Few.const _).mul (ht.add (Few.const 1)))
  have hq : Few (fun X => divisions l (lowDepth l m X)) :=
    (Few.const _).mul (hn.add (Few.const 1))
  have hf := (ht.add (Few.const 1)).power (show 1 ≤ 4*l by omega)
  exact ⟨hn,(hf.add ((hq.mul hc).add (Few.const 1))).add (Few.const 1)⟩

#print axioms low_estimates


lemma HighWitness.first (h : HighWitness l n p Y) (hn : 1 ≤ n) :
    ∃ Z ≤ Y, HighWitness l n p Z ∧ (allThrough p Z).card ≤ (wideHits n p).card + 1 := by
  classical
  let test (c : ℕ) := (p*c-32).Prime ∧ (2*n+1:ℝ)*lg p < n*lg (p*c)
  obtain ⟨d,hd⟩ := h.dvd
  have ht : test d := by unfold test; rw [← hd]; exact ⟨h.shift,h.high⟩
  have hex : ∃ c, test c := ⟨d,ht⟩
  let c := Nat.find hex
  have hc : test c := Nat.find_spec hex
  have hl : p*c ≤ Y := by rw [hd]; exact Nat.mul_le_mul_left p (Nat.find_min' hex ht)
  obtain ⟨i,hi,hdiv,hle⟩ := h.used
  refine ⟨p*c,hl,⟨h.prime,dvd_mul_right _ _,hc.1,hc.2,hl.trans h.bound,
    ⟨i,hi,hdiv,hl.trans hle⟩⟩,?_⟩
  apply le_trans _ (Finset.card_insert_le c _)
  apply Finset.card_le_card
  intro v hv
  obtain ⟨h2,hpc,hpr⟩ := (mem_allThrough h.prime).mp hv
  have hvc := Nat.le_of_mul_le_mul_left hpc h.prime.pos
  rcases hvc.eq_or_lt with he|hlt
  · exact Finset.mem_insert.mpr (Or.inl he)
  apply Finset.mem_insert.mpr
  apply Or.inr
  apply (mem_wideHits hn h.prime).mpr
  refine ⟨⟨h2,le_of_not_gt ?_⟩,hpr⟩
  intro hgt
  apply Nat.find_min hex hlt
  refine ⟨hpr,?_⟩
  rw [lg_prod h.prime.pos (by omega)]
  linarith

#print axioms HighWitness.first
