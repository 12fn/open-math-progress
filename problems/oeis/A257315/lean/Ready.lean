import RunAlternative
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

variable {hnp : ¬Perm}

lemma following_interval (hnp : ¬Perm) (hij : i < j) (hj : j ≤ following hnp i) :
    joint j = joint (i+1) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj' ih =>
    have he : joint j = joint (j+1) := by
      by_contra hn
      exact (Nat.lt_of_succ_le hj).not_ge (following_min hnp hj' hn)
    exact he.symm.trans (ih (by omega))

def Ready (hnp : ¬Perm) (V n i : ℕ) : Prop :=
  ∀ j < n, JHigh V (advance hnp j i)

lemma before_advance (hnp : ¬Perm) (hi : V < joint i)
    (hr : Ready hnp V n i) (hik : i ≤ k) (hk : k ≤ advance hnp n i) :
    V < joint k := by
  induction n with
  | zero =>
    rw [advance_zero] at hk
    rwa [le_antisymm hk hik]
  | succ n ih =>
    rcases le_or_gt k (advance hnp n i) with h|h
    · exact ih (fun j hj => hr j (by omega)) h
    rw [advance_step] at hk
    rw [following_interval hnp h hk]
    exact (hr n (Nat.lt_succ_self _)).2.2

def StoppedAt (V i j : ℕ) : Prop :=
  i ≤ j ∧ JDown V j ∧ ∀ k, i ≤ k → k ≤ j → V < joint k

lemma first_stop (hnp : ¬Perm) (hi : JChange i) (hv : V < joint i)
    (h : ¬Ready hnp V n i) : ∃ j < n, StoppedAt V i (advance hnp j i) := by
  classical
  unfold Ready at h
  push Not at h
  let j := Nat.find h
  have hj : j < n ∧ ¬JHigh V (advance hnp j i) := Nat.find_spec h
  have hr : Ready hnp V j i := by
    intro k hk
    exact Classical.byContradiction fun hn =>
      hk.not_ge (Nat.find_min' h ⟨hk.trans hj.1,hn⟩)
  have he : i ≤ advance hnp j i := (advance_strict hnp i).monotone (Nat.zero_le j)
  have hh {k : ℕ} := before_advance (k := k) hnp hv hr
  have hg := hh he le_rfl
  have hc := hi.advance hnp j
  exact ⟨j,hj.1,he,⟨hc.1,hg,le_of_not_gt fun hgt => hj.2 ⟨hc,hg,hgt⟩⟩,
    fun _ hki hkj => hh hki hkj⟩

lemma many_before (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hj : JChange j) (hi : JChange i) (hji : j < i) (hjx : joint j ≤ X)
    (hix : X^(l^n) < joint i) : advance hnp n j < i := by
  have hl := hr.1
  have hb := hr.2.1.trans hx
  induction n with
  | zero => exact hji
  | succ n ih =>
    have hw := Nat.pow_le_pow_right (by omega : 0 < X)
      (Nat.pow_le_pow_right (by omega : 0 < l) (Nat.le_succ n))
    have hh := following_min hnp (ih (hw.trans_lt hix)) hi.2
    rw [advance_step]
    apply hh.lt_of_ne
    intro he
    have hb' := advance_bound (m := 0) hnp hr hx hj (by simpa using hjx) (n+1)
    rw [Nat.zero_add,advance_step,he] at hb'
    exact hix.not_ge hb'

lemma earlier_ready (hnp : ¬Perm) (hr : Regime l B) (hv : B ≤ V)
    (hj : joint 2 ≤ V) (hi : JChange i) (hhi : (V^l)^(l^n) < joint i) :
    ∃ u < i, joint u ≤ V^l ∧ joint u < joint (u+1) ∧ Ready hnp V n u ∧
      ∀ k, u ≤ k → k ≤ i → V < joint k := by
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) V
  have hhi' := (Nat.le_self_pow (pow_pos (by omega : 0 < l) n).ne' (V^l)).trans_lt hhi
  have hi' : 2 < i := hi.1.lt_of_ne (fun he => hhi'.not_ge (he ▸ hj.trans hle))
  obtain ⟨u,hu,hui,hlo,hnext⟩ := final_before (P := fun t => joint t ≤ V^l)
    (hj.trans hle) hi'
  have hall (k : ℕ) (huk : u < k) (hki : k ≤ i) : V^l < joint k := by
    rcases hki.eq_or_lt with rfl|hlt
    · exact hhi'
    exact lt_of_not_ge (hnext k huk hlt)
  have hup : JUp (V^l) u := ⟨hu,hlo,hall _ (by omega) hui⟩
  have hc : JChange u := ⟨hu,(hlo.trans_lt hup.2.2).ne⟩
  have ha (k : ℕ) (huk : u ≤ k) (hki : k ≤ i) : V < joint k := by
    rcases huk.eq_or_lt with rfl|hlt
    · exact (hup.band hr hv).1
    exact hle.trans_lt (hall k hlt hki)
  have htop := many_before hnp hr (hv.trans hle) hc hi hui hlo hhi
  refine ⟨u,hui,hlo,hlo.trans_lt hup.2.2,?_,ha⟩
  intro j hj'
  have hlo' : u ≤ advance hnp j u := (advance_strict hnp u).monotone (Nat.zero_le j)
  have hhi'' : advance hnp j u < i := ((advance_strict hnp u) hj').trans htop
  exact ⟨hc.advance hnp j,ha _ hlo' hhi''.le,ha _ (by omega) hhi''⟩

#print axioms earlier_ready

def Repair (hnp : ¬Perm) (V n i j u : ℕ) : Prop :=
  (j = n ∧ u = i) ∨
  (j < n ∧ u < i ∧ StoppedAt V i (advance hnp j i) ∧ ∀ k, u ≤ k → k ≤ i → V < joint k)

lemma repair_exists (hnp : ¬Perm) (hr : Regime l B) (hv : B ≤ V)
    (hj : joint 2 ≤ V) (hi : JChange i) (hhi : (V^l)^(l^n) < joint i) :
    ∃ j ≤ n, ∃ u, joint u ≤ joint i ∧ Ready hnp V n u ∧
      (joint i < joint (i+1) → joint u < joint (u+1)) ∧ Repair hnp V n i j u := by
  by_cases h : Ready hnp V n i
  · exact ⟨n,le_rfl,i,le_rfl,h,id,Or.inl ⟨rfl,rfl⟩⟩
  have hl := hr.1
  have ht := (Nat.le_self_pow (pow_pos (by omega : 0 < l) n).ne' (V^l)).trans_lt hhi
  have hv' := (Nat.le_self_pow (by omega : l ≠ 0) V).trans_lt ht
  obtain ⟨j,hj',hs⟩ := first_stop hnp hi hv' h
  obtain ⟨u,hu,hlo,hup,hg,hc⟩ := earlier_ready hnp hr hv hj hi hhi
  exact ⟨j,hj'.le,u,hlo.trans ht.le,hg,fun _ => hup,Or.inr ⟨hj',hu,hs,hc⟩⟩

lemma Repair.separate (h : Repair hnp V n i j u) (h' : Repair hnp V n k j u)
    (hk : JChange k) (hik : i < k) : False := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2,h3,h4⟩
  · rcases h' with h'|h' <;> omega
  rcases h' with h'|⟨_,hu,hk',hle⟩
  · omega
  have hl := advance_mono hnp hk hik j
  have hdown := h3.2.1.2.2
  have hi := h3.1
  rcases le_total (advance hnp j i+1) k with ht|ht
  · exact (hle _ (by omega) ht).not_ge hdown
  exact (hk'.2.2 _ ht hl).not_ge hdown

lemma repair_set (hnp : ¬Perm) (hr : Regime l B) (hv : B ≤ V)
    (hj : joint 2 ≤ V) (S : Finset ℕ)
    (hS : ∀ i ∈ S, JChange i ∧ (V^l)^(l^n) < joint i ∧ joint i ≤ W ∧ joint i < joint (i+1)) :
    ∃ T : Finset ℕ, S.card ≤ (n+1)*T.card ∧
      ∀ u ∈ T, joint u ≤ W ∧ Ready hnp V n u ∧ joint u < joint (u+1) := by
  classical
  choose! g hg f hf using fun i hi =>
    repair_exists hnp hr hv hj (hS i hi).1 (hS i hi).2.1
  let T := S.image f
  refine ⟨T,?_,fun u hu => ?_⟩
  · rw [← Finset.card_range (n+1),← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun i => (g i,f i))
    · exact fun i hi => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hg i hi)),Finset.mem_image_of_mem _ hi⟩
    intro i hi k hk he
    have hr' := (hf k hk).2.2.2
    have he' : g i = g k ∧ f i = f k := Prod.mk.inj he
    rw [← he'.1,← he'.2] at hr'
    rcases lt_trichotomy i k with hl|hl|hl
    · exact ((hf _ hi).2.2.2.separate hr' (hS _ hk).1 hl).elim
    · exact hl
    exact (hr'.separate (hf _ hi).2.2.2 (hS _ hi).1 hl).elim
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨(hf _ hi).1.trans (hS _ hi).2.2.1,(hf _ hi).2.1,(hf _ hi).2.2.1 (hS _ hi).2.2.2⟩

#print axioms repair_set
