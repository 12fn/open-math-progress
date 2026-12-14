import Fault
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def NearlyPure (H : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ 17*H < 24*lg p ∧ lg p ≤ H ∧ OneFault p ∧
  ((p-32).Prime ∨ ∃ q : ℕ, q.Prime ∧ 17*H < 24*lg q ∧ lg q ≤ H ∧ (p*q-32).Prime) ∧
  ∃ r t : ℕ, r.Prime ∧ H < lg r ∧ 0 < t ∧ 17 * lg (r*t) ≤ 24 * lg p ∧ (p*(r*t)-32).Prime

lemma MarkUp.nearly (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hc : OneFault (joint i)) : NearlyPure H (joint i) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hb := w.base_lt.1.trans (h.high w hf).1
  have hh := hf.2 i hs.1 _ hs.2.1.two_le hs.2.2.1
  obtain ⟨r,t,hr,hr',ht,he⟩ := h.pair
  rw [max_eq_right hb.le,he,lg_prod hs.2.1.pos (Nat.mul_pos hr.pos ht)] at hh
  refine ⟨hs.2.1,(h.high w hf).2,h.log_floor.1,hc,?_,r,t,hr,hr',ht,by linarith,?_⟩
  · have hx : (a i - 32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
    rcases (h.small_term w hf).2 with he|⟨q,hq,hql,hqu,he⟩
    · exact Or.inl (by rwa [he] at hx)
    exact Or.inr ⟨q,hq,hql,hqu,by rwa [he] at hx⟩
  rw [← he]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1))

lemma mark_half (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B) :
    ∃ P : Finset ℕ, 2*(markCount H + 1) ≤ markCount J + 2*P.card ∧
      ∀ p ∈ P, NearlyPure H p := by
  classical
  obtain ⟨S,hcard,hs⟩ := mark_up_set hn w.init
  have ht : Set.InjOn joint ↑S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hs i hi).distinct (hs j hj) w hf h he).elim
    · exact h
    exact ((hs j hj).distinct (hs i hi) w hf h he.symm).elim
  let T := S.image joint
  have hu : T.card = markCount H + 1 := (Finset.card_image_of_injOn ht).trans hcard
  have hm := multi_bound hn hf (J := J) (T.filter (fun p => ¬OneFault p)) (by
    intro p hp
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨H,w,i,hs i hi,rfl⟩,hh⟩)
  refine ⟨T.filter OneFault,?_,?_⟩
  · have he := Finset.card_filter_add_card_filter_not (s := T) OneFault
    omega
  intro p hp
  obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact (hs i hi).nearly w hf hh


def ManyNearly : Prop :=
  ∀ K : ℕ, ∀ D : ℝ, ∃ J : ℝ, D < J ∧ 0 < J ∧
    ∀ H : ℝ, 707*H ≤ 1000*J → 24*J ≤ 17*H →
      ∃ P : Finset ℕ, K ≤ P.card ∧ ∀ p ∈ P, NearlyPure H p

def FewFaults (B : ℕ) : Prop :=
  ∃ C : ℕ, ∀ D : ℝ, ∃ J : ℝ, D < J ∧ 0 < J ∧
    markCount J = C ∧ (BandFaults B J).Finite ∧ (BandFaults B J).ncard ≤ C ∧
    ∀ H : ℝ, 707*H ≤ 1000*J → 24*J ≤ 17*H →
       ∃ P : Finset ℕ, markCount H + 1 ≤ C + P.card ∧ C ≤ markCount H ∧
          ∀ p ∈ P, Straddles H p

lemma nearly_of_large (hn : ¬Perm) (hf : FastControl B)
    (hg : ∀ K : ℕ, ∃ D : ℝ, ∀ J > D, K ≤ markCount J) : ManyNearly := by
  intro K D
  obtain ⟨A,ha⟩ := hg (2*K)
  obtain ⟨J,hJ,hp,hh⟩ := good_window hn hf (max A (max D (max (lg (a 3)) (10*lg B))))
  obtain ⟨hja,hjd⟩ := max_lt_iff.mp hJ
  obtain ⟨hd,hl⟩ := max_lt_iff.mp hjd
  obtain ⟨h3,hb⟩ := max_lt_iff.mp hl
  refine ⟨J,hd,hp,fun H hlo hhi => ?_⟩
  have w : LogWindow B J H := ⟨by linarith,by linarith,hb.le,hlo,hhi⟩
  obtain ⟨_,_,hle,_⟩ := hh H hlo hhi
  obtain ⟨P,hcnt,hP⟩ := mark_half hn w hf
  have := ha J hja
  exact ⟨P,by omega,hP⟩

lemma recurring_minimum (K : ℕ)
    (hk : ∀ D : ℝ, ∃ J > D, markCount J < K) :
    ∃ C : ℕ, ∀ D : ℝ, ∃ J > D, markCount J = C ∧ ∀ H ≥ J, C ≤ markCount H := by
  classical
  let P (C : ℕ) := ∀ D : ℝ, ∃ J > D, markCount J ≤ C
  have he : ∃ C, P C := by
    refine ⟨K,fun D => ?_⟩
    obtain ⟨J,hj,hh⟩ := hk D
    exact ⟨J,hj,hh.le⟩
  let C := Nat.find he
  have hh : ∃ A : ℝ, ∀ H > A, C ≤ markCount H := by
    by_contra! hn
    have hc : 0 < C := by obtain ⟨_,_,h⟩ := hn 0; omega
    apply Nat.find_min he (show C-1 < C by omega)
    intro D
    obtain ⟨J,hj,hc'⟩ := hn D
    exact ⟨J,hj,by omega⟩
  obtain ⟨A,ha⟩ := hh
  refine ⟨C,fun D => ?_⟩
  obtain ⟨J,hj,hc⟩ := Nat.find_spec he (max D A)
  obtain ⟨hd,hja⟩ := max_lt_iff.mp hj
  exact ⟨J,hd,le_antisymm hc (ha J hja),fun H hH => ha H (hja.trans_le hH)⟩

lemma fault_cases (hn : ¬Perm) (hf : FastControl B) : ManyNearly ∨ FewFaults B := by
  by_cases h : ∀ K : ℕ, ∃ D : ℝ, ∀ J > D, K ≤ markCount J
  · exact Or.inl (nearly_of_large hn hf h)
  push Not at h
  obtain ⟨K,hk⟩ := h
  obtain ⟨C,hc⟩ := recurring_minimum K hk
  refine Or.inr ⟨C,fun D => ?_⟩
  obtain ⟨J,hJ,he,hm⟩ := hc (max (max D 0) (max (lg (a 3)) (10*lg B)))
  obtain ⟨hd,hh⟩ := max_lt_iff.mp hJ
  obtain ⟨hd,hp⟩ := max_lt_iff.mp hd
  obtain ⟨h3,hb⟩ := max_lt_iff.mp hh
  obtain ⟨hfin,hcnt⟩ := all_faults hn hf J
  refine ⟨J,hd,hp,he,hfin,hcnt.trans_eq he,fun H hlo hhi => ?_⟩
  have w : LogWindow B J H := ⟨by linarith,by linarith,hb.le,hlo,hhi⟩
  obtain ⟨P,hcnt,hP⟩ := mark_excess hn w hf
  rw [he] at hcnt
  exact ⟨P,hcnt,hm H w.base_lt.2.le,hP⟩

theorem explicit_fault_alternatives (hn : ¬Perm) :
    (∀ b ≥ 3, FastGaps b) ∨
      (PureWindows ∧ (∀ D, ∃ p > D, ∃ r, OpenPartner p r) ∧
        ∃ B, FastControl B ∧ (ManyNearly ∨ FewFaults B)) := by
  apply or_iff_not_imp_left.mpr
  intro hg
  obtain ⟨hw,ho⟩ := (explicit_windows hn).resolve_left hg
  push Not at hg
  obtain ⟨b,_,hg⟩ := hg
  obtain ⟨B,hf⟩ := fast_of_no_gap hn hg
  exact ⟨hw,ho,B,hf,fault_cases hn hf⟩

#print axioms explicit_fault_alternatives

