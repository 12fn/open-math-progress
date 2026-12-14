import PhaseTest
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

def CountedPrime (l K u p : ℕ) : Prop :=
  u = p ∨ (p.Prime ∧ Desert (branchPower l (4*K)) p ∧
    (fixedHits l p).card * logStep l < 2*(↑(4*K:ℕ):ℝ)*lg l)

inductive ArcSteps (l B K b X u : ℕ) : ℕ → ℕ → Prop
  | zero : ArcSteps l B K b X u 0 u
  | next {n p r : ℕ} : ArcSteps l B K b X u n p →
      FixedArc l B (4*K) b X u p r → NearRoot l K u r → ArcSteps l B K b X u (n+1) r

lemma PhaseTrace.steps (h : PhaseTrace l B K b X u r) :
    ∃ n, ArcSteps l B K b X u n r := by
  induction h with
  | base => exact ⟨0,.zero⟩
  | step _ he hn ih =>
    obtain ⟨n,hn'⟩ := ih
    exact ⟨n+1,.next hn' he hn⟩

lemma PhaseTarget.counted (h : PhaseTarget l B K b X u r) :
    CountedPrime l K u r := by
  rcases h.2 with he|hh
  · exact Or.inl he
  exact Or.inr ⟨hh.prime,hh.desert,hh.few⟩

lemma ArcSteps.dry (h : ArcSteps l B K b X u n p) (hne : u ≠ p) :
    Desert (branchPower l (4*K)) p := by
  cases h with
  | zero => exact (hne rfl).elim
  | next _ he _ => exact he.dry

lemma ArcSteps.bounds (h : ArcSteps l B K b X u n p) (hu : u.Prime)
    (hl : 2 ≤ l) : p.Prime ∧ NearRoot l K u p := by
  cases h with
  | zero =>
    have he : p ≤ p^phaseExp l K := Nat.le_self_pow
      (pow_ne_zero _ (by omega : l ≠ 0)) _
    exact ⟨hu,he,he⟩
  | next _ he hn =>
    obtain ⟨_,_,hf,_⟩ := he.link
    exact ⟨hf.target,hn⟩

lemma LowPrice.fixed (h : LowPrice l B K p v) (hl : 2 ≤ l)
    (hb : B^(l+1) ≤ p) (hp : p.Prime) (hpr : p < r^l) (hm : p*r ≤ v) :
    (fixedHits l p).card * logStep l < 2*K*lg l := by
  have hin : fixedHits l p ⊆ paidBefore l p v := by
    intro c hc
    have hle := (mem_fixedHits hl).mp hc
    have hlt := (Nat.pow_lt_pow_iff_left (by omega : l ≠ 0)).mp
      (hle.2.1.trans_lt hpr)
    exact mem_paidBefore.mpr ⟨(mem_activeHits.mp (fixedHits_active hl hp hc)).1,
      (Nat.mul_lt_mul_of_pos_left hlt hp.pos).trans_le hm⟩
  have hh := Finset.sum_le_sum (s := fixedHits l p) (fun _ hc => fixed_weight hl hp hb hc)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact (hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hin
    (fun _ _ _ => le_max_right _ _))).trans_lt h

lemma ArcSteps.drops (h : ArcSteps l B K b X u n p)
    (he : FixedArc l B (4*K) b X u p r) (hl : 2 ≤ l) (hb : B^(l+1) ≤ X)
    (hn : ¬CountedPrime l K u p) : r^l ≤ p := by
  have hne : u ≠ p := fun h => hn (Or.inl h)
  obtain ⟨v,w,hlink,_,hc⟩ := he.link
  have hp := hlink.source
  have hbp := hb.trans ((Nat.le_self_pow (by omega : l ≠ 0) X).trans hlink.src.le)
  have hv := hlink.first.two_le
  have hm := (Nat.le_of_dvd (by omega : 0 < v) hlink.prod).trans (le_max_left v w)
  exact le_of_not_gt fun hlt => hn (Or.inr ⟨hp,h.dry hne,
    (hc.resolve_left hne.symm).fixed hl hbp hp hlt hm⟩)
#print axioms ArcSteps.drops

def ShortestArc (l B K b X u n p : ℕ) :=
  ArcSteps l B K b X u n p ∧ ∀ m, ArcSteps l B K b X u m p → n ≤ m

lemma PhaseTrace.shortest (h : PhaseTrace l B K b X u p) :
    ∃ n, ShortestArc l B K b X u n p := by
  classical
  exact ⟨Nat.find h.steps,Nat.find_spec h.steps,fun _ => Nat.find_min' h.steps⟩

lemma ShortestArc.prev (h : ShortestArc l B K b X u (n+1) r) :
    ∃ p, ShortestArc l B K b X u n p ∧ FixedArc l B (4*K) b X u p r ∧ NearRoot l K u r := by
  obtain ⟨hs,hm⟩ := h
  cases hs with
  | next hp he hb =>
    exact ⟨_,⟨hp,fun m hv => Nat.le_of_succ_le_succ (hm _ (.next hv he hb))⟩,he,hb⟩

lemma ShortestArc.trim (h : ShortestArc l B K b X u n r) (hm : m ≤ n) :
    ∃ p, ShortestArc l B K b X u m p := by
  induction n, hm using Nat.le_induction generalizing r with
  | base => exact ⟨_,h⟩
  | succ n hn ih =>
    obtain ⟨p,hp,_⟩ := h.prev
    exact ih hp

lemma FixedArc.height (he : FixedArc l B (4*K) b X u p r) (hl : 2 ≤ l) :
    Shift32.height r ≤ Shift32.height p + lg l := by
  obtain ⟨v,w,hf,_⟩ := he.link
  have hgt := hf.first.two_le
  have hle := (Nat.le_of_dvd (by omega : 0 < v)
    ((dvd_mul_left r p).trans hf.prod)).trans hf.bound
  have hh := height_mono hf.target.one_lt hle
  rw [height_power hf.source.one_lt (by omega : 1 ≤ l)] at hh
  exact hh
#print axioms ShortestArc.trim

lemma ShortestArc.tally (h : ShortestArc l B K b X u n r)
    (hl : 2 ≤ l) (hb : B^(l+1) ≤ X) :
    ∃ T : Finset ℕ, (∀ q ∈ T, CountedPrime l K u q ∧
      ∃ m < n, ShortestArc l B K b X u m q) ∧
      height r + n*lg l ≤ height u + 2*T.card*lg l := by
  induction n generalizing r with
  | zero =>
    cases h.1 with
    | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,he,_⟩ := h.prev
    obtain ⟨T,ht,hgt⟩ := ih hp
    have hne : p ∉ T := by
      intro hm
      obtain ⟨m,hm',hm''⟩ := (ht _ hm).2
      exact hm'.not_ge (hp.2 m hm''.1)
    have hs q (hq : q ∈ T) : CountedPrime l K u q ∧ ∃ m < n+1, ShortestArc l B K b X u m q := by
      obtain ⟨hc,m,hm,hq'⟩ := ht q hq
      exact ⟨hc,m,by omega,hq'⟩
    by_cases hc : CountedPrime l K u p
    · refine ⟨insert p T,?_,?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hh
        · exact ⟨hc,n,by omega,hp⟩
        exact hs q hh
      rw [Finset.card_insert_of_notMem hne]
      push_cast
      linarith [he.height hl]
    have hd := hp.1.drops he hl hb hc
    obtain ⟨_,_,hf,_⟩ := he.link
    have hh := height_mono (one_lt_pow₀ hf.target.one_lt (by omega : l ≠ 0)) hd
    rw [height_power hf.target.one_lt (by omega : 1 ≤ l)] at hh
    refine ⟨T,hs,?_⟩
    push_cast
    unfold lg at *
    linarith

lemma ShortestArc.many (h : ShortestArc l B K b X u (6*K+2) r)
    (hl : 2 ≤ l) (hb : B^(l+1) ≤ X) (hu : u.Prime) :
    ∃ T : Finset ℕ, K < T.card ∧ ∀ q ∈ T, CountedPrime l K u q ∧
      ∃ m < 6*K+2, ShortestArc l B K b X u m q := by
  obtain ⟨T,ht,hgt⟩ := h.tally hl hb
  refine ⟨T,?_,ht⟩
  obtain ⟨hr,hb'⟩ := h.1.bounds hu hl
  have hh := height_mono hu.one_lt hb'.1
  have hp : 0 < phaseExp l K := pow_pos (by omega : 0 < l) _
  rw [height_power hr.one_lt hp,phaseExp,Nat.cast_pow,Real.log_pow] at hh
  by_contra! hle
  have hpos := lg_pos (by omega : 1 < l)
  have ht' := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ K by exact_mod_cast hle) hpos.le
  unfold lg at *
  push_cast at hgt hh
  linarith
#print axioms ShortestArc.many

lemma shorten_targets (hl : 2 ≤ l) (hb : B^(l+1) ≤ X) (hu : u.Prime)
    (hs : K < S.card) (ht : ∀ r ∈ S, PhaseTarget l B K b X u r) :
    ∃ T : Finset ℕ, K < T.card ∧ ∀ q ∈ T, CountedPrime l K u q ∧
      ∃ m < 6*K+2, ShortestArc l B K b X u m q := by
  by_cases hlong : ∃ q, ShortestArc l B K b X u (6*K+2) q
  · obtain ⟨q,hq⟩ := hlong
    exact hq.many hl hb hu
  refine ⟨S,hs,fun q hq => ⟨(ht q hq).counted,?_⟩⟩
  obtain ⟨n,hn⟩ := (ht q hq).1.shortest
  exact ⟨n,lt_of_not_ge (fun hge => hlong (hn.trim hge)),hn⟩

structure ArcSample (l B K b X u : ℕ) (S : Finset ℕ) : Prop where
  root : u.Prime
  large : X^l < u
  many : K ≤ S.card
  fresh : u ∉ S
  vertex : ∀ q ∈ S, q.Prime ∧ X^l < q ∧ NearRoot l K u q ∧
    Desert (branchPower l (4*K)) q ∧
    (fixedHits l q).card * logStep l < 8*K*lg l ∧
    ∃ m ≤ 6*K+1, ShortestArc l B K b X u m q

lemma sample_arcs (hl : 2 ≤ l) (hb : B^(l+1) ≤ X) (hu : u.Prime)
    (hg : X^l < u) (hs : K < S.card) (ht : ∀ r ∈ S, PhaseTarget l B K b X u r) :
    ∃ T, ArcSample l B K b X u T := by
  obtain ⟨T,hT,h⟩ := shorten_targets hl hb hu hs ht
  have hm : K ≤ (T.erase u).card := by
    by_cases he : u ∈ T
    · rw [Finset.card_erase_of_mem he]; omega
    rw [Finset.erase_eq_of_notMem he]; omega
  refine ⟨T.erase u,hu,hg,hm,
    Finset.notMem_erase _ _,fun q hq => ?_⟩
  obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hc,m,hm,ha⟩ := h q hq
  obtain ⟨hp,hd,hf⟩ := hc.resolve_left hne.symm
  have hh := ha.1.bounds hu hl
  have hx : X^l < q := by
    cases ha.1 with
    | zero => exact hg
    | next _ he _ =>
      obtain ⟨_,_,hlink,_⟩ := he.link
      exact hlink.dst
  refine ⟨hp,hx,hh.2,hd,?_,m,by omega,ha⟩
  push_cast at hf
  linarith

def ArcTest (l B : ℕ) := ∀ K b : ℕ, 1 ≤ K → ∃ U, ∀ X ≥ U, ∃ u S, ArcSample l B K b X u S

theorem arc_test (hnp : ¬Perm) (hr : Regime l B) : ArcTest l B := by
  intro K b hk
  obtain ⟨U,hU⟩ := phase_test hnp hr K b hk
  refine ⟨max U (B^(l+1)),fun X hx => ?_⟩
  obtain ⟨u,hg,hu,S,hs,ht⟩ := hU X (by omega)
  exact ⟨u,sample_arcs hr.1 (by omega) hu hg hs ht⟩

#print axioms arc_test
