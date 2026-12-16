import Stretch
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}
variable {b : ℕ} {δ : ℝ}

def SparsePair (b : ℕ) (δ : ℝ) (p : ℕ) : Prop :=
  ((faults p).card : ℝ) < Real.exp (δ * lg p) ∧
  ∃ r : ℕ, r.Prime ∧ p < r ∧ r^17 ≤ p^24 ∧ (p*r-32).Prime ∧ ClearTo b p (p*r) ∧
    ((p-32).Prime ∨ ∃ q : ℕ, q.Prime ∧ q < r ∧ p^17 < q^24 ∧ (p*q-32).Prime)

def LocalObstruction (b : ℕ) (δ : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ (¬ShortAt b p ∨ SparsePair b δ p)

lemma PairedUp.sparse_pair (hi : PairedUp H i) (w : LogWindow B J H) (hf : FastRange B H)
    (hc : ClearTo b (joint i) (a (i+1)))
    (hn : ((faults (joint i)).card : ℝ) < Real.exp (δ * lg (joint i))) :
    SparsePair b δ (joint i) := by
  obtain ⟨h,r,hr,hr',he⟩ := hi
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  have hb := w.base_lt.1.trans (h.high_local w hf).1
  have hl := h.log_floor.1
  have htop := (hf.at_low hi h.2.1).2.2 _ hp.two_le hs.2.2.1
  rw [max_eq_right hb.le,he,lg_prod hp.pos hr.pos] at htop
  rw [he] at hc
  refine ⟨hn,r,hr,lt_of_lg hr.pos (hl.trans_lt hr'),?_,?_,hc,?_⟩
  · apply le_of_lg (pow_pos hp.pos _)
    rw [lg_pow,lg_pow]
    norm_num
    linarith
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1))
  have hx : (a i - 32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
  rcases (h.small_term_local w hf).2 with he|⟨q,hq,hql,hqu,he⟩
  · exact Or.inl (by rwa [he] at hx)
  refine Or.inr ⟨q,hq,lt_of_lg hr.pos (hqu.trans_lt hr'),?_,by rwa [he] at hx⟩
  apply lt_of_lg (pow_pos hq.pos _)
  rw [lg_pow,lg_pow]
  norm_num
  linarith

lemma ShortBand.find_pair (s : ShortBand b A Y l) (hn : ¬Perm) (hy : 0 < Y)
    (h3 : a 3 ≤ A) (hδ : 0 < δ) (hd : 41/17 < δ * ((24:ℝ)/17)^m)
    (hu : stretch (20 * lg (A^l)) (m+1) ≤ lg Y) :
    ∃ p > A, p ≤ Y ∧ p.Prime ∧ Odd p ∧ SparsePair b δ p := by
  have ha := s.low
  have hv := lg_pos (by omega : 1 < A)
  have hlog := s.log_base
  have h3' := lg_le (show 0 < a 3 by have := (a_odd_and_ge_35 (by decide : 2 ≤ 3)).2; omega) h3
  obtain ⟨H,hh,i,hi,hl,hs⟩ := s.sparse_source hn hy (by linarith) (by linarith)
    (by linarith) hδ hd hu
  have h2 := hi.1.1
  have hle := hi.1.log_floor.1
  have ht := joint_spec (by omega : 2 ≤ i)
  have hp := ht.2.1
  have w : LogWindow (A^l) (17*H/24) H := by constructor <;> linarith
  have hgt : A < joint i := lt_of_lg hp.pos (by linarith)
  have hc := s.free i ht.1 _ hgt hp ht.2.2.1
  exact ⟨_,hgt,le_of_lg hy (hle.trans hh),hp,(a_odd_and_ge_35 ht.1).1.of_dvd_nat ht.2.2.1,
    hi.sparse_pair w (s.fast hy hh) hc hs⟩


def AcrossPowers (b W : ℕ) (δ : ℝ) : Prop :=
  ∃ N, ∀ A ≥ N, ∃ p > A, p ≤ A^W ∧ LocalObstruction b δ p

lemma finite_obstruction (hn : ¬Perm) (hr : Regime l B)
    (hδ : 0 < δ) (hd : 41/17 < δ * ((24:ℝ)/17)^m)
    (hw : ((24:ℝ)/17)^(m+1) * (20*l) < W) (b : ℕ) : AcrossPowers b W δ := by
  classical
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  refine ⟨max (max M B) (a 3),fun A ha => ?_⟩
  obtain ⟨hh,h3⟩ := max_le_iff.mp ha
  obtain ⟨hma,hba⟩ := max_le_iff.mp hh
  have ha35 := hr.2.1.trans hba
  have hpos := lg_pos (by omega : 1 < A)
  have hu : stretch (20 * lg (A^l)) (m+1) ≤ lg (A^W) := by
    unfold stretch
    rw [lg_pow,lg_pow]
    linarith [mul_lt_mul_of_pos_right hw hpos]
  by_cases hg : ∀ p > A, p ≤ A^W → p.Prime → Odd p → ShortAt b p
  · have s : ShortBand b A (A^W) l := by
      refine ⟨ha35,hr.1,(hr.2.2.1 A hba).2,?_,hg⟩
      intro i hi p hp hpr hd
      exact clear_departure hM hi hpr hd (hma.trans_lt hp)
    obtain ⟨p,hp,hp',hpr,ho,hs⟩ := s.find_pair hn (by positivity) h3 hδ hd hu
    exact ⟨p,hp,hp',hpr,ho,Or.inr hs⟩
  push Not at hg
  obtain ⟨p,hp,hp',hpr,ho,hnot⟩ := hg
  exact ⟨p,hp,hp',hpr,ho,Or.inl hnot⟩

theorem power_obstruction (hn : ¬Perm) (hδ : 0 < δ) :
    ∃ W : ℕ, ∀ b : ℕ, AcrossPowers b W δ := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (41/17/δ) (by norm_num : (1:ℝ) < 24/17)
  have hd := (div_lt_iff₀' hδ).mp hm
  obtain ⟨W,hw⟩ := exists_nat_gt (((24:ℝ)/17)^(m+1) * (20*l))
  exact ⟨W,finite_obstruction hn hr hδ hd hw⟩

theorem perm_of_clear_intervals (h : ∃ δ : ℝ, 0 < δ ∧ ∀ W : ℕ, ∃ b : ℕ,
    ∀ N, ∃ A ≥ N, ∀ p > A, p ≤ A^W → ¬LocalObstruction b δ p) : Perm := by
  by_contra hn
  obtain ⟨δ,hδ,hh⟩ := h
  obtain ⟨W,hw⟩ := power_obstruction hn hδ
  obtain ⟨b,hb⟩ := hh W
  obtain ⟨N,hN⟩ := hw b
  obtain ⟨A,ha,h⟩ := hb N
  obtain ⟨p,hp,hp',he⟩ := hN A ha
  exact h p hp hp' he

#print axioms power_obstruction
#print axioms perm_of_clear_intervals

