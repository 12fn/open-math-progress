import SquarePeak
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

lemma FullSource.root (hp : FullSource l H p) : CapSource l H p := by
  obtain ⟨i,hi,hd,hb⟩ := hp.reach
  have hl := lg_pos hp.prime.one_lt
  refine ⟨⟨i+1,hp.prime,i,Nat.lt_succ_self _,hi,hd,?_⟩,hp.lo,by linarith [hp.hi]⟩
  exact (Nat.pow_le_pow_right hp.prime.pos (by decide : 3 ≤ 2*2)).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left hb _)

lemma square_terminal_choice (hnp : ¬Perm) (hr : Regime l B)
    (ht : HighEnough l B (lg (rootTop l k A))) (hn : l ≤ n)
    (hs : Sealed b D) (hD : 2*l*lg D ≤ lg (rootTop l k A)) (h3 : a 3 ≤ D) (hbase : B^(2*l) ≤ D)
    (ha : 35 ≤ A) (hd : divisions l n < A)
    (hc : ∀ J ≤ lg (rootTop l k A), capCount J ≤ (rootBottom l A)^l) :
    ∃ p, FullSource l (lg (rootTop l k A)) p ∧ SquareReach l b p ∧ (paidFaults b n p).card^k < p := by
  obtain ⟨T,he,hT⟩ := cap_up_set hnp ht.start
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hp := (hT i hi).square_source hr ht
  have hreach := (hT i hi).square_reach hr ht hs
    ((Nat.le_self_pow (by have := hr.1; omega : 2*l ≠ 0) B).trans hbase) hD
  exact ⟨_,hp,hreach,power_of_terminal hr.1 ha hd hp.root
    (hp.mesh_cap hnp hr ht.positive hn hs hbase hD h3 hc)⟩


def FullConclusion (l b n k p : ℕ) : Prop :=
  SquareReach l b p ∧ ((paidFaults b n p).card^k < p ∨
    ∃ S : Finset ℕ, (∀ q ∈ S, SquareFriend l b p q) ∧
      (paidFaults b n p).card ≤ divisions l n * (S.card+1))

lemma full_choice (hnp : ¬Perm) (hr : Regime l B) (hn : l ≤ n) (hk : 1 ≤ k)
    (hs : Sealed b D) (hb : B ≤ D) (h3 : a 3 ≤ D) (hbase : B^(2*l) ≤ D) (hA : D ≤ A)
    (ha : capped 4 ≤ A) (hd : divisions l n < A) :
    ∃ p > A, p ≤ rootTop l k A ∧ FullConclusion l b n k p := by
  have ha35 := hs.1.trans hA
  have hlog := lg_le (by have := hs.1; omega : 0 < D) hA
  have hb' := lg_le (by have := hr.2.1; omega : 0 < B) hb
  obtain ⟨hp,hl,hu⟩ := root_limits hr.1 hk ha35
  have ht : HighEnough l B (lg (rootBottom l A)) := by
    refine ⟨hp,(lg_le (capped_pos (by decide)) ha).trans hl,?_⟩
    rw [lg_root_bottom]
    exact mul_le_mul_of_nonneg_left (hb'.trans hlog) (by positivity)
  have hD : 2*l*lg D ≤ lg (rootBottom l A) := by
    rw [lg_root_bottom]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  suffices hx : ∃ H, lg (rootBottom l A) ≤ H ∧ H ≤ lg (rootTop l k A) ∧
      ∃ p, FullSource l H p ∧ SquareReach l b p ∧ ((paidFaults b n p).card^k < p ∨
        ∃ S : Finset ℕ, (∀ q ∈ S, SquareFriend l b p q) ∧
          (paidFaults b n p).card ≤ divisions l n * (S.card+1)) by
    obtain ⟨H,h1,h2,p,hp',hreach,hh⟩ := hx
    have hgt := hp'.large hr.1 (by rwa [← lg_root_bottom] : 2*l*lg A ≤ H)
    have htop : p ≤ rootTop l k A := by
      apply le_of_lg (by unfold rootTop; positivity)
      linarith [hp'.hi]
    exact ⟨p,hgt,htop,hreach,hh⟩
  have hlogbase := hb'.trans (hlog.trans hl)
  obtain ⟨J,hj,hmax⟩ := cap_peak hnp hr (hlogbase.trans hu)
  rcases le_total (lg (rootBottom l A)) J with hh|hh
  · obtain ⟨p,hp',hreach,hf⟩ := square_peak_choice hnp hr (ht.up hh) hn hs hb (hD.trans hh) h3 hbase
      (fun R hR => hmax R (hR.trans hj))
    exact ⟨J,hh,hj,p,hp',hreach,Or.inr hf⟩
  have hcap := cap_uniform hnp hr hlogbase hh
  have hpos : (0:ℝ) < rootBottom l A := by unfold rootBottom; positivity
  rw [lg,Real.exp_log hpos,Nat.floor_natCast] at hcap
  obtain ⟨p,hp',hreach,hc⟩ := square_terminal_choice hnp hr (ht.up hu) hn hs (hD.trans hu) h3 hbase
    ha35 hd (fun R hR => (hmax R hR).trans hcap)
  exact ⟨_,hu,le_rfl,p,hp',hreach,Or.inl hc⟩

theorem uniform_full_obstruction (hnp : ¬Perm) :
    ∃ l ≥ 2, ∀ k ≥ 1, ∀ n ≥ l, ∀ b : ℕ, ∃ T, ∀ A ≥ T, ∃ p > A,
      p ≤ A^(rootWidth l k) ∧ FullConclusion l b n k p := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,fun k hk n hn b => ?_⟩
  obtain ⟨M,hs⟩ := seal_exists hnp b
  let D := max M (max (B^(2*l)) (a 3))
  have hm : M ≤ D := le_max_left _ _
  have hD : max (B^(2*l)) (a 3) ≤ D := le_max_right _ _
  have hs' : Sealed b D :=
    ⟨hs.1.trans hm,fun i hi hh => hs.2 i hi (hm.trans_lt hh)⟩
  refine ⟨max D (max (capped 4) (divisions l n + 1)),fun A hA => ?_⟩
  have hl := hr.1
  have hB := Nat.le_self_pow (by omega : 2*l ≠ 0) B
  exact full_choice hnp hr hn hk hs' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms uniform_full_obstruction

