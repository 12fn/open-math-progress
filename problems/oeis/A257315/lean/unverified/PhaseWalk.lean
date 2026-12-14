import Phase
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

inductive PhaseTrace (l B K b X u : ℕ) : ℕ → Prop
  | base : PhaseTrace l B K b X u u
  | step {p r : ℕ} : PhaseTrace l B K b X u p →
      FixedArc l B (4*K) b X u p r → NearRoot l K u r → PhaseTrace l B K b X u r

def StopHere (l K X N p : ℕ) : Prop :=
  p ≤ (X^l)^l ∨ p ∈ markers l K N ∨ Funded l (4*K) (N+1) p

def PhaseRoot (l B K b X N i : ℕ) : Prop :=
  ∃ j ≥ 2, phaseNo l K j = phaseNo l K i ∧ X^l < joint j ∧
    StopHere l K X N (joint j) ∧ PhaseTrace l B K b X (joint j) (joint i)

lemma PhaseRoot.self (hi : 2 ≤ i) (hg : X^l < joint i)
    (h : StopHere l K X N (joint i)) : PhaseRoot l B K b X N i :=
  ⟨_,hi,rfl,hg,h,.base⟩

lemma BranchSetup.phase_move (h : BranchSetup l B (4*K) b D X) (hk : 1 ≤ K)
    (hi : JHigh (X^l) i) (hn : i+1 ≤ N)
    (heq : phaseNo l K i = phaseNo l K (i+1))
    (hd : Desert (branchPower l (4*K)) (joint (i+1)))
    (hu : ¬Funded l (4*K) (N+1) (joint (i+1)))
    (hback : Desert (branchPower l (4*K)) (joint i) → ¬Funded l (4*K) (N+1) (joint i) →
      PhaseRoot l B K b X N i) : PhaseRoot l B K b X N (i+1) := by
  have hp := joint_spec hi.1.1
  have hq := joint_spec (Nat.le_succ_of_le hi.1.1)
  have hb := h.bounds.1.trans h.bounds.2.1
  have hg := hb.trans hi.2.2.le
  have hn' := Nat.lt_succ_of_le hn
  have hsize : joint i ≤ joint (i+1)^(branchPower l (4*K)) := le_of_not_gt fun hgt =>
    hu (root_by_drop h.regime hi.1 hg hn' hgt).funded
  have hl := hi.link h.regime h.bounds.1 h.sealing h.big
  have he := price_before h.regime hq.2.1 (h.big_joint hi.2.2) hq.1 hq.2.2.1 hn' hu
  by_cases hf : Funded l (4*K) (N+1) (joint i)
  · exact ⟨i,hp.1,heq,hi.2.1,Or.inr (Or.inr hf),
      .step .base ⟨⟨_,_,hl,he,Or.inl rfl⟩,hsize,hd⟩
        (phase_near h.regime hk hp.1 hq.1 (hb.trans hi.2.1.le) hg heq)⟩
  have hprev : Desert (branchPower l (4*K)) (joint i) := by
    intro c hc hc' hpr
    have hcl := (Nat.pow_le_pow_iff_left (by have := branch_lt h.regime.1 (4*K); omega :
      branchPower l (4*K) ≠ 0)).mp (hc'.trans hsize)
    have hx := (a_odd_and_ge_35 hq.1).2
    have hprod := (Nat.mul_le_mul_left (joint i) hcl).trans
      (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hi.1.product)
    exact hf (root_by_success h.regime hp.1 hp.2.1 hp.2.2.1
      ((h.power.trans h.bounds.2.1).trans_lt hi.2.1) hc hpr hc' hprod hn').funded
  obtain ⟨j,hj,he',hp',hstop,hpback⟩ := hback hprev hf
  have hh := price_both h.regime hp (h.big_joint hi.2.1) hn' hf
  exact ⟨j,hj,he'.trans heq,hp',hstop,.step hpback ⟨⟨_,_,hl,he,Or.inr hh⟩,hsize,hd⟩
    (phase_near h.regime hk hj hq.1 (hb.trans hp'.le) hg (he'.trans heq))⟩

#print axioms BranchSetup.phase_move

lemma BranchSetup.phase_route (h : BranchSetup l B (4*K) b D X) (hk : 1 ≤ K)
    (hi : 2 ≤ i) (hn : i ≤ N) (hg : X^l < joint i)
    (hd : Desert (branchPower l (4*K)) (joint i)) (hu : ¬Funded l (4*K) (N+1) (joint i)) :
    PhaseRoot l B K b X N i := by
  induction i, hi using Nat.le_induction with
  | base => exact (hg.not_ge (h.init.trans h.bounds.2.1)).elim
  | succ i hi ih =>
    have hq := joint_spec (Nat.le_succ_of_le hi)
    have hp := joint_spec hi
    rcases (phase_mono h.regime.1 hk (Nat.le_succ i)).eq_or_lt with heq|hlt
    · by_cases hne : joint i = joint (i+1)
      · rw [← hne] at hg hd hu
        obtain ⟨j,hj,he',hp',hstop,hback⟩ := ih (by omega) hg hd hu
        exact ⟨j,hj,he'.trans heq,hp',hstop,hne ▸ hback⟩
      by_cases hgt : X^l < joint i
      · exact h.phase_move hk ⟨⟨hi,hne⟩,hgt,hg⟩ hn heq hd hu (ih (by omega) hgt)
      have hb := h.bounds.1.trans h.bounds.2.1
      have hx := (a_odd_and_ge_35 hq.1).2
      have hle := Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hq.2.2.1
      exact PhaseRoot.self hq.1 hg (Or.inl (hle.trans ((h.regime.2.2.1 _ hb).2 i hi _
        hp.2.1 hp.2.2.1 (le_of_not_gt hgt))))
    exact PhaseRoot.self hq.1 hg (Or.inr (Or.inl
      (marker_mem hn (by simpa [IsMarker] using hlt))))

def PhaseTarget (l B K b X p r : ℕ) : Prop :=
  PhaseTrace l B K b X p r ∧ (p = r ∨ ScarceTerminal l B (4*K) r)

def PhaseCover (l B K b X N r : ℕ) : Prop :=
  ∃ p > X^l, p.Prime ∧ StopHere l K X N p ∧ PhaseTarget l B K b X p r

lemma BranchSetup.phase_cover (h : BranchSetup l B (4*K) b D X) (hk : 1 ≤ K)
    (hi : 3 ≤ i) (hn : i < N) (hg : X^l < joint i)
    (hgain : 0 < gain i) : PhaseCover l B K b X N (joint i) := by
  by_cases hf : Funded l (4*K) (N+1) (joint i)
  · exact ⟨_,hg,hf.1,Or.inr (Or.inr hf),.base,Or.inl rfl⟩
  have hh := scarce_gain h.regime hi ((h.power.trans h.bounds.2.1).trans_lt hg)
    hgain (Nat.succ_lt_succ hn) hf
  obtain ⟨j,hj,_,hp,hfund,htrace⟩ :=
    h.phase_route hk (by omega : 2 ≤ i) hn.le hg hh.desert hf
  exact ⟨_,hp,(joint_spec hj).2.1,hfund,htrace,Or.inr hh⟩
#print axioms BranchSetup.phase_cover
