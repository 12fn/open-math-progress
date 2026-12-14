import LocalUp
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

open scoped Classical in
noncomputable def faults (p : ℕ) : Finset ℕ :=
  (Finset.range (p+1)).filter (SquareFault p)

lemma mem_faults : c ∈ faults p ↔ SquareFault p c := by
  classical
  rw [faults,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

def UpSource (H : ℝ) (p : ℕ) : Prop :=
  ∃ i, MarkUp H i ∧ joint i = p

lemma UpSource.size (hs : UpSource H p) (w : LogWindow B J H) (hf : FastRange B H) :
    p.Prime ∧ Odd p ∧ J < lg p ∧ lg p ≤ H := by
  obtain ⟨i,hi,rfl⟩ := hs
  have hi' := hi.1
  have hh := joint_spec (by omega : 2 ≤ i)
  exact ⟨hh.2.1,(a_odd_and_ge_35 hh.1).1.of_dvd_nat hh.2.2.1,
    (hi.high_local w hf).1,hi.log_floor.1⟩

lemma local_sources (hn : ¬Perm) (w : LogWindow B J H) (hf : FastRange B H) :
    ∃ P : Finset ℕ, P.card = markCount H + 1 ∧ ∀ p ∈ P, UpSource H p := by
  classical
  obtain ⟨S,hcard,hS⟩ := mark_up_set hn w.init
  have hi : Set.InjOn joint ↑S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hS i hi).distinct_local (hS j hj) w hf h he).elim
    · exact h
    exact ((hS j hj).distinct_local (hS i hi) w hf h he.symm).elim
  refine ⟨S.image joint,(Finset.card_image_of_injOn hi).trans hcard,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨i,hS i hi,rfl⟩

lemma sum_faults_le (hn : ¬Perm) (w : LogWindow B J H) (hf : FastRange B H)
    (P : Finset ℕ) (hP : ∀ p ∈ P, UpSource H p) :
    ∑ p ∈ P, (faults p).card ≤ markCount J := by
  classical
  let S := P.sigma faults
  have he (z : Σ _ : ℕ, ℕ) (hz : z ∈ S) :
      ∃ k, MarkDown J k ∧ LargestAt z.1 k ∧ a k = z.1*z.2 := by
    obtain ⟨hp,hc⟩ := Finset.mem_sigma.mp hz
    obtain ⟨i,hi,hp'⟩ := hP _ hp
    rw [← hp'] at hc ⊢
    exact hi.fault_local w hf (mem_faults.mp hc)
  choose! g hg using he
  have hfin := marks_finite hn J
  rw [← Finset.card_sigma,markCount,Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn g
  · intro z hz
    exact hfin.mem_toFinset.mpr (hg z hz).1
  intro x hx y hy he
  obtain ⟨_,h1,h2⟩ := hg x hx
  obtain ⟨_,h3,h4⟩ := hg y hy
  rw [he] at h1 h2
  have hp := h1.unique h3
  apply Sigma.ext hp
  apply heq_of_eq
  apply Nat.eq_of_mul_eq_mul_left h1.1.pos
  rw [← h2,hp,h4]


lemma le_floor_exp (hp : 0 < p) (hl : lg p ≤ J) : p ≤ ⌊Real.exp J⌋₊ :=
  Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hp : (0:ℝ) < p)).mp hl)

lemma mark_count_crude (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ J) :
    markCount J ≤ ⌊Real.exp J⌋₊ ^ l := by
  classical
  have hb := hr.2.1
  have hc := (hr.2.2.1 _ (le_floor_exp (by omega) hB)).2
  have hfin := marks_finite hn J
  rw [markCount,Set.ncard_eq_toFinset_card _ hfin]
  refine le_trans ?_ (Finset.card_range _).le
  apply Finset.card_le_card_of_injOn (fun i => a (i+2) - 1)
  · intro i hi
    have hh : MarkDown J i := hfin.mem_toFinset.mp hi
    have h3 := hh.1
    have hs := joint_spec (by omega : 2 ≤ i+1)
    have hl := Mark.le hh.2.2 hs.2.1 hs.2.2.1
    have he := hc _ hs.1 _ hs.2.1 hs.2.2.1 (le_floor_exp hs.2.1.pos hl)
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
    change a (i+2) ≤ ⌊Real.exp J⌋₊ ^ l at he
    apply Finset.mem_range.mpr
    change a (i+2) - 1 < _
    omega
  intro i _ j _ he
  change a (i+2) - 1 = a (j+2) - 1 at he
  have hi := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
  have hj := (a_odd_and_ge_35 (by omega : 2 ≤ j+2)).2
  have h := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
    (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) (by omega)
  omega

lemma mark_count_cap (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ J) :
    (markCount J : ℝ) ≤ Real.exp (l*J) := by
  rw [Real.exp_nat_mul]
  apply (Nat.cast_le.mpr (mark_count_crude hn hr hB) :
    (markCount J : ℝ) ≤ ((⌊Real.exp J⌋₊ ^ l : ℕ) : ℝ)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.exp_pos _).le) _

lemma mark_count_lower (hn : ¬Perm) (w : LogWindow B J H) (hf : FastRange B H)
    {R : ℝ} (hl : ∀ p, UpSource H p → R ≤ (faults p).card) :
    R * ((markCount H : ℝ) + 1) ≤ markCount J := by
  obtain ⟨P,he,hP⟩ := local_sources hn w hf
  have hs := sum_faults_le hn w hf P hP
  have hle := Finset.sum_le_sum (s := P) (fun p hp => hl p (hP p hp))
  rw [Finset.sum_const,nsmul_eq_mul,he,Nat.cast_add,Nat.cast_one,mul_comm] at hle
  apply hle.trans
  exact_mod_cast hs

#print axioms mark_count_cap
#print axioms mark_count_lower

