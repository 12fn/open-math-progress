import Crossing
noncomputable section
open Filter Set Topology
namespace Randic
open Limb
variable {n : ℕ} {t r : ℝ}

def rivals (n : ℕ) := {a : Limb | edges a + 1 = n ∧ branched a}
def bad (n : ℕ) := {t : ℝ | 0 < t ∧ ∃ a ∈ rivals n, 0 ≤ X t a (U t)}
def cut (n : ℕ) := sInf (bad n)
def alpha (n : ℕ) := -cut n

lemma finite_limbs (n : ℕ) : {a | edges a ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (finite_empty (α:=Limb)).subset
    rintro a (ha : edges a ≤ 0)
    cases a <;> simp [edges] at ha
  | succ n ih =>
    apply ((((finite_singleton tip).union (ih.image line)).union (ih.image2 fork ih)).union
      ((ih.prod (ih.prod ih)).image (fun w => fan w.1 w.2.1 w.2.2))).subset
    rintro z (hz : edges z ≤ n+1)
    cases z with
    | tip => exact Or.inl (Or.inl (Or.inl rfl))
    | line a =>
      rw [edges] at hz
      exact Or.inl (Or.inl (Or.inr ⟨a, Nat.le_of_succ_le_succ hz,rfl⟩))
    | fork a b =>
      rw [edges] at hz
      exact Or.inl (Or.inr ⟨a, show edges a ≤ n by omega,b, show edges b ≤ n by omega,rfl⟩)
    | fan a b c =>
      rw [edges] at hz
      exact Or.inr ⟨(a,b,c), ⟨show edges a ≤ n by omega, show edges b ≤ n by omega,
        show edges c ≤ n by omega⟩,rfl⟩

lemma finite_rivals (n : ℕ) : (rivals n).Finite := by
  apply (finite_limbs n).subset
  rintro a ⟨h,_⟩
  change edges a ≤ n
  omega

lemma continuous_X (a : Limb) : Continuous fun t => X t a (U t) := by
  have hu : Continuous U := Real.continuous_const_rpow (by norm_num)
  have hw : Continuous W := Real.continuous_const_rpow (by norm_num)
  have hv : Continuous V := Real.continuous_const_rpow (by norm_num)
  have aux (z : Limb) (p : ℝ → ℝ) (hp : Continuous p) : Continuous fun t => gain t z (p t) := by
    induction z generalizing p with
    | tip => simp only [gain]; exact (hp.mul hu).sub continuous_const
    | line a ia => simp only [gain]; exact (hp.sub continuous_const).add (ia _ continuous_const)
    | fork a b ia ib =>
      simp only [gain]
      exact (((hp.mul hw).sub continuous_const).add (ia W hw)).add (ib W hw)
    | fan a b c ia ib ic =>
      simp only [gain]
      exact ((((hp.mul hv).sub continuous_const).add (ia V hv)).add (ib V hv)).add (ic V hv)
  exact ((aux a U hu).sub (hu.sub continuous_const)).sub (hu.sub continuous_const)

lemma bad_closed (hr : Root r) (n : ℕ) : IsClosed (bad n) := by
  have e : bad n = Ici r ∩ ⋃ a ∈ rivals n, {t | 0 ≤ X t a (U t)} := by
    ext t
    simp only [bad, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iUnion]
    constructor
    · rintro ⟨ht,a,ha,h⟩
      exact ⟨le_of_not_gt (fun h' => (upper hr ht h'.le a ha.2).not_ge h),a,ha,h⟩
    · rintro ⟨hlt,a,ha,h⟩
      exact ⟨hr.pos.trans_le hlt,a,ha,h⟩
  rw [e]
  exact isClosed_Ici.inter ((finite_rivals n).isClosed_biUnion
    fun a _ => isClosed_le continuous_const (continuous_X a))

lemma bad_bdd (n : ℕ) : BddBelow (bad n) := ⟨0, fun _ h => h.1.le⟩

lemma cut_bad (hn : 10 ≤ n) : cut n ∈ bad n := by
  obtain ⟨r,hr⟩ := root_exists
  obtain ⟨a,he,hb,hx⟩ := pair_win n hn
  exact (bad_closed hr n).csInf_mem ⟨1,one_pos,a,⟨he,hb⟩,hx.le⟩ (bad_bdd n)

lemma cut_above (hr : Root r) (hn : 10 ≤ n) : r < cut n := by
  obtain ⟨ht,a,ha,h⟩ := cut_bad hn
  exact lt_of_not_ge fun h' => (upper hr ht h' a ha.2).not_ge h

lemma early (ht : 0 < t) (h : t < cut n) (a : Limb) (ha : a ∈ rivals n) :
    X t a (U t) < 0 :=
  lt_of_not_ge fun hw => h.not_ge (csInf_le (bad_bdd n) ⟨ht,a,ha,hw⟩)

lemma before_win (ht : 0 < t) (a : Limb) (ha : a ∈ rivals n) (hw : 0 < X t a (U t)) :
    cut n < t := by
  have h : {s : ℝ | 0 < X s a (U s)} ∈ 𝓝 t :=
    (isOpen_lt continuous_const (continuous_X a)).mem_nhds hw
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,hst⟩ := exists_between (max_lt ht hl)
  obtain ⟨hs0,hls⟩ := max_lt_iff.mp hs
  have hw' : 0 < X s a (U s) := hlu ⟨hls,hst.trans hu⟩
  exact lt_of_le_of_lt (csInf_le (bad_bdd n) ⟨hs0,a,ha,hw'.le⟩) hst

lemma cut_lt_one (hn : 10 ≤ n) : cut n < 1 := by
  obtain ⟨a,he,hb,hx⟩ := pair_win n hn
  exact before_win one_pos a ⟨he,hb⟩ hx

lemma endpoint (hn : 10 ≤ n) :
    (∀ a ∈ rivals n, X (cut n) a (U (cut n)) ≤ 0) ∧
    ∃ a ∈ rivals n, X (cut n) a (U (cut n)) = 0 := by
  obtain ⟨ht,a,ha,h⟩ := cut_bad hn
  have hle (z : Limb) (hz : z ∈ rivals n) : X (cut n) z (U (cut n)) ≤ 0 :=
    le_of_not_gt fun hw => lt_irrefl _ (before_win ht z hz hw)
  exact ⟨hle,a,ha,(hle a ha).antisymm h⟩

lemma late (hn : 10 ≤ n) (h : cut n < t) : ∃ a ∈ rivals n, 0 < X t a (U t) := by
  obtain ⟨ht,a,ha,hx⟩ := cut_bad hn
  exact ⟨a,ha,crossing ht (cut_lt_one hn) h a ha.2 hx⟩

lemma mono_step (hn : 10 ≤ n) : alpha n ≤ alpha (n+1) := by
  obtain ⟨ht,a,⟨he,hb⟩,hx⟩ := cut_bad hn
  unfold alpha
  apply neg_le_neg
  apply csInf_le (bad_bdd _)
  refine ⟨ht,line a,⟨by rw [edges,he],hb⟩,?_⟩
  rw [X_line]
  obtain ⟨_,hvw,hw,hu⟩ := weights ht
  apply hx.trans
  cases a with
  | tip => contradiction
  | line => simp only [X_line, le_refl]
  | fork =>
    rw [X_fork,X_fork]
    linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hw)]
  | fan =>
    rw [X_fan,X_fan]
    linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hvw.trans hw))]

theorem limit (hr : Root r) : Tendsto alpha atTop (𝓝 (-r)) := by
  apply Tendsto.neg
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 10] with n hn
    exact ha.trans (cut_above hr hn)
  · intro b hb
    filter_upwards [eventual_win hr hb] with n hn
    obtain ⟨a,he,hb',hx⟩ := hn
    exact before_win (hr.pos.trans hb) a ⟨he,hb'⟩ hx

end Randic
