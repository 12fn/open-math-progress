import CubeDrop
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {S T w : ℕ}

lemma tail_incoming (hnp : ¬Perm) (V : ℕ) :
    ∃ T ≥ 3, ∀ i ≥ T, V < incoming i := by
  obtain ⟨N,hN,hg⟩ := tail_joint hnp V
  exact ⟨N,hN,fun i hi => (hg i hi).trans_le (joint_le_incoming (hN.trans hi))⟩

lemma f_finite (hnp : ¬Perm) (V : ℕ) : {i | FDown V i}.Finite := by
  obtain ⟨N,_,hN⟩ := tail_incoming hnp V
  exact (Set.finite_Iio N).subset fun i hi => lt_of_not_ge fun hle =>
    (hN (i+1) (Nat.le_succ_of_le hle)).not_ge hi.2.2

open scoped Classical in
lemma incoming_balance (hv : incoming 3 ≤ V) (hn : 3 ≤ N) :
    ((Finset.range N).filter (FUp V)).card =
      ((Finset.range N).filter (FDown V)).card + if V < incoming N then 1 else 0 := by
  induction N, hn using Nat.le_induction with
  | base =>
    have hempty (P : ℕ → Prop) (h : ∀ i, P i → 3 ≤ i) :
        (Finset.range 3).filter P = ∅ := by
      ext i
      simp only [Finset.mem_range,Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun hi => hi.1.not_ge (h i hi.2)
    rw [hempty _ (fun _ h => h.1),hempty _ (fun _ h => h.1),if_neg hv.not_gt,add_zero]
  | succ n hn ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (FUp V) := by simp
    have h3 : n ∉ (Finset.range n).filter (FDown V) := by simp
    split_ifs with a b c <;> try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h3]
      unfold FUp FDown at *
      grind

lemma f_up_set (hnp : ¬Perm) (hv : incoming 3 ≤ V) :
    ∃ S : Finset ℕ, S.card = fCount V + 1 ∧ ∀ i ∈ S, FUp V i := by
  classical
  obtain ⟨N,hN,ht⟩ := tail_incoming hnp V
  have he : {i | FDown V i} =
      ↑((Finset.range N).filter (FDown V)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle =>
      (ht _ (Nat.le_succ_of_le hle)).not_ge h.2.2,h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (FUp V),?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  rw [incoming_balance hv (by omega),if_pos (ht N le_rfl),fCount,he,Set.ncard_coe_finset]


open scoped Classical in
noncomputable def cubeFees (S p : ℕ) := (Finset.range p).filter (CubeFee S p)

lemma mem_cubeFees : c ∈ cubeFees S p ↔ CubeFee S p c := by
  simp only [cubeFees,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨h.lt,h⟩⟩

def CubeSource (S p : ℕ) := ∃ i, FUp (S^2) i ∧ joint i = p

lemma cube_sources (hnp : ¬Perm) (hc : CubeBand S (S^2)) (h3 : incoming 3 ≤ S^2) :
    ∃ P : Finset ℕ, P.card = fCount (S^2) + 1 ∧ ∀ p ∈ P, CubeSource S p := by
  obtain ⟨T,ht,hT⟩ := f_up_set hnp h3
  refine ⟨T.image joint,?_,fun p hp => ?_⟩
  · rw [Finset.card_image_of_injOn,ht]
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hT i hi).distinct (hT j hj) hc h he).elim
    · exact h
    exact ((hT j hj).distinct (hT i hi) hc h he.symm).elim
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
  exact ⟨i,hT i hi,he⟩

lemma CubeSource.props (h : CubeSource S p) (hc : CubeBand S (S^2)) :
    p.Prime ∧ S < p ∧ p ≤ S^2 := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨(joint_spec (by have := hi.1; omega : 2 ≤ i)).2.1,(hi.band hc).1,hi.depart.1⟩

lemma CubeSource.fee (h : CubeSource S p) (hc : CubeBand S (S^2))
    (hf : CubeFee S p c) : ∃ k, FDown S k ∧ a k = p*c := by
  obtain ⟨hp,hp',hu⟩ := h.props hc
  obtain ⟨i,hi,rfl⟩ := h
  have hi' := hi.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have he : joint i*c-32+32 = joint i*c := by have := hf.ok.two_le; omega
  have hlo := (Nat.mul_le_mul_left (joint i) (hf.lt.le.trans hu)).trans_lt hi.depart.2.2
  obtain ⟨k,hk,_,he'⟩ := saturated hs.1 hp hs.2.2.1 hf.ok (by rw [he]; exact dvd_mul_right _ _)
    (by rwa [he])
  rw [he] at he'
  have hk3 : 3 ≤ k := by
    have hgt := (hc.1.trans_lt hp').trans_le
      (Nat.le_mul_of_pos_right (joint i) (by have := hf.two; omega : 0 < c))
    by_contra! hlt
    interval_cases k
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  exact ⟨k,hf.drop hc hp hp' hu hk3 he',he'⟩

#print axioms CubeSource.fee


lemma cube_fees_le (hnp : ¬Perm) (hc : CubeBand S (S^2)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, CubeSource S p) :
    ∑ p ∈ P, (cubeFees S p).card ≤ fCount S := by
  classical
  let Z := P.sigma (cubeFees S)
  have hex (z : (p : ℕ) × ℕ) (hz : z ∈ Z) :
      ∃ k, FDown S k ∧ a k = z.1*z.2 := by
    obtain ⟨p,c⟩ := z
    obtain ⟨hp,hh⟩ := Finset.mem_sigma.mp hz
    exact (hP _ hp).fee hc (mem_cubeFees.mp hh)
  choose! f hf using hex
  have ht := f_finite hnp S
  rw [← Finset.card_sigma,fCount,Set.ncard_eq_toFinset_card _ ht]
  apply Finset.card_le_card_of_injOn f (fun z hz => ht.mem_toFinset.mpr (hf z hz).1)
  rintro ⟨p,c⟩ hpc ⟨q,d⟩ hqd he
  obtain ⟨hp,hc'⟩ := Finset.mem_sigma.mp hpc
  obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hqd
  obtain ⟨hpr,hps,_⟩ := (hP p hp).props hc
  obtain ⟨hqr,_,_⟩ := (hP q hq).props hc
  have hm : p*c = q*d := (hf _ hpc).2.symm.trans ((congrArg a he).trans (hf _ hqd).2)
  have he' : p = q := by
    have hl := (mem_cubeFees.mp hc').lt
    have hl' := (mem_cubeFees.mp hd).lt
    have hc2 := (mem_cubeFees.mp hc').two
    have hd2 := (mem_cubeFees.mp hd).two
    rcases le_total q p with h|h
    · exact recorded_unique hpr (by omega) (hl'.trans_le h) hm hqr
    exact (recorded_unique hqr (by omega) (hl.trans_le h) hm.symm hpr).symm
  subst q
  have he' := Nat.eq_of_mul_eq_mul_left hpr.pos hm
  rw [he']

lemma f_count_le (hnp : ¬Perm) (S : ℕ) : fCount S ≤ S^2 := by
  have ht := f_finite hnp S
  rw [fCount,Set.ncard_eq_toFinset_card _ ht,← Finset.card_range (S^2)]
  apply Finset.card_le_card_of_injOn (fun i => a (i+1)-1)
  · intro i hi
    have h := ht.mem_toFinset.mp hi
    have hi' := h.1
    obtain ⟨h1,h2,h3⟩ := incoming_bounds (by omega : 3 ≤ i+1)
    have hu := h3.trans (Nat.pow_le_pow_left h.2.2 2)
    apply Finset.mem_range.mpr
    change a (i+1)-1 < S^2
    omega
  intro i hi j hj he
  have hi' := (ht.mem_toFinset.mp hi).1
  have hj' := (ht.mem_toFinset.mp hj).1
  have hi2 := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hj2 := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
  change a (i+1)-1 = a (j+1)-1 at he
  have heq : a (i+1) = a (j+1) := by omega
  exact Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i))
    (Set.mem_Ici.mpr (Nat.succ_pos j)) heq)

#print axioms cube_fees_le
#print axioms f_count_le

