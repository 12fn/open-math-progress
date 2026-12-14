import RiseChoice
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

def ValueUp (V i : ℕ) := 3 ≤ i ∧ a i ≤ V ∧ V < a (i+1)
def ValueDown (V i : ℕ) := 3 ≤ i ∧ V < a i ∧ a (i+1) ≤ V
noncomputable def valueCount (V : ℕ) := {i | ValueDown V i}.ncard

lemma tail_value (hnp : ¬Perm) (V : ℕ) :
    ∃ N ≥ 3, ∀ i ≥ N, V < a i := by
  obtain ⟨N,hN,h⟩ := tail_incoming hnp V
  exact ⟨N,hN,fun i hi => (h i hi).trans_le (incoming_bounds (hN.trans hi)).2.1⟩

lemma value_finite (hnp : ¬Perm) (V : ℕ) : {i | ValueDown V i}.Finite := by
  obtain ⟨N,_,hN⟩ := tail_value hnp V
  exact (Set.finite_Iio N).subset fun i hi => lt_of_not_ge fun hle =>
    (hN (i+1) (Nat.le_succ_of_le hle)).not_ge hi.2.2

open scoped Classical in
lemma value_balance (hv : a 3 ≤ V) (hn : 3 ≤ N) :
    ((Finset.range N).filter (ValueUp V)).card =
      ((Finset.range N).filter (ValueDown V)).card + if V < a N then 1 else 0 := by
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
    have h1 : n ∉ (Finset.range n).filter (ValueUp V) := by simp
    have h3 : n ∉ (Finset.range n).filter (ValueDown V) := by simp
    split_ifs with a b c <;> try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h3]
      unfold ValueUp ValueDown at *
      grind

lemma value_up_set (hnp : ¬Perm) (hv : a 3 ≤ V) :
    ∃ S : Finset ℕ, S.card = valueCount V + 1 ∧ ∀ i ∈ S, ValueUp V i := by
  classical
  obtain ⟨N,hN,ht⟩ := tail_value hnp V
  have he : {i | ValueDown V i} =
      ↑((Finset.range N).filter (ValueDown V)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle =>
      (ht _ (Nat.le_succ_of_le hle)).not_ge h.2.2,h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (ValueUp V),?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  rw [value_balance hv (by omega),if_pos (ht N le_rfl),valueCount,he,Set.ncard_coe_finset]


#print axioms value_up_set

lemma ValueUp.separated (hi : ValueUp X i) (hj : ValueUp X j)
    (hp : p.Prime) (hd : p ∣ a i) (hd' : p ∣ a j) : i = j := by
  have hi' := hi.1
  have hj' := hj.1
  rcases lt_trichotomy i j with hlt|h|hgt
  · exact (hi.2.2.not_ge ((later_ge (by omega : 2 ≤ i) hlt hp hd hd').trans hj.2.1)).elim
  · exact h
  exact (hj.2.2.not_ge ((later_ge (by omega : 2 ≤ j) hgt hp hd' hd).trans hi.2.1)).elim

lemma ValueUp.bounds (hi : ValueUp (V^l) i) (hr : Regime l B) (hv : B ≤ V)
    (hp : p.Prime) (hd : p ∣ a i) : V < p ∧ a (i+1) ≤ p^l := by
  have h := hi.1
  have hg : V < p := lt_of_not_ge fun hle =>
    hi.2.2.not_ge ((hr.2.2.1 _ hv).2 i (by omega) p hp hd hle)
  exact ⟨hg,(hr.2.2.1 _ (hv.trans hg.le)).2 _ (by omega : 2 ≤ i) _ hp hd le_rfl⟩

lemma value_min (l M : ℕ) :
    ∃ A ≥ M, ∀ V ≥ A, valueCount (A^l) ≤ valueCount (V^l) := by
  let Z := {m | ∃ V ≥ M, valueCount (V^l) = m}
  obtain ⟨A,hA,he⟩ := Nat.sInf_mem (show Z.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨A,hA,fun V hv => he.le.trans
    (Nat.sInf_le (show valueCount (V^l) ∈ Z from ⟨V,hA.trans hv,rfl⟩))⟩

def AtSource (A x y m : ℕ) : Prop :=
  (m-32).Prime ∧ m ≤ y ∧ Small A m ∧ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ m

open scoped Classical in
noncomputable def atSource (A x y : ℕ) : Finset ℕ :=
  (Finset.range (y+1)).filter (AtSource A x y)

lemma mem_atSource : m ∈ atSource A x y ↔ AtSource A x y m := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

lemma ValueUp.drop (hi : ValueUp ((A^l)^l) i) (hr : Regime l B) (ha : B ≤ A)
    (hm : AtSource A (a i) (a (i+1)) m) : ∃ k, ValueDown (A^l) k ∧ a k = m := by
  obtain ⟨hpr,hmy,⟨t,ht,htA,htm⟩,p,hp,hd,hpm⟩ := hm
  have hav := (hr.2.2.1 _ ha).1
  have hg := (hi.bounds hr (ha.trans hav) hp hd).1
  have h1 := hpr.two_le
  have h2 := Nat.le_of_dvd (by omega : 0 < m) hpm
  have he : m-32+32 = m := by omega
  have h3 := hi.1
  obtain ⟨k,hk,hke⟩ := saturated_incl (by omega : 2 ≤ i) hp hd hpr (by rwa [he]) (by rwa [he])
  rw [he] at hke
  have hk3 : 3 ≤ k := by
    have hb := hr.2.1
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  exact ⟨k,⟨hk3,by omega,(hr.2.2.1 _ ha).2 k (by omega) t ht (by rwa [hke]) htA⟩,hke⟩
#print axioms ValueUp.drop
