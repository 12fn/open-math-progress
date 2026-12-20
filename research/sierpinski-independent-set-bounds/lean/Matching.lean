import Geometry

open Finset
noncomputable section
namespace Gasket
variable {A : Type} [DecidableEq A] [Fintype A]
open scoped Classical

/-- The boundary signature of the initial complete graph. -/
def clique (s : Finset A) : ℝ := if s.card ≤ 1 then 1 else 0

def matchings (u : Finset A) : Finset (Finset (Edge A)) :=
  univ.filter fun t =>
    (∀ e ∈ t, e.val ⊆ u) ∧
    ∀ e ∈ t, ∀ f ∈ t, ∀ k ∈ e.val, k ∈ f.val → e = f

lemma mem_M {u : Finset A} {t : Finset (Edge A)} :
    t ∈ matchings u ↔ (∀ e ∈ t, e.val ⊆ u) ∧
    ∀ e ∈ t, ∀ f ∈ t, ∀ k ∈ e.val, k ∈ f.val → e = f := by
  simp [matchings]

lemma legal_iff (s : Finset A) (t : Finset (Edge A)) :
    (∀ i, (row i s t).card ≤ 1) ↔ t ∈ matchings sᶜ := by
  simp_rw [card_row]
  rw [mem_M]
  constructor
  · intro h
    have hinc (i : A) : (incident i t).card ≤ 1 := by specialize h i; omega
    constructor
    · intro e he i hi
      apply mem_compl.mpr
      intro his
      have hp := card_pos.mpr (show (incident i t).Nonempty from ⟨e, mem_filter.mpr ⟨he,hi⟩⟩)
      specialize h i
      rw [if_pos his] at h
      omega
    · intro e he f hf k hk hk'
      exact card_le_one_iff.mp (hinc k) (mem_filter.mpr ⟨he,hk⟩) (mem_filter.mpr ⟨hf,hk'⟩)
  · rintro ⟨hs,hd⟩ i
    by_cases hi : i ∈ s
    · have hempty : incident i t = ∅ := by
        ext e
        simp only [incident, mem_filter, notMem_empty, iff_false]
        exact fun ⟨he,he'⟩ => mem_compl.mp (hs e he he') hi
      simp [hi, hempty]
    · rw [if_neg hi, zero_add, card_le_one]
      intro e he f hf
      obtain ⟨he,he'⟩ := mem_filter.mp he
      obtain ⟨hf,hf'⟩ := mem_filter.mp hf
      exact hd e he f hf i he' hf'

lemma term_clique (s : Finset A) (t : Finset (Edge A)) :
    term clique s t = if t ∈ matchings sᶜ then 1 else 0 := by
  by_cases ht : t ∈ matchings sᶜ
  · rw [if_pos ht]
    exact prod_eq_one fun i _ => if_pos ((legal_iff s t).mpr ht i)
  · rw [if_neg ht]
    rw [← legal_iff] at ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    exact prod_eq_zero (mem_univ i) (if_neg hi.not_ge)

def chunk (u : Finset A) (i j : A) :=
  (matchings (insert i u)).filter fun t => ∃ e ∈ t, e.val = {i,j}

lemma M_split {u : Finset A} {i : A} (hi : i ∉ u) :
    (matchings (insert i u)).card =
      (matchings u).card + ∑ j ∈ u, (chunk u i j).card := by
  have heq : matchings (insert i u) = matchings u ∪ u.biUnion (chunk u i) := by
    ext t
    rw [mem_union, mem_biUnion]
    constructor
    · intro h
      by_cases hex : ∃ e ∈ t, i ∈ e.val
      · obtain ⟨e,he,hi'⟩ := hex
        have hc : (e.val.erase i).card = 1 := by rw [card_erase_of_mem hi', size_two]
        obtain ⟨j, hj⟩ := card_eq_one.mp hc
        have hm : j ∈ e.val.erase i := by simp [hj]
        obtain ⟨hn,hj'⟩ := mem_erase.mp hm
        have hju := (mem_M.mp h).1 e he hj'
        rw [mem_insert, or_iff_right hn] at hju
        exact Or.inr ⟨j,hju,mem_filter.mpr ⟨h,e,he,by rw [← hj,insert_erase hi']⟩⟩
      · left
        refine mem_M.mpr ⟨?_, (mem_M.mp h).2⟩
        intro e he k hk
        rcases mem_insert.mp ((mem_M.mp h).1 e he hk) with rfl|hku
        · exact (hex ⟨e,he,hk⟩).elim
        · exact hku
    · rintro (h|⟨j,_,h⟩)
      · obtain ⟨hs,hd⟩ := mem_M.mp h
        exact mem_M.mpr ⟨fun e he => (hs e he).trans (subset_insert _ _),hd⟩
      · exact (mem_filter.mp h).1
  have hd : Disjoint (matchings u) (u.biUnion (chunk u i)) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht'
    obtain ⟨_,e,he,hv⟩ := mem_filter.mp hj
    exact hi ((mem_M.mp ht).1 e he (by simp [hv]))
  have hpair : (↑u : Set A).PairwiseDisjoint (chunk u i) := by
    intro j hj k _ hn
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨hm,e,he,he'⟩ := mem_filter.mp ht
    obtain ⟨_,f,hf,hf'⟩ := mem_filter.mp ht'
    have ee := (mem_M.mp hm).2 e he f hf i (by simp [he']) (by simp [hf'])
    subst f
    have h : j ∈ e.val := by simp [he']
    rw [hf',mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hi hj
    · exact hn rfl
  rw [heq,card_union_of_disjoint hd,card_biUnion hpair]

lemma chunk_size {u : Finset A} {i j : A} (hi : i ∉ u) (hj : j ∈ u) :
    (chunk u i j).card = (matchings (u.erase j)).card := by
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  let e : Edge A := ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, by simp [hij]⟩⟩
  have hei : i ∈ e.val := by simp [e]
  have hej : j ∈ e.val := by simp [e]
  have hemt (t : Finset (Edge A)) (ht : t ∈ chunk u i j) : e ∈ t := by
    obtain ⟨_,f,hf,hv⟩ := mem_filter.mp ht
    rwa [← show f = e from Subtype.ext hv]
  have hnot (t : Finset (Edge A)) (ht : t ∈ matchings (u.erase j)) : e ∉ t :=
    fun he => hi (mem_erase.mp ((mem_M.mp ht).1 e he hei)).2
  refine card_bij' (fun t _ => t.erase e) (fun t _ => insert e t) ?_ ?_
    (fun t ht => insert_erase (hemt t ht)) (fun t ht => erase_insert (hnot t ht))
  · intro t ht
    have hm := mem_M.mp (mem_filter.mp ht).1
    refine mem_M.mpr ⟨?_, fun f hf g hg => hm.2 f (mem_erase.mp hf).2 g (mem_erase.mp hg).2⟩
    intro f hf k hk
    obtain ⟨hne,hf'⟩ := mem_erase.mp hf
    have hke : k ∉ e.val := fun hh => hne (hm.2 f hf' e (hemt _ ht) k hk hh)
    have hku := hm.1 f hf' hk
    simp only [e, mem_insert, mem_singleton, not_or] at hke
    exact mem_erase.mpr ⟨hke.2,(mem_insert.mp hku).resolve_left hke.1⟩
  · intro t ht
    obtain ⟨hs,hd⟩ := mem_M.mp ht
    have sep (f) (hf : f ∈ t) (k) (hk : k ∈ f.val) (he : k ∈ e.val) : False := by
      obtain ⟨hn,hku⟩ := mem_erase.mp (hs f hf hk)
      rcases mem_insert.mp he with rfl|hkj
      · exact hi hku
      · exact hn (mem_singleton.mp hkj)
    refine mem_filter.mpr ⟨mem_M.mpr ⟨?_,?_⟩,e,mem_insert_self _ _,rfl⟩
    · intro f hf k hk
      rcases mem_insert.mp hf with rfl|hf'
      · rcases mem_insert.mp hk with rfl|hkj
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((mem_singleton.mp hkj).symm ▸ hj)
      · exact mem_insert_of_mem (mem_erase.mp (hs _ hf' hk)).2
    · intro f hf g hg k hk hk'
      rcases mem_insert.mp hf with rfl|hf' <;> rcases mem_insert.mp hg with rfl|hg'
      · rfl
      · exact (sep _ hg' k hk' hk).elim
      · exact (sep _ hf' k hk hk').elim
      · exact hd _ hf' _ hg' k hk hk'

lemma M_count (n : ℕ) (u : Finset A) (hu : u.card = n) :
    ((matchings u).card : ℝ) = I n := by
  have hempty (v : Finset A) (hv : v.card ≤ 1) : matchings v = {∅} := by
    ext t
    rw [mem_singleton, mem_M]
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hc := (card_le_card (h.1 e he)).trans hv
      rw [size_two] at hc
      omega
    · rintro rfl
      simp
  induction n using Nat.twoStepInduction generalizing u with
  | zero => simp [hempty u (by omega), I]
  | one => simp [hempty u (by omega), I]
  | more n ih ih' =>
    obtain ⟨i,v,hi,rfl,hv⟩ := card_eq_succ.mp hu
    rw [M_split hi, Nat.cast_add, Nat.cast_sum, ih' v hv, I]
    have hs : (∑ j ∈ v, ((chunk v i j).card : ℝ)) = ∑ _j ∈ v, I n := by
      refine sum_congr rfl fun j hj => ?_
      rw [chunk_size hi hj, ih _ (by rw [card_erase_of_mem hj, hv]; omega)]
    rw [hs, sum_const, nsmul_eq_mul, hv, Nat.cast_add, Nat.cast_one]

theorem first_stage : glue (clique (A := A)) = base := by
  ext s
  unfold glue base
  simp_rw [term_clique]
  rw [sum_boole, filter_mem_eq_inter, univ_inter, M_count _ _ (card_compl s)]

end Gasket
