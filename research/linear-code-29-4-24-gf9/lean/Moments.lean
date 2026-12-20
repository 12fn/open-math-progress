import Reduction
import Pencil
noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype V]
variable (q : Fintype.card K = 9) (g : Forms K V)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5) (dim : finrank K V = 4)
def slice (s : Finset I) := (univ.erase (0:V)).filter (fun x => s ⊆ zeros g x)
def freq (s : Finset I) (n : ℕ) := ((slice g s).filter fun x => (zeros g x).card = n).card

@[simp] lemma mem_slice {s : Finset I} {x : V} : x ∈ slice g s ↔ x ≠ 0 ∧ s ⊆ zeros g x := by
  simp [slice]

include q in
lemma by_eight (T : Finset V) (hn : (0:V) ∉ T)
    (stable : ∀ x ∈ T, ∀ r : K, r ≠ 0 → r • x ∈ T) : 8 ∣ T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    · obtain ⟨x,hx⟩ := h
      have nx : x ≠ 0 := by rintro rfl; contradiction
      let O := (univ.erase (0:K)).image (fun a => a • x)
      have co : O.card = 8 := by
        rw [show O = _ from rfl, card_image_of_injective _ (smul_left_injective K nx)]
        simp [q]
      have sub : O ⊆ T := by
        intro t ht
        obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
        exact stable x hx _ (mem_erase.mp ha).1
      have proper : T \ O ⊂ T := by
        refine ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 ?_⟩
        exact mem_image.mpr ⟨1,by simp,one_smul K x⟩
      have hd : 8 ∣ (T \ O).card := by
        refine ih _ proper (fun e => hn (mem_sdiff.mp e).1) ?_
        intro y hy r hr
        obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
        apply mem_sdiff.mpr
        refine ⟨stable _ hy _ hr,fun e => ny ?_⟩
        obtain ⟨a,ha,he⟩ := mem_image.mp e
        apply mem_image.mpr
        refine ⟨r⁻¹*a,mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hr) (mem_erase.mp ha).1,mem_univ _⟩,?_⟩
        rw [mul_smul,he,inv_smul_smul₀ hr]
      have hc := card_le_card sub
      rw [card_sdiff_of_subset sub,co] at hd
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

include q in
lemma mult8 (s : Finset I) (n : ℕ) : 8 ∣ freq g s n := by
  apply by_eight q
  · simp
  intro x hx r hr
  have e : zeros g (r • x) = zeros g x := by ext; simp [map_smul,smul_eq_mul,hr]
  simp only [mem_filter,mem_slice,e] at hx ⊢
  exact ⟨⟨smul_ne_zero hr hx.1.1,hx.1.2⟩,hx.2⟩

include q small dim
lemma slice_card (s : Finset I) (hs : s.card ≤ 3) :
    (slice g s).card = 9^(4-s.card)-1 := by
  have e : slice g s = (univ.filter fun x => x ∈ vanish g s).erase (0:V) := by
    ext; simp [mem_vanish]
  rw [e,card_erase_of_mem (by simp),← Fintype.card_subtype (fun x : V => x ∈ vanish g s)]
  change Fintype.card ↥(vanish g s) - 1 = _
  rw [Module.card_eq_pow_finrank (K:=K), q, rank_small q g small dim s hs]

lemma slice_moment (s : Finset I) (t : ℕ) (ht : t+s.card ≤ 3) :
    ∑ x ∈ slice g s, ((zeros g x).card - s.card).choose t =
    (29-s.card).choose t * (9^(4-(t+s.card))-1) := by
  let R := ((univ : Finset I) \ s).powersetCard t
  have e (x) (hx : x ∈ slice g s) :
      ((zeros g x).card - s.card).choose t = ∑ u ∈ R, if u ⊆ zeros g x then 1 else 0 := by
    rw [sum_boole_nat,← card_sdiff_of_subset ((mem_slice g).mp hx).2,← card_powersetCard]
    congr 1
    ext u
    simp only [mem_filter,R,mem_powersetCard,subset_iff,mem_sdiff,mem_univ]
    grind
  rw [sum_congr rfl e,sum_comm]
  calc
    _ = ∑ _u ∈ R, (9^(4-(t+s.card))-1) := by
      refine sum_congr rfl ?_
      intro u hu
      obtain ⟨hu,tu⟩ := mem_powersetCard.mp hu
      have d : Disjoint u s := disjoint_left.mpr fun i hi => (mem_sdiff.mp (hu hi)).2
      have card : (u ∪ s).card = t+s.card := by rw [card_union_of_disjoint d,tu]
      have un : (slice g s).filter (fun x => u ⊆ zeros g x) = slice g (u ∪ s) := by
        ext; simp [Finset.union_subset_iff]; tauto
      rw [sum_boole_nat,un,slice_card q g small dim _ (by omega),card]
    _ = _ := by simp [R,card_sdiff_of_subset (subset_univ s),I]

omit q dim in
lemma expand (s : Finset I) (f : ℕ → ℕ) :
    ∑ x ∈ slice g s, f (zeros g x).card =
      freq g s 0 * f 0 + freq g s 1 * f 1 + freq g s 2 * f 2 +
      freq g s 3 * f 3 + freq g s 4 * f 4 + freq g s 5 * f 5 := by
  have b : ∀ x ∈ slice g s, (zeros g x).card ∈ range 6 := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (small x ((mem_slice g).mp hx).1))
  rw [← sum_fiberwise_of_maps_to b]
  have h (n : ℕ) : (∑ x ∈ (slice g s).filter fun x => (zeros g x).card = n,
      f (zeros g x).card) = freq g s n * f n := by
    rw [sum_congr rfl (g:=fun _ => f n) (fun x hx => congrArg f (mem_filter.mp hx).2)]
    simp [freq]
  simp only [h]
  simp [sum_range_succ]

omit q dim in
lemma too_small (s : Finset I) (n : ℕ) (h : n < s.card) : freq g s n = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  have := card_le_card ((mem_slice g).mp u).2
  omega

omit q small dim in
lemma flags (s : Finset I) (n : ℕ) (_h : s.card ≤ n) :
    ∑ i ∈ univ \ s, freq g (insert i s) n = freq g s n * (n - s.card) := by
  let A := (slice g s).filter (fun x => (zeros g x).card = n)
  have e (i : I) : freq g (insert i s) n = ∑ x ∈ A, if i ∈ zeros g x then 1 else 0 := by
    rw [sum_boole_nat]
    unfold freq
    congr 1
    ext; simp [A,insert_subset_iff]; tauto
  simp_rw [e]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ ∈ A, (n-s.card) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      rw [sum_boole_nat,show ((univ \ s).filter fun i => i ∈ zeros g x) = zeros g x \ s by
        ext; simp [and_comm]]
      rw [card_sdiff_of_subset ((mem_slice g).mp u).2,v]
    _ = _ := by simp [A,freq]

lemma pair_bound (s : Finset I) (hs : s.card = 2) :
    freq g s 2 + freq g s 3 ≤ 8 := by
  have h0 := slice_moment q g small dim s 0 (by omega)
  have h1 := slice_moment q g small dim s 1 (by omega)
  rw [expand g small s (fun j => (j-s.card).choose 0),hs] at h0
  rw [expand g small s (fun j => (j-s.card).choose 1),hs] at h1
  norm_num [Nat.choose] at h0 h1
  have := mult8 q g s 2
  have := mult8 q g s 3
  omega

lemma local_bound (i : I) : freq g {i} 2 + 2 * freq g {i} 3 ≤ 224 := by
  have h := sum_le_card_nsmul (univ \ ({i} : Finset I))
    (fun j => freq g (insert j {i}) 2 + freq g (insert j {i}) 3) 8
    (fun j hj => pair_bound q g small dim _ (by
      have h : j ≠ i := by simpa using (mem_sdiff.mp hj).2
      simp [h]))
  rw [sum_add_distrib,flags g _ _ (by simp),flags g _ _ (by simp),card_sdiff_of_subset (subset_univ _)] at h
  norm_num [I] at h
  omega

lemma local_eq (i : I) :
    let N := freq g {i}
    6*N 1 + 3*N 2 + N 3 = 672 ∧ N 4 + 672 = 8*N 1 + 3*N 2 ∧
    N 2 + 2*N 3 ≤ 224 ∧ 8 ∣ N 1 ∧ 8 ∣ N 2 := by
  have h0 := slice_moment q g small dim {i} 0 (by simp)
  have h1 := slice_moment q g small dim {i} 1 (by simp)
  have h2 := slice_moment q g small dim {i} 2 (by simp)
  have hz := too_small g small {i} 0 (by simp)
  rw [expand g small {i} (fun j => (j-({i}:Finset I).card).choose 0)] at h0
  rw [expand g small {i} (fun j => (j-({i}:Finset I).card).choose 1)] at h1
  rw [expand g small {i} (fun j => (j-({i}:Finset I).card).choose 2)] at h2
  norm_num [Nat.choose] at h0 h1 h2
  exact ⟨by omega, by omega, local_bound q g small dim i, mult8 q g _ _, mult8 q g _ _⟩

lemma global_eq :
    10*freq g ∅ 0 + 4*freq g ∅ 1 + freq g ∅ 2 = 7136 ∧
    (∑ i, freq g {i} 1) = freq g ∅ 1 ∧
    (∑ i, freq g {i} 2) = 2*freq g ∅ 2 := by
  have h0 := slice_moment q g small dim ∅ 0 (by simp)
  have h1 := slice_moment q g small dim ∅ 1 (by simp)
  have h2 := slice_moment q g small dim ∅ 2 (by simp)
  have h3 := slice_moment q g small dim ∅ 3 (by simp)
  rw [expand g small ∅ (fun j => (j-(∅:Finset I).card).choose 0)] at h0
  rw [expand g small ∅ (fun j => (j-(∅:Finset I).card).choose 1)] at h1
  rw [expand g small ∅ (fun j => (j-(∅:Finset I).card).choose 2)] at h2
  rw [expand g small ∅ (fun j => (j-(∅:Finset I).card).choose 3)] at h3
  norm_num [Nat.choose] at h0 h1 h2 h3
  exact ⟨by omega, by simpa using flags g ∅ 1 (by simp),
    by simpa [mul_comm] using flags g ∅ 2 (by simp)⟩
end Nine
