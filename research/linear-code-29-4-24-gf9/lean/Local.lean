import Moments

noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine
variable {K V : Type} [Field K] [Fintype K] [CharP K 3] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype V]
variable (q : Fintype.card K = 9) (g : Forms K V)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5) (dim : finrank K V = 4)
def good (i : I) := ∀ x : V, g i x = 0 → powerSum g x = 0
def goodSet := univ.filter (good g)
def U (i : I) := vanish g {i}
def localForms (i : I) : Forms K (U g i) := fun j => (g j).domRestrict _
def signs (i : I) (a : K) := signCount (localForms g i) a

@[simp] lemma inU {i : I} {x : V} : x ∈ U g i ↔ g i x = 0 := by
  simp [U,mem_vanish]

lemma sub_sum (i : I) (f : K → ℕ) (z : f 0 = 0) :
    ∑ x, f (powerSum (localForms g i) x) =
    ∑ x ∈ slice g {i}, f (powerSum g x) := by
  change ∑ x : U g i, f (powerSum g x) = _
  rw [← add_sum_erase _ _ (mem_univ (0 : U g i))]
  have z0 : powerSum g 0 = 0 := by simp [powerSum]
  simp only [ZeroMemClass.coe_zero,z0,z,zero_add]
  refine sum_bij' (fun u _ => u.val)
    (fun x hx => ⟨x,(mem_vanish g {i} x).mpr ((mem_slice g).mp hx).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact (mem_slice g).mpr ⟨fun e => (mem_erase.mp hu).1 (Subtype.ext e),
      (mem_vanish g {i} u).mp u.property⟩
  · intro x hx
    exact mem_erase.mpr ⟨fun e => ((mem_slice g).mp hx).1 (congrArg Subtype.val e),mem_univ _⟩
  all_goals intros; rfl

include q in
lemma byZeros (x : V) : powerSum g x = ↑(29 - (zeros g x).card) := by
  have e : (univ.filter (fun j => g j x ≠ 0)) = univ \ zeros g x := by ext; simp
  simp only [powerSum,eight q,← ite_not (g _ _ = 0),← sum_filter,e]
  rw [sum_const,card_sdiff_of_subset (subset_univ _)]
  simp [I]

include q small in
lemma bySize (i : I) (f : K → ℕ) (z : f 0 = 0) :
    ∑ x, f (powerSum (localForms g i) x) =
      (freq g {i} 1 + freq g {i} 4) * f 1 + freq g {i} 3 * f (-1) := by
  rw [sub_sum g i f z]
  simp_rw [byZeros q]
  rw [expand g small {i} (fun j => f ↑(29-j))]
  have h : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have a : (28:K) = 1 := by linear_combination 9*h
  have b : (27:K) = 0 := by linear_combination 9*h
  have c : (26:K) = -1 := by linear_combination 9*h
  have d : (25:K) = 1 := by linear_combination 8*h
  have e : (24:K) = 0 := by linear_combination 8*h
  norm_num [too_small g small {i} 0 (by simp)]
  rw [a,b,c,d,e,z]
  ring

lemma different : (1:K) ≠ -1 := by
  intro h
  have z : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  exact one_ne_zero (α:=K) (by linear_combination z-h)

include q small dim
lemma sign_eq (i : I) :
    signs g i 1 = freq g {i} 1 + freq g {i} 4 ∧
    signs g i (-1) = freq g {i} 3 ∧
    (∑ x, flag (powerSum (localForms g i) x)) = 3 * freq g {i} 1 := by
  have h1 := bySize q g small i (fun a => if a = 1 then 1 else 0) (by simp)
  have h2 := bySize q g small i (fun a => if a = -1 then 1 else 0) (by simp)
  have h3 := bySize q g small i flag flag_zero
  have h := local_eq q g small dim i
  simp only [signs,signCount,sum_boole_nat]
  have d := different (K:=K)
  simp [d,Ne.symm d] at h1 h2
  exact ⟨h1,h2,by simp [flag] at h3; unfold flag; omega⟩

lemma dichotomy (i : I) :
    (good g i ∧ freq g {i} 1 = 0 ∧ freq g {i} 2 = 224) ∨
    (¬ good g i ∧ 56 ≤ freq g {i} 1) := by
  obtain ⟨h1,h2,h3⟩ := sign_eq q g small dim i
  have h := local_eq q g small dim i
  have iff0 : good g i ↔ freq g {i} 1 = 0 := by
    constructor
    · intro goodi
      have he (x : U g i) : powerSum (localForms g i) x = 0 :=
        goodi x ((inU g).mp x.property)
      simp only [he,flag_zero,sum_const_zero] at h3
      omega
    · intro h0 x hx
      rw [h0,mul_zero] at h3
      exact flag_eq.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h3
        ⟨x,(inU g).mpr hx⟩ (mem_univ _))
  by_cases e : freq g {i} 1 = 0
  · left; exact ⟨iff0.mpr e,e,by omega⟩
  right; refine ⟨mt iff0.mp e,?_⟩
  by_contra! hs
  have hn : Fintype.card (U g i) = 729 := by
    rw [Module.card_eq_pow_finrank (K:=K)]
    unfold U
    rw [rank_small q g small dim {i} (by simp),q]
    simp
  have := large q hn (localForms g i) (by change 9 < signs g i 1; omega)
     (by change signs g i (-1) < 72; omega)
  omega

lemma five : 5 ≤ (goodSet g).card := by
  obtain ⟨h0,h1,h2⟩ := global_eq q g small dim
  have h : ∑ _i : I, 1120 ≤ ∑ i : I, (12*freq g {i} 1 + 5*freq g {i} 2) := by
    apply sum_le_sum
    intro i _
    have := local_eq q g small dim i
    omega
  rw [sum_const, card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,← mul_sum,h1,h2,
    smul_eq_mul] at h
  have h' : ∑ _i ∈ univ \ goodSet g, 56 ≤ ∑ i : I, freq g {i} 1 := by
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=univ \ goodSet g) (fun _ => Nat.zero_le _))
    apply sum_le_sum
    intro i hi
    have ni : ¬good g i := by simpa [goodSet] using (mem_sdiff.mp hi).2
    exact ((dichotomy q g small dim i).resolve_left (fun u => ni u.1)).2
  rw [sum_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,smul_eq_mul,h1] at h'
  omega

lemma not_all : ∃ x, powerSum g x ≠ 0 := by
  by_contra! hall
  have h (i : I) : freq g {i} 1 = 0 ∧ freq g {i} 2 = 224 :=
    ((dichotomy q g small dim i).resolve_right fun u => u.1 (fun x _ => hall x)).2
  obtain ⟨h0,h1,h2⟩ := global_eq q g small dim
  simp [fun i => (h i).1] at h1
  simp [fun i => (h i).2,I] at h2
  omega

end Nine
