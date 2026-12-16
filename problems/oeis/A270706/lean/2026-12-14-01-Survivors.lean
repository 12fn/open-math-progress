import Moduli
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma lcm2 {a b P : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : P ≠ 0)
    (h : a^2 ∣ P) (g : b^2 ∣ P) : (Nat.lcm a b)^2 ∣ P := by
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.lcm_ne_zero ha hb)) hp,
    Nat.factorization_pow,Nat.factorization_lcm ha hb]
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ ha) hp,Nat.factorization_pow] at h
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ hb) hp,Nat.factorization_pow] at g
  intro p
  specialize h p
  specialize g p
  simp only [Finsupp.smul_apply,Finsupp.sup_apply,smul_eq_mul] at *
  omega

lemma lcm_sq {s : ℕ} {u : Fin s → ℕ} {P : ℕ} (hp : P ≠ 0)
    (hu : ∀ i, 0 < u i) (h : ∀ i, u i ^ 2 ∣ P) (v : Finset (Fin s)) :
    (v.lcm u)^2 ∣ P := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v _ ih =>
    rw [lcm_insert]
    exact lcm2 (hu i).ne' (lcm_ne_zero_iff.mpr fun j _ => (hu j).ne') hp (h i) ih

def part {s : ℕ} (u : Fin s → ℕ) (v : Finset (Fin s)) (X n : ℕ) :=
  ∏ i ∈ v, resid X (u i) n

lemma part_cycle {s : ℕ} {u : Fin s → ℕ} (h : ∀ i, 0 < u i)
    (v : Finset (Fin s)) (X : ℕ) : cycles (∏ i ∈ v, u i) (part u v X) := by
  intro a b e
  exact prod_congr rfl fun i hi => resid_cycle (h i) X (e.of_dvd (dvd_prod_of_mem _ hi))

lemma sq_dvd {s : ℕ} {u : Fin s → ℕ} {X m : ℕ}
    (h : ∀ i, Good (u i)) (hd : ∀ v : Finset (Fin s), ∏ i ∈ v, u i ∣ m)
    (hn : avg m (part u univ X) ≠ 0) (i : Fin s) : u i ^ 2 ∣ ∏ j, u j := by
  rw [←mul_prod_erase _ u (mem_univ i),sq]
  apply mul_dvd_mul_left
  by_contra hc
  have h1 : u i ∣ m := by simpa using hd {i}
  apply hn
  rw [avg]
  have hv := vanish (h i).pos (h i).odd h1 (hd _) hc
    (part_cycle (fun j => (h j).pos) (univ.erase i) X) X
  simp only [part,← mul_prod_erase univ (fun j => resid X (u j) _) (mem_univ i)]
  unfold part at hv
  rw [hv,zero_div]

def cover (Q : ℕ) := (Icc 1 (Q^2)).biUnion (box 4)

lemma cover_card {Q t : ℕ} (ht : Tau (Q^2) t) : (cover Q).card ≤ Q^2 * t^4 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => t^4) ?_).trans
  · simp
  intro d hd
  simpa [Moment.box,Fintype.card_piFinset] using Nat.pow_le_pow_left (ht d hd) 4



lemma covered {m Q X : ℕ} {u : Fin 4 → ℕ} (h : ∀ i, Good (u i))
    (hl : ∀ i, u i ≤ Q) (hd : ∀ d ∈ Icc 1 (Q^4), d ∣ m)
    (hn : avg m (part u univ X) ≠ 0) : u ∈ cover Q := by
  have h0 (i) := (h i).pos
  have hb (v : Finset (Fin 4)) : ∏ i ∈ v, u i ≤ Q^4 := by
    apply (prod_le_prod_of_subset_of_one_le' (s := v) (subset_univ _)
      (f := u) (fun i _ _ => h0 i)).trans
    simpa using prod_le_prod' (s := univ) (f := u) (g := fun _ => Q) (fun i _ => hl i)
  have hp (v : Finset (Fin 4)) : 0 < ∏ i ∈ v, u i := prod_pos (fun i _ => h0 i)
  have hi := sq_dvd h (fun v => hd _ (mem_Icc.mpr ⟨hp v,hb v⟩)) hn
  have hh := (Nat.le_of_dvd (hp _) (lcm_sq (hp _).ne' h0 hi univ)).trans (hb _)
  have he : univ.lcm u ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (h0 i).ne'
  have hl2 : univ.lcm u ≤ Q^2 := by nlinarith
  refine mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨Nat.pos_of_ne_zero he,hl2⟩,?_⟩
  exact mem_box.mpr fun i => Nat.mem_divisors.mpr ⟨dvd_lcm (mem_univ i),he⟩

end
end A270706.Level
