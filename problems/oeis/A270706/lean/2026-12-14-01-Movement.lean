import Panels
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
def primes (B : ℕ) := inc5 (small B)
def mass (E : Finset ℕ) (X d B : ℕ) := M E X d (primes B)
def drift (up : Bool) (E : Finset ℕ) (X D d B : ℕ) :=
  let a := C E X d (primes B)
  let m := mass E X d B
  (if up then a-m else m-a) - charge E X (D*5) d (primes B)

lemma mass_nn (E : Finset ℕ) (X d B : ℕ) : 0 ≤ mass E X d B :=
  M_nn (adm5 (small_admissible B)) .. 

lemma trivial_lower (E : Finset ℕ) (X D d B : ℕ) :
    drift false E X D d B ≤ mass E X d B := by
  simp only [drift,Bool.false_eq_true,if_false]
  exact (sub_le_self _ (charge_nn ..)).trans (sub_le_self _ (C_nn ..))

lemma density_le {s : Finset ℕ} (hs : admissible s) (n : ℕ) :
    density n s ≤ 1 := by
  apply prod_le_one
  · intro p hp
    simpa [density] using (density_pos (s := {p}) (by simpa [admissible] using hs p hp) n).le
  exact fun p _ => sub_le_self _ (by positivity)

lemma density_loss {s : Finset ℕ} (hs : admissible s) (n : ℕ) :
    1 - density n s ≤ ∑ p ∈ s, rate n p := by
  induction s using Finset.induction_on with
  | empty => simp [density]
  | @insert p s h ih =>
    have ha : admissible s := fun q hq => hs _ (mem_insert_of_mem hq)
    have e : density n (insert p s) = (1-rate n p)*density n s := prod_insert h
    rw [sum_insert h,e]
    nlinarith [ih ha,mul_le_mul_of_nonneg_left (density_le ha n) (rate_nn n p)]

lemma mass_drop {E : Finset ℕ} {X d b B : ℕ} {θ : ℝ} (hb : b ≤ B)
    (he : ∀ n ∈ E, (∑ p ∈ small B \ small b, rate n p) ≤ θ) :
    mass E X d b - mass E X d B ≤ θ * mass E X d b := by
  have hs := small_mono hb
  have ha : admissible (small B \ small b) :=
    fun p h => small_admissible B p (mem_sdiff.mp h).1
  have hu : primes b ⊆ primes B := insert_subset_insert 5 hs
  have hd : primes B \ primes b = small B \ small b := by
    ext p
    simp only [primes,inc5]
    have hh : p ∈ small B → 5 < p := fun hp => (small_spec.mp hp).2.2
    grind
  unfold mass M
  rw [←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hc : mterm X d (primes B) n = density n (small B \ small b)*mterm X d (primes b) n := by
    unfold mterm density
    rw [←hd,←prod_sdiff hu]
    ring
  rw [hc]
  have hh := mul_le_mul_of_nonneg_right ((density_loss ha n).trans (he n hn))
    (mterm_nn (adm5 (small_admissible b)) X d n)
  simpa only [primes,sub_mul,one_mul] using hh

lemma primes_step {p : ℕ} (hp : p+1 ∈ small (p+1)) :
    primes (p+1) = insert (p+1) (primes p) ∧ p+1 ∉ primes p := by
  obtain ⟨_,_,h5⟩ := small_spec.mp hp
  rw [primes,extend_small hp,inc5_insert]
  refine ⟨rfl,?_⟩
  simp [primes,inc5,show p+1 ≠ 5 by omega,small_spec]

lemma move {p d : ℕ} (hp : p+1 ∈ small (p+1)) (hc : d.Coprime (p+1))
    (up : Bool) (E : Finset ℕ) (X D : ℕ) :
    drift up E X D d (p+1) = drift up E X D d p + drift (!up) E X D (d*(p+1)) p ∧
      mass E X d (p+1) = mass E X d p - mass E X (d*(p+1)) p := by
  obtain ⟨he,hn⟩ := primes_step hp
  cases up <;> simp only [drift,mass,he,M_step hn hc,C_step hc,charge_add hn,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,and_true] <;> ring


lemma walk {E : Finset ℕ} {X D d b B : ℕ} {e : ℝ} {up : Bool} (hb : b ≤ B)
    (hc : ∀ p ∈ small B, d.Coprime p)
    (h : ∀ p, b ≤ p → p+1 ∈ small B →
      drift (!up) E X D (d*(p+1)) p ≤ mass E X (d*(p+1)) p * e) :
    drift up E X D d B ≤ drift up E X D d b + (mass E X d b - mass E X d B)*e := by
  induction B,hb using Nat.le_induction with
  | base => simp
  | succ p hbp ih =>
    have hm := small_mono (Nat.le_succ p)
    have hx := ih (fun q hq => hc q (hm hq)) (fun i hi hh => h i hi (hm hh))
    by_cases hp : p+1 ∈ small (p+1)
    · obtain ⟨h1,h2⟩ := move hp (hc _ hp) up E X D
      rw [h1,h2]
      linarith [h p hbp hp]
    · have hh : small (p+1) = small p := by
        apply Subset.antisymm _ hm
        intro q hq
        have hne : q ≠ p+1 := by rintro rfl; contradiction
        obtain ⟨hl,hh⟩ := small_spec.mp hq
        exact small_spec.mpr ⟨by omega,hh⟩
      simpa only [drift,mass,primes,hh] using hx

end
end A270706.Level
