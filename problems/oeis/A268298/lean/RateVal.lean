import RateSep
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rate_val {A B : ℕ} (ha : 0 < A) (_hb : A < B) (hn : ¬3 ∣ B-A) :
    padicValNat 3 (rateNum B) = B*padicValNat 3 B ∧
    padicValNat 3 (rateDen A B) = A*padicValNat 3 A := by
  have hd : 0 < B-A := by omega
  unfold rateNum rateDen
  rw [padicValNat.mul (by positivity) (by positivity),padicValNat.pow,padicValNat.pow,
    padicValNat.pow,padicValNat.eq_zero_of_not_dvd hn,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma rate_val_pair {f g t : ℕ} (hf : 0 < f) (hg : 0 < g) (ht : 0 < t)
    (hf3 : ¬3 ∣ f) (hg3 : ¬3 ∣ g) (ht3 : 3 ∣ t) :
    let A := min f (t*g)
    let B := max f (t*g)
    (padicValNat 3 (rateNum B) = t*g*padicValNat 3 t ∧ padicValNat 3 (rateDen A B) = 0) ∨
    (padicValNat 3 (rateNum B) = 0 ∧ padicValNat 3 (rateDen A B) = t*g*padicValNat 3 t) := by
  have htg : 3 ∣ t*g := dvd_mul_of_dvd_left ht3 _
  have hne : f ≠ t*g := fun h => hf3 (h.symm ▸ htg)
  have hd : padicValNat 3 (t*g) = padicValNat 3 t := by
    rw [padicValNat.mul ht.ne' hg.ne',padicValNat.eq_zero_of_not_dvd hg3,add_zero]
  dsimp only
  rcases lt_or_gt_of_ne hne with h|h
  · have hn : ¬3 ∣ t*g-f := fun h' => hf3 ((Nat.dvd_sub_iff_right h.le htg).mp h')
    obtain ⟨h1,h2⟩ := rate_val hf h hn
    rw [min_eq_left h.le,max_eq_right h.le,h1,h2,hd,padicValNat.eq_zero_of_not_dvd hf3,mul_zero]
    exact Or.inl ⟨rfl,rfl⟩
  have hn : ¬3 ∣ f-t*g := fun h' => hf3 ((Nat.dvd_sub_iff_left h.le htg).mp h')
  obtain ⟨h1,h2⟩ := rate_val (Nat.mul_pos ht hg) h hn
  rw [min_eq_right h.le,max_eq_left h.le,h1,h2,hd,padicValNat.eq_zero_of_not_dvd hf3,mul_zero]
  exact Or.inr ⟨rfl,rfl⟩

def rateA (t : ℕ) (z : ℕ × ℕ) := min z.1 (t*z.2)
def rateB (t : ℕ) (z : ℕ × ℕ) := max z.1 (t*z.2)

lemma rate_data {R t : ℕ} {z : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) :
    0 < rateA t z ∧ rateA t z < rateB t z ∧ rateB t z ≤ t*R ∧
    ((padicValNat 3 (rateNum (rateB t z)) = t*z.2*padicValNat 3 t ∧
      padicValNat 3 (rateDen (rateA t z) (rateB t z)) = 0) ∨
    (padicValNat 3 (rateNum (rateB t z)) = 0 ∧
      padicValNat 3 (rateDen (rateA t z) (rateB t z)) = t*z.2*padicValNat 3 t)) := by
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  obtain ⟨he,hR⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have hf3 : ¬3 ∣ z.1 := fun h => h3 (by rw [← he];exact dvd_mul_of_dvd_left h _)
  have hg3 : ¬3 ∣ z.2 := fun h => h3 (by rw [← he];exact dvd_mul_of_dvd_right h _)
  have hne : z.1 ≠ t*z.2 := fun h => hf3 (by rw [h];exact dvd_mul_of_dvd_left ht3 _)
  unfold rateA rateB
  refine ⟨lt_min hf (by positivity),by omega,?_,rate_val_pair hf hg ht hf3 hg3 ht3⟩
  rw [← he]
  exact max_le ((Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_left _ ht))
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf))

lemma rate_injective {R t : ℕ} {z y : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) (hy : y ∈ R.divisorsAntidiagonal)
    (he : rateNum (rateB t z)*rateDen (rateA t y) (rateB t y) =
          rateNum (rateB t y)*rateDen (rateA t z) (rateB t z)) : z=y := by
  obtain ⟨ha,hb,_,hv⟩ := rate_data h3 ht ht3 hz
  obtain ⟨ha',hb',_,hv'⟩ := rate_data h3 ht ht3 hy
  have h := congrArg (padicValNat 3) he
  rw [padicValNat.mul (rate_num_pos (ha.trans hb)).ne' (rate_den_pos ha' hb').ne',
    padicValNat.mul (rate_num_pos (ha'.trans hb')).ne' (rate_den_pos ha hb).ne'] at h
  have h1 : t*z.2*padicValNat 3 t = t*y.2*padicValNat 3 t := by
    rcases hv with h1|h1 <;> rcases hv' with h2|h2 <;> omega
  have h2 := Nat.eq_of_mul_eq_mul_left ht
    (Nat.eq_of_mul_eq_mul_right (one_le_padicValNat_of_dvd ht.ne' ht3) h1)
  have h3' := (Nat.mem_divisorsAntidiagonal.mp hz).1
  rw [h2,← (Nat.mem_divisorsAntidiagonal.mp hy).1] at h3'
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)) h3') h2
#print axioms rate_injective
