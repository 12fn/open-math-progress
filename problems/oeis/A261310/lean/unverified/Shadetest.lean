import TrioRatio
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def pegs (q r F G : ℕ) : Finset ℕ :=
    insert 0 (((Icc 1 F).image (q*·)) ∪ ((Icc 1 G).image (r*·)))

theorem peg_count (q r F G : ℕ) : (pegs q r F G).card ≤ F+G+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (by simp [Nat.card_Icc]))
    (card_image_le.trans (by simp [Nat.card_Icc]))

theorem peg_of_dvd (hd : q ∣ i) (hi : 0 < i) (hb : i ≤ F*q) :
    i ∈ (Icc 1 F).image (q*·) := by
  obtain ⟨j,rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_mul_pos_right hi
  rw [mul_comm F q] at hb
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hi,
    Nat.le_of_mul_le_mul_left hb hq⟩,rfl⟩

theorem slot_diff (hc : p.Coprime 10) (ht : p ∣ X t) (hi : p ∣ X i) (hl : t ≤ i) :
    p ∣ i-t :=
  x_time_mod hl hc ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm)

def nextOffset (p j : ℕ) := p*(j/p+1)

theorem exact_offset (hp : 0 < p) (hi : p ∣ i) (hj : j < i) (hu : i ≤ j+p) :
    i = nextOffset p j := by
  obtain ⟨w,rfl⟩ := hi
  have he : j/p < w := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm])
  have hh : w-1 ≤ j/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,Nat.mul_sub,mul_one];omega)
  unfold nextOffset
  rw [show j/p+1=w by omega]

def shadowSlots (t M p A N : ℕ) (E : Finset ℕ) := (range N).filter fun l =>
    ∃ j ∈ E, p*A ∣ X (t+M*l+nextOffset p j)

theorem unique_shadow (hp : 0 < p) (hc : (p*A).Coprime 10) (hM : M=p*v) (hv : A.Coprime v)
    (hi : i < A) (hk : k < A)
    (h1 : p*A ∣ X (t+M*i+j)) (h2 : p*A ∣ X (t+M*k+j)) : i=k := by
  have aux (u w : ℕ) (hu : u < w) (hw : w < A)
      (h3 : p*A ∣ X (t+M*u+j)) (h4 : p*A ∣ X (t+M*w+j)) : False := by
    have hl := Nat.mul_le_mul_left M hu.le
    have hd := slot_diff hc h3 h4 (by omega)
    rw [show t+M*w+j-(t+M*u+j)=M*(w-u) by rw [Nat.mul_sub];omega,hM,mul_assoc] at hd
    have hh := hv.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hp hd)
    have := Nat.le_of_dvd (by omega) hh
    omega
  rcases lt_trichotomy i k with h|h|h
  · exact (aux i k h hk h1 h2).elim
  · exact h
  exact (aux k i h hi h2 h1).elim

theorem shadow_count (t : ℕ) (E : Finset ℕ) (hp : 0 < p) (hc : (p*A).Coprime 10)
    (hM : M=p*v) (hv : A.Coprime v) (hn : N ≤ A) :
    (shadowSlots t M p A N E).card ≤ E.card := by
  let R := shadowSlots t M p A N E
  have hh : ∀ i ∈ R, ∃ j ∈ E, p*A ∣ X (t+M*i+nextOffset p j) :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf hf' using hh
  apply card_le_card_of_injOn f
  · exact fun i hi => hf i hi
  intro i hi k hk he
  have hk' := hf' k hk
  rw [←he] at hk'
  exact unique_shadow hp hc hM hv ((mem_range.mp (mem_filter.mp hi).1).trans_le hn)
    ((mem_range.mp (mem_filter.mp hk).1).trans_le hn) (hf' i hi) hk'
end ZeroSpacing

