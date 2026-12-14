import ReturnSlot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {a M N F : ℕ}

def barred (t M a N F : ℕ) := (range N).filter fun l =>
    ∃ j ∈ Icc 1 F, a^2 ∣ X (t+M*l+a*j)

theorem unique_barred (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hi : i < a) (hk : k < a)
    (h1 : a^2 ∣ X (t+M*i+a*j)) (h2 : a^2 ∣ X (t+M*k+a*j)) : i=k := by
  have aux (u w : ℕ) (hu : u < w) (hw : w < a)
      (h3 : a^2 ∣ X (t+M*u+a*j)) (h4 : a^2 ∣ X (t+M*w+a*j)) : False := by
    have hl := Nat.mul_le_mul_left M hu.le
    have hd := x_time_mod (by omega : t+M*u+a*j ≤ t+M*w+a*j) (hc.pow_left 2)
      ((Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr h4).symm)
    rw [show t+M*w+a*j-(t+M*u+a*j)=M*(w-u) by rw [Nat.mul_sub];omega,hM,mul_assoc,sq] at hd
    have hh := hv.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
    have := Nat.le_of_dvd (by omega) hh
    omega
  rcases lt_trichotomy i k with h|h|h
  · exact (aux i k h hk h1 h2).elim
  · exact h
  exact (aux k i h hi h2 h1).elim

theorem barred_card (t F : ℕ) (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hn : N ≤ a) : (barred t M a N F).card ≤ F := by
  let E := barred t M a N F
  have hh : ∀ i ∈ E, ∃ j ∈ Icc 1 F, a^2 ∣ X (t+M*i+a*j) :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf hf' using hh
  have he : E.card ≤ (Icc 1 F).card := by
    apply card_le_card_of_injOn f
    · exact fun i hi => hf i hi
    intro i hi k hk he
    have hk' := hf' k hk
    rw [←he] at hk'
    exact unique_barred hc hM hv ((mem_range.mp (mem_filter.mp hi).1).trans_le hn)
      ((mem_range.mp (mem_filter.mp hk).1).trans_le hn) (hf' i hi) hk'
  simpa [Nat.card_Icc] using he

theorem no_square (hc : a.Coprime 10) (ht : a ∣ X (t+M*i))
    (hi : i < N) (he : i ∉ barred t M a N F) (hs : t+M*i < s) (hb : s ≤ t+M*i+F*a) :
    ¬ a^2 ∣ X s := by
  intro hd
  have hu : a ∣ X s := (dvd_pow_self a (by decide : 2 ≠ 0)).trans hd
  have hh := x_time_mod hs.le hc ((Nat.modEq_zero_iff_dvd.mpr ht).trans
    (Nat.modEq_zero_iff_dvd.mpr hu).symm)
  obtain ⟨j,hj⟩ := hh
  have hp : 0 < a := by by_contra! h;rw [show a=0 by omega,zero_mul] at hj;omega
  have hj1 : j ≤ F := Nat.le_of_mul_le_mul_left (by rw [←hj,mul_comm a F];omega) hp
  have hj2 : 1 ≤ j := by by_contra! h;rw [show j=0 by omega,mul_zero] at hj;omega
  exact he (mem_filter.mpr ⟨mem_range.mpr hi,j,mem_Icc.mpr ⟨hj2,hj1⟩,by
    rwa [show t+M*i+a*j=s by omega]⟩)
end ZeroSpacing
