import HarmonicFront
open Finset OMA.S_oeis_a268298
namespace A268298

def harmonicNat (L : ℕ) := ∑ j ∈ range L, harmonicBase/(j+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma odd_harmonic_check {L : ℕ} (hL : 0 < L) (hu : L ≤ 68)
    (h : 81 ∣ (2*L+1)*harmonicNat L+2*harmonicBase) :
    L=8 ∨ L=23 ∨ L=25 ∨ L=66 := by
  let f : ℕ → ℕ := Nat.rec 0 (fun i z => z+harmonicBase/(i+1))
  have he (n : ℕ) : harmonicNat n = f n := by
    unfold harmonicNat
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ,ih]
  have htest : ∀ i : Fin 69, 0 < i.val →
      81 ∣ (2*i.val+1)*f i.val+2*harmonicBase →
      i.val=8 ∨ i.val=23 ∨ i.val=25 ∨ i.val=66 := by unfold f;decide +kernel
  rw [he] at h
  exact htest ⟨L,by omega⟩ hL h

lemma harmonic_transfer {n H : ℕ} {z : ℤ} (hn : 0 < n)
    (hz : z ≡ -(n:ℤ) [ZMOD (3:ℤ)^(1+padicValNat 3 n)])
    (hh : z*H ≡ 2*(harmonicBase:ℤ) [ZMOD 81]) :
    81 ∣ n*H+2*harmonicBase := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := padicValNat 3 n
  have h27 : (27:ℤ) ∣ z*H := (hh.of_dvd (by decide : (27:ℤ) ∣ 81)).dvd_iff.mpr (by decide)
  have hdiv : (3:ℤ)^(3-a) ∣ H := by
    by_cases ha : 3 ≤ a
    · rw [Nat.sub_eq_zero_of_le ha,pow_zero];exact one_dvd _
    have hne : ¬3^(1+a) ∣ z.natAbs := by
      intro h
      have h' : (3:ℤ)^(1+a) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h)
      have h'' := dvd_neg.mp (hz.dvd_iff.mp h')
      have h''' : 3^(1+a) ∣ n := by exact_mod_cast h''
      have := (padicValNat_dvd_iff_le hn.ne').mp h'''
      change 1+a ≤ a at this
      omega
    have h27' := Int.natAbs_dvd_natAbs.mpr h27
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h27'
    have h := prime_split_aux Nat.prime_three (1+a) (2-a) _ H hne
      (by rw [show 1+a+(2-a)=3 by omega];exact h27')
    rw [show 2-a+1=3-a by omega] at h
    exact_mod_cast h
  have hd := mul_dvd_mul hz.dvd hdiv
  rw [← pow_add,sub_mul] at hd
  have hm : -(n:ℤ)*H ≡ z*H [ZMOD 81] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr
      ((pow_dvd_pow 3 (show 4 ≤ 1+padicValNat 3 n+(3-a) by dsimp [a];omega)).trans hd))
  have hi := (hm.trans hh).dvd
  rw [neg_mul,sub_neg_eq_add,add_comm] at hi
  exact_mod_cast hi
