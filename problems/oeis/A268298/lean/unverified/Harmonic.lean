import GeomTower
open Finset OMA.S_oeis_a268298
namespace A268298

def harmonicBase : ℕ := 79211881234889091923261227200

lemma harmonic_dvd {l : ℕ} (hl : 0 < l) (hu : l ≤ 68) : l ∣ harmonicBase := by
  have h : ∀ i : Fin 69, 0 < i.val → i.val ∣ harmonicBase := by decide +kernel
  exact h ⟨l,by omega⟩ hl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma harmonic_check {L : ℕ} (hl : 0 < L) (hu : L ≤ 68)
    (h : L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) :
    ¬81 ∣ ∑ i ∈ range L, harmonicBase/(i+1) := by
  let f : ℕ → ℕ := Nat.rec 0 (fun i z => z+harmonicBase/(i+1))
  have he (n : ℕ) : (∑ i ∈ range n, harmonicBase/(i+1)) = f n := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ,ih]
  have htest : ∀ i : Fin 69, 0 < i.val → (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      ¬81 ∣ f i.val := by unfold f;decide +kernel
  rw [he]
  exact htest ⟨L,by omega⟩ hl h

lemma geom_power_dvd {l a : ℕ} {x : ℤ} (hx : (3:ℤ) ∣ x-1) (ha : 3^a ∣ l) :
    (3:ℤ)^(1+a) ∣ x^l-1 := by
  have h := geom_tower (by decide : 0 < 1) (by simpa using hx : (3:ℤ)^1 ∣ x-1) ha
  have hd : (3:ℤ)^a ∣ ∑ i ∈ range l, x^i :=
    (h.of_dvd (pow_dvd_pow _ (by omega : a ≤ 1+a))).dvd_iff.mpr (by exact_mod_cast ha)
  rw [← geom_sum_mul,add_comm,pow_succ]
  exact mul_dvd_mul hd hx

lemma geom_harmonic {x : ℤ} {l n : ℕ} (hx : (3:ℤ) ∣ x-1) (hn : l*n=harmonicBase) :
    (∑ i ∈ range n, (x^l)^i) ≡ n*x^l [ZMOD 81] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpos : l*n ≠ 0 := by rw [hn];decide
  have h : 3 ≤ padicValNat 3 l + padicValNat 3 n := by
    rw [← padicValNat.mul (left_ne_zero_of_mul hpos) (right_ne_zero_of_mul hpos),
      ← padicValNat_dvd_iff_le hpos,hn]
    decide
  have h1 := geom_power_dvd hx (show 3^(padicValNat 3 l) ∣ l from pow_padicValNat_dvd)
  have h2 : 3^(padicValNat 3 n) ∣ n := pow_padicValNat_dvd
  have h3 := geom_tower (by omega : 0 < 1+padicValNat 3 l) h1 h2
  have hh : (81:ℤ) ∣ 3^(1+padicValNat 3 l + padicValNat 3 n) :=
    pow_dvd_pow 3 (show 4 ≤ 1+padicValNat 3 l + padicValNat 3 n by omega)
  apply (h3.of_dvd hh).trans
  rw [Int.modEq_iff_dvd,show (n:ℤ)*x^l-n=(x^l-1)*n by ring]
  apply hh.trans
  rw [pow_add]
  exact mul_dvd_mul h1 (by exact_mod_cast h2)
