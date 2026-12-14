import Obstruction
import Mathlib.Tactic.NormNum

namespace A211384Partial
open OMA.S_oeis_a211384

def smoothWitnesses : List ℕ :=
  [21, 27, 33, 121, 143, 245, 375, 385, 455, 625, 845, 1625, 2197, 8281, 16807]

def smoothProduct (i j k l h : ℕ) : ℕ := 3^i*5^j*7^k*11^l*13^h

theorem smooth_cover (i j k l h : ℕ) :
    smoothProduct i j k l h ≤ 31213 ∨
    ∃ d ∈ smoothWitnesses, d ∣ smoothProduct i j k l h := by
  let m := smoothProduct i j k l h
  by_cases hc : smoothWitnesses.any (fun d => decide (d ∣ m)) = true
  · obtain ⟨d,hd,hm⟩ := List.any_eq_true.mp hc
    exact Or.inr ⟨d,hd,of_decide_eq_true hm⟩
  left
  have low {b e t : ℕ} (hw : b^t ∈ smoothWitnesses) (hd : b^e ∣ m) : e<t := by
    by_contra! he
    apply hc
    exact List.any_eq_true.mpr ⟨b^t,hw,decide_eq_true (dvd_trans (pow_dvd_pow b he) hd)⟩
  have hi : i<3 := low (b := 3) (by decide) ⟨5^j*7^k*11^l*13^h, by dsimp [m,smoothProduct]; ac_rfl⟩
  have hj : j<4 := low (b := 5) (by decide) ⟨3^i*7^k*11^l*13^h, by dsimp [m,smoothProduct]; ac_rfl⟩
  have hk : k<5 := low (b := 7) (by decide) ⟨3^i*5^j*11^l*13^h, by dsimp [m,smoothProduct]; ac_rfl⟩
  have hl : l<2 := low (b := 11) (by decide) ⟨3^i*5^j*7^k*13^h, by dsimp [m,smoothProduct]; ac_rfl⟩
  have hh : h<3 := low (b := 13) (by decide) ⟨3^i*5^j*7^k*11^l, by dsimp [m,smoothProduct]; ac_rfl⟩
  have finiteCheck : ∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 5, ∀ l : Fin 2, ∀ h : Fin 3,
      (smoothWitnesses.any (fun d => decide (d ∣ smoothProduct i j k l h))) ≠ true →
      smoothProduct i j k l h ≤ 31213 := by decide +kernel
  exact finiteCheck ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ ⟨h,hh⟩ hc

theorem smooth_classification_from_checks
    (hw : ∀ d ∈ smoothWitnesses, 3 ∣ a d)
    (hb : ∀ n ≤ 31214, 1<n → ¬n.Prime → (a n = a (n-1)+1 ↔ n=10 ∨ n=25))
    (i j k l h n : ℕ) (hn : 1 < n) (hcomp : ¬n.Prime)
    (hi : n=smoothProduct i j k l h ∨ n=smoothProduct i j k l h + 1) :
    a n = a (n-1)+1 ↔ n=10 ∨ n=25 := by
  by_cases small : n ≤ 31214
  · exact hb n small hn hcomp
  obtain hl | ⟨d,hd,hdiv⟩ := smooth_cover i j k l h
  · omega
  have hodd : smoothProduct i j k l h % 2 = 1 := by
    simp [smoothProduct, Nat.mul_mod, Nat.pow_mod]
  have hu := no_unit_around_odd_multiple hodd hdiv (hw d hd)
  rcases hi with rfl | rfl <;> simp_all <;> omega

end A211384Partial
