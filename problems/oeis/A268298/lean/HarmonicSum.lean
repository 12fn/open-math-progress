import HarmonicScale
open Finset OMA.S_oeis_a268298
namespace A268298

lemma harmonic_other {k b g y : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+3) ∣ D)
    (h1 : 3^(k+1)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(k+1)*g ∨ ¬3^b ∣ y+1) :
    D*G (3^(k+1)*g) y ≡ 0 [ZMOD 81*↑(3^(k+1):ℕ)] := by
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,
    show 81*(3:ℤ)^(k+1)=3^(k+5) by ring]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+5 ≤ b+3)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h1 h2
  rw [hm]
  have hi := mul_dvd_mul hd (other_three hy hg ht h1 h2)
  rw [← pow_add,show b+3+(m+1)=k+5 by omega] at hi
  exact hi

lemma harmonic_factor {p d w u : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (h : u=d*3^w) : (3:ℤ)^(padicValNat 3 (p^d-1)+w+3) ∣ (p:ℤ)^(u*harmonicBase)-1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hu : 0 < u := by rw [h];positivity
  have h' := (three_period (a:=w+3) (i:=u*harmonicBase) hp.one_lt h3 hd hd1 hd2 (by exact Nat.mul_pos hu (by decide))).mpr
    (by rw [pow_add 3 w,← mul_assoc,← h];exact mul_dvd_mul_left _ (by decide))
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
    add_assoc _ w]
  exact_mod_cast h'

lemma harmonic_sum {f : ℕ → ℤ} {r u L : ℕ} {c z : ℤ}
    (hu : 0 < u) (hr : u*L ≤ r)
    (h0 : ∀ i, i ≤ r → (∀ j, j < L → i ≠ u*(j+1)) → f i ≡ 0 [ZMOD z])
    (h1 : ∀ j, j < L → f (u*(j+1)) ≡ c*↑(harmonicBase/(j+1):ℕ) [ZMOD z]) :
    (∑ i ∈ range (r+1), f i) ≡ c*↑(∑ j ∈ range L, harmonicBase/(j+1):ℕ) [ZMOD z] := by
  let S := (range L).image (fun j => u*(j+1))
  have hs : S ⊆ range (r+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hr))
  have hh : (∑ i ∈ range (r+1), f i) ≡ ∑ i ∈ S, f i [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1), if i ∈ S then f i else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hh =>
        exact h0 i (by have := mem_range.mp hi;omega)
          (fun j hj he => hh (mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩))
    rw [← sum_filter,show (range (r+1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply hh.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    exact Nat.succ.inj ((Nat.mul_left_cancel hu) h)),Nat.cast_sum,mul_sum]
  exact Int.ModEq.sum fun j hj => h1 j (mem_range.mp hj)
