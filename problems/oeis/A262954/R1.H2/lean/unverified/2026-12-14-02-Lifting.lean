import Beyond
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
def center (P i a : ℕ) := ((i:ℤ)-a).bmod P
def dist (P i a : ℕ) := (center P i a).natAbs
def lift (P i a : ℕ) := (i:ℤ)-center P i a

theorem lift_mod (P i a : ℕ) : lift P i a ≡ a [ZMOD (P:ℤ)] := by
  have he : center P i a ≡ (i:ℤ)-a [ZMOD (P:ℤ)] := Int.bmod_emod
  simpa [lift] using (Int.ModEq.refl (n:=(P:ℤ)) (i:ℤ)).sub he

theorem lift_inj {P : ℕ} (ha : a<P) (hb : b<P) (h : lift P i a = lift P i b) : a=b := by
  have hm := lift_mod P i a
  rw [h] at hm
  exact (Int.natCast_modEq_iff.mp (hm.symm.trans (lift_mod P i b))).eq_of_lt_of_lt ha hb

theorem lift_root (ha : a ∈ sites c n d) :
    8*(lift (56*d) i a).natAbs^4 ≡ 8*n+1 [MOD d] := by
  have ht := (lift_mod (56*d) i a).of_dvd (show (d:ℤ) ∣ (↑(56*d:ℕ):ℤ) by
    exact_mod_cast dvd_mul_left d 56)
  apply Nat.ModEq.trans _ (mem_filter.mp ha).2.2
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [show 4=2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  exact (ht.pow 4).mul_left _

def nearSet (c n d i L : ℕ) := {a ∈ sites c n d | dist (56*d) i a<L}

theorem near_card (hu : i+L≤U) (c n d : ℕ) :
    (nearSet c n d i L).card ≤ 2*(Local.rootsOn (range U) n d).card := by
  let f (a : ℕ) := (decide (0 ≤ lift (56*d) i a), (lift (56*d) i a).natAbs)
  have he : (nearSet c n d i L).card ≤
      ((univ : Finset Bool) ×ˢ (Local.rootsOn (range U) n d)).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hh,hv⟩ := mem_filter.mp ha
      unfold dist at hv
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr ?_,lift_root hh⟩⟩
      change (lift (56*d) i a).natAbs < U
      unfold lift;omega
    intro a ha b hb eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply lift_inj (i:=i) (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1)
    simp only [decide_eq_decide] at h₁
    omega
  simpa using he

def nearCount (c n X i L : ℕ) :=
  ∑ d ∈ roughSet 2 X, ((nearSet c n d i L).card:ℝ)

theorem near_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (X c L : ℕ) :
    nearCount c n X i L ≤ 8*42^11*(Y+L:ℝ)*rootLight n X := by
  have ht := tally_bound (hy.trans (Nat.pow_le_pow_left (Nat.le_add_right Y L) 4)) X
  calc
    _ ≤ 2*tally n X (Y+L) := by
      rw [tally,mul_sum]
      exact sum_le_sum fun d _ => by exact_mod_cast near_card (Nat.add_le_add_right hi L) c n d
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by push_cast;ring)

def firstBand (P W : ℕ) := Ico 1 (min ((P+1)/2) ((2*P-1)/W+1))
def lastBand (P W : ℕ) := Ico (max ((P+1)/2) (P-(2*P-1)/W)) P

theorem band_union {P : ℕ} (hP : 0<P) (hw : 0<W) :
    band P W = firstBand P W ∪ lastBand P W := by
  have h (x : ℕ) : W*x < 2*P ↔ x ≤ (2*P-1)/W := by
    rw [Nat.le_div_iff_mul_le hw,mul_comm];omega
  ext x
  rw [band,mem_filter,mem_erase,mem_range,h,firstBand,lastBand,mem_union,mem_Ico,mem_Ico]
  by_cases hx : x<P
  · rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega)];split <;> omega
  omega

theorem band_disjoint (P W : ℕ) : Disjoint (firstBand P W) (lastBand P W) := by
  apply disjoint_left.mpr
  intro x hx hv
  rw [firstBand,mem_Ico] at hx
  rw [lastBand,mem_Ico] at hv
  omega

end
end A262954.Window
