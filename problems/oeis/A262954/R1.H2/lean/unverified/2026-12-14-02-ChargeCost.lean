import SplitAtM
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def badMass (n X M : ℕ) := ∑ g ∈ M.divisors, if g≤X then charge n g else 0

def rootMass (n X : ℕ) := ∑ d ∈ roughSet 2 X, charge n d

theorem bad_nn (n X M : ℕ) : 0 ≤ badMass n X M :=
  sum_nonneg (fun _ _ => by split;exact charge_nn ..;exact le_rfl)

theorem mass_nn (n X : ℕ) : 0 ≤ rootMass n X := sum_nonneg (fun _ _ => charge_nn ..)

theorem mass_mono (h : Y≤X) (n : ℕ) : rootMass n Y ≤ rootMass n X := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => charge_nn ..)
  intro d hd
  obtain ⟨hp,hy,ho⟩ := Wide.odd_mem.mp hd
  exact Wide.odd_mem.mpr ⟨hp,hy.trans h,ho⟩

theorem mass_split (hw : shallow n X) :
    rootMass n X ≤ badMass n X (8*n+1) * av X 6 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then charge n v.1 else 0) * (LogBound.tau v.2^6/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F
    exact mul_nonneg (by split;exact charge_nn ..;exact le_rfl) (by positivity)
  have he : badMass n X (8*n+1) * av X 6 = ∑ v ∈ P,F v := by
    rw [badMass,av,sum_mul,sum_product]
    exact sum_congr rfl fun g _ => by rw [mul_sum]
  rw [he]
  have hh : ∑ d ∈ roughSet 2 X, ∑ v ∈ P with G v=d,F v ≤ ∑ v ∈ P,F v := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,ho⟩ := Wide.odd_mem.mp hd
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [charge,hz,card_empty,Nat.cast_zero,mul_zero,zero_div]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  have hv : (g,e) ∈ P.filter (fun v => G v=d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h₁ hp,(Nat.le_of_dvd hp h₁).trans hl⟩⟩,he.symm⟩
  apply le_trans _ (single_le_sum (f:=F) (fun _ _ => hn _) hv)
  rw [he,charge_mul (Nat.pos_of_dvd_of_pos h₀ hp) (Nat.pos_of_dvd_of_pos h₁ hp)
    (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl)]
  exact mul_le_mul_of_nonneg_left (charge_clean (odd_dvd ho h₁) hc) (charge_nn ..)

end
end A262954.Window
