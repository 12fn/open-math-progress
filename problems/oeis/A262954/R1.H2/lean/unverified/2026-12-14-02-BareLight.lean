import MeetLow
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

open MainWeight (roughSet)
def bareLight (n X : ℕ) := ∑ d ∈ roughSet 2 X, ((blocked n d).card:ℝ)/d
theorem bare_split (hw : shallow n X) :
    bareLight n X ≤ badLight n X (8*n+1) * av X 2 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then toll n v.1 else 0) * (LogBound.tau v.2^2/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F LogBound.tau
    exact mul_nonneg (by split;exact toll_nn ..;exact le_rfl) (by positivity)
  have he : badLight n X (8*n+1) * av X 2 = ∑ v ∈ P,F v := by
    rw [badLight,av,sum_mul,sum_product]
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
  · rw [hz,card_empty,Nat.cast_zero,zero_div]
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
  have hgp := Nat.pos_of_dvd_of_pos h₀ hp
  have hep := Nat.pos_of_dvd_of_pos h₁ hp
  rw [he,Local.blocked_mul hgp hep (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl),toll,div_mul_div_comm]
  have hh : 1 ≤ g.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hgp.ne'⟩⟩
  unfold LogBound.tau
  rw [Nat.cast_mul,Nat.cast_mul]
  have he₁ : ((blocked n g).card:ℝ) ≤ g.divisors.card*((blocked n g).card:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hh)
  have he₂ : ((blocked n e).card:ℝ) ≤ (e.divisors.card:ℝ)^2 := by
    exact_mod_cast clean_roots (odd_dvd ho h₁) hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul he₁ he₂ (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

def reducedCost (n : ℕ) := (4*(Nat.log 2 (bits n):ℝ)+54)^14*((bits n:ℝ)+2)^4

theorem bare_cost (hn : 40000000<n) (hw : shallow n (2*spanT n)) (hx : X≤2*spanT n) :
    bareLight n X ≤ reducedCost n := by
  have hs : shallow n X := fun p hp hl => hw p hp (hl.trans hx)
  have hh : har X ≤ (bits n:ℝ)+2 :=
    ((har_mono (span_bit hn hx)).trans (har_pow _)).trans_eq (by push_cast;ring)
  apply (bare_split hs).trans
  exact mul_le_mul ((bad_bound hs (dvd_refl _)).trans
    (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14))
    ((av_le X 2).trans (pow_le_pow_left₀ (by unfold har;positivity) hh 4))
    (sum_nonneg fun i _ => by unfold LogBound.tau;positivity) (by positivity)

end
end A262954.Window
