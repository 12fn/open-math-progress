import ShortOne
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def toll (n d : ℕ) : ℝ := LogBound.tau d*(blocked n d).card/d

theorem toll_nn (n d : ℕ) : 0 ≤ toll n d := by unfold toll LogBound.tau;positivity

theorem toll_mul (hg : 0<g) (he : 0<e) (hc : g.Coprime e) (n : ℕ) :
    toll n (g*e) = toll n g * toll n e := by
  unfold toll LogBound.tau
  rw [hc.card_divisors_mul,Local.blocked_mul hg he hc]
  push_cast;ring

theorem toll_clean (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    toll n e ≤ LogBound.tau e^3/e := by
  unfold toll
  rw [show LogBound.tau e^3=LogBound.tau e*LogBound.tau e^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by unfold LogBound.tau;exact_mod_cast clean_roots ho hc)
    (LogBound.tau_pos _)

def badLight (n X M : ℕ) := ∑ g ∈ M.divisors, if g≤X then toll n g else 0

def rootLight (n X : ℕ) := ∑ d ∈ roughSet 2 X, toll n d

theorem badLight_nn (n X M : ℕ) : 0 ≤ badLight n X M :=
  sum_nonneg (fun _ _ => by split;exact toll_nn ..;exact le_rfl)

theorem light_nn (n X : ℕ) : 0 ≤ rootLight n X := sum_nonneg (fun _ _ => toll_nn ..)

theorem light_mono (h : Y≤X) (n : ℕ) : rootLight n Y ≤ rootLight n X := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => toll_nn ..)
  intro d hd
  obtain ⟨hp,hy,ho⟩ := Wide.odd_mem.mp hd
  exact Wide.odd_mem.mpr ⟨hp,hy.trans h,ho⟩

theorem light_split (hw : shallow n X) :
    rootLight n X ≤ badLight n X (8*n+1) * av X 3 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then toll n v.1 else 0) * (LogBound.tau v.2^3/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F LogBound.tau
    exact mul_nonneg (by split;exact toll_nn ..;exact le_rfl) (by positivity)
  have he : badLight n X (8*n+1) * av X 3 = ∑ v ∈ P,F v := by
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
  · rw [toll,hz,card_empty,Nat.cast_zero,mul_zero,zero_div]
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
  rw [he,toll_mul (Nat.pos_of_dvd_of_pos h₀ hp) (Nat.pos_of_dvd_of_pos h₁ hp)
    (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl)]
  exact mul_le_mul_of_nonneg_left (toll_clean (odd_dvd ho h₁) hc) (toll_nn ..)


theorem one_bound (hp : p.Prime) (hm : p∣8*n+1) :
    (blocked n p).card ≤ 1 := by
  rw [card_le_one_iff]
  have hz (x) (hx : x ∈ blocked n p) : x=0 := by
    have h₂ : p≠2 := by intro he;subst p;omega
    exact Nat.eq_zero_of_dvd_of_lt (root_zero hp h₂ (dvd_refl p) hm (mem_filter.mp hx).2)
      (mem_range.mp (mem_filter.mp hx).1)
  exact fun x y hx hy => (hz x hx).trans (hz y hy).symm

theorem toll_pp (hp : p.Prime) (hm : p∣8*n+1) (hk : 1≤k) :
    toll n (p^k) ≤ (k+1:ℝ)/p := by
  have h := antitone_nat_of_succ_le (Local.ratio_anti hp n) hk
  have ht : ((blocked n (p^k)).card:ℝ)/(p:ℝ)^k ≤ ((blocked n p).card:ℝ)/p := by
    simpa [Local.ratio] using (Rat.cast_le (K:=ℝ)).mpr h
  rw [toll,tau_at hp,Nat.cast_pow,mul_div_assoc]
  simpa [div_eq_mul_inv] using (mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (one_bound hp hm)) (by positivity))) (show (0:ℝ)≤k+1 by positivity))

def rev (M : ℕ) := ∑ d ∈ M.divisors, (1:ℝ)/d

theorem rev_nn (M : ℕ) : 0≤rev M := sum_nonneg fun _ _ => by positivity

theorem rev_low (hp : p.Prime) (hk : 0<k) : 1+1/(p:ℝ) ≤ rev (p^k) := by
  rw [rev,Nat.sum_divisors_prime_pow hp]
  have he : 1+1/(p:ℝ) = ∑ j ∈ range 2, (1:ℝ)/↑(p^j:ℕ) := by simp [sum_range_succ]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

theorem rev_mul (hc : a.Coprime b) : rev (a*b) = rev a * rev b := by
  rw [rev,rev,rev,Local.divisor_product hc,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.cast_mul,div_mul_div_comm,one_mul]

theorem light_one (n : ℕ) : toll n 1=1 := by simp [toll,LogBound.tau]

end
end A262954.Window
