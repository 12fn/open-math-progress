import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace MainWeight
open Finset Sift Bilinear Straight
open scoped Classical
noncomputable section
variable {p n a d k K j i H Z X Y m b L R : ℕ}

def roughSet (Z Y : ℕ) := {d ∈ Icc 1 Y | Rough Z d}
def repeated (Z Y : ℕ) := roughSet Z Y \ shortSet Z Y
def absolute (n Z Y : ℕ) := ∑ d ∈ roughSet Z Y, |gauss n d|
def expected (n Z Y : ℕ) := ∑ d ∈ roughSet Z Y, gauss n d

theorem mem_rough : d ∈ roughSet Z Y ↔ 0 < d ∧ d ≤ Y ∧ Rough Z d := by
  simp only [roughSet,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

theorem mem_repeated : d ∈ repeated Z Y ↔ d ∈ roughSet Z Y ∧ ¬Squarefree d := by
  rw [repeated,mem_sdiff,mem_short,mem_rough]
  tauto

theorem full_power (hz : 1 < Z) (hy : Y ≤ Z^K) (hd : d ∈ repeated Z Y) :
    ∃ p ∈ sqPrimes Z Y, ∃ a ∈ Icc 2 K, ∃ b ∈ roughSet Z Y,
      (p^a).Coprime b ∧ d = p^a*b := by
  obtain ⟨hd,hn⟩ := mem_repeated.mp hd
  obtain ⟨hd,hl,hr⟩ := mem_rough.mp hd
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨p,hp,h⟩ := hn
  have hv := dvd_trans (dvd_mul_right ..) h
  have ht := hr p hp hv
  have hh := Nat.ordProj_dvd d p
  have hi := (Nat.le_of_dvd hd hh).trans hl
  have hu : d / p^d.factorization p ∣ d := Nat.div_dvd_of_dvd hh
  refine ⟨p,mem_filter.mpr ⟨mem_ps.mpr ⟨ht,(Nat.le_of_dvd hd hv).trans hl,hp⟩,
    by rw [sq]; exact (Nat.le_of_dvd hd h).trans hl⟩,d.factorization p,mem_Icc.mpr ⟨?_,?_⟩,
    _,mem_rough.mpr ⟨Nat.pos_of_dvd_of_pos hu hd,(Nat.le_of_dvd hd hu).trans hl,
    rough_of_dvd hr hu⟩,(Nat.coprime_ordCompl hp hd.ne').pow_left _,(Nat.ordProj_mul_ordCompl_eq_self d p).symm⟩
  · exact (hp.pow_dvd_iff_le_factorization hd.ne').mp (by rw [sq]; exact h)
  · exact (Nat.pow_le_pow_iff_right hz).mp
      ((Nat.pow_le_pow_left ht.le _).trans (hi.trans hy))

theorem power_le (hz : 1 < Z) (hp : p ∈ sqPrimes Z Y) (ha : 2 ≤ a) (n : ℕ) :
    |gauss n (p^a)| ≤ rootRatio n (p^2) := by
  obtain ⟨hl,_,hp⟩ := mem_ps.mp (mem_filter.mp hp).1
  have he : Rough Z (p^a) := by
    intro q hq h
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)]
  have hm := antitone_nat_of_succ_le (Local.ratio_anti hp n) ha
  rw [abs_gauss n (rough_odd hz he),rootRatio]
  simpa [Local.ratio] using (Rat.cast_le (K:=ℝ)).mpr hm


theorem majorize {α β : Type} [Nonempty β] {S : Finset α} {T : Finset β}
    {f : α → ℝ} {g : β → ℝ} (r : β → α)
    (hg : ∀ y ∈ T, 0 ≤ g y)
    (h : ∀ x ∈ S, ∃ y ∈ T, x = r y ∧ f x ≤ g y) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  classical
  choose! u hu he hl using h
  have hi : Set.InjOn u S := by
    intro x hx y hy hxy
    exact (he x hx).trans ((congrArg r hxy).trans (he y hy).symm)
  have hs : S.image u ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hu x hx
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => hg y hy))
  rw [sum_image hi]
  exact sum_le_sum hl

theorem power_bound (hz : 1 < Z) (hy : Y ≤ Z^K) (n : ℕ) :
    ∑ d ∈ repeated Z Y, |gauss n d| ≤
      ∑ p ∈ sqPrimes Z Y, ∑ _a ∈ Icc 2 K, ∑ b ∈ roughSet Z Y, rootRatio n (p^2)*|gauss n b| := by
  let T := sqPrimes Z Y ×ˢ (Icc 2 K ×ˢ roughSet Z Y)
  let g (v : ℕ × ℕ × ℕ) := rootRatio n (v.1^2)*|gauss n v.2.2|
  have he : ∑ d ∈ repeated Z Y, |gauss n d| ≤ ∑ v ∈ T, g v := by
    apply majorize (fun v => v.1^v.2.1*v.2.2) (by intros; unfold g rootRatio; positivity)
    intro d hd
    obtain ⟨p,hp,a,ha,b,hb,h,rfl⟩ := full_power hz hy hd
    refine ⟨(p,a,b),mem_product.mpr ⟨hp,mem_product.mpr ⟨ha,hb⟩⟩,rfl,?_⟩
    rw [show gauss n (p^a*b) = gauss n (p^a) * gauss n b by
      simp only [gauss,Short.single_mul h,Rat.cast_mul],abs_mul]
    exact mul_le_mul_of_nonneg_right (power_le hz hp (mem_Icc.mp ha).1 n) (abs_nonneg _)
  simpa only [T,g,sum_product] using he

def lossFactor (Z K : ℕ) : ℝ := 4*K*(K+1:ℝ)/Z

theorem repeated_bound (hz : 1 < Z) (hy : Y ≤ Z^K) (hn : 8*n+1 ≤ Z^K) :
    ∑ d ∈ repeated Z Y, |gauss n d| ≤ lossFactor Z K * absolute n Z Y := by
  have hv : 0 ≤ absolute n Z Y := sum_nonneg fun _ _ => abs_nonneg _
  apply le_trans (power_bound hz hy n)
  simp only [← mul_sum,sum_const,nsmul_eq_mul,← sum_mul,absolute]
  have he : ((Icc 2 K).card:ℝ) ≤ K := by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 2 K).card ≤ K)
  have ht := mul_le_mul he (square_sum hz hn Y)
    (sum_nonneg fun _ _ => by unfold rootRatio; positivity) (Nat.cast_nonneg _)
  apply le_trans _ ((mul_le_mul_of_nonneg_right ht hv).trans_eq (by unfold lossFactor absolute; ring))
  exact le_of_eq (by unfold absolute; ring)


theorem decompose (Z Y : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ repeated Z Y, f d) + ∑ d ∈ shortSet Z Y, f d =
    ∑ d ∈ roughSet Z Y, f d := by
  apply sum_sdiff
  intro d hd
  obtain ⟨h,hl,hr,_⟩ := mem_short.mp hd
  exact mem_rough.mpr ⟨h,hl,hr⟩

theorem absolute_le (hz : 1 < Z) (hl : 1 ≤ Real.log Z)
    (hy : Y ≤ Z^K) (hy' : 0 < Y) (hn : 8*n+1 ≤ Z^K) (hf : lossFactor Z K ≤ 1/2) :
    absolute n Z Y ≤ 2*Real.exp (4*(K+7)) := by
  have ha : 0 ≤ absolute n Z Y := sum_nonneg fun _ _ => abs_nonneg _
  have ht : Real.log Y ≤ K*Real.log Z := by
    have hh := Real.log_le_log (by exact_mod_cast hy' : (0:ℝ) < Y)
      (by exact_mod_cast hy : (Y:ℝ) ≤ ↑(Z^K))
    rwa [Nat.cast_pow,Real.log_pow] at hh
  have h0 : 0 < Real.log Z := by linarith
  have hv := (abs_short (Z:=Z) n hy').trans
    (V_le (by omega) h0 hy' (gauss_valid hz Y n))
  have he : 4*(Real.log Y+7)/Real.log Z ≤ 4*(K+7) := by
    rw [div_le_iff₀ h0]
    linarith only [ht,hl]
  have hm := hv.trans (Real.exp_le_exp.mpr he)
  have hb := (repeated_bound hz hy hn).trans (mul_le_mul_of_nonneg_right hf ha)
  have hd := decompose Z Y (fun d => |gauss n d|)
  unfold absolute at *
  linarith only [hd,hb,hm]

theorem expected_error (hz : 1 < Z) (hl : 1 ≤ Real.log Z)
    (hy : Y ≤ Z^K) (hy' : 0 < Y) (hn : 8*n+1 ≤ Z^K) (hf : lossFactor Z K ≤ 1/2) :
    |expected n Z Y - part (ps Z Y) (gauss n) (Real.log Y)| ≤
      lossFactor Z K * (2*Real.exp (4*(K+7))) := by
  rw [← short_gauss n hy',expected,← decompose Z Y,add_sub_cancel_right]
  exact (abs_sum_le_sum_abs ..).trans ((repeated_bound hz hy hn).trans
    (mul_le_mul_of_nonneg_left (absolute_le hz hl hy hy' hn hf)
      (by unfold lossFactor; positivity)))

end
end MainWeight


end A262954
