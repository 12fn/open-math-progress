import RootDiv
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

def stock (Y : ℕ) := Local.pack (allP Y) (fun _ => 4)
theorem stock_pos (Y : ℕ) : 0<stock Y :=
  Local.pack_pos (fun _ h => (mem_allP.mp h).1) _
theorem stock_dvd (hl : X≤Y) : stock X ∣ stock Y :=
  prod_dvd_prod_of_subset _ _ (fun p => p^4) (fun p hp => mem_allP.mpr
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2.trans hl⟩)

theorem no_five (hs : shallow n D) (hp : p.Prime) (hk : 4≤k) (hd : p^(k+1)≤D) :
    stepB n (p^(k+1))=0 := by
  by_cases he : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    simp [stepB,Local.b,hh]
  by_cases h : p∣8*n+1
  · have hv (x) (hx : 8*x^4 ≡ 8*n+1 [MOD p^k]) : False :=
      Wide.root_no_four hs (by rwa [← pow_succ]) hp he (dvd_pow_self p (by omega)) h hx
        (pow_dvd_pow p hk)
    have h₁ : blocked n (p^k)=∅ := eq_empty_of_forall_notMem fun x hx => hv x (mem_filter.mp hx).2
    have h₂ : blocked n (p^(k+1))=∅ := eq_empty_of_forall_notMem fun x hx =>
      hv x ((mem_filter.mp hx).2.of_dvd (pow_dvd_pow p (Nat.le_succ k)))
    simp [step_as,primitive_pow hp,h₁,h₂]
  simp [stepB,b_vanish hp he h (show 0<k by omega)]

theorem step_support (hs : shallow n D) (hp : 0<d) (hd : d≤D) (hw : stepB n d ≠ 0) :
    d∣stock D := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k h =>
    cases k with
    | zero => simp
    | succ k =>
      have hl : p≤D := (Nat.le_self_pow (by omega : k+1≠0) p).trans hd
      have hh : k+1≤4 := by by_contra! he; exact hw (no_five hs h (by omega) hd)
      exact dvd_trans (pow_dvd_pow p hh)
        (dvd_prod_of_mem (fun i => i^4) (mem_allP.mpr ⟨h,hl⟩))
  | coprime x y hx hy hc ih ig =>
    rw [step_mul hc] at hw
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hw
    exact hc.mul_dvd_of_dvd_of_dvd
      (ih (by omega) ((Nat.le_mul_of_pos_right _ (by omega)).trans hd) h₁)
      (ig (by omega) ((Nat.le_mul_of_pos_left _ (by omega)).trans hd) h₂)

def stage (n D Y : ℕ) :=
   ∑ t ∈ (stock Y).divisors, stepB n t * series (D/t)

theorem final_stage (hs : shallow n D) : stage n D D = cyl n D 1 0 1 := by
  rw [stage,cyl_conv]
  let S := (stock D).divisors ∩ Icc 1 D
  apply (sum_subset (show S ⊆ (stock D).divisors from inter_subset_left) ?_).symm.trans
    (sum_subset (show S ⊆ Icc 1 D from inter_subset_right) ?_)
  · intro d hd h
    have hh : D<d := by
      have hl := Nat.pos_of_mem_divisors hd
      by_contra! hv
      exact h (mem_inter.mpr ⟨hd,mem_Icc.mpr ⟨hl,hv⟩⟩)
    simp [series,Nat.div_eq_of_lt hh]
  intro d hd h
  by_cases hw : stepB n d=0
  · rw [hw,zero_mul]
  exact False.elim (h (mem_inter.mpr ⟨Nat.mem_divisors.mpr
    ⟨step_support hs (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hw,(stock_pos D).ne'⟩,hd⟩))

end
end A262954.Window
