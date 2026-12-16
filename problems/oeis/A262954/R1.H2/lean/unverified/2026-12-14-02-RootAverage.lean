import Lifts
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Wave (digit_mod)
variable {f : ℕ → ℂ}

theorem periods (d p : ℕ) (f : ℕ → ℂ) :
    ∑ y ∈ range (d*p), f y = ∑ x ∈ range d, ∑ j ∈ range p, f (x+d*j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=p),sum_add_distrib]
    exact congrArg (_+·) (sum_congr rfl fun j _ => by rw [add_comm (d*p)])

def repeats (d : ℕ) (f : ℕ → ℂ) := ∀ x y, x ≡ y [MOD d] → f x = f y

theorem root_sum (hf : repeats d f) (h : ∀ x ∈ blocked n d, (children n d p x).card=k) :
    ∑ y ∈ blocked n (d*p), f y = k*∑ x ∈ blocked n d, f x := by
  rw [blocked,blocked,sum_filter,periods,sum_filter,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : (∑ j ∈ range p, if 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] then f (x+d*j) else 0) =
      ∑ _j ∈ children n d p x, f x := by
    rw [children,sum_filter]
    exact sum_congr rfl fun j _ => by rw [hf _ _ (digit_mod x d j)]
  rw [he,sum_const,nsmul_eq_mul]
  split
  · rename_i hh
    rw [h x (mem_filter.mpr ⟨hx,hh⟩)]
  rename_i hh
  have hz : children n d p x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have ha := (mem_filter.mp hj).2.of_dvd (dvd_mul_right d p)
    exact hh ((((digit_mod x d j).pow 4).mul_left 8).symm.trans ha)
  simp [hz]

def rootAvg (n d : ℕ) (f : ℕ → ℂ) := (∑ x ∈ blocked n d, f x)/(blocked n d).card

theorem lift_induction (hw : shallow n X) (hq : 0<q) (hm : q*k≤X)
    (ho : k%2=1) (hf : repeats q f) :
    ∑ x ∈ blocked n (q*k), f x = (blocked n (q*k)).card * rootAvg n q f := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=1
    · rw [h,mul_one,rootAvg]
      by_cases h' : (blocked n q).card=0
      · simp [card_eq_zero.mp h']
      rw [mul_div_cancel₀ _ (by exact_mod_cast h')]
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨j,rfl⟩ := hpk
    have h₂ : p≠2 := by intro hp;subst p;omega
    have hj : 0<j := Nat.pos_of_mul_pos_left (by omega : 0<p*j)
    have hj' : j<p*j := by nlinarith [hp.one_lt]
    have hodd : j%2=1 := by
      rw [Nat.mul_mod,Nat.odd_iff.mp (hp.odd_of_ne_two h₂),one_mul,Nat.mod_mod] at ho
      exact ho
    rw [mul_comm p j,← mul_assoc] at hm ⊢
    obtain ⟨l,hl⟩ := child_count hw hm hp h₂
    have hc := root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl) hl
    simp only [sum_const,nsmul_eq_mul,mul_one] at hc
    rw [root_sum (f:=f) (fun _ _ hxy => hf _ _ (hxy.of_dvd (dvd_mul_right q j))) hl,hc,
      ih j hj' (by nlinarith [hp.one_lt]) hodd,mul_assoc]

end
end A262954.Wide
