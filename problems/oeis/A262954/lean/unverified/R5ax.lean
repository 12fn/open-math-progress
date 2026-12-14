import R5aw
open OMA.S_oeis_a262954
namespace A262954
namespace Formula
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)

open Progressions (volume_hit volume_compare volume_same rate_le reach_div)
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {b₀ b₁ : ℕ → ℝ}
open Progressions (line compound load load_nn prediction_nn)
open Progressions (select Fair unit_fair)

def residue (n H : ℕ) (f : ℕ → ℝ) (t : ℝ) (d : Finset ℕ) :=
  ∑ i ∈ range H, f i*w (seen n i) d - t*w (rate n) d

theorem select_total (hw : (2*H)^4 ≤ n) (hp : p ∈ primes N) (hi : i ∈ range H)
    (f : ℕ → ℝ) :
    ∑ j ∈ blocked n p, select n p j f i = f i * seen n i p := by
  have ht : point n i % p ∈ blocked n p ↔ p ∣ Sift.residual n i :=
    residue_divides (mem_primes.mp hp).1 (phase_spec hw (mem_range.mp hi)).1
  simp only [select,sum_ite_eq,ht,seen,mul_ite,mul_one,mul_zero]

theorem split_residue (hw : (2*H)^4 ≤ n) (hp : p ∈ primes N) (hd : p ∉ d)
    (f : ℕ → ℝ) (t : ℝ) :
    residue n H f t (insert p d) =
      ∑ j ∈ blocked n p, residue n H (select n p j f) (t/p) d := by
  simp only [residue,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sum_comm (s:=blocked n p)]
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul,select_total hw hp hi,w,w,prod_insert hd,mul_assoc]
  rw [w,w,prod_insert hd,rate]
  ring

theorem fair_bound (hw : (2*H)^4 ≤ n) (hf : Fair H N f t η A)
    (hd : d ⊆ primes N) (ha : (modulus d:ℝ) ≤ A) :
    |residue n H f t d| ≤ η * w (rate n) d := by
  induction N generalizing d f t η A with
  | zero =>
    have he : d = ∅ := by simpa [primes] using hd
    subst d
    simpa only [residue,w,prod_empty,mul_one] using hf.base (by simpa [modulus] using ha)
  | succ N ih =>
    by_cases ht : N+1 ∈ d
    · have hp := hd ht
      let e := d.erase (N+1)
      have he : e ⊆ primes N := by
        intro q hq
        obtain ⟨h₁,h₂⟩ := mem_erase.mp hq
        obtain ⟨ha,hb,hc⟩ := mem_primes.mp (hd h₂)
        exact mem_primes.mpr ⟨ha,hb,by omega⟩
      have hx : N+1 ∉ e := notMem_erase _ _
      have hh : d = insert (N+1) e := (insert_erase ht).symm
      have hu : (modulus e:ℝ) ≤ A/↑(N+1) := by
        rw [hh,modulus,prod_insert hx,Nat.cast_mul,mul_comm] at ha
        exact (le_div_iff₀ (by positivity)).mpr ha
      rw [hh,split_residue hw hp hx]
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_sum fun j hj => ih
        (hf.select hp N.lt_succ_self n (mem_range.mp ((sparse_blocks n _ hp).1 hj))) he hu).trans
      rw [sum_const,nsmul_eq_mul,w,w,prod_insert hx,rate]
      exact le_of_eq (by ring)
    have he : d ⊆ primes N := by
      intro p hb
      have hn : p ≠ N+1 := fun h => ht (h ▸ hb)
      obtain ⟨ha,hb,hc⟩ := mem_primes.mp (hd hb)
      exact mem_primes.mpr ⟨ha,hb,by omega⟩
    exact ih (hf.down N.le_succ le_rfl) he ha

end
end Formula


end A262954
