import R5ay
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)

def hit (n i p : ℕ) : ℝ := if point n i % p ∈ blocked n p then 1 else 0

theorem hit_seen (hw : (2*H)^4 ≤ n) (hp : p ∈ primes N) (hi : i ∈ range H) :
    hit n i p = seen n i p := by
  have ht : point n i % p ∈ blocked n p ↔ p ∣ Sift.residual n i :=
    residue_divides (mem_primes.mp hp).1 (phase_spec hw (mem_range.mp hi)).1
  simp only [hit,seen,ht]

theorem hit_nn (n i p : ℕ) : 0 ≤ hit n i p := by unfold hit; split <;> norm_num

def residue (n H : ℕ) (f : ℕ → ℝ) (t : ℝ) (d : Finset ℕ) :=
  ∑ i ∈ range H, f i*w (hit n i) d - t*w (rate n) d

theorem select_total (n i p : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ blocked n p, select n p j f i = f i * hit n i p := by
  simp only [select,sum_ite_eq,hit,mul_ite,mul_one,mul_zero]

theorem split_residue (_hp : p ∈ primes N) (hd : p ∉ d)
    (f : ℕ → ℝ) (t : ℝ) :
    residue n H f t (insert p d) =
      ∑ j ∈ blocked n p, residue n H (select n p j f) (t/p) d := by
  simp only [residue,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sum_comm (s:=blocked n p)]
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul,select_total,w,w,prod_insert hd,mul_assoc]
  rw [w,w,prod_insert hd,rate]
  ring

theorem fair_bound (hf : Fair H N f t η A)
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
      rw [hh,split_residue hp hx]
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

def dev (H : ℕ) (d : Finset ℕ) (n : ℕ) :=
  (∑ i ∈ range H, w (hit n i) d) - (H:ℝ)*w (rate n) d

theorem dev_eq (hw : (2*H)^4 ≤ n) (hd : d ⊆ primes N) :
    dev H d n = Formula.err n H d := by
  simp only [dev,Formula.err,Formula.residue,one_mul]
  exact congrArg (· - _) (sum_congr rfl fun i hi => prod_congr rfl fun p hp =>
    hit_seen hw (hd hp) hi)

theorem dev_bound (hd : d ⊆ primes N) (n H : ℕ) : |dev H d n| ≤ 2^d.card := by
  have he := fair_bound (n:=n) (unit_fair H N (Nat.cast_nonneg (α:=ℝ) (modulus d))) hd le_rfl
  simp only [residue,one_mul] at he
  apply he.trans
  rw [modulus,Nat.cast_prod,w,← prod_mul_distrib]
  apply le_trans _ (prod_const (s:=d) (b:=(2:ℝ))).le
  refine prod_le_prod (fun p _ => mul_nonneg (Nat.cast_nonneg _) (rate_pos n p)) fun p hp => ?_
  have hv : (0:ℝ) < p := by exact_mod_cast (mem_primes.mp (hd hp)).1.pos
  rw [rate,mul_div_cancel₀ _ hv.ne']
  exact_mod_cast bad_roots (mem_primes.mp (hd hp)).1 (mem_primes.mp (hd hp)).2.1 n

end
end Covariance


end A262954
