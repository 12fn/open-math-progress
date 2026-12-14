import Events
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def tilt (p n : ℕ) : ℝ := (DivSum.chi 2 p:ℝ) * RootMoment.bias p n

theorem tilt_le (hp : p ∈ primesTo Q) (n : ℕ) : |tilt p n| ≤ 4/(p:ℝ) := by
  obtain ⟨_,h₁,h₂⟩ := mem_primesTo.mp hp
  have ht : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid h₁ h₂).2.1
  have hh : |(DivSum.chi 2 p:ℝ)|=1 := by unfold DivSum.chi;split <;> norm_num
  rw [tilt,abs_mul,hh,one_mul,RootMoment.bias,abs_div,abs_of_nonneg (a:=(p:ℝ)) (Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card],by linarith⟩) (Nat.cast_nonneg _)

theorem tilt_congr {a b : ℕ} (he : a ≡ b [MOD p]) : tilt p a = tilt p b := by
  rw [tilt,tilt,RootMoment.bias_congr he]

theorem prime_odd (hp : p ∈ primesTo Q) : p.Coprime 2 :=
  (Nat.coprime_primes (mem_primesTo.mp hp).2.1 Nat.prime_two).mpr (mem_primesTo.mp hp).2.2

theorem count_root (hp : p ∈ primesTo Q) (hs : p.Coprime s) (u r : ℕ) :
    ∑ j ∈ range p, (if 8*r^4 ≡ 8*(u+s*j)+1 [MOD p] then (1:ℝ) else 0) = 1 := by
  have h₈ : p.Coprime 8 := by
    simpa using (prime_odd hp).pow_right 3
  have hl := Nat.mod_lt (8*r^4) (mem_primesTo.mp hp).2.1.pos
  obtain ⟨a,ha,he⟩ := index_residue (a:=8*u+1) (Nat.coprime_mul_iff_right.mpr ⟨h₈,hs⟩) hl
  have ho (j : ℕ) (hj : j ∈ range p) :
      8*r^4 ≡ 8*(u+s*j)+1 [MOD p] ↔ j = a := by
    rw [Nat.ModEq,show 8*(u+s*j)+1=8*u+1+8*s*j by ring,eq_comm,he j,
      Nat.mod_eq_of_lt (mem_range.mp hj)]
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · exact if_pos ((ho a (mem_range.mpr ha)).mpr rfl)
  exact fun j hj he => if_neg (fun h => he ((ho j hj).mp h))

theorem zero_prog (hp : p ∈ primesTo Q) (hs : p.Coprime s) (u : ℕ) :
    ∑ j ∈ range p, tilt p (u+s*j) = 0 := by
  have he : ∑ j ∈ range p, ((blocked (u+s*j) p).card:ℝ) = p := by
    simp only [blocked,← sum_boole]
    rw [sum_comm]
    simp only [count_root hp hs,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp only [tilt,← mul_sum,RootMoment.bias,← sum_div,sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul,
    mul_one,sub_self,zero_div,mul_zero]


open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)

def drift (S : Finset ℕ) (n : ℕ) := ∑ p ∈ S, tilt p n

def piece (f : Fin k → ℕ) (n : ℕ) := ∏ i, tilt (f i) n

theorem expand (S : Finset ℕ) (k n : ℕ) :
    drift S n ^ k = ∑ f ∈ tuples k S, piece f n := by
  simpa only [drift,tuples,piece,prod_const,card_univ,Fintype.card_fin] using
    (prod_univ_sum (fun _ : Fin k => S) (fun _ q => tilt q n))

theorem piece_congr {f : Fin k → ℕ} (he : a ≡ b [MOD ∏ i, f i]) :
    piece f a = piece f b :=
  prod_congr rfl fun _ hi => tilt_congr (he.of_dvd (dvd_prod_of_mem f hi))

theorem zero_piece (hp : p ∈ primesTo Q) {f : Fin k → ℕ} (hs : p.Coprime (∏ i, f i)) :
    ∑ n ∈ range ((∏ i, f i)*p), piece f n * tilt p n = 0 := by
  rw [rect]
  refine sum_eq_zero fun u _ => ?_
  have he (j : ℕ) : piece f (u+(∏ i, f i)*j) = piece f u :=
    piece_congr (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])
  simp_rw [he,← mul_sum,zero_prog hp hs,mul_zero]

theorem joint_zero (hg : Grid Q U m) (hk : k+1 ≤ m) (hp : p ∈ primesTo Q)
    (hs : S ⊆ primesTo Q) (he : p ∉ S) {f : Fin k → ℕ} (hf : f ∈ tuples k S) :
    ∑ n ∈ range (points U), weight (points U) U.factorial n *
      (piece f n * tilt p n) = 0 := by
  have ht (i : Fin k) := hs (tuples_mem.mp hf i)
  have hc : p.Coprime (∏ i, f i) := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes (mem_primesTo.mp hp).2.1 (mem_primesTo.mp (ht i)).2.1).mpr
      (fun h => he (h.symm ▸ tuples_mem.mp hf i))
  have hl := (mem_primesTo.mp hp).2.1.pos
  have hq := (mem_primesTo.mp hp).1
  have hd : 0 < (∏ i, f i)*p := mul_pos (prod_pos fun i _ => (mem_primesTo.mp (ht i)).2.1.pos) hl
  have hv : (∏ i, f i)*p ≤ U := by
    have ha : (∏ i, f i) ≤ Q^k := by
      simpa using (prod_le_prod' (s:=univ) (fun i _ => (mem_primesTo.mp (ht i)).1))
    apply (Nat.mul_le_mul ha hq).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (hl.trans_le hq) hk).trans hg.large
  have hu : (∏ i, f i)*p ≤ 16*U := by omega
  exact weight_zero hd ((Nat.dvd_factorial hd hv).trans (dvd_mul_left ..))
    (Nat.mul_le_mul_right U.factorial hu) (points_pos hg.pos) _
    (fun _ _ h => congrArg₂ (· * ·) (piece_congr (h.of_dvd (dvd_mul_right ..)))
      (tilt_congr (h.of_dvd (dvd_mul_left ..)))) (zero_piece hp hc)

theorem linear_zero (hg : Grid Q U m) (hk : k+1 ≤ m) (hp : p ∈ primesTo Q)
    (hs : S ⊆ primesTo Q) (he : p ∉ S) :
    ∑ n ∈ range (points U), weight (points U) U.factorial n *
      (drift S n ^ k * tilt p n) = 0 := by
  simp_rw [expand,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun _ hf => joint_zero hg hk hp hs he hf


end
end A262954.Typical
