import R2ae
open OMA.S_oeis_a262954
namespace A262954

namespace Shield
open Finset Moment Mesh Wave
noncomputable section

def weight (M L t : ℕ) := ‖∑ j ∈ range L, tone M t j‖^2

theorem weight_nonneg (M L t : ℕ) : 0 ≤ weight M L t := sq_nonneg _

theorem weight_prog {M L d s : ℕ} (hs : 0 < s) (hl : L ≤ s)
    (hd : 0 < d) (hm : M=d*s) (u : ℕ) :
    ∑ i ∈ range s, weight M L (u+d*i) = (s:ℝ)*L := by
  have he (i j : ℕ) : tone M (u+d*i) j = tone M u j * tone s i j := by
    rw [tone,tone,tone,← e_add,hm]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [weight,he]
  have hh := gram_inj hs (S:=range L) (r:=fun i => i)
    (fun _ h => (mem_range.mp h).trans_le hl)
    (fun _ _ _ _ h => h) (fun j => tone M u j)
  simpa [tone] using hh

theorem weight_total {M L : ℕ} (hm : 0 < M) (hl : L ≤ M) :
    ∑ t ∈ range M, weight M L t = (M:ℝ)*L := by
  simpa using weight_prog hm hl (by decide : 0 < 1) (one_mul M).symm 0

theorem weight_zero {M L d : ℕ} (hd : 0 < d) (hd' : d ∣ M) (hl : d*L ≤ M)
    (hm : 0 < M) (f : ℕ → ℝ) (hf : ∀ u v, u ≡ v [MOD d] → f u=f v)
    (hz : ∑ u ∈ range d, f u = 0) :
    ∑ t ∈ range M, weight M L t * f t = 0 := by
  obtain ⟨s,rfl⟩ := hd'
  have hs := Nat.pos_of_mul_pos_left hm
  have he (u i : ℕ) : f (u+d*i) = f u := hf _ _ (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])
  rw [rect]
  simp_rw [he,← sum_mul,weight_prog hs (Nat.le_of_mul_le_mul_left hl hd) hd rfl]
  rw [← mul_sum,hz,mul_zero]

theorem weighted_major {N M L : ℕ} (hn : 0 < N) (hl : 0 < L)
    (hm : M=16*N*L) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (L:ℝ)^2 * ∑ n ∈ range N, f n ≤ 4 * ∑ n ∈ range M, weight M L n * f n := by
  have hh : N ≤ M := hm.symm ▸ (le_trans (by omega : N ≤ 16*N) (Nat.le_mul_of_pos_right _ hl))
  have he (n) (h : n ∈ range N) : (L:ℝ)^2*f n ≤ 4*(weight M L n*f n) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf n)
    have hu := pow_le_pow_left₀ (by positivity) (booster hm hn hl (mem_range.mp h)) 2
    rw [mul_pow] at hu
    exact hu.trans_eq (by unfold weight; ring)
  rw [mul_sum]
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun n _ _ =>
      mul_nonneg (weight_nonneg ..) (hf _))) (by norm_num)


open scoped Classical

theorem completed {N Q H B r V : ℕ} {S : Finset ℕ} {A : ℝ} (hN : 0 < N)
    (hQ : Q^(2*r) ≤ N) (hp : 0 ≤ A) (ha : ∀ d ∈ S, ∀ n, |mass H d n| ≤ A)
    (hs : S ⊆ Icc 1 Q) (hb : ∀ q ∈ S, height q ≤ B)
    (hv : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    ∑ n ∈ range N, band H S n ^ (2*r) ≤
      64*(N:ℝ)*((B:ℝ)^r*V^(2*r))*A^(2*r) := by
  let L := N.factorial
  let M := 16*N*L
  let T := tuples (2*r) S
  let P := {q ∈ T | paired univ q}
  have hl : 0 < L := Nat.factorial_pos _
  have hM : 0 < M := by unfold M; positivity
  have hL : L ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have h₀ : ∀ q ∈ S, 0 < q := fun _ h => (mem_Icc.mp (hs h)).1
  have hc : P.card ≤ B^r*V^(2*r) := paired_size h₀ hb hv
  have ht (q) (hq : q ∈ T) (hn : ¬paired univ q) :
      ∑ n ∈ range M, weight M L n * term univ H q n = 0 := by
    have hh (i) (_ : i ∈ (univ : Finset (Fin (2*r)))) := h₀ _ (tuples_mem.mp hq i)
    have hd := prod_pos hh
    have hd' : (∏ i, q i) ≤ N := by
      apply le_trans (b:=∏ _i : Fin (2*r), Q)
      · exact prod_le_prod' fun i _ => (mem_Icc.mp (hs (tuples_mem.mp hq i))).2
      · simpa using hQ
    exact weight_zero hd ((Nat.dvd_factorial hd hd').trans (dvd_mul_left ..))
      (Nat.mul_le_mul_right _ (hd'.trans (by omega : N ≤ 16*N))) hM _
      (fun _ _ h => term_congr h _) (term_zero hh hn H)
  have hu (q) (hq : q ∈ T) :
      ∑ n ∈ range M, weight M L n * term univ H q n ≤
        if paired univ q then ((M:ℝ)*L)*A^(2*r) else 0 := by
    split
    · rw [← weight_total hM hL,sum_mul]
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (term_max ha hq n) (weight_nonneg ..)
    · rename_i h
      exact le_of_eq (ht q hq h)
  have he := weighted_major hN hl (show M=16*N*L from rfl)
    (fun n => band H S n ^ (2*r)) (fun n => (even_two_mul r).pow_nonneg _)
  have hw : (∑ n ∈ range M, weight M L n * band H S n ^ (2*r)) ≤
      (P.card:ℝ)*((M*L:ℝ)*A^(2*r)) := by
    simp_rw [band_expand,mul_sum]
    rw [sum_comm]
    apply (sum_le_sum hu).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh := he.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hc' : (P.card:ℝ) ≤ (B:ℝ)^r*V^(2*r) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  apply hh.trans
  have hm : (M:ℝ) = 16*N*(L:ℝ) := by unfold M; push_cast; rfl
  rw [hm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc' (by positivity :
      0 ≤ (16*N*(L:ℝ)*L)*A^(2*r))) (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by ring)

end
end Shield
end A262954
