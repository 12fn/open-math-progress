import R5ad
open OMA.S_oeis_a262954
namespace A262954
namespace Progressions
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}

structure Fair (H N : ℕ) (f : ℕ → ℝ) (t η A : ℝ) : Prop where
  positive : ∀ i, 0 ≤ f i
  total_nn : 0 ≤ t
  tol_nn : 0 ≤ η
  rows : ∀ d ⊆ primes N, (modulus d:ℝ) ≤ A →
    ∀ r < modulus d, |row H (modulus d) r f - t/(modulus d:ℝ)| ≤ η/(modulus d:ℝ)

theorem Fair.down (hf : Fair H N f t η A) (hn : Z ≤ N) (ha : x ≤ A) :
    Fair H Z f t η x := ⟨hf.positive,hf.total_nn,hf.tol_nn,
      fun d hd he => hf.rows d (hd.trans (primes_mono hn)) (he.trans ha)⟩

theorem Fair.base (hf : Fair H N f t η A) (ha : 1 ≤ A) :
    |∑ i ∈ range H, f i - t| ≤ η := by
  have he := hf.rows ∅ (empty_subset _) (by simpa [modulus] using ha) 0 (by simp [modulus])
  simpa [row,modulus,Nat.mod_one] using he

def select (n p j : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  if point n i % p = j then f i else 0

theorem select_row (hp : p ∈ primes p) (hn : N < p) (hd : d ⊆ primes N)
    (hr : r < modulus d) (n H : ℕ) (hj : j < p) :
    ∃ l < p*modulus d, ∀ f : ℕ → ℝ,
      row H (modulus d) r (select n p j f) = row H (p*modulus d) l f := by
  have hm : p.Coprime (modulus d) := Nat.Coprime.prod_right fun q hq =>
    (before hp hn (hd hq)).symm
  obtain ⟨l,hl,he⟩ := row_class hp hr hm n H j hj
  exact ⟨l,hl,fun f => by simpa only [row,select,sum_filter] using he f⟩

theorem Fair.select (hf : Fair H M f t η A) (hp : p ∈ primes M) (hn : N < p)
    (n : ℕ) (hj : j < p) :
    Fair H N (select n p j f) (t/p) (η/p) (A/p) := by
  refine ⟨fun i => ?_,div_nonneg hf.total_nn (Nat.cast_nonneg _),
    div_nonneg hf.tol_nn (Nat.cast_nonneg _),?_⟩
  · unfold Progressions.select; split
    · exact hf.positive _
    exact le_rfl
  intro d hd he r hr
  have hp₀ := (mem_primes.mp hp).1.pos
  have hs : insert p d ⊆ primes M :=
    insert_subset hp (hd.trans (primes_mono (hn.le.trans (mem_primes.mp hp).2.2)))
  have hpd : p ∉ d := fun h => hn.not_ge (mem_primes.mp (hd h)).2.2
  have hm : modulus (insert p d) = p*modulus d := prod_insert hpd
  obtain ⟨l,hl,hf'⟩ := select_row (self_prime hp) hn hd hr n H hj
  have hc : (modulus (insert p d):ℝ) ≤ A := by
    rw [hm,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp he
  have ht := hf.rows _ hs hc l (by rwa [hm])
  rw [hm,Nat.cast_mul] at ht
  rw [hf',div_div,div_div]
  exact ht


def output (n H N : ℕ) (f : ℕ → ℝ) (F : Pattern) :=
  ∑ i ∈ range H, f i * pass F N (point n i)

theorem output_nn (hf : Fair H N f t η A) (F : Pattern) (n : ℕ) :
    0 ≤ output n H N f F :=
  sum_nonneg fun _ _ => mul_nonneg (hf.positive _) (pass_nn ..)

theorem out_hit (hp : N+1 ∈ primes (N+1)) (n H : ℕ) (f : ℕ → ℝ) (F : Pattern) :
    output n H (N+1) f F = output n H N f F -
      ∑ j ∈ range (N+1), F.f (N+1) j * output n H N (select n (N+1) j f) F := by
  simp only [output,mul_sum]
  rw [sum_comm (s:=range (N+1)),← sum_sub_distrib]
  have hn : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  refine sum_congr rfl fun i _ => ?_
  simp only [select,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_range,
    Nat.mod_lt _ (Nat.succ_pos N),if_true,Linear.pass,primes_hit hp,prod_insert hn]
  ring

theorem out_delta (hp : N+1 ∈ primes (N+1)) (n H : ℕ) (f : ℕ → ℝ) (F : Pattern) (t : ℝ) :
    output n H (N+1) f F - t/B (N+1) =
      output n H N f F - t/B N - ∑ j ∈ range (N+1), F.f (N+1) j *
        (output n H N (select n (N+1) j f) F - t/((N+1:ℕ):ℝ)/B N) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,F.total _ hp]
  rw [out_hit hp,div_eq_mul_inv t (B (N+1)),invB_hit hp,g]
  ring

end
end Progressions



end A262954
