import R5as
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

def poly (C : Finset (Finset ℕ)) (f : ℕ → ℝ) := ∑ d ∈ C, signed f d

def keep (N : ℕ) (f : ℕ → ℝ) := ∏ p ∈ primes N, (1-f p)

theorem poly_all (N : ℕ) (f : ℕ → ℝ) : poly (primes N).powerset f = keep N f := by
  simp only [poly,Moments.signed_neg,w,keep,sub_eq_add_neg,Pi.neg_apply,prod_one_add]

def OK (N : ℕ) (A : ℝ) (C : Finset (Finset ℕ)) :=
  ∀ d ∈ C, d ⊆ primes N ∧ (modulus d:ℝ) ≤ A

structure Fence (h : Bool) (N : ℕ) (A : ℝ) (b : ℕ → ℝ) (C : Finset (Finset ℕ)) : Prop where
  sizes : OK N A C
  pos : ∀ n, 0 ≤ b n
  onCube : ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
    dir h (keep N f - poly C f) ≤ 0
  onRate : ∀ n, dir h (poly C (rate n) - volume n N) ≤ b n * (volume n N * B N)

def Admits (h : Bool) (N : ℕ) (A : ℝ) (b : ℕ → ℝ) :=
  ∃ C, Fence h N A b C

theorem next_out (N : ℕ) : N+1 ∉ primes N :=
  fun hp => (Nat.lt_succ_self _).not_ge (mem_primes.mp hp).2.2

theorem OK.missing (ha : OK N A C) (hd : d ∈ C) : N+1 ∉ d :=
  fun hp => next_out _ ((ha d hd).1 hp)

theorem OK.inj (ha : OK N A C) : Set.InjOn (insert (N+1)) (↑C : Set (Finset ℕ)) := by
  intro a ha' b hb' he
  simpa only [erase_insert (ha.missing ha'),erase_insert (ha.missing hb')]
    using congrArg (fun d : Finset ℕ => d.erase (N+1)) he

def extend (N : ℕ) (C E : Finset (Finset ℕ)) := C ∪ E.image (insert (N+1))

theorem OK.disjoint (ha : OK N A C) (E : Finset (Finset ℕ)) :
    Disjoint C (E.image (insert (N+1))) := by
  rw [disjoint_left]
  intro d hd he
  obtain ⟨e,_,rfl⟩ := mem_image.mp he
  exact ha.missing hd (mem_insert_self ..)

theorem poly_extend (ha : OK N A C) (hb : OK N x E) (f : ℕ → ℝ) :
    poly (extend N C E) f = poly C f - f (N+1) * poly E f := by
  rw [poly,extend,sum_union (ha.disjoint _),sum_image hb.inj,poly,poly,sub_eq_add_neg,
    mul_sum,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun d hd => ?_)
  rw [Moments.signed_neg,Moments.signed_neg,w,w,prod_insert (hb.missing hd),Pi.neg_apply,neg_mul]

theorem OK.extend_ok (hp : N+1 ∈ primes (N+1)) (ha : OK N A C) (hb : OK N (A/↑(N+1)) E) :
    OK (N+1) A (extend N C E) := by
  intro d hd
  rw [primes_hit hp]
  rcases mem_union.mp hd with ht|ht
  · exact ⟨(ha d ht).1.trans (subset_insert ..),(ha d ht).2⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  refine ⟨insert_subset_insert _ (hb e he).1,?_⟩
  rw [modulus,prod_insert (hb.missing he),Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hb e he).2


theorem keep_step (hp : N+1 ∈ primes (N+1)) (f : ℕ → ℝ) :
    keep (N+1) f = keep N f - f (N+1) * keep N f := by
  rw [keep,primes_hit hp,prod_insert (next_out _),keep]; ring

theorem Fence.join (hp : N+1 ∈ primes (N+1))
    (ha : Fence h N A b₀ C) (hb : Fence (!h) N (A/↑(N+1)) b₁ E) :
    Fence h (N+1) A (fun n => b₀ n + rate n (N+1)*b₁ n) (extend N C E) := by
  have hnn (n : ℕ) := add_nonneg (ha.pos n) (mul_nonneg (rate_pos n (N+1)) (hb.pos n))
  refine ⟨ha.sizes.extend_ok hp hb.sizes,hnn,?_,?_⟩
  · intro f hf hg
    rw [keep_step hp,poly_extend ha.sizes hb.sizes,
      show ∀ a b c d z : ℝ, a-z*b-(c-z*d) = (a-c)-z*(b-d) by intros; ring,
      dir_sub,dir_weight]
    exact add_nonpos (ha.onCube f hf hg)
      (mul_nonpos_of_nonneg_of_nonpos (hf _) (hb.onCube f hf hg))
  intro n
  rw [poly_extend ha.sizes hb.sizes,volume_hit hp,
    show ∀ a b c z : ℝ, a-z*b-(1-z)*c = (a-c)-z*(b-c) by intros; ring,
    dir_sub,dir_weight]
  apply (add_le_add (ha.onRate n)
    (mul_le_mul_of_nonneg_left (hb.onRate n) (rate_pos n (N+1)))).trans
  rw [← mul_assoc (rate n (N+1)),← add_mul,← volume_hit hp]
  exact mul_le_mul_of_nonneg_left (volume_compare hp n) (hnn n)

theorem Admits.join (hp : N+1 ∈ primes (N+1))
    (ha : Admits h N A b₀) (hb : Admits (!h) N (A/↑(N+1)) b₁) :
    Admits h (N+1) A (fun n => b₀ n + rate n (N+1)*b₁ n) := by
  obtain ⟨C,hc⟩ := ha
  obtain ⟨E,he⟩ := hb
  exact ⟨_,hc.join hp he⟩

theorem Admits.skip (ha : Admits h N A b₀) (hp : N+1 ∉ primes (N+1)) :
    Admits h (N+1) A b₀ := by
  obtain ⟨C,hc,hb,hf,ht⟩ := ha
  exact ⟨C,by simpa only [OK,primes_none hp] using hc,hb,
    by simpa only [keep,primes_none hp] using hf,
    by simpa only [volume_same hp,B_skip hp] using ht⟩

end
end Formula


end A262954
