import Sift
namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

lemma weight_union {A S : Finset ℕ} (h : Disjoint A S) :
    f.W (A ∪ S) = f.W A * f.W S := prod_union h

lemma start_layer {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
    (ha : ∀ p ∈ A, valid p) (hs : ∀ p ∈ S, valid p) (hd : Disjoint A S)
    (hε : 0 ≤ ε) (h : |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)) :
    |f.diff N M a (A ∪ S)| ≤ (ε+1)*f.F A*((N:ℝ)/M*f.W S) := by
  have h₀ : 0 ≤ (N:ℝ)/M := by positivity
  have h₁ := f.weight_pos ha
  have h₂ := f.weight_pos hs
  have h₃ := f.weight_le A ha
  have h₄ := f.one_le A
  have hle : f.sift N M a (A ∪ S) ⊆ f.sift N M a S := by
    intro i h
    obtain ⟨h,h',h''⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,h',fun p hp => h'' p (mem_union_right A hp)⟩
  have hcard : ((f.sift N M a (A ∪ S)).card:ℝ) ≤ (f.sift N M a S).card :=
    by exact_mod_cast card_le_card hle
  have h₅ : (N:ℝ)/M*(f.W A*f.W S) ≤ N/M*f.W S := by
    rw [show (N:ℝ)/M*(f.W A*f.W S)=f.W A*(N/M*f.W S) by ring]
    exact mul_le_of_le_one_left (by positivity) h₃
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity : 0 ≤ ε+1) h₄) (by positivity))
  rw [diff,f.weight_union hd,abs_le]
  rw [diff,abs_le] at h
  constructor
  · linarith [show 0 ≤ ((f.sift N M a (A ∪ S)).card:ℝ) by positivity,
      show 0 ≤ ε*(N/M*f.W S) by positivity]
  · linarith [show 0 ≤ (N:ℝ)/M*(f.W A*f.W S) by positivity]

def primeTo (M : ℕ) (S : Finset ℕ) := ∀ p ∈ S, M.Coprime p

def Accurate (N B : ℕ) (ε : ℝ) (S : Finset ℕ) := ∀ M a : ℕ, 0 < M → primeTo M S →
  M*B ≤ N → |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)

lemma layer {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, valid p) (hz : 0<Z)
    (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ)
    (A : Finset ℕ) (ha : ∀ p ∈ A, valid p ∧ p ≤ Z) (hd : Disjoint A S)
    (M a : ℕ) (hm : 0<M) (hc : primeTo M (A ∪ S)) (hn : M*(B*Z^k) ≤ N) :
    |f.diff N M a (A ∪ S)| ≤ (ε+(1/2:ℝ)^k)*f.F A*((N:ℝ)/M*f.W S) := by
  induction k generalizing A M a with
  | zero =>
    rw [pow_zero]
    rw [pow_zero,mul_one] at hn
    exact f.start_layer (fun p hp => (ha p hp).1) hs hd hε
      (h M a hm (fun p hp => hc p (mem_union_right _ hp)) hn)
  | succ k ih =>
    induction A using Finset.induction_on with
    | empty =>
      rw [empty_union] at hc ⊢
      have hs' := f.weight_pos hs
      have hB : M*B ≤ N := le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
        (pow_pos (hz) _))) hn
      rw [F,prod_empty,mul_one]
      exact (h M a hm hc hB).trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (1/2:ℝ)^(k+1) by positivity]) (by positivity))
    | @insert p A hp iA =>
      have hp' := ha p (mem_insert_self p _)
      have ha' := fun q (hq : q ∈ A) => ha q (mem_insert_of_mem hq)
      have hd' : Disjoint A S := Disjoint.mono_left (subset_insert _ _) hd
      have hpS := disjoint_left.mp hd (mem_insert_self p A)
      rw [insert_union] at hc ⊢
      have co := hc p (mem_insert_self _ _)
      have hc' : primeTo M (A ∪ S) := fun q hq => hc q (mem_insert_of_mem hq)
      have hcp : primeTo (M*p) (A ∪ S) := by
        intro q hq
        have hne : p≠q := by rintro rfl; simp [hp,hpS] at hq
        have hpr : q.Prime := (mem_union.mp hq).elim (fun hq => (ha' _ hq).1.1) (fun hq => (hs _ hq).1)
        exact (hc' q hq).mul_left ((Nat.coprime_primes hp'.1.1 hpr).mpr hne)
      have hn' : M*p*(B*Z^k) ≤ N := by
        calc
          _ ≤ M*Z*(B*Z^k) := by have := hp'.2;gcongr
          _ = M*(B*Z^(k+1)) := by ring
          _ ≤ _ := hn
      have hpos := hp'.1.1.pos
      have h₁ := iA ha' hd' hc'
      have h₂ := fun r => ih A ha' hd' (M*p) r (by positivity) hcp hn'
      refine (f.expand co (by simp [hp,hpS]) h₁ h₂).trans ?_
      have hs' := f.weight_pos hs
      have hf := f.one_le A
      have hpδ := f.nonneg p
      have he : ((f.bad p).card:ℝ)*((ε+(1/2:ℝ)^k)*f.F A*(N/(↑(M*p):ℝ)*f.W S)) =
          f.δ p*((ε+(1/2:ℝ)^k)*f.F A*(N/M*f.W S)) := by
        rw [δ,Nat.cast_mul];ring
      rw [he,show f.F (insert p A)=(1+2*f.δ p)*f.F A from prod_insert hp,pow_succ]
      have : 0 ≤ f.F A := by linarith
      linarith only [show 0 ≤ f.δ p*ε*f.F A*(N/M*f.W S) by positivity]
end A282161.Brun.Rule
