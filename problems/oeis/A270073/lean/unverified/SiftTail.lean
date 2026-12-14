import TightCover
namespace FourSquareRefinement.Sieve
open Finset

def siftTail (p s i : ℕ) :=
  (Nat.primesLE (2*p/2^i)).filter fun q => 2*p < q*2^s

lemma siftMem {p s i q : ℕ} :
    q ∈ siftTail p s i ↔ (q*2^i ≤ 2*p ∧ q.Prime) ∧ 2*p < q*2^s := by
  rw [siftTail,mem_filter,Nat.mem_primesLE,Nat.le_div_iff_mul_le (by positivity)]

lemma bandDiff {p s i : ℕ} (hi : i<s) :
    #(bucket p i)+#(siftTail p s (i+1))=#(siftTail p s i) := by
  have hd : Disjoint (bucket p i) (siftTail p s (i+1)) := by
    rw [disjoint_left]
    exact fun q h₁ h₂ => (mem_filter.mp h₁).2.not_ge (siftMem.mp h₂).1.1
  rw [← card_union_of_disjoint hd]
  congr 1
  ext q
  rw [mem_union,siftMem,siftMem,bucket,mem_filter,Nat.mem_primesLE,
    Nat.le_div_iff_mul_le (by positivity)]
  have h₁ := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ i))
  have h₂ := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : 0<2) hi)
  constructor
  · rintro (⟨h,h'⟩|⟨⟨h,h'⟩,hl⟩)
    · exact ⟨h,h'.trans_le h₂⟩
    · exact ⟨⟨h₁.trans h,h'⟩,hl⟩
  · rintro ⟨⟨h,h'⟩,hl⟩
    rcases le_or_gt (q*2^(i+1)) (2*p) with hq|hq
    · exact Or.inr ⟨⟨hq,h'⟩,hl⟩
    · exact Or.inl ⟨⟨h,h'⟩,hq⟩

lemma tailEstimate {p i s : ℕ} (hp : 2^(21*(s+14)) ≤ p) :
    (20*s+294)*#(siftTail p s i)*2^i ≤ 4*p := by
  have hlo (q : ℕ) (h : q ∈ siftTail p s i) : 2^(20*s+294) ≤ q := by
    have hu := (mem_filter.mp h).2
    have hh : (2:ℕ)^(20*s+294)*2^s ≤ 2^(21*(s+14)) := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)
    exact le_of_mul_le_mul_right (hh.trans (by omega)) (by positivity : 0 < (2:ℕ)^s)
  let t := 2*p/2^i
  have hpow : (2:ℕ)^((20*s+294)*#(siftTail p s i)) ≤ 2^(2*t) := by
    calc
      _ = ∏ _ ∈ siftTail p s i, (2:ℕ)^(20*s+294) := by rw [prod_const,pow_mul]
      _ ≤ ∏ q ∈ siftTail p s i, q := prod_le_prod (fun _ _ => Nat.zero_le _) hlo
      _ ≤ ∏ q ∈ Nat.primesLE t, q := prod_le_prod_of_subset_of_one_le
        (filter_subset _ _) (fun _ _ => Nat.zero_le _) (fun _ ht _ => (Nat.mem_primesLE.mp ht).2.one_le)
      _ = primorial t := (primorial_eq_prod_primesLE t).symm
      _ ≤ 4^t := primorial_le_four_pow t
      _ = 2^(2*t) := by rw [pow_mul]; rfl
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  have hu : t*2^i ≤ 2*p := Nat.div_mul_le_self _ _
  exact (Nat.mul_le_mul_right (2^i) hl).trans (by linarith)

end FourSquareRefinement.Sieve
