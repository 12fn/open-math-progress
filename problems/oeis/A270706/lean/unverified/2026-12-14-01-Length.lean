import Direct
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def track (n H B a : ℕ) := survivors n (5*H) (small B) 5 a

lemma track_empty {B : ℕ} (hb : B < 7) (n H a : ℕ) :
    (track n H B a).card = H := by
  have he : small B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,⟨_,hi⟩,h5⟩ := small_spec.mp hp
    omega
  have h : track n H B a = (range (5*H)).filter (fun i => i ≡ a [MOD 5]) := by
    ext i;simp [track,he,mem_survivors,Avoids]
  rw [h,progression_card _ _ _ (by decide)]
  simp

lemma track_full {B H : ℕ} (hb : 7 ≤ B) (hH : B^125 ≤ H) (n a : ℕ) :
    512 ≤ (track n H B a).card := by
  have ht := direct_lower n a hb (Nat.mul_le_mul_left 5 hH)
  have hw : 0 < log B := by linarith [log_large hb]
  have he : 4*log B ≤ (B:ℝ)^2 := by
    have h : (7:ℝ) ≤ B := by exact_mod_cast hb
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (B:ℝ))]
  have h2 : (1024:ℝ)*(4*log B)^40 ≤ H := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 40)
      (by norm_num : (0:ℝ) ≤ 1024)).trans
    have hx : 1024 ≤ B^45 := le_trans (by decide) (Nat.pow_le_pow_left hb 45)

    rw [←pow_mul]
    have hh : 1024*B^80 ≤ H := by
      apply (Nat.mul_le_mul_right _ hx).trans
      rw [←pow_add]
      exact hH
    exact_mod_cast hh
  have h3 : (512:ℝ) ≤ (track n H B a).card := by
    apply le_trans _ ht
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  exact_mod_cast h3

def fits (n H B : ℕ) : Prop :=
  18 ≤ H ∧ (5*H)^4 < n ∧ n ≤ (5*(H+1))^4 ∧ B^125 ≤ H ∧ H < (B+1)^125

lemma set_size {n : ℕ} (hn : 67108864 ≤ n) : ∃ H B, fits n H B := by
  obtain ⟨H,hH,hH'⟩ := pick_level (fun u => (5*u)^4) (n-1) (by simp)
    ⟨n,lt_of_lt_of_le (by omega : n-1 < 5*n) (Nat.le_self_pow (by decide) _)⟩
  change (5*H)^4 ≤ n-1 at hH
  change n-1 < (5*(H+1))^4 at hH'
  have hl : 18 ≤ H := by
    by_contra! hh
    have : (5*(H+1))^4 ≤ (5*18)^4 := by gcongr;omega
    norm_num at this;omega
  obtain ⟨B,hB,hB'⟩ := pick_level (fun u => u^125) H (by simp)
    ⟨H+1,lt_of_lt_of_le (by omega : H < H+1) (Nat.le_self_pow (by decide) _)⟩
  exact ⟨H,B,hl,by omega,by omega,hB,hB'⟩


lemma fits_cap {n H B : ℕ} (h : fits n H B) :
    8*n+1 < (max 7 (B+1))^512 := by
  let z := max 7 (B+1)
  have hz : 7 ≤ z := le_max_left ..
  have hu : 8*n+1 ≤ 5001*(H+1)^4 := by
    have h := h.2.2.1
    rw [mul_pow] at h
    have h1 : 0 < (H+1)^4 := by positivity
    norm_num at h
    omega
  have h2 : H+1 ≤ z^125 := h.2.2.2.2.trans_le (Nat.pow_le_pow_left (le_max_right ..) _)
  apply lt_of_le_of_lt (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)))
  rw [←pow_mul,show 512 = 12+125*4 by decide,pow_add]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hz 12)) (by positivity)

lemma fits_short {n H B : ℕ} (h : fits n H B) (hl : H < 512) :
    8*n+1 < (max 7 (B+1))^32 := by
  have hu := h.2.2.1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 hl) 4)
  have hm := Nat.pow_le_pow_left (le_max_left 7 (B+1)) 32
  apply lt_of_lt_of_le _ hm
  norm_num at hu ⊢
  omega

open Sift (badCount badOrder bad_even)
lemma inert_mass {m b : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, Inert p → b ≤ p) : b^badCount m ≤ m := by
  calc
    _ = ∏ p ∈ m.primeFactors, b^badOrder m p := by rw [badCount,prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ m.primeFactors, p^m.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      unfold badOrder
      split
      · rename_i he
        exact Nat.pow_le_pow_left (h p hp ⟨hp',by unfold chi at he;split_ifs at he;omega⟩) _
      · rw [pow_zero]
        exact pow_pos hp'.pos _
    _ = m := Nat.prod_factorization_pow_eq_self hm.ne'

open OMA.S_oeis_a270706
lemma track_value {n H B a i k : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^k) (hi : i ∈ track n H B a) :
    Even (countAt n i) ∧ countAt n i < k ∧
      (countAt n i = 0 → ∃ v, Represents n v ∧ v.1 = i+1) := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  obtain ⟨hz,hs⟩ := ha i hr
  let m := (shift n (i+1)).toNat
  have hm := positive_window hn.2.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hx' : m ≤ 8*n+1 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  refine ⟨bad_even (by have := shift_mod n (i+1);change m % 8 = 1;omega),?_,?_⟩
  · have hp : (max 7 (B+1))^badCount m ≤ m := by
      apply inert_mass hm'
      intro p hp hp'
      have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
      have h5 : p ≠ 5 := by
        intro e;rw [e] at hd;exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
      exact max_le (by have := hp'.2;omega) (outside hb hz hp' hd)
    exact lt_of_not_ge (fun h => (hx'.trans_lt hu).not_ge
      ((Nat.pow_le_pow_right (by omega : 0 < max 7 (B+1)) h).trans hp))
  · intro h
    apply (pair_or_rep hm hb hz hs).resolve_left
    rintro ⟨p,q,hp,_,_,_,_,hd⟩
    have hd' : (p:ℤ) ∣ (m:ℤ) := he ▸ dvd_trans (dvd_mul_right _ _) hd
    exact (bad_pos hm' hp (by exact_mod_cast hd')).ne' h

end
end A270706.Grid
