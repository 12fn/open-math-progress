import R3ae
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}

def line (H m r : ℕ) := {i ∈ range H | i%m=r}

def sieveLine (n H : ℕ) (S : Finset ℕ) (m r : ℕ) :=
  {i ∈ line H m r | ∀ p ∈ S, point n i%p ∉ blocked n p}

theorem line_size (hr : r < m) (hh : m ≤ H) :
    ((line H m r).card:ℚ) ≤ 2 * ((H:ℚ)/m) := by
  have h := filter_class (f:=blocked 0) (S:=∅) (a:=0) (m:=2) (H:=H) hr
  simp [survivors] at h
  have h' : (line H m r).card = len m H r := h
  have hp : 0 < m := by omega
  have he : (1:ℚ) ≤ (H:ℚ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast hh)
  rw [h']
  linarith [(abs_le.mp (len_error (H:=H) (r:=r) hp)).2]

theorem line_class (hp : p.Prime) (ho : p ≠ 2) (hm : p.Coprime m) (hr : r < m)
    (n H : ℕ) (S : Finset ℕ) {a : ℕ} (ha : a < p) :
    ∃ k < p*m, (sieveLine n H S m r).filter (fun i => point n i%p=a) =
      sieveLine n H S (p*m) k := by
  obtain ⟨t,ht,he⟩ := index_residue (a:=phase n) ((Nat.coprime_primes hp Nat.prime_two).mpr ho) ha
  let k := Nat.chineseRemainder hm t r
  have hk : k.val < p*m := Nat.chineseRemainder_lt_mul hm t r hp.ne_zero (by omega)
  refine ⟨k.val,hk,?_⟩
  ext i
  have hv : i%(p*m) = k.val ↔ i ≡ k.val [MOD p*m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hk]
  have hg : k.val%p = t := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht] using k.property.1
  have hh : k.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using k.property.2
  unfold sieveLine line
  rw [mem_filter,mem_filter,mem_filter,mem_filter,mem_filter,show point n i%p=a ↔ i%p=t from he i,hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
  simp only [Nat.ModEq,hg,hh]
  tauto

theorem line_recur (n H m r p : ℕ) (S : Finset ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ sieveLine n H (insert p S) m r, f i =
      (∑ i ∈ sieveLine n H S m r, f i) -
      ∑ a ∈ blocked n p, ∑ i ∈ sieveLine n H S m r with point n i%p = a, f i := by
  have he : sieveLine n H (insert p S) m r =
      (sieveLine n H S m r).filter (fun i => point n i%p ∉ blocked n p) := by
    ext i
    simp only [sieveLine,mem_filter,forall_mem_insert]
    tauto
  rw [he,sum_fiberwise_eq_sum_filter,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not ..


def envelope (A M : ℚ) (Q s : ℕ) (w : ℚ) := A*w + 2*M*w^Q/(Q:ℚ)^s

theorem envelope_step (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w) (s : ℕ) :
    envelope A M Q (s+1) w + u*envelope A M Q s w ≤
      envelope A M Q (s+1) ((1+5*u)*w) := by
  have h₁ : 1 + (Q:ℚ)*u ≤ (1+5*u)^Q := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ 5*u) Q)
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) Q) hu]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*M*w^Q/(Q:ℚ)^(s+1) by positivity)
  have he : u*(2*M*w^Q/(Q:ℚ)^s) = (2*M*w^Q/(Q:ℚ)^(s+1))*((Q:ℚ)*u) := by
    rw [pow_succ]
    field_simp
  unfold envelope
  rw [mul_pow (1+5*u)]
  simp only [div_eq_mul_inv] at he h₂ ⊢
  linarith only [he,h₂,show 0 ≤ A*u*w by positivity]

theorem line_extend (hp : p.Prime) (ho : p ≠ 2) (hm : p.Coprime m) (hr : r < m)
    {X Y : ℚ} (h₁ : |∑ i ∈ sieveLine n H S m r, f i| ≤ H/(m:ℚ)*X)
    (h₂ : ∀ k < p*m, |∑ i ∈ sieveLine n H S (p*m) k, f i| ≤ H/↑(p*m:ℕ)*Y) :
    |∑ i ∈ sieveLine n H (insert p S) m r, f i| ≤
      H/(m:ℚ) * (X + ((blocked n p).card:ℚ)/p*Y) := by
  have he (a : ℕ) (ha : a ∈ blocked n p) :
      |∑ i ∈ sieveLine n H S m r with point n i%p=a, f i| ≤ H/↑(p*m:ℕ)*Y := by
    obtain ⟨k,hk,hw⟩ := line_class hp ho hm hr n H S (mem_range.mp (mem_filter.mp ha).1)
    rw [hw]; exact h₂ k hk
  rw [line_recur]
  apply le_trans (abs_sub ..)
  apply le_trans (add_le_add h₁ ((abs_sum_le_sum_abs ..).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)


def smooth (Z m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ Z ∧ p ≠ 2

def flat (H Z L : ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ Z^L, smooth Z m → ∀ r < m, |∑ i ∈ line H m r, f i| ≤ H/(m:ℚ)*A

theorem line_zero (hn : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (ha : 0 ≤ A) (hr : r < m) (hh : m ≤ H) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤
       H/(m:ℚ)*envelope A M Q 0 (weight (blocked n) S) := by
  have he : (↑(sieveLine n H S m r).card:ℚ) ≤ 2*(H/(m:ℚ)) :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (line_size hr hh)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun i hi => hf i (mem_range.mp
    (mem_filter.mp (mem_filter.mp hi).1).1))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he hn)
  have hw := weight_ge (blocked n) S
  have hw' := zero_le_one.trans hw
  have hi := one_le_pow₀ (n:=Q) hw
  unfold envelope
  rw [pow_zero,div_one]
  have h : 2*M ≤ A*weight (blocked n) S + 2*M*weight (blocked n) S^Q := by
    apply le_add_of_nonneg_of_le (mul_nonneg ha hw')
    exact le_mul_of_one_le_right (by positivity) hi
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by positivity))

theorem line_bound (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hz : 1 < Z) (hh : Z^L ≤ H) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H Z L f A) (n : ℕ) (hs : S ⊆ primesTo Z)
    (hm : smooth Z m) (hc : ∀ p ∈ S, p.Coprime m)
    (ht : m * Z^s ≤ Z^L) (hr : r < m) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤
      H/(m:ℚ)*envelope A M Q s (weight (blocked n) S) := by
  induction S using Finset.induction_on generalizing s r m with
  | empty =>
    have hm' : m ≤ Z^L := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
    have he : sieveLine n H ∅ m r = line H m r := by simp [sieveLine]
    rw [he,weight,prod_empty,envelope,mul_one]
    apply le_trans (hg m hm' hm r hr)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  | @insert p S hp ih =>
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hl,hpr,ho⟩ := mem_primesTo.mp hp'
    have hpm := hc p (mem_insert_self ..)
    have hc' (q : ℕ) (h : q ∈ S) := hc q (mem_insert_of_mem h)
    cases s with
    | zero =>
      rw [pow_zero,mul_one] at ht
      exact line_zero hb hf ha hr (ht.trans hh)
    | succ s =>
      have he : smooth Z (p*m) := by
        intro q hq hd
        rcases hq.dvd_mul.mp hd with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpr).mp h]
          exact ⟨hl,ho⟩
        · exact hm q hq h
      have hu : ∀ q ∈ S, q.Coprime (p*m) := by
        intro q hq
        exact ((Nat.coprime_primes (mem_primesTo.mp (hs' hq)).2.1 hpr).mpr
          (fun h => hp (h ▸ hq))).mul_right (hc' q hq)
      have hv : p*m*Z^s ≤ Z^L := by
        rw [mul_comm p,mul_assoc]
        exact le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hl))
          (by rwa [← pow_succ'])
      have hi := line_extend hpr ho hpm hr (ih hs' hm hc' ht hr)
        (fun k hk => ih hs' he hu hv hk)
      apply hi.trans
      rw [show weight (blocked n) (insert p S) =
          (1+5*(((blocked n p).card:ℚ)/p))*weight (blocked n) S by
            rw [weight,prod_insert hp,weight,mul_div_assoc]]
      exact mul_le_mul_of_nonneg_left
        (envelope_step ha hb hq (by positivity) (zero_le_one.trans (weight_ge ..)) s) (by positivity)


theorem all_weight (n j : ℕ) (hs : S ⊆ primesTo (cutoff j)) :
    weight (blocked n) S ≤ 2^(120*j) := by
  induction j generalizing S with
  | zero =>
    have h : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hl,ht,he⟩ := mem_primesTo.mp (hs hp)
      have := ht.two_le
      norm_num [cutoff] at hl
      omega
    simp [h,weight]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht : T ⊆ S := filter_subset ..
    have hh : T ⊆ primesTo (cutoff j) := by
      intro p hp
      exact mem_primesTo.mpr ⟨(mem_filter.mp hp).2,(mem_primesTo.mp (hs (ht hp))).2⟩
    have hu (p : ℕ) (hp : p ∈ S \ T) :
        Valid (blocked n) p ∧ cutoff j < p ∧ p ≤ (cutoff j)^2 := by
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      obtain ⟨hl,hpr,ho⟩ := mem_primesTo.mp (hs hp)
      rw [← cutoff_succ]
      exact ⟨block_valid hpr ho,lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨hp,h⟩),hl⟩
    have he : weight (blocked n) S =
        weight (blocked n) (S \ T)*weight (blocked n) T := (prod_sdiff ht).symm
    rw [he,Nat.mul_succ,add_comm,pow_add]
    exact mul_le_mul (weight_le (cutoff_le j) hu) (ih hh)
      (zero_le_one.trans (weight_ge ..)) (by positivity)

theorem sieve_flat (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hh : (cutoff j)^L ≤ H) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H (cutoff j) L f A) (n : ℕ) :
    |∑ i ∈ candidates n H (primesTo (cutoff j)), f i| ≤
      H*envelope A M Q L (2^(120*j)) := by
  have hm : smooth (cutoff j) 1 := fun p hp h => (hp.not_dvd_one h).elim
  have ht := line_bound ha hb hq (cutoff_le j) hh hf hg n
    (Subset.refl (primesTo (cutoff j))) hm (fun _ _ => Nat.coprime_one_right _)
    (by rw [one_mul] : 1*(cutoff j)^L ≤ (cutoff j)^L) (by decide : 0 < 1)
  have he : sieveLine n H (primesTo (cutoff j)) 1 0 =
      candidates n H (primesTo (cutoff j)) := by
    have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
    rw [sieveLine,hl]
    rfl
  rw [he,Nat.cast_one,div_one] at ht
  apply ht.trans
  have hw := all_weight n j (Subset.refl (primesTo (cutoff j)))
  have hx := zero_le_one.trans (weight_ge (blocked n) (primesTo (cutoff j)))
  unfold envelope
  gcongr

end
end Bilinear

end A262954
