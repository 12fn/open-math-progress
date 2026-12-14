import salvage
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Escape
open Factorial
lemma inert {p a b : ℕ} (hp : p.Prime) (hr : p % 8 = 5) (h : p ∣ a^2+2*b^2) :
    p^2 ∣ a^2+2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at he
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(a:ZMod p)/b,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hb)]
      linear_combination -he
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  rw [hb] at he
  have ha : (a:ZMod p) = 0 := by simpa using he
  exact dvd_add (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp ha) 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hb) 2) _)

lemma exclude {p w n : ℕ} (hp : p.Prime) (hl : 5 < p) (hr : p % 8 = 5)
    (hn : n ≡ w + (5*p-1)/8 [MOD p^2]) (x z : ℕ) : n ≠ w+x^4+tri z := by
  intro e
  have hh : (2*z+1)^2+2*(2*x^2)^2 ≡ 5*p [MOD p^2] := by
    apply Nat.ModEq.add_right_cancel' (8*w)
    have ha : (2*z+1)^2+2*(2*x^2)^2 + 8*w = 8*n+1 := by
      nlinarith only [e,tri_twice z]
    rw [ha]
    exact ((hn.mul_left 8).add_right 1).trans (by
      rw [show 8*(w+(5*p-1)/8)+1 = 5*p+8*w by omega])
  have hd := inert hp hr ((hh.dvd_iff (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))).mpr (dvd_mul_left _ _))
  have hh' := (hh.dvd_iff (dvd_refl _)).mp hd
  exact (Nat.le_of_dvd (by positivity) hh').not_gt (by nlinarith)


theorem avoid_finite (W : Finset ℕ) : ∃ m r : ℕ, 0 < m ∧
    ∀ n, n ≡ r [MOD m] → ∀ w ∈ W, ∀ x z, n ≠ w+x^4+tri z := by
  induction W using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert w W _ ih =>
    obtain ⟨m,r,hm,h⟩ := ih
    obtain ⟨p,hl,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (m+5)
      (by decide : (8:ℕ) ≠ 0) (by decide : Nat.Coprime 5 8)
    have hc : m.Coprime (p^2) :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hm hd).not_gt (by omega))).symm.pow_right _
    obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hc r (w+(5*p-1)/8)
    refine ⟨m*p^2,s,Nat.mul_pos hm (pow_pos hp.pos 2),?_⟩
    intro n hn v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact exclude hp (by omega) hr ((hn.of_dvd (dvd_mul_left _ _)).trans hs')
    · exact h n ((hn.of_dvd (dvd_mul_right _ _)).trans hs) v hv

theorem unbounded_input (Y H B : ℕ) : ∃ n : ℕ, B+H < n ∧
    ∀ i : ℕ, i ≤ H → ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y := by
  let W := ((range (Y+1)) ×ˢ (range (H+1))).image fun v => (v.1^2).totient+v.2
  obtain ⟨m,r,hm,h⟩ := avoid_finite W
  let n := r+(B+H+1)*m
  have hn : n ≡ r [MOD m] := by simp [n,Nat.ModEq,Nat.add_mod]
  have hn' : B+H < n := by
    have := Nat.le_mul_of_pos_right (B+H+1) hm
    unfold n;omega
  refine ⟨n,hn',?_⟩
  intro i hi x y z hz
  by_contra! hy
  have hw : (y^2).totient+i ∈ W :=
    mem_image.mpr ⟨(y,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  have he : x^4+(y^2).totient+tri z=n-i := hz.2.2
  exact h n hn _ hw x z (by omega)


theorem runs (k m r H B : ℕ) (hm : 0 < m) : ∃ n, B+H < n ∧ n ≡ r [MOD m] ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1) := by
  let d := (H+1)*m
  have hd : H < d := Nat.le_mul_of_pos_right _ hm
  let c := B+H+1
  let e (j : ℕ) := r+(c+j)*d
  by_contra! h
  have h' (j : ℕ) : ∃ i ≤ H, a (e j-i)^(4*k+1) ≤ (e j-i)^k := by
    have hj := Nat.le_mul_of_pos_right (c+j) (by omega : 0 < d)
    exact h (e j) (by unfold e;unfold c at *;omega) (by simp [e,d,Nat.ModEq,← mul_assoc,Nat.add_mod])
  choose f hf hf' using h'
  obtain ⟨C,hC⟩ := interval_count k (show (0:ℝ)<1/(2*d) by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*C+(r+c*(d:ℝ))/d)
  have hj : J ≤ #(bad k (e J)) := by
    rw [← card_range J]
    apply card_le_card_of_injOn (fun j => e j-f j)
    · intro j hj
      have := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (mem_range.mp hj) c) (by omega : 0 < d)
      exact mem_filter.mpr ⟨mem_range.mpr (by simp only [e, card_range];omega),hf' j⟩
    · have hsep (i j : ℕ) (hij : i < j) : e i-f i < e j-f j := by
        have hh := Nat.mul_le_mul_right d (show c+i+1 ≤ c+j by omega)
        rw [Nat.succ_mul] at hh
        have := hf j
        unfold e
        omega
      exact (show StrictMono (fun j => e j-f j) from fun _ _ hij => hsep _ _ hij).injective.injOn
  have hh := (Nat.cast_le.mpr hj).trans (hC (e J))
  unfold e at hh
  push_cast at hh
  have hd' : 0 < (d:ℝ) := by positivity
  field_simp at hJ hh
  linarith


theorem large_runs (k Y H B : ℕ) : ∃ n, B+H < n ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1) ∧
      ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y := by
  let W := ((range (Y+1)) ×ˢ (range (H+1))).image fun v => (v.1^2).totient+v.2
  obtain ⟨m,r,hm,h⟩ := avoid_finite W
  obtain ⟨n,hn',hn,hg⟩ := runs k m r H B hm
  refine ⟨n,hn',fun i hi => ⟨hg i hi,?_⟩⟩
  intro x y z hz
  by_contra! hy
  have hw : (y^2).totient+i ∈ W :=
    mem_image.mpr ⟨(y,i),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  have he : x^4+(y^2).totient+tri z=n-i := hz.2.2
  exact h n hn _ hw x z (by omega)
#print axioms large_runs
