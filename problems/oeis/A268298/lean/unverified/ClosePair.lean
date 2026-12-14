import CloseDouble
open Finset OMA.S_oeis_a268298
namespace A268298

lemma below_thirtytwo {q u b : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u)
    (hb : b=u/32) : 4*mag (2*u*q) b ≤ (2*q).choose (u-1) := by
  have hb3 : 3 ≤ b := by omega
  have hu' : u ≤ 40*b := by omega
  have hP : 2*u*q/b ≤ 12800*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu') (show q ≤ 4*(40*b) by omega)]
  have hc := bin_upper_nat (n:=2*u*q/b) (b:=1) (a:=2^16) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 4 ≤ 2^16) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b),← pow_mul] at h
  have hh := bin_lower_nat (n:=2*q) (b:=1) (k:=u-1) (a:=2) (by omega)
  rw [one_pow,one_mul] at hh
  exact h.trans ((Nat.pow_le_pow_right (by decide) (by omega : 16*b ≤ u-1)).trans hh)
#print axioms below_thirtytwo

theorem close_pair_exclude {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hne : f ≠ x) (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u)
    (hP : 3^(k+1)*M=2*u*q)
    (hzu : |G (3^(k+1)*g) f| = |G (2*q) u|) (hzv : |G (3^(k+1)*y) x| = |G (2*u) q|)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ u/32) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hi : (x,y) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hx,hm.ne'⟩
  have hj : (f,g) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩
  have hij : (x,y) ≠ (f,g) := fun h => hne (Prod.mk.inj h).1.symm
  have hmag : |G (t*g) f| = (↑((2*q).choose (u-1)) : ℤ) := by
    rw [show t=3^(k+1) by rfl,hzu,G_F (by omega) (by omega),F,abs_mul]
    simp
  have h9 : 9*(u/32)^2 ≤ 2*u*q := by nlinarith [Nat.pow_le_pow_left (by omega : 4*(u/32) ≤ u) 2]
  intro he
  have hzero := residual (k:=k) hm h3
  rw [he,sub_self] at hzero
  refine one_tail M.divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) hi hj hij (min_inj (by omega) ht3 h3)
    ?_ (by omega : 0 < u/32) h9 ?_ ?_ ?_ hzero.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change 2*|G (3^(k+1)*y) x| ≤ |G (t*g) f|
    rw [hzv,hmag]
    exact twice_peak_all hu hq hq'
  · change _ ≤ |G (t*g) f|
    rw [hmag]
    exact_mod_cast below_thirtytwo hu hq hq' rfl
  · intro z hz hx' hf'
    have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hb := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=M → z.1=a → z=(a,b) := by
      intro a b hab ha'
      exact Prod.ext ha' (Nat.eq_of_mul_eq_mul_left ha (by rw [heq,ha',hab]))
    have hh := hs z.1 z.2 heq (fun h => hf' (heq' f g hf h)) (fun h => hx' (heq' x y hx h))
    exact ⟨hh,abs_G_small (by omega : 2 < t) ha hb (by rw [← hP,← heq];dsimp [t];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hh 2)).trans h9)⟩
#print axioms close_pair_exclude
