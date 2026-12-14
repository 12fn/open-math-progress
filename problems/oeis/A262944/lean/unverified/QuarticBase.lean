import Mathlib
namespace OMA.S_oeis_a262944

/-- The condition in the name of A262944 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧
  ∃ k : ℕ, x ^ 4 + y * (y + 1) / 2 + k ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + k * (3 * k - 1) / 2 = n

/-- A262944: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262944
open OMA.S_oeis_a262944

namespace QuarticShift

def LocalNorm (d m : ℕ) : Prop :=
  ∃ c s : ℕ, m = c ^ 2 * s ∧ IsSquare (-(d : ZMod s))

def NormRep (d m : ℕ) : Prop :=
  ∃ a b : ℕ, m = a ^ 2 + d * b ^ 2

lemma smallNorm {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hns : m.sqrt * m.sqrt < m) (h : IsSquare (-(d : ZMod m))) :
    ∃ a b : ℤ, 0 < a ^ 2 + (d : ℤ) * b ^ 2 ∧
      (m : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2 ∧
      a ^ 2 + (d : ℤ) * b ^ 2 < ((d : ℤ) + 1) * m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t, ht⟩ := h
  let f (p : Fin (m.sqrt + 1) × Fin (m.sqrt + 1)) : ZMod m :=
    (p.1.val : ZMod m) - t * p.2.val
  have hc : Fintype.card (ZMod m) <
      Fintype.card (Fin (m.sqrt + 1) × Fin (m.sqrt + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt m
  obtain ⟨⟨i,j⟩, ⟨k,l⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a : ℤ := (i.val : ℤ) - k.val
  let b : ℤ := (j.val : ℤ) - l.val
  have ha : a ^ 2 < (m : ℤ) := by
    have hb : |a| ≤ (m.sqrt : ℤ) := by unfold a; rw [abs_le]; omega
    have hs := mul_self_le_mul_self (abs_nonneg a) hb
    rw [abs_mul_abs_self] at hs
    rw [sq]
    exact hs.trans_lt (by exact_mod_cast hns)
  have hb : b ^ 2 < (m : ℤ) := by
    have hb : |b| ≤ (m.sqrt : ℤ) := by unfold b; rw [abs_le]; omega
    have hs := mul_self_le_mul_self (abs_nonneg b) hb
    rw [abs_mul_abs_self] at hs
    rw [sq]
    exact hs.trans_lt (by exact_mod_cast hns)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have hn : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hz
      apply hne
      unfold a b at hz
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by omega) (sq_pos_of_ne_zero h))
  · have he' : (a : ZMod m) = t * (b : ZMod m) := by
      dsimp [f] at he
      unfold a b
      push_cast
      linear_combination he
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he']
    linear_combination -(b : ZMod m) ^ 2 * ht
  · nlinarith [mul_lt_mul_of_pos_left hb (show (0:ℤ) < d by omega)]

lemma intNorm {d m : ℕ} (a b : ℤ) (he : (m : ℤ) = a^2 + d * b^2) :
    NormRep d m := by
  refine ⟨a.natAbs, b.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]; exact he

lemma normOfRoot {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : IsSquare (-(d : ZMod m))) : NormRep d m := by
  rcases (Nat.sqrt_le m).eq_or_lt with hs | hs
  · exact ⟨m.sqrt, 0, by simpa [sq] using hs.symm⟩
  obtain ⟨a,b,hpos,⟨q,hq⟩,hbound⟩ := smallNorm (by omega) (by omega) hs h
  have hm' : (0:ℤ) < m := by omega
  have hq1 : 0 < q := pos_of_mul_pos_right (hq ▸ hpos) hm'.le
  have hq2 : q < (d:ℤ) + 1 := by
    rw [hq, mul_comm] at hbound
    exact lt_of_mul_lt_mul_right hbound hm'.le
  rcases hd with rfl | rfl
  · norm_num at hq
    rcases show q = 1 ∨ q = 2 by omega with rfl | rfl
    · exact intNorm a b (by norm_num; linarith)
    · have ha : (2:ℤ) ∣ a ^ 2 := by exact ⟨(m:ℤ)-b^2, by linarith⟩
      obtain ⟨c,hc⟩ := (Int.prime_two.dvd_of_dvd_pow ha)
      rw [hc] at hq
      exact intNorm b c (by norm_num; linarith)
  · norm_num at hq
    rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl | rfl | rfl
    · exact intNorm a b (by norm_num; linarith)
    · have h4 : (a : ZMod 4)^2 + 3 * (b : ZMod 4)^2 = 2 := by
        have hh : (a : ZMod 4)^2 + 3 * (b : ZMod 4)^2 = (m : ZMod 4) * 2 := by
          have hz := congrArg (fun z : ℤ => (z : ZMod 4)) hq
          push_cast at hz
          exact hz
        have htwo : (m:ZMod 4) * 2 = 2 := by
          rw [← Nat.cast_ofNat (R := ZMod 4) (n := 2), ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
          change m * 2 % 4 = 2 % 4
          omega
        exact hh.trans htwo
      exact absurd h4 ((show ∀ i j : ZMod 4, i^2 + 3*j^2 ≠ 2 by decide) _ _)
    · have ha : (3:ℤ) ∣ a ^ 2 := by exact ⟨(m:ℤ)-b^2, by linarith⟩
      have hp : Prime (3 : ℤ) := by norm_num
      obtain ⟨c,hc⟩ := hp.dvd_of_dvd_pow ha
      rw [hc] at hq
      exact intNorm b c (by norm_num; linarith)

lemma local_iff_norm {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1) :
    LocalNorm d m ↔ NormRep d m := by
  constructor
  · rintro ⟨c, s, rfl, hr⟩
    have hs : s % 2 = 1 := by
      rw [Nat.mul_mod] at hm
      by_contra hf
      rw [show s % 2 = 0 by omega, mul_zero] at hm
      contradiction
    obtain ⟨a,b,h⟩ := normOfRoot hd hs hr
    exact ⟨c*a,c*b,by rw [h]; ring⟩
  · rintro ⟨a,b,rfl⟩
    have hg : 0 < a.gcd b := by
      by_contra! hf
      obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
      simp at hm
    obtain ⟨g,x,y,_,hc,rfl,rfl⟩ := Nat.exists_coprime' hg
    let s := x^2+d*y^2
    refine ⟨g,s,by dsimp [s]; ring, ?_⟩
    have hy : y.Coprime s := by
      unfold s
      rw [show d*y^2 = d*y*y by ring, Nat.coprime_add_mul_right_right]
      exact (hc.pow_left 2).symm
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ((ZMod.isUnit_iff_coprime y s).mpr hy)
    have hzero : (x : ZMod s)^2 + d * (y : ZMod s)^2 = 0 := by
      simpa only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using ZMod.natCast_self s
    refine ⟨x*u,?_⟩
    linear_combination -u ^ 2 * hzero + d * (y*u+1) * hu

lemma parity2 {r u v : ℕ} (h : 8*r+1 = u^2+2*v^2) :
    u % 2 = 1 ∧ v % 2 = 0 := by
  have hz : (u : ZMod 8)^2 + 2 * (v : ZMod 8)^2 = 1 := by
    have he := congrArg (fun z : ℕ => (z : ZMod 8)) h.symm
    push_cast at he
    simpa only [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add] using he
  have hw : ∀ i j : ZMod 8, i^2+2*j^2=1 → i.val % 2 = 1 ∧ j.val % 2 = 0 := by decide
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (show 2 ∣ 8 by decide)] using hw _ _ hz

lemma squareRep {r : ℕ} (h : LocalNorm 2 (8*r+1)) :
    ∃ y k : ℕ, y*(y+1)/2 + k^2 = r := by
  obtain ⟨u,v,he⟩ := (local_iff_norm (.inl rfl) (by omega)).mp h
  obtain ⟨hu,hv⟩ := parity2 he
  obtain ⟨y, rfl⟩ : ∃ y, u = 2*y+1 := ⟨u/2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, v = 2*k := ⟨v/2, by omega⟩
  refine ⟨y,k,?_⟩
  have hy : 2*r = y*(y+1)+2*k^2 := by linarith
  omega

lemma squareLocal {r : ℕ} (h : ∃ y k : ℕ, y*(y+1)/2 + k^2 = r) :
    LocalNorm 2 (8*r+1) := by
  obtain ⟨y,k,rfl⟩ := h
  apply (local_iff_norm (.inl rfl) (by omega)).mpr
  refine ⟨2*y+1,2*k,?_⟩
  have hy : 2 ∣ y*(y+1) := Nat.even_mul_succ_self y |>.two_dvd
  have h2 := Nat.mul_div_cancel' hy
  linarith

lemma squareP {r x : ℕ} (h : LocalNorm 2 (8*r+1)) (hr : ¬ IsSquare r) :
    ∃ y, P (x^4+r) x y := by
  obtain ⟨y,k,hk⟩ := squareRep h
  refine ⟨y,?_,k,.inl (by omega)⟩
  by_contra! hy
  apply hr
  refine ⟨k,?_⟩
  simpa [Nat.eq_zero_of_le_zero hy,sq] using hk.symm

lemma pentIdentity (k : ℕ) : (6*(k:ℤ)-1)^2 = 24*((k*(3*k-1)/2:ℕ):ℤ)+1 := by
  by_cases hk : k = 0
  · subst k; norm_num
  have he : 2 ∣ k*(3*k-1) := by
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · apply dvd_mul_of_dvd_right
      obtain ⟨t,ht⟩ := h
      exact ⟨3*t+1,by omega⟩
  have h2 := Nat.mul_div_cancel' he
  zify [show 1 ≤ 3*k by omega] at h2 ⊢
  linarith

lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1 := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self y).two_dvd
  zify at h2 ⊢
  linarith

def PentOK (r : ℕ) (u v : ℤ) : Prop :=
  u^2 + 3*v^2 = 4*(6*(r:ℤ)+1) ∧ u % 6 = 5 ∧ -1 ≤ u ∧ 3 ≤ |v|

lemma pentFromOK {r : ℕ} {u v : ℤ} (h : PentOK r u v) :
    ∃ y k : ℕ, 0 < y ∧ (2*(y:ℤ)+1 = |v|) ∧ y*(y+1)/2 + k*(3*k-1)/2 = r := by
  obtain ⟨he,hu,hu',hv⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, u = 6*(k:ℤ)-1 := ⟨((u+1)/6).toNat,by omega⟩
  have ho : v % 2 = 1 := by
    by_contra hf
    obtain ⟨t,rfl⟩ : ∃ t : ℤ, v = 2*t := ⟨v/2, by omega⟩
    have ha : 1 = 4*(6*(r:ℤ)-9*k^2+3*k-3*t^2)+4 := by linarith
    omega
  obtain ⟨y,hy⟩ : ∃ y : ℕ, 2*(y:ℤ)+1 = |v| := by
    refine ⟨v.natAbs/2,?_⟩
    rw [← Int.natCast_natAbs]
    omega
  refine ⟨y,k,by omega,hy,?_⟩
  have ht := triIdentity y
  rw [hy,sq_abs] at ht
  rw [← Int.natCast_inj, Nat.cast_add]
  linarith [pentIdentity k]

lemma orient {r m f : ℕ} (he : 6*r+1 = f*m) (hf : f % 6 = 1)
    (h : LocalNorm 3 m) :
    ∃ a b : ℤ, (m:ℤ) = a^2 + 3*b^2 ∧ 0 ≤ b ∧ a % 3 = 1 ∧ (a+b) % 2 = 1 := by
  have hm : m % 6 = 1 := by
    have hh := congrArg (· % 6) he
    rw [Nat.mul_mod f m, hf, one_mul, Nat.mod_mod] at hh
    omega
  obtain ⟨u,v,hv⟩ := (local_iff_norm (.inr rfl) (by omega)).mp h
  zify at hv
  have hu : (u:ℤ) % 3 ≠ 0 := by
    intro hn
    obtain ⟨w,hw⟩ : ∃ w : ℤ, u = 3*w := ⟨(u:ℤ)/3,by omega⟩
    rw [hw] at hv
    have h3 : (m:ℤ) = 3*(3*w^2+v^2) := by linarith
    omega
  obtain ⟨a,ha,hau⟩ : ∃ a : ℤ, a%3=1 ∧ a^2=(u:ℤ)^2 := by
    by_cases h1 : (u:ℤ) % 3 = 1
    · exact ⟨u,h1,rfl⟩
    · exact ⟨-(u:ℤ),by omega,neg_sq _⟩
  rw [← hau] at hv
  refine ⟨a,v,hv,by omega,ha,?_⟩
  have hp (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
  have := hp a
  have := hp v
  omega

lemma sevenPent {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ u v, PentOK r u v := by
  obtain ⟨a,b,hm,hb,ha,hpar⟩ := orient he (by decide) h
  zify at he
  rcases le_or_gt 3 |a-5*b| with h1|h1
  · by_cases hh : -1 ≤ 5*a+3*b
    · exact ⟨5*a+3*b,a-5*b,by unfold PentOK; refine ⟨by linarith,by omega,hh,h1⟩⟩
    · refine ⟨-a+9*b,3*a+b,by linarith,by omega,by omega, le_trans ?_ (neg_le_abs _)⟩
      omega
  · rw [abs_lt] at h1
    by_cases hh : 0 < b
    · refine ⟨5*a-3*b,a+5*b,?_⟩
      unfold PentOK
      exact ⟨by linarith,by omega,by omega,le_trans (by omega) (le_abs_self _)⟩
    · refine ⟨-a+9*b,3*a+b,?_⟩
      unfold PentOK
      exact ⟨by linarith,by omega,by omega,le_trans (by omega) (le_abs_self _)⟩

lemma sevenP {x r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 m) :
    ∃ y, P (x^4+r) x y := by
  obtain ⟨_,_,hu⟩ := sevenPent he h
  obtain ⟨y,k,hy,_,hk⟩ := pentFromOK hu
  exact ⟨y,hy,k,.inr (by omega)⟩

lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
  apply (Set.finite_Iic (n,n)).subset
  rintro ⟨x,y⟩ ⟨hy,k,hk⟩
  change x ≤ n ∧ y ≤ n
  have hx : x ≤ x^4 := Nat.le_self_pow (by decide) _
  have ht : 2*y ≤ y*(y+1) := by nlinarith
  rcases hk with h|h <;> dsimp at h <;> omega

def Hit (n x : ℕ) : Prop :=
  ∃ r, n = x^4+r ∧ ((LocalNorm 2 (8*r+1) ∧ ¬ IsSquare r) ∨
    ∃ m, 6*r+1 = 7*m ∧ LocalNorm 3 m)

lemma hitP {n x : ℕ} (h : Hit n x) : ∃ y, P n x y := by
  obtain ⟨r,rfl,h⟩ := h
  rcases h with ⟨hs,hr⟩ | ⟨m,he,hp⟩
  · exact squareP hs hr
  · exact sevenP he hp

lemma twoHits {n x z : ℕ} (hne : x ≠ z) (h : Hit n x) (h' : Hit n z) :
    1 < a n := by
  obtain ⟨y,hy⟩ := hitP h
  obtain ⟨w,hw⟩ := hitP h'
  exact (Set.one_lt_ncard_iff (finitePairs n)).mpr
    ⟨(x,y),(z,w),hy,hw,fun he => hne (congrArg Prod.fst he)⟩

lemma normMul {d m n : ℕ} (hm : NormRep d m) (hn : NormRep d n) : NormRep d (m*n) := by
  obtain ⟨x,y,rfl⟩ := hm
  obtain ⟨a,b,rfl⟩ := hn
  apply intNorm ((x:ℤ)*a-d*y*b) ((x:ℤ)*b+y*a)
  push_cast
  ring

lemma normSquare (d c : ℕ) : NormRep d (c^2) :=
  ⟨c,0,by simp⟩

def Bad (d m p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬IsSquare (-(d:ZMod p)) ∧ Odd (m.factorization p)

lemma noBad {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) (p : ℕ) : ¬ Bad d m p := by
  obtain ⟨c,s,rfl,hs⟩ := h
  rintro ⟨hp,hn,ho⟩
  have hnd : ¬p ∣ s := by
    intro hps
    apply hn
    obtain ⟨t,ht⟩ := hs
    refine ⟨ZMod.castHom hps (ZMod p) t,?_⟩
    simpa only [map_neg,map_natCast,map_mul] using congrArg (ZMod.castHom hps (ZMod p)) ht
  have hc := pos_of_mul_pos_left hm (Nat.zero_le _)
  have hsp := pos_of_mul_pos_right hm (Nat.zero_le _)
  rw [Nat.factorization_mul hc.ne' hsp.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd hnd,
    smul_eq_mul,add_zero] at ho
  exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul _)

lemma normOfNoBad {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m % 2 = 1)
    (h : ∀ p, ¬ Bad d m p) : NormRep d m := by
  have hm' : m ≠ 0 := by omega
  have hpow : ∀ p ∈ m.primeFactors, NormRep d (p ^ m.factorization p) := by
    intro p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    rcases Nat.even_or_odd (m.factorization p) with ⟨k,hk⟩ | ho
    · rw [hk,pow_add,← sq]
      exact normSquare _ _
    · have hroot : IsSquare (-(d : ZMod p)) := by
        by_contra hn
        exact h p ⟨hpr,hn,ho⟩
      have hp2 : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with rfl | h2
        · omega
        · exact h2
      obtain ⟨k,hk⟩ := ho
      rw [hk,pow_succ,mul_comm 2,pow_mul]
      exact normMul (normSquare _ _) (normOfRoot hd hp2 hroot)
  have hprod (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
      NormRep d (∏ p ∈ s, p ^ m.factorization p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,0,by simp⟩
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      exact normMul (hpow p (hs (by simp))) (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
  exact (Nat.prod_primeFactors_pow_factorization hm').symm ▸ hprod _ (Finset.Subset.refl _)

lemma bad_dvd {d m p : ℕ} (h : Bad d m p) : p ∣ m := by
  by_contra hn
  have ho := h.2.2
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at ho
  exact Nat.not_odd_zero ho

lemma bad_residue {r p : ℕ} (h : Bad 2 (8*r+1) p) : p % 8 = 5 ∨ p % 8 = 7 := by
  have hp := h.1
  have hd := bad_dvd h
  have hn : p ≠ 2 := by intro he; subst p; omega
  have : Fact p.Prime := ⟨hp⟩
  have hs : ¬ IsSquare (-2 : ZMod p) := by simpa using h.2.1
  rw [ZMod.exists_sq_eq_neg_two_iff hn] at hs
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr hn
  omega

lemma twoBad {r : ℕ} (hn : ¬LocalNorm 2 (8*r+1)) :
    ∃ p q, p ≠ q ∧ Bad 2 (8*r+1) p ∧ Bad 2 (8*r+1) q := by
  obtain ⟨p,hp⟩ : ∃ p, Bad 2 (8*r+1) p := by
    by_contra! hf
    exact hn ((local_iff_norm (.inl rfl) (by omega)).mpr
      (normOfNoBad (.inl rfl) (by omega) hf))
  refine ⟨p,?_⟩
  by_contra! h
  obtain ⟨k,hk⟩ := bad_dvd hp
  have hk2 : k % 2 = 1 := by
    by_contra hf
    have hd : 2 ∣ 8*r+1 := hk ▸ dvd_mul_of_dvd_right (show 2 ∣ k by omega) p
    omega
  have hnb (q : ℕ) : ¬Bad 2 k q := by
    rintro ⟨hq,hs,ho⟩
    have hfa : (8*r+1).factorization q = p.factorization q + k.factorization q := by
      rw [hk, Nat.factorization_mul hp.1.ne_zero (by omega),Finsupp.add_apply]
    by_cases he : p = q
    · subst q
      have hp' := hp.2.2
      rw [hfa,hp.1.factorization_self] at hp'
      exact (Nat.not_even_iff_odd.mpr hp') (Odd.add_odd odd_one ho)
    · apply h q he hp
      refine ⟨hq,hs,?_⟩
      rwa [hfa,Nat.factorization_eq_zero_of_not_dvd
        (show ¬ q ∣ p from mt (Nat.prime_dvd_prime_iff_eq hq hp.1).mp (Ne.symm he)),zero_add]
  obtain ⟨u,v,hu⟩ := normOfNoBad (.inl rfl) hk2 hnb
  have hm : (p : ZMod 8) * ((u:ZMod 8)^2+2*(v:ZMod 8)^2) = 1 := by
    rw [hu] at hk
    have he := congrArg (fun z : ℕ => (z : ZMod 8)) hk.symm
    push_cast at he
    simpa only [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add] using he
  have hh : ∀ t i j : ZMod 8, t*(i^2+2*j^2)=1 → t.val = 1 ∨ t.val = 3 := by decide
  have hh' := hh _ _ _ hm
  rw [ZMod.val_natCast] at hh'
  have := bad_residue hp
  omega

def trial (n p : ℕ) : ℕ := if p ∣ 8*n+1 then 1 else 0

lemma avoids {p n r x : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (he : n = x^4 + r) (ht : x ≡ trial n p [MOD p]) : ¬p ∣ 8*r+1 := by
  intro h
  have hc : 8*n+1 ≡ 8*(trial n p)^4 [MOD p] := by
    calc
      8*n+1 = 8*x^4 + (8*r+1) := by rw [he]; ring
      _ ≡ 8*(trial n p)^4 + 0 [MOD p] :=
        ((ht.pow 4).mul_left 8).add (Nat.modEq_zero_iff_dvd.mpr h)
      _ = _ := add_zero _
  unfold trial at hc
  split_ifs at hc with hn
  · have hd : p ∣ 8 := by simpa using (hc.dvd_iff (dvd_refl p)).mp hn
    have ht' := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht')
  · apply hn
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hc)

lemma avoidSquare (n : ℕ) : ∃ i : ℕ, ∀ x r : ℕ,
    n = x^4+r → x ≡ i [MOD 11] → ¬IsSquare r := by
  have h11 : ∀ t : ZMod 11, ∃ u : ZMod 11, ∀ k : ZMod 11, t ≠ u^4+k*k := by decide
  obtain ⟨u,hu⟩ := h11 n
  refine ⟨u.val,?_⟩
  rintro x r he hx ⟨k,rfl⟩
  have hx' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  rw [ZMod.natCast_zmod_val] at hx'
  apply hu k
  rw [he]
  push_cast
  rw [hx']

def Sifted (s : Finset ℕ) (n x : ℕ) : Prop :=
  ∃ r, n = x^4+r ∧ ¬IsSquare r ∧ ∀ p ∈ s, ¬p ∣ 8*r+1

def period (s : Finset ℕ) := ∏ p ∈ insert 11 s, p

lemma siftClass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    (n : ℕ) : ∃ u < period s, ∀ x : ℕ, x^4 ≤ n → x ≡ u [MOD period s] → Sifted s n x := by
  obtain ⟨i,hi⟩ := avoidSquare n
  let a (p : ℕ) := if p = 11 then i else trial n p
  let t := insert 11 s
  have hp (p) (h : p ∈ t) : Nat.Prime p := by
    rcases Finset.mem_insert.mp h with rfl|h'
    · decide
    · exact (hs p h').1
  have hn (p) (h : p ∈ t) : id p ≠ 0 := (hp p h).ne_zero
  have hco : (↑t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p h q hq hne
    exact (Nat.coprime_primes (hp p h) (hp q hq)).mpr hne
  let u := Nat.chineseRemainderOfFinset a id t hn hco
  refine ⟨u.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hco,?_⟩
  intro x hx hx'
  have hcon (p) (h : p ∈ t) : x ≡ a p [MOD p] := by
    have hd : p ∣ period s := Finset.dvd_prod_of_mem (fun i => i) h
    exact (hx'.of_dvd hd).trans (u.property p h)
  have he : n = x^4 + (n-x^4) := by omega
  refine ⟨n-x^4,he,hi _ _ he ?_,?_⟩
  · simpa [a] using hcon 11 (Finset.mem_insert_self _ _)
  · intro p h
    obtain ⟨hpp,hres⟩ := hs p h
    apply avoids hpp (by omega) he
    simpa only [a,if_neg (show p ≠ 11 by omega)] using hcon p (Finset.mem_insert_of_mem h)

lemma siftMany (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) :
    ∃ x z, x ≠ z ∧ Sifted s n x ∧ Sifted s n z := by
  obtain ⟨u,hu,h⟩ := siftClass s hs n
  have hsum : u + period s ≡ u [MOD period s] := by
    exact Nat.ModEq.add_right_cancel (c := 0) (d := 0) (by rfl) (by simp [Nat.ModEq])
  exact ⟨u,u+period s,by omega,h _ ((Nat.pow_le_pow_left (by omega) 4).trans hn) (by rfl),
    h _ ((Nat.pow_le_pow_left (by omega) 4).trans hn) hsum⟩

def Blocked (s : Finset ℕ) (n x : ℕ) : Prop :=
  ∃ r p q, n = x^4+r ∧ ¬ IsSquare r ∧ p ≠ q ∧ p ∉ s ∧ q ∉ s ∧
    Bad 2 (8*r+1) p ∧ Bad 2 (8*r+1) q

lemma obstruction {s : Finset ℕ} {n x : ℕ} (hs : Sifted s n x) (hf : ¬ Hit n x) :
    Blocked s n x := by
  obtain ⟨r,he,hr,h⟩ := hs
  obtain ⟨p,q,hpq,hp,hq⟩ := twoBad (r := r) (fun hl => hf ⟨r,he,.inl ⟨hl,hr⟩⟩)
  exact ⟨r,p,q,he,hr,hpq,fun hps => h p hps (bad_dvd hp),
    fun hqs => h q hqs (bad_dvd hq),hp,hq⟩

lemma tail_obstruction (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p%8 = 5 ∨ p%8 = 7))
    {n : ℕ} (hn : (2*period s)^4 ≤ n) (hf : a n ≤ 1) :
    ∃ x, Blocked s n x ∧ ¬ Hit n x := by
  obtain ⟨x,z,hxz,hx,hz⟩ := siftMany s hs hn
  by_cases h : Hit n x
  · have h' : ¬ Hit n z := fun h' => (twoHits hxz h h').not_ge hf
    exact ⟨z,obstruction hz h',h'⟩
  · exact ⟨x,obstruction hx h,h⟩

lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1) := by
  apply (Set.one_lt_ncard_iff (finitePairs _)).mpr
  refine ⟨(x,3*y+1),(x,y+4*k),?_,?_,?_⟩
  · refine ⟨by dsimp; omega,3*k,.inl ?_⟩
    dsimp
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have ht := triIdentity (3*y+1)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
    linarith [triIdentity y]
  · refine ⟨by dsimp; omega,(2*(y:ℤ)+1-k).natAbs,.inl ?_⟩
    dsimp
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [Int.natAbs_sq]
    have ht := triIdentity (y+4*k)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith [triIdentity y]
  · simp only [ne_eq,Prod.mk.injEq]
    omega

lemma doubleLocal {x m : ℕ} (hm : 0 < m) (h : LocalNorm 2 (8*m+1)) :
    1 < a (x^4 + 9*m + 1) := by
  obtain ⟨y,k,rfl⟩ := squareRep h
  rw [add_comm (y*(y+1)/2)]
  apply doubleShift
  by_contra! hf
  rw [show y = 0 by omega,show k = 0 by omega] at hm
  contradiction

lemma greedy {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, i ≤ f i) (h : f 0 ≤ n) :
    ∃ i, f i ≤ n ∧ n < f (i+1) := by
  let i := Nat.findGreatest (fun i => f i ≤ n) n
  refine ⟨i,Nat.findGreatest_spec (P := fun i => f i ≤ n) (Nat.zero_le n) h,?_⟩
  by_contra! h'
  exact Nat.findGreatest_is_greatest (P := fun i => f i ≤ n)
    (show i < i+1 by omega) ((hf _).trans h') h'

lemma greedyQuartic {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ x, x^4+10 ≤ n ∧ n < x^4+4*t^12+10 := by
  obtain ⟨x,hx,hx'⟩ := greedy (f := fun x => x^4+10)
    (fun i => (Nat.le_self_pow (by decide : 4 ≠ 0) i).trans (Nat.le_add_right _ _)) hn
  have hxt : x+1 ≤ t^4 := by
    by_contra! hf
    have hs := Nat.pow_le_pow_left (show t^4 ≤ x by omega) 4
    rw [← pow_mul] at hs
    norm_num at hs
    omega
  have hu := Nat.pow_le_pow_left hxt 3
  rw [← pow_mul] at hu
  norm_num at hu
  exact ⟨x,hx,by nlinarith [Nat.zero_le (x^2)]⟩

lemma greedySquare {n t x : ℕ} (ht : 2 ≤ t)
    (hx : x^4+10 ≤ n) (hx' : n < x^4+4*t^12+10) :
    ∃ k, 0 < k ∧ x^4+9*k^2+1 ≤ n ∧ n < x^4+9*k^2+1+9*(2*t^6+1) := by
  obtain ⟨i,hi,hi'⟩ := greedy (f := fun i => x^4+9*(i+1)^2+1)
    (fun i => by nlinarith [Nat.zero_le (x^4)]) (by dsimp; omega : x^4+9*(0+1)^2+1 ≤ n)
  have hk : i+1 ≤ t^6 := by
    by_contra! hf
    have hu := Nat.pow_le_pow_left hf.le 2
    rw [← pow_mul] at hu
    have hv := Nat.pow_le_pow_left ht 12
    norm_num at hu hv
    omega
  exact ⟨i+1,by omega,hi,by linarith⟩

lemma nearDouble {n t : ℕ} (hn : 10 ≤ n) (ht : n ≤ t^16) :
    ∃ m ≤ n, n < m+27*t^3 ∧ 1 < a m := by
  have ht' : 2 ≤ t := by
    by_contra! hf
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 16
    rw [one_pow] at this
    omega
  obtain ⟨x,hx,hx'⟩ := greedyQuartic hn ht
  obtain ⟨k,hk,hk1,hk2⟩ := greedySquare ht' hx hx'
  obtain ⟨y,hy,hy'⟩ := greedy (f := fun y => x^4+9*(k^2+y*(y+1)/2)+1)
    (fun y => by
      have h : 2*y ≤ y*(y+1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) y]
      omega) (by simpa using hk1 : x^4+9*(k^2+0*(0+1)/2)+1 ≤ n)
  have hu : y+1 ≤ 3*t^3 := by
    by_contra! hf
    have hsq := Nat.pow_le_pow_left (show 3*t^3 ≤ y by omega) 2
    rw [mul_pow,← pow_mul] at hsq
    have hv := Nat.pow_le_pow_left ht' 6
    have hl : y^2 ≤ y*(y+1) := by nlinarith
    norm_num at hsq hv
    omega
  have he : (y+1)*(y+1+1) = y*(y+1)+2*(y+1) := by ring
  rw [he] at hy'
  exact ⟨_,hy,by omega,doubleShift x y k (by omega)⟩

lemma inertBoth {p : ℕ} (hp : Nat.Prime p) (hp5 : p % 24 = 5) :
    ¬ IsSquare (-2 : ZMod p) ∧ ¬ IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  · intro hs
    have hneg : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have h3 : IsSquare ((3:ℕ) : ZMod p) := by simpa using hs.mul hneg
    let h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hres := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (show p % 4 = 1 by omega) (show 3 ≠ (2:ℕ) by decide)).mp h3
    obtain ⟨t,ht⟩ := hres
    have he : (p : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    rw [he] at ht
    exact (show ∀ u : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ u*u by decide) _ ht

lemma inertBlocks {p m d : ℕ} (hp : Nat.Prime p) (hn : ¬ IsSquare (-(d:ZMod p)))
    (hdiv : p ∣ m) (he : NormRep d m) : p^2 ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,rfl⟩ := he
  have hsym : legendreSym p (-(d:ℤ)) = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by push_cast; exact hn)
  have hz : (p:ℤ) ∣ (x:ℤ)^2 - (-(d:ℤ)) * (y:ℤ)^2 := by
    rw [neg_mul,sub_neg_eq_add]
    exact_mod_cast hdiv
  obtain ⟨hx,hy⟩ := legendreSym.prime_dvd_of_eq_neg_one hsym hz
  have hx' : p ∣ x := by exact_mod_cast hx
  have hy' : p ∣ y := by exact_mod_cast hy
  exact dvd_add (pow_dvd_pow_of_dvd hx' 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy' 2) _)

lemma pentNorm {y k r : ℕ} (hr : y*(y+1)/2 + k*(3*k-1)/2 = r) :
    NormRep 3 (4*(6*r+1)) := by
  apply intNorm (6*(k:ℤ)-1) (2*(y:ℤ)+1)
  rw [← hr]
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith [pentIdentity k, triIdentity y]

lemma progressionBlock (a m x c : ℕ) (hm : 0 < m) (hc : c = 8 ∨ c = 6) :
    ∃ b l : ℕ, 0 < l ∧ ∀ n : ℕ, n ≡ b [MOD l] → n ≡ a [MOD m] ∧
      ∀ r, n = x^4+r → ¬ NormRep (if c = 8 then 2 else 3) (4*(c*r+1)) := by
  have hu : IsUnit ((5 : ℕ) : ZMod 24) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (m+5)
  have h5 : p % 24 = 5 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hco := (Nat.coprime_of_lt_prime hm.ne' (show m < p by omega) hpr).symm.pow_right 2
  let z := (5*p-1)/c
  have hz : c*z+1 = 5*p := by unfold z; rcases hc with rfl|rfl <;> omega
  let b := Nat.chineseRemainder hco a (x^4+z)
  refine ⟨b.val,m*p^2,mul_pos hm (pow_pos hpr.pos 2),?_⟩
  intro n hn
  refine ⟨(hn.of_dvd (dvd_mul_right _ _)).trans b.property.1,?_⟩
  intro r hr hnorm
  have hr' : r ≡ z [MOD p^2] := by
    have ht := (hn.of_dvd (dvd_mul_left _ _)).trans b.property.2
    rw [hr] at ht
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ht
  have hc' : 4*(c*r+1) ≡ 20*p [MOD p^2] := by
    have ht := (((hr'.mul_left c).add_right 1).mul_left 4)
    rw [hz, show 4*(5*p)=20*p by ring] at ht
    exact ht
  have hs : ¬IsSquare (-((if c = 8 then 2 else 3 : ℕ) : ZMod p)) := by
    rcases hc with rfl|rfl
    · simpa using (inertBoth hpr h5).1
    · simpa using (inertBoth hpr h5).2
  have hd := (hc'.dvd_iff (show p ∣ p^2 by simp [sq])).mpr (dvd_mul_left p 20)
  have h2 := (hc'.dvd_iff (dvd_refl _)).mp (inertBlocks hpr hs hd hnorm)
  rw [sq] at h2
  have h20 : p ∣ 20 := (Nat.dvd_of_mul_dvd_mul_right hpr.pos h2)
  have hp20 := Nat.le_of_dvd (by decide : 0 < 20) h20
  omega

lemma avoidFinite (B : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n : ℕ, n ≡ a [MOD m] → ∀ x < B, ∀ y, ¬P n x y := by
  induction B with
  | zero => exact ⟨0,1,by decide,fun _ _ _ hx => by omega⟩
  | succ B ih =>
    obtain ⟨a,m,hm,h⟩ := ih
    obtain ⟨b,l,hl,hb⟩ := progressionBlock a m B 8 hm (.inl rfl)
    obtain ⟨c,t,ht,hc⟩ := progressionBlock b l B 6 hl (.inr rfl)
    refine ⟨c,t,ht,?_⟩
    intro n hn x hx y
    obtain ⟨hn',h6⟩ := hc n hn
    obtain ⟨hn'',h8⟩ := hb n hn'
    rcases Nat.lt_succ_iff.mp hx |>.eq_or_lt with rfl|hx'
    · rintro ⟨_,k,hk|hk⟩
      · apply h8 (y*(y+1)/2+k^2) (by omega)
        exact normMul (normSquare 2 2)
          ((local_iff_norm (.inl rfl) (by omega)).mp (squareLocal ⟨y,k,rfl⟩))
      · apply h6 (y*(y+1)/2+k*(3*k-1)/2) (by omega)
        exact pentNorm (y := y) (k := k) rfl
    · exact h n hn'' x hx' y

lemma unboundedShift (B L : ℕ) : ∃ n > L, ∀ x < B, ∀ y, ¬P n x y := by
  obtain ⟨a,m,hm,h⟩ := avoidFinite B
  refine ⟨a+(L+1)*m,by nlinarith,h _ ?_⟩
  simp [Nat.ModEq]

namespace Progressions

def R (x k v : ℕ) := x^4+k^2+2*v^2+v

lemma Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m])
    (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
    R x k v ≡ R a b c [MOD m] :=
  (((hx.pow 4).add (hk.pow 2)).add ((hv.pow 2).mul_left 2)).add hv

def Regular (p n x : ℕ) : Prop := 8*((n:ZMod p)-(x:ZMod p)^4)+1 ≠ 0

open Polynomial in
lemma primeStart (p n : ℕ) (hp : p.Prime) :
    ∃ x k v, Regular p n x ∧ R x k v ≡ n [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl|hp2
  · clear this
    refine ⟨0,0,n,?_,?_⟩
    · unfold Regular
      rw [show (8:ZMod 2) = 0 by decide]
      simp
    · simp [Nat.ModEq,R,Nat.add_mod]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := ZMod p),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (hp.mod_two_eq_one_iff_ne_two.mp hp2)
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨x,hx⟩ : ∃ x, Regular p n x := by
    by_cases h0 : Regular p n 0
    · exact ⟨0,h0⟩
    · refine ⟨1,?_⟩
      unfold Regular at *
      simp at h0 ⊢
      intro hf
      apply (pow_ne_zero 3 h2)
      linear_combination h0 - hf
  obtain ⟨k,v,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_quadratic (b := (0 : ZMod p)) (c := 0) one_ne_zero)
    (degree_quadratic (b := 1) (c := (x:ZMod p)^4-n) h2)
    (by rw [ZMod.card]; exact hp2)
  refine ⟨x,k.val,v.val,hx,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold R
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simp at h
  linear_combination h

lemma correction {p n x k v : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (h : R x k v ≡ n [MOD p]) (a : ℤ) :
    ∃ i j : ℕ, (p:ℤ) ∣ a-2*k*i-(4*(v:ℤ)+1)*j := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : (2:ZMod p)*k ≠ 0 ∨ (4:ZMod p)*v+1 ≠ 0 := by
    by_contra! hf
    rw [← ZMod.natCast_eq_natCast_iff] at h
    unfold R at h
    push_cast at h
    apply hr
    rw [← h]
    linear_combination 4*(k:ZMod p)*hf.1 + (4*(v:ZMod p)+1)*hf.2
  rcases hd with hi | hj
  · refine ⟨((a:ZMod p)/(2*k)).val,0,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hi]
    ring
  · refine ⟨0,((a:ZMod p)/(4*v+1)).val,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hj]
    ring

lemma liftOne {p n x k v m : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (hd : p ∣ m) (h : R x k v ≡ n [MOD m]) :
    ∃ u w, R x u w ≡ n [MOD m*p] := by
  obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp h
  obtain ⟨i,j,c,hc⟩ := correction hp hr (h.of_dvd hd) a
  obtain ⟨z,hz⟩ := hd
  refine ⟨k+m*i,v+m*j,Nat.modEq_iff_dvd.mpr ⟨c-z*((i:ℤ)^2+2*(j:ℤ)^2),?_⟩⟩
  unfold R at ha ⊢
  push_cast at ha ⊢
  zify at hz
  linear_combination ha + (m:ℤ)*hc - m*((i:ℤ)^2+2*(j:ℤ)^2)*hz

lemma primePower (p n e : ℕ) (hp : p.Prime) : ∃ x k v, R x k v ≡ n [MOD p^e] := by
  obtain ⟨x,k,v,hr,h⟩ := primeStart p n hp
  have hall (s : ℕ) : ∃ u w, R x u w ≡ n [MOD p^(s+1)] := by
    induction s with
    | zero => exact ⟨k,v,by simpa using h⟩
    | succ s ih =>
      obtain ⟨u,w,hw⟩ := ih
      rw [pow_succ]
      exact liftOne hp hr (dvd_pow_self _ (by omega)) hw
  cases e with
  | zero => exact ⟨0,0,0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ s => exact ⟨x,hall s⟩

lemma allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, R x k v ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => exact primePower p n e hp
  | coprime a b ha hb hab ia ib =>
    obtain ⟨u,v,w,he⟩ := ia (by omega)
    obtain ⟨r,s,t,hf⟩ := ib (by omega)
    obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hab u r
    obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hab v s
    obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hab w t
    exact ⟨x,k,y,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(Rcongr hx hk hy).trans he,(Rcongr hx' hk' hy').trans hf⟩⟩

def rotated (m x k v : ℕ) := x^4+(1+8*m^2)*(k^2+2*v^2+v)+m^2

lemma rotateDouble (m x k v : ℕ) (h : 2*v+1 < 4*m*k) : 1 < a (rotated m x k v) := by
  apply (Set.one_lt_ncard_iff (finitePairs _)).mpr
  refine ⟨(x,4*m*k+2*v),(x,4*m*k-(2*v+1)),?_,?_,?_⟩
  · refine ⟨by dsimp; omega,((k:ℤ)-m*(4*(v:ℤ)+1)).natAbs,.inl ?_⟩
    dsimp [rotated]
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [Int.natAbs_sq]
    have ht := triIdentity (4*m*k+2*v)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith
  · refine ⟨by dsimp;omega,k+m*(4*v+1),.inl ?_⟩
    dsimp [rotated]
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have ht := triIdentity (4*m*k-(2*v+1))
    rw [Nat.cast_sub h.le] at ht
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
    linarith
  · simp only [ne_eq,Prod.mk.injEq]
    omega

lemma rotateMod (m x k v : ℕ) : rotated m x k v ≡ R x k v [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [rotated,R,add_assoc]

lemma rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2*m) (hv : v < m) :
    rotated m x k v < 65*m^4 := by
  have h1 := Nat.pow_lt_pow_left hx (by decide : 4 ≠ 0)
  have h2 := Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)
  have h3 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  have h4 : v ≤ v^2 := Nat.le_self_pow (by decide) _
  have h5 : m^2 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : k^2+2*v^2+v < 7*m^2 := by nlinarith
  have h7 : 1+8*m^2 ≤ 9*m^2 := by omega
  unfold rotated
  nlinarith [Nat.mul_le_mul h7 h6.le]

lemma residueDouble (m n : ℕ) (hm : 0 < m) :
    ∃ N < 65*m^4, N ≡ n [MOD m] ∧ 1 < a N := by
  obtain ⟨x,k,v,h⟩ := allModuli m n hm
  have hx := Nat.mod_lt x hm
  have hk := Nat.mod_lt k hm
  have hv := Nat.mod_lt v hm
  refine ⟨rotated m (x%m) (m+k%m) (v%m),rotatedBound hx (by omega) hv,?_,?_⟩
  · exact (rotateMod ..).trans ((Rcongr (Nat.mod_modEq x m)
      (Nat.add_modEq_left.trans (Nat.mod_modEq k m)) (Nat.mod_modEq v m)).trans h)
  · apply rotateDouble
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m,Nat.zero_le (m*(k%m))]


lemma frequentDouble (m n L : ℕ) (hm : 0 < m) :
    ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N := by
  obtain ⟨x,k,v,h⟩ := allModuli m n hm
  have hv := Nat.mod_lt v hm
  let z := (L+1)*m+x
  have hz : L < z := by unfold z; nlinarith
  have hzm : z ≡ x [MOD m] := by simp [z,Nat.ModEq,Nat.add_mod]
  refine ⟨rotated m z (m+k) (v%m),?_,?_,?_⟩
  · unfold rotated
    have := Nat.le_self_pow (by decide : 4 ≠ 0) z
    omega
  · exact (rotateMod ..).trans ((Rcongr hzm Nat.add_modEq_left (Nat.mod_modEq v m)).trans h)
  · apply rotateDouble
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m,Nat.zero_le (m*k)]

end Progressions

namespace Sieve

open Finset
open scoped BigOperators
noncomputable section

lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hpp := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hco : (p^(n/p)).Coprime (∏ q ∈ s, q^(n/q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hpp (hs' q hq)).mpr
        (show p ≠ q from fun h => hp (h.symm ▸ hq))).pow _ _
    apply hco.mul_dvd_of_dvd_of_dvd _ (ih hs')
    rw [hpp.pow_dvd_iff_le_factorization (Nat.factorial_pos n).ne',
      Nat.factorization_factorial hpp (show Nat.log p n < Nat.log p n + 2 by omega)]
    have ht := single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
    simpa using ht

lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n := by
  have hnat : (∏ p ∈ s, p^(n/p)) ≤ n^n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) (primorialDiv s hs n)).trans (Nat.factorial_le_pow n)
  have hp : 0 < (∏ p ∈ s, p^(n/p)) := prod_pos (fun p h => pow_pos (hs p h).pos _)
  have h := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hnat)
  rw [Nat.cast_prod, Real.log_prod, Nat.cast_pow, Real.log_pow] at h
  · simpa only [Nat.cast_pow,Real.log_pow] using h
  · intro p h
    exact_mod_cast (pow_pos (hs p h).pos (n/p)).ne'

lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128 := by
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hz2 : (0:ℝ) < (z:ℝ)^2 * Real.log z := by positivity
  apply le_of_mul_le_mul_right _ hz2
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 64*((↑(z^2/p):ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hzp,hpz,hw⟩ := hs p h
      have hn : z^2 ≤ 2*(z^2/p)*p := by
        have hh := Nat.lt_mul_div_succ (z^2) hp.pos
        have ha := Nat.le_div_iff_mul_le hp.pos |>.mpr (show 1*p ≤ z^2 by simpa using hpz)
        nlinarith
      have ht : (z:ℝ)^2 ≤ 2*(↑(z^2/p):ℝ)*p := by exact_mod_cast hn
      have hlog := Real.log_le_log (show (0:ℝ) < z by linarith) (Nat.cast_le.mpr hzp.le)
      have hh : w p * (z:ℝ)^2 ≤ 64*(↑(z^2/p):ℝ) := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp.pos)
        nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (z:ℝ))]
      calc
        _ = w p * (z:ℝ)^2 * Real.log z := by ring
        _ ≤ 64*(↑(z^2/p):ℝ)*Real.log p :=
          mul_le_mul hh hlog hl.le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      have h := logSum s (fun p h => (hs p h).1) (z^2)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      linarith

def rate (p : ℕ) : ℝ := if p < 41 then 6 else 4

lemma rate_pos (p : ℕ) : 0 < rate p := by unfold rate;split <;> norm_num

def width (p : ℕ) : ℕ := if p < 41 then 4 else 8
lemma width_le (p : ℕ) : width p ≤ 8 := by unfold width; split <;> decide
lemma width_ge (p : ℕ) : 4 ≤ width p := by unfold width; split <;> decide

def T (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s with z < p, (1+rate p*w p)

def V (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-w p)

def Correct (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ z^2 ∧ 0 ≤ w p ∧ w p*p ≤ width p

lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192 := by
  have hsum := sumWeights (s := s.filter (z < ·)) hz (fun p => rate p * w p) (fun p h => by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨hp,_,h3,_,h4⟩ := hs p h1
    refine ⟨hp,h2,h3,?_⟩
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left h4 (rate_pos p).le)
    unfold rate width; split <;> norm_num)
  calc
    _ ≤ ∏ p ∈ s with z < p, Real.exp (rate p*w p) := by
      apply prod_le_prod
      · intro p h
        have := (hs p (mem_filter.mp h).1).2.2.2.1
        have := rate_pos p
        positivity
      · intro p _
        linarith [Real.add_one_le_exp (rate p*w p)]
    _ ≤ Real.exp 128 := by
      rw [← Real.exp_sum,Real.exp_le_exp]; exact hsum
    _ ≤ 2^192 := by
      rw [show (128:ℝ) = ↑(64:ℕ)*2 by norm_num,Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 2).le
        (show Real.exp 2 ≤ 8 by
          rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
          nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]) 64
      exact h.trans_eq (by norm_num)

lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p) := by
  obtain ⟨_,h,_,hh,hw⟩ := hs p hp
  by_cases hl : p < 41
  · rw [width,if_pos hl] at hw
    rw [rate,if_pos hl]
    have h' : (11:ℝ) ≤ p := by exact_mod_cast h
    norm_num at hw
    constructor <;> nlinarith
  · rw [width,if_neg hl] at hw
    rw [rate,if_neg hl]
    have h' : (41:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
    norm_num at hw
    constructor <;> nlinarith

lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 := (admissible hs hp).1

lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w) := by linarith [mul_le_mul_of_nonneg_left hr hw]

lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s :=
  prod_pos (fun _ hp => by linarith [half hs hp])

lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s := by
  apply prod_pos
  intro p hp
  have := (hs p (mem_filter.mp hp).1).2.2.2.1
  have := rate_pos p
  positivity

lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s := by
  let L := s.filter (z < ·)
  let S := s.filter (· ≤ z)
  have hmain : 1 ≤ T w z s * V w L := by
    unfold T V
    rw [← prod_mul_distrib]
    calc
      _ = ∏ _p ∈ L, (1:ℝ) := by simp
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => by norm_num)
        intro p hp
        have hp' := (mem_filter.mp hp).1
        have hw := (hs p hp').2.2.2.1
        linarith [largeFactor _ _ hw (admissible hs hp').2]
  have he : V w s = V w L * V w S := by
    simpa only [V,L,S,not_lt] using
      (prod_filter_mul_prod_filter_not s (z < ·) (fun p => 1-w p)).symm
  have hS : Correct w z S := fun p hp => hs p (mem_filter.mp hp).1
  rw [he,← mul_assoc]
  exact le_mul_of_one_le_left (vPos hS).le hmain

abbrev Event := ℕ → ℕ → Bool

def rejected (F : Event) (u P : Finset ℕ) : Finset ℕ :=
  u.filter (fun i => ∀ p ∈ P, F p i = true)

def sift (F : Event) (u P : Finset ℕ) : Finset ℕ :=
  u.filter (fun i => ∀ p ∈ P, F p i = false)

def Approx (F : Event) (w : ℕ → ℝ) (u P : Finset ℕ) (X D : ℝ) : Prop :=
  ∀ Q ⊆ P, |((rejected F u Q).card:ℝ) - X*(∏ p ∈ Q, w p)| ≤ D*(∏ p ∈ Q, (p:ℝ)*w p)

lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p)) := by
  intro Q hQ
  have hpQ : p ∉ Q := fun h => hp (hQ h)
  have hh := ha (insert p Q) (insert_subset_insert p hQ)
  have he : rejected F u (insert p Q) = rejected F (u.filter (fun i => F p i)) Q := by
    ext i
    simp [rejected,and_assoc]
  rwa [he,prod_insert hpQ,prod_insert hpQ,← mul_assoc,← mul_assoc] at hh

lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ) := by
  have he : sift F u (insert p P) = (sift F u P).filter (fun i => ¬F p i = true) := by
    ext i
    simp [sift,and_comm,and_left_comm]
  have he' : sift F (u.filter (fun i => F p i)) P = (sift F u P).filter (fun i => F p i) := by
    ext i
    simp [sift,and_assoc,and_comm]
  rw [he,he',eq_sub_iff_add_eq,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

def Estimate (z : ℕ) : Prop :=
  ∀ (F : Event) (w : ℕ → ℝ) (P : Finset ℕ), Correct w z P →
    ∀ (k : ℕ) (u : Finset ℕ) (X D : ℝ), 0 ≤ D → D*((z:ℝ)^2)^(200+k) ≤ X →
      Approx F w u P X D →
      2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w z P*(X*V w P)

lemma estimateTwo : Estimate 2 := by
  intro F w P hP k u X D hD hX ha
  have he : P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,h1,h2,_⟩ := hP p hp
    norm_num at h2
    omega
  subst P
  have hd := ha ∅ (by simp)
  simp [rejected] at hd
  simp [sift,V,T]
  have hl : (2:ℝ)^k ≤ ((↑(2:ℕ) : ℝ)^2)^(200+k) := by
    calc
      _ ≤ (4:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by norm_num; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : 0 ≤ X := le_trans (by positivity) hX
  nlinarith [mul_le_mul hl hd (abs_nonneg _) (by positivity)]

lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P := by
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hm := mul_nonneg hX (vPos hs).le
  have hh : D*((b:ℝ)^2)^(200+(200+2*k)) ≤ X := by
    rw [Nat.cast_pow,← pow_mul] at hx
    rw [← pow_mul]
    rw [show 2*(200+(200+2*k)) = 2*(2*(200+k)) by omega, pow_mul (b:ℝ) 2]
    exact hx
  have hf := ih F w P hs (200+2*k) u X D hd hh ha
  have hl : 2*T w b P ≤ (2:ℝ)^(200+k) := by
    calc
      _ ≤ (2:ℝ)^193 := by linarith [tBound hb hs]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(200+k) by positivity)
  rw [← mul_assoc,← pow_add,show 200+k+k = 200+2*k by omega]
  exact hf.trans (mul_le_mul_of_nonneg_right hl hm)

lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P) := by
  let S := P.filter (· ≤ b^2)
  have hS : Correct w b S := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4,_,h5⟩ := hs p h1
    exact ⟨h3,h4,h2,h5⟩
  have hsub : S ⊆ P := filter_subset _ _
  have ha' : Approx F w u S X D := fun Q hQ => ha Q (hQ.trans hsub)
  have h := estimateSmall hb ih hS hd hx ha'
  rw [pow_zero,one_mul] at h ⊢
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hv := mul_le_mul_of_nonneg_left (compareV hs) hX
  change X*V w S ≤ _ at hv
  have hle : ((sift F u P).card:ℝ) ≤ (sift F u S).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hiu,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiu,fun p hp => hi' p (hsub hp)⟩
  have ht : 1 ≤ T w (b^2) P := by
    unfold T
    calc
      _ = ∏ _p ∈ P.filter (b^2 < ·), (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => by
        exact le_add_of_nonneg_right (mul_nonneg (rate_pos p).le (hs p (mem_filter.mp hp).1).2.2.2.1))
  have hm := mul_nonneg hX (vPos hs).le
  rw [abs_le] at h ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht hm,
      Nat.cast_nonneg (α := ℝ) (sift F u P).card]
  · linarith

lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V)) := by
  have hp : 0 ≤ 2*T*(X*V) := le_trans (by positivity) h1
  have hc : 1+2*w ≤ (1+r*w)*(1-w) := largeFactor _ _ hw hl
  rw [show x-y-X*((1-w)*V) = (x-X*V)-(y-X*w*V) by ring]
  calc
    _ ≤ 2^(k+1)*(|x-X*V|+|y-X*w*V|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (1+2*w)*(2*T*(X*V)) := by rw [pow_succ] at h1 ⊢;linarith
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc hp]

lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2) := by
  intro F w P
  induction P using Finset.induction_on_max with
  | empty =>
    intro _ k u X D hd hx ha
    have h := estimateSmall hb ih (show Correct w b ∅ by simp [Correct]) hd hx ha
    have hX : 0 ≤ X := le_trans (by positivity) hx
    simp only [T,V,filter_empty,prod_empty,mul_one] at h ⊢
    linarith
  | insert p s hmax rec =>
    intro hs k u X D hd hx ha
    have hp : p ∉ s := fun h => lt_irrefl p (hmax p h)
    have hX : 0 ≤ X := le_trans (by positivity) hx
    by_cases hsmall : p ≤ b^2
    · have hh : Correct w b (insert p s) := by
        intro q hq
        obtain ⟨h1,h2,_,h3⟩ := hs q hq
        refine ⟨h1,h2,?_,h3⟩
        rcases mem_insert.mp hq with rfl|h
        · exact hsmall
        · exact (hmax q h).le.trans hsmall
      have h := estimateSmall hb ih hh hd hx ha
      have he : (insert p s).filter (b^2 < ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact (mem_filter.mp hq).2.not_ge (hh q (mem_filter.mp hq).1).2.2.1
      rw [T,he,prod_empty,mul_one]
      linarith [mul_nonneg hX (vPos hh).le]
    cases k with
    | zero => exact estimateStart hb ih hs hd hx ha
    | succ k =>
      have hc : Correct w (b^2) s := fun q h => hs q (mem_insert_of_mem h)
      have has : Approx F w u s X D := fun Q h => ha Q (h.trans (subset_insert _ _))
      obtain ⟨_,_,hpb,hw,_⟩ := hs p (mem_insert_self _ _)
      have h1 := rec hc (k+1) u X D hd hx has
      have hx' : D*(p*w p)*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X*w p := by
        have he : (p:ℝ) ≤ (↑(b^2:ℕ):ℝ)^2 := by exact_mod_cast hpb
        calc
          _ = D*((↑(b^2:ℕ):ℝ)^2)^(200+k)*p*w p := by ring
          _ ≤ D*((↑(b^2:ℕ):ℝ)^2)^(200+k)*((↑(b^2:ℕ):ℝ)^2)*w p := by gcongr
          _ ≤ _ := by rw [mul_assoc D,← pow_succ];exact mul_le_mul_of_nonneg_right hx hw
      have h2 := rec hc k _ _ _ (by positivity) hx' (restrictApprox ha hp)
      have ht : T w (b^2) (insert p s) = (1+rate p*w p)*T w (b^2) s := by
        rw [T,T,filter_insert,if_pos (lt_of_not_ge hsmall),prod_insert]
        simp [hp]
      have hv : V w (insert p s) = (1-w p)*V w s := prod_insert hp
      rw [ht,hv,siftDiff]
      exact combine h1 h2 hw (admissible hs (mem_insert_self _ _)).2

lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b := by
  let f (j : ℕ) := 2^(2^j)
  have hs (j) : f (j+1) = (f j)^2 := by dsimp [f]; rw [pow_succ, pow_mul]
  have hb (j) : 2 ≤ f j ∧ Estimate (f j) := by
    induction j with
    | zero => exact ⟨by decide,estimateTwo⟩
    | succ j ih =>
      rw [hs];exact ⟨ih.1.trans (Nat.le_self_pow (by decide) _),estimateStep ih.1 ih.2⟩
  have he : ∃ j, Z ≤ (f j)^2 := by
    refine ⟨Z,?_⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2^Z)).le).trans
      (Nat.le_self_pow (by decide) _)
  refine ⟨f (Nat.find he),(hb _).1,?_,Nat.find_spec he,(hb _).2⟩
  cases ht : Nat.find he with
  | zero => exact hz
  | succ j =>
    rw [hs]
    exact le_of_not_ge (Nat.find_min he (show j < Nat.find he by omega))

set_option exponentiation.threshold 1024 in
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty := by
  obtain ⟨b,hb,hbz,hzb,he⟩ := ceiling Z hz
  have hc : Correct w b P := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    exact ⟨h1,h2,h3.trans hzb,h4⟩
  have hsize : 1*((b:ℝ)^2)^(200+200) ≤ (X:ℝ) := by
    rw [one_mul,← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left hbz 800).trans hx
  have h := he F w P hc 200 u X 1 (by norm_num) hsize ha
  have hZ : 0 < Z := by omega
  have hX : 0 < (X:ℝ) := by exact_mod_cast (pow_pos hZ 800).trans_le hx
  have hv := mul_pos hX (vPos hc)
  by_contra hf
  rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_pos hv] at h
  have ht := le_of_mul_le_mul_right h hv
  linarith [tBound hb hc]

lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hp' := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ s,q) := Nat.Coprime.prod_right
      (fun q hq => (Nat.coprime_primes hp' (hs' q hq)).mpr
        (fun h => hp (h.symm ▸ hq)))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨h p (mem_insert_self _ _),ih hs' (fun q hq => h q (mem_insert_of_mem hq))⟩

lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1 := by
  let s := (range N).filter (fun x => x ≡ a [MOD m])
  have he (x) (hx : x ∈ s) : m*(x/m)+a%m = x := by
    have h : x%m = a%m := (mem_filter.mp hx).2
    rw [← h,Nat.div_add_mod]
  have h1 : s.card ≤ N/m+1 := by
    rw [← card_range (N/m+1)]
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy hh
      change x/m = y/m at hh
      have htt := he x hx
      rwa [hh,he y hy,eq_comm] at htt
  have h2 : N/m ≤ s.card := by
    rw [← card_range (N/m)]
    apply card_le_card_of_injOn (fun j => m*j+a%m)
    · intro j hj
      have hj' := mem_range.mp hj
      have hle := Nat.mul_le_mul_left m (show j+1 ≤ N/m from hj')
      rw [mul_add,mul_one] at hle
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · dsimp
        have := Nat.mod_lt a hm
        have := Nat.mul_div_le N m
        omega
      · simp [Nat.ModEq,Nat.add_mod]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb1 : (↑(N/m):ℝ) ≤ N/(m:ℝ) := (le_div_iff₀ hm').mpr
    (by exact_mod_cast Nat.div_mul_le_self N m)
  have hb2 : (N:ℝ)/m < (↑(N/m):ℝ)+1 := (div_lt_iff₀ hm').mpr (by
    rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ N hm)
  change |(s.card:ℝ)-N/m| ≤ 1
  rw [abs_le]
  have ha : (s.card:ℝ) ≤ ↑(N/m) + (1:ℝ) := by exact_mod_cast h1
  have hb : (↑(N/m):ℝ) ≤ s.card := by exact_mod_cast h2
  constructor <;> linarith

abbrev Residues := (p : ℕ) → Finset (ZMod p)

def event (A : Residues) (p i : ℕ) : Bool := decide ((i:ZMod p) ∈ A p)
def weight (A : Residues) (p : ℕ) : ℝ := ((A p).card:ℝ) / p

def tuple (Q : Finset ℕ) (i : ℕ) : (p : ℕ) → p ∈ Q → ZMod p :=
  fun p _ => (i:ZMod p)

lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1 := by
  classical
  let r (p : ℕ) := if hp : p ∈ Q then (t p hp).val else 0
  have hn (p) (hp : p ∈ Q) : id p ≠ 0 := (hs p hp).ne_zero
  have hc : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq h => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr h
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r id Q hn hc
  have he (p) (hp : p ∈ Q) : (a:ZMod p) = t p hp := by
    let : NeZero p := ⟨hn p hp⟩
    have hv := (ZMod.natCast_eq_natCast_iff a (r p) p).mpr (ha p hp)
    rwa [show r p = (t p hp).val by simp [r,hp],ZMod.natCast_zmod_val] at hv
  have hm : 0 < ∏ p ∈ Q, p := prod_pos (fun p hp => (hs p hp).pos)
  have hfilter : (range N).filter (fun i => tuple Q i = t) =
      (range N).filter (fun i => i ≡ a [MOD ∏ p ∈ Q, p]) := by
    apply filter_congr
    intro i _
    constructor
    · intro h
      apply combineCongr hs
      intro p hp
      rw [← ZMod.natCast_eq_natCast_iff,he p hp]
      exact congrFun (congrFun h p) hp
    · intro h
      funext p hp
      have h' := h.of_dvd (dvd_prod_of_mem (fun q => q) hp)
      exact ((ZMod.natCast_eq_natCast_iff i a p).mpr h').trans (he p hp)
  rw [hfilter]
  exact residueError N _ a hm

lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1 := by
  classical
  intro Q hQ
  let f := tuple Q
  let T := Q.pi A
  let M : ℝ := ((∏ p ∈ Q, p : ℕ) : ℝ)
  have he : rejected (event A) (range N) Q = (range N).filter (fun i => f i ∈ T) := by
    apply filter_congr
    intro i _
    simp [f,T,tuple,event,mem_pi]
  have hw : (N:ℝ) * (∏ p ∈ Q, weight A p) = ∑ _ ∈ T, (N:ℝ)/M := by
    simp only [weight,prod_div_distrib,sum_const,nsmul_eq_mul,T,card_pi,Nat.cast_prod,M]
    ring
  have hb : (∏ p ∈ Q, (p:ℝ)*weight A p) = ∑ _ ∈ T, (1:ℝ) := by
    simp only [sum_const,nsmul_eq_mul,T,card_pi,Nat.cast_prod,mul_one]
    apply prod_congr rfl
    intro p hp
    have hne : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p (hQ hp)).ne_zero
    exact mul_div_cancel₀ _ hne
  rw [he,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,hw,hb,one_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun t _ => tupleError N Q (fun p hp => hs p (hQ hp)) t))

lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p := by
  have hh (p) (hp : p ∈ P) : Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧
      0 ≤ weight A p ∧ weight A p * p ≤ width p := by
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    refine ⟨h1,h2,h3,by unfold weight;positivity,?_⟩
    rw [weight,div_mul_cancel₀ _ (by exact_mod_cast h1.ne_zero)]
    exact_mod_cast h4
  obtain ⟨i,hi⟩ := positive hz hh hN (approximation A N P (fun p hp => (hs p hp).1))
  simpa only [sift,mem_filter,mem_range,event,decide_eq_false_iff_not] using
    (show ∃ i, i ∈ sift (event A) (range N) P from ⟨i,hi⟩)

open Polynomial

def quarticSet (n a : ℕ) : Residues := fun p =>
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    (((X^4 - C ((8*n+1:ZMod p)/8)).roots).toFinset).image
      (fun x => (x-a)/(385:ZMod p))
  else ∅

lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [quarticSet,dif_pos hp]
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C])))

lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p := by
  let : Fact p.Prime := ⟨hp⟩
  have h8 : (8:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 8), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd (by decide : 0 < 8) h).not_gt (by omega)
  have h385 : (385:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 385),Ne,ZMod.natCast_eq_zero_iff]
    change ¬ p ∣ 5*7*11
    rw [hp.dvd_mul,hp.dvd_mul]
    rintro ((h|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega
  rw [quarticSet,dif_pos hp]
  refine mem_image.mpr ⟨(a:ZMod p)+385*i,?_,?_⟩
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 4) _)]
    rw [Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff h8]
    have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [he]
    push_cast at hr ⊢
    linear_combination -hr
  · rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h385]

lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1 := by
  let P := (range (Z+1)).filter (fun p => p.Prime ∧ 11 < p)
  have hs (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 11 ≤ p ∧ p ≤ Z ∧ (quarticSet n a p).card ≤ width p := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),(quarticCard n a p h2).trans (width_ge p)⟩
  obtain ⟨i,hi,h⟩ := avoidSet (quarticSet n a) hz (le_refl _) hs
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩) (quarticMem hp hl he hd)

def Allowed (A : Residues) (Z : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p

set_option exponentiation.threshold 4096 in
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M := X*V (weight A) P
    M ≤ 2*((sift (event A) u P).card:ℝ) ∧ ((sift (event A) u P).card:ℝ) ≤ 2*M := by
  obtain ⟨b,hb,hbz,hzb,he⟩ := ceiling Z hz
  have hc : Correct (weight A) b P := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    refine ⟨h1,h2,h3.trans hzb,by unfold weight;positivity,?_⟩
    rw [weight,div_mul_cancel₀ _ (by exact_mod_cast h1.ne_zero)]
    exact_mod_cast h4
  have hsize : D*((b:ℝ)^2)^(200+200) ≤ X := by
    rw [← pow_mul]
    apply le_trans _ hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hbz) 800) hd
  have h := he _ _ _ hc 200 u _ _ hd hsize ha
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hv := mul_nonneg hX (vPos hc).le
  have ht := mul_le_mul_of_nonneg_right (tBound hb hc) hv
  have hh : |((sift (event A) u P).card:ℝ)-X*V (weight A) P| ≤ (X*V (weight A) P)/2 := by
    linarith
  rw [abs_le] at hh
  dsimp
  constructor <;> linarith

lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P := by
  let u := range (q*Z^800)
  let w := weight A
  have hqP : q ∉ P := fun h => hl.not_ge (hs q h).2.2.1
  have hp (p : ℕ) (h : p ∈ insert q P) : p.Prime := by
    rcases mem_insert.mp h with rfl|h'
    · exact hq
    · exact (hs p h').1
  have ha := restrictApprox (approximation A (q*Z^800) _ hp) hqP
  have hw : 0 ≤ w q := by unfold w weight; positivity
  have he : 1*((q:ℝ)*w q)*(Z:ℝ)^800 = (↑(q*Z^800):ℝ)*w q := by push_cast;ring
  have hbound := (relative hz hs (by positivity : 0 ≤ 1*((q:ℝ)*w q)) he.le ha).2
  have hsub : (sift (event A) (range (Z^801)) P).filter (fun i => event A q i)
      ⊆ sift (event A) (u.filter (fun i => event A q i)) P := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,h2⟩,h4⟩
    have hle : Z^801 ≤ q*Z^800 := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le
    exact (mem_range.mp h3).trans_le hle
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  apply le_trans hbound
  have hw4 : (q:ℝ)*w q ≤ R := by
    unfold w weight
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne_zero)]
    exact_mod_cast hb
  have h0 : 0 ≤ V w P := by
    apply prod_nonneg
    intro p h
    obtain ⟨h1,h2,_,h4⟩ := hs p h
    have := width_le p
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by exact_mod_cast h1.pos : (0:ℝ)<p)).mpr
    rw [one_mul]
    exact_mod_cast (show (A p).card ≤ p by omega)
  rw [← he]
  change 2*(1*((q:ℝ)*w q)*Z^800*V w P) ≤ _
  calc
    _ ≤ 2*(1*R*(Z:ℝ)^800*V w P) := by gcongr
    _ = _ := by unfold w;ring

lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p := by
  let F := event A
  let s := sift F (range (Z^801)) P
  let b (q : ℕ) := s.filter (fun i => F q i)
  let L := (Z:ℝ)^800 * V (weight A) P
  have hZ : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
  have hv : 0 < V (weight A) P := by
    apply prod_pos
    intro p h
    obtain ⟨h1,h2,_,h4⟩ := hs p h
    have := width_le p
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by exact_mod_cast h1.pos : (0:ℝ)<p)).mpr
    rw [one_mul]
    exact_mod_cast (show (A p).card < p by omega)
  have hL : 0 < L := by unfold L;positivity
  have hx : 1*(Z:ℝ)^800 ≤ ((Z^801:ℕ):ℝ) := by
    rw [one_mul,Nat.cast_pow]; exact pow_le_pow_right₀ hZ.le (by decide)
  have hlow := (relative hz hs zero_le_one hx
    (approximation A _ _ (fun p h => (hs p h).1))).1
  have hc : (Z:ℝ)*L ≤ 2*(s.card:ℝ) := by
    rw [Nat.cast_pow,pow_succ',mul_assoc] at hlow
    exact hlow
  have hbad : ((E.biUnion b).card:ℝ) ≤ E.card * (2*R*L) := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := E) (f := fun q => ((b q).card:ℝ)) (g := fun _ => 2*R*L)
        (fun q h => by
          obtain ⟨hp,hl,h4⟩ := hE q h
          unfold L
          rw [← mul_assoc]
          exact extraCost hz hs hp hl h4))
  have hlt : (E.biUnion b).card < s.card := by
    have hsc : (4:ℝ)*R*E.card < Z := by exact_mod_cast hsize
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith [mul_lt_mul_of_pos_right hsc hL])
  obtain ⟨i,hi,hnb⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
  refine ⟨i,mem_range.mp hi1,?_⟩
  intro p hp hpi
  have hF : F p i := by simpa only [F,event,decide_eq_true_eq] using hpi
  rcases mem_union.mp hp with h|h
  · rw [hi2 p h] at hF
    contradiction
  · exact hnb (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨hi,hF⟩⟩)

lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 := by
  let P := (range (Z+1)).filter (fun p => p.Prime ∧ 11 < p)
  let L := E.filter (fun p => p.Prime ∧ Z < p)
  have hs : Allowed (quarticSet n a) Z P := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),(quarticCard n a p h2).trans (width_ge p)⟩
  have ht (p) (hp : p ∈ L) : Nat.Prime p ∧ Z < p ∧ (quarticSet n a p).card ≤ 4 := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
    exact ⟨h1,h2,quarticCard n a p h1⟩
  have hsize := lt_of_le_of_lt (Nat.mul_le_mul_left 16 (card_filter_le E _ : L.card ≤ E.card)) hE
  obtain ⟨i,hi,h⟩ := avoidMore (R := 4) (by omega) hs ht hsize
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  apply h p _ (quarticMem hp hl he hd)
  apply mem_union.mpr
  by_cases hsmall : p ≤ Z
  · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩)
  · exact .inr (mem_filter.mpr ⟨hZ.resolve_left hsmall,hp,by omega⟩)
end
end Sieve

namespace Waves

noncomputable section
open Finset
open scoped Classical

def Near (α ε : ℝ) := ∃ a : ℤ, |α - a| ≤ ε

lemma closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (he : ∀ h ∈ s, |e h| ≤ ε) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j-e i| * s.card ≤ 5*ε := by
  let f (h : ℕ) := (e h + ε) * (s.card:ℝ) / (5*ε)
  have hL' : (2:ℝ) ≤ s.card := by exact_mod_cast hL
  have hz (h) (hh : h ∈ s) : 0 ≤ f h := by
    have h0 : 0 ≤ e h + ε := by linarith [(abs_le.mp (he h hh)).1]
    unfold f
    positivity
  have hm : Set.MapsTo (fun h => ⌊f h⌋₊) ↑s ↑(range (s.card-1)) := by
    intro h hh
    apply mem_range.mpr
    apply (Nat.floor_lt (hz _ hh)).mpr
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    apply (div_lt_iff₀ (by positivity : 0 < 5*ε)).mpr
    nlinarith [(abs_le.mp (he h hh)).2]
  obtain ⟨i,hi,j,hj,hne,hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range];omega : (range (s.card-1)).card < s.card) hm
  have h1 := Nat.floor_le (hz i hi)
  have h2 := Nat.floor_le (hz j hj)
  have h3 := Nat.lt_floor_add_one (f i)
  have h4 := Nat.lt_floor_add_one (f j)
  rw [hf] at h1 h3
  have hl : |f j - f i| ≤ 1 := by rw [abs_le];constructor <;> linarith
  rw [show f j - f i = (e j-e i)*(s.card:ℝ)/(5*ε) by dsimp [f];ring,
    abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.card),abs_of_pos (by positivity : 0 < 5*ε),
    div_le_iff₀ (by positivity),one_mul] at hl
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,hl⟩
  · exact ⟨j,hj,i,hi,h,by rwa [abs_sub_comm]⟩

lemma firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ Near (q*α) (5*ε/s.card) := by
  choose! k hk using he
  obtain ⟨i,hi,j,hj,hij,h⟩ := closeTwo (fun i => i*α - k i) hε hL hk
  refine ⟨j-i,by omega,by have := mem_range.mp (hs hj);omega,k j-k i,?_⟩
  rw [Nat.cast_sub hij.le,Int.cast_sub,show ((j:ℝ)-i)*α-((k j:ℝ)-k i) =
    (j*α-k j)-(i*α-k i) by ring]
  exact (le_div_iff₀ (by exact_mod_cast (show 0<s.card by omega) : (0:ℝ) < s.card)).mpr h

lemma minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ}
    (ha : |q*α-a| ≤ T)
    (hmin : ∀ m : ℕ, 0 < m → m < q → ¬Near (m*α) T)
    (hij : i<j) (hd : j-i<q) (ht : (q:ℤ)*b-a*i = q*c-a*j) : False := by
  apply hmin (j-i) (by omega) hd
  refine ⟨c-b,?_⟩
  rw [Nat.cast_sub hij.le,Int.cast_sub]
  have ht' := congrArg (fun z : ℤ => (z:ℝ)) ht
  push_cast at ht'
  have he : (q:ℝ) * (((j:ℝ)-i)*α-((c:ℝ)-b)) = ((j:ℝ)-i)*(q*α-a) := by
    linear_combination ht'
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hij' : (0:ℝ) ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have hd' : (j:ℝ)-i ≤ q := by rw [← Nat.cast_sub hij.le];exact_mod_cast hd.le
  apply le_of_mul_le_mul_left _ hq'
  rw [← abs_of_pos hq',← abs_mul,he,abs_mul,abs_of_nonneg hij',abs_of_pos hq']
  exact mul_le_mul hd' ha (abs_nonneg _) hq'.le

lemma integerCount (R : ℝ) (hr : 0 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2*R+1 := by
  have hf := Int.floor_nonneg.mpr hr
  have he : (((Icc (-⌊R⌋) ⌊R⌋).card:ℕ):ℤ) = ⌊R⌋+1 - -⌊R⌋ := by
    rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
  have he' := congrArg (fun z : ℤ => (z:ℝ)) he
  push_cast at he'
  linarith [Int.floor_le R]

lemma concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (hsize : 32*M*ε < s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q*s.card ≤ 8*M ∧ Near (q*α) (5*ε/s.card) := by
  let T := 5*ε/s.card
  have hL' : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have H := firstDenom hs hε hL he
  let q := Nat.find H
  obtain ⟨hq,hqM,a,ha⟩ := Nat.find_spec H
  change 0 < q at hq
  change q ≤ M at hqM
  change |q*α-a| ≤ T at ha
  have hmin (m : ℕ) (hm : 0 < m) (hl : m<q) (ht : Near (m*α) T) : False :=
    Nat.find_min H hl ⟨hm,hl.le.trans hqM,ht⟩
  choose! k hk using he
  let t (h : ℕ) := (q:ℤ)*k h-a*h
  let R := q*ε+1
  have hT : M*T ≤ 1 := by
    rw [show M*T=(M*(5*ε))/s.card by unfold T;ring,div_le_iff₀ hL']
    nlinarith
  have ht (h) (hh : h ∈ s) : |(t h:ℝ)| ≤ R := by
    have hM : (h:ℝ) ≤ M := by exact_mod_cast (mem_range.mp (hs hh)).le
    rw [show (t h:ℝ) = h*(q*α-a) - q*(h*α-k h) by unfold t;push_cast;ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    rw [show R = 1 + q*ε by dsimp [R];ring]
    exact add_le_add ((mul_le_mul hM ha (abs_nonneg _) (by positivity)).trans hT)
      (mul_le_mul_of_nonneg_left (hk h hh) (by positivity))
  have hc : s.card ≤ (Icc (-⌊R⌋) ⌊R⌋).card * (M/q+1) := by
    rw [← card_range (M/q+1),← card_product]
    apply card_le_card_of_injOn (fun h => (t h,h/q))
    · intro h hh
      have hw : |t h| ≤ ⌊R⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact ht h hh)
      refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hw),mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hh)).le)
    · intro i _ j _ h
      have ht' : t i = t j := congrArg Prod.fst h
      have hd : i/q=j/q := congrArg Prod.snd h
      have hi := Nat.lt_mul_div_succ i hq
      have hj := Nat.lt_mul_div_succ j hq
      have h1 := Nat.mul_div_le i q
      have h2 := Nat.mul_div_le j q
      rw [hd,mul_add,mul_one] at hi
      rw [hd] at h1
      rw [mul_add,mul_one] at hj
      rcases lt_trichotomy i j with h|h|h
      · exact (minimalGap ha hmin h (by omega) ht').elim
      · exact h
      · exact (minimalGap ha hmin h (by omega) ht'.symm).elim
  refine ⟨q,hq,?_,⟨a,ha⟩⟩
  have hc' : s.card*q ≤ (Icc (-⌊R⌋) ⌊R⌋).card * (2*M) := by
    apply (Nat.mul_le_mul_right q hc).trans
    rw [mul_assoc,mul_comm (M/q+1),mul_add,mul_one]
    exact Nat.mul_le_mul_left _ (by have := Nat.mul_div_le M q; omega)
  have hl : (s.card:ℝ)*q ≤ (2*R+1)*(2*M) :=
    (show (s.card:ℝ)*q ≤ ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ)*(2*M) by exact_mod_cast hc').trans
      (mul_le_mul_of_nonneg_right (integerCount R (by unfold R;positivity)) (by positivity))
  have hz := mul_le_mul_of_nonneg_right hsize.le (Nat.cast_nonneg (α:=ℝ) q)
  unfold R at hl
  exact_mod_cast (show (q:ℝ)*s.card ≤ 8*M by linarith)

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2*Real.pi*x):ℂ))
def wave (P : ℕ → ℝ) (N : ℕ) := ∑ h ∈ range N, phase (P h)
def delta (P : ℕ → ℝ) (h i : ℕ) := P (i+h)-P i

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma phase_int (a : ℤ) : phase a = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp [Complex.conj_I,map_ofNat]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * starRingEnd ℂ (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma phaseLower (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖ := by
  let t := x - (round x:ℝ)
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : phase t = phase x := by rw [show t = x-round x from rfl,phase_sub,phase_int,map_one,mul_one]
  rw [← he,phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show 2*Real.pi*t/2 = Real.pi*t by ring,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg t))
    (by nlinarith : Real.pi*|t| ≤ Real.pi/2)
  rw [show 2/Real.pi * (Real.pi*|t|) = 2*|t| by field_simp] at h
  change 4*|t| ≤ _
  rcases le_total 0 t with ht0|ht0
  · rw [abs_of_nonneg ht0] at h ⊢
    linarith [le_abs_self (Real.sin (Real.pi*t))]
  · rw [abs_of_nonpos ht0,mul_neg Real.pi,Real.sin_neg] at h
    rw [abs_of_nonpos ht0]
    linarith [neg_le_abs (Real.sin (Real.pi*t))]

lemma linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ i, P i = α*i+β) (N : ℕ) :
    ‖wave P N‖*|α-round α| ≤ 1 := by
  have he (i : ℕ) : phase (P i) = (phase α)^i * phase β := by
    rw [h,phase_add]
    congr 1
    unfold phase
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hw : wave P N = (∑ i ∈ range N, (phase α)^i) * phase β := by
    simp only [wave,he,sum_mul]
  rw [hw,norm_mul,phase_norm,mul_one]
  have hh := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (phase α) N)
  rw [norm_mul] at hh
  have ht := norm_sub_le ((phase α)^N) 1
  rw [norm_pow,phase_norm,one_pow,norm_one] at ht
  linarith [mul_le_mul_of_nonneg_left (phaseLower α)
    (norm_nonneg (∑ i ∈ range N, (phase α)^i))]

lemma triangleSum (P : ℕ → ℝ) (N : ℕ) :
    ‖wave P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N-h)‖ := by
  let f (i j : ℕ) := (phase (P j-P i)).re
  let g (i j : ℕ) := if i≤j then f i j else 0
  have symm (i j : ℕ) : f i j = f j i := by
    dsimp [f]
    rw [← neg_sub,phase_neg,Complex.conj_re]
  have h1 : ‖wave P N‖^2 = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
    have ht := congrArg Complex.re (Complex.mul_conj' (wave P N))
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at ht
    rw [← ht,mul_comm]
    simp only [wave,map_sum,sum_mul,mul_sum,f,phase_sub,Complex.re_sum]
    rw [sum_comm]
    simp only [mul_comm]
  have h2 : (∑ i ∈ range N, ∑ j ∈ range N, g i j) =
      ∑ h ∈ range N, (wave (delta P h) (N-h)).re := by
    have hs (i : ℕ) : (∑ j ∈ range N, g i j) =
        ∑ h ∈ range N, if h+i<N then f i (i+h) else 0 := by
      have he : (range N).filter (fun j => i≤j) = Ico i N := by ext; simp [and_comm]
      have he' : (range N).filter (fun h => h+i<N) = range (N-i) := by
        ext; simp only [mem_filter,mem_range];omega
      dsimp only [g]
      rw [← sum_filter,he,sum_Ico_eq_sum_range,← sum_filter,he']
    simp_rw [hs]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    have he : (range N).filter (fun i => h+i<N) = range (N-h) := by
      ext; simp only [mem_filter,mem_range];omega
    rw [← sum_filter,he,wave,Complex.re_sum]
    rfl
  have h3 : (∑ i ∈ range N, ∑ j ∈ range N, f i j) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, (g i j + g j i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h.le,not_le.mpr h]
    · subst j; simp [g,f,phase]
    · simp [g,h.le,not_le.mpr h,symm j i]
  simp only [sum_add_distrib] at h3
  rw [sum_comm (f := fun i j => g j i),h2] at h3
  rw [h1,two_mul]
  have hl := sum_le_sum (s:=range N) (fun h _ => Complex.re_le_norm (wave (delta P h) (N-h)))
  exact h3.trans (add_le_add hl hl)

def scale (M j : ℕ) : ℝ := (M:ℝ)/2^j
def level (F : ℕ → ℝ) (N M j : ℕ) :=
  (range N).filter fun h => scale M (j+1) ≤ F h

lemma scale_pos {M : ℕ} (hM : 0<M) (i : ℕ) : 0 < scale M i := by
  unfold scale
  positivity

lemma levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0<M) (hf : ∀ h, F h ≤ M) (J : ℕ) :
    ∑ h ∈ range N, F h ≤ N * scale M J +
      ∑ j ∈ range J, (level F N M j).card * scale M j := by
  have h (h : ℕ) : ∀ i, F h ≤ scale M i + ∑ j ∈ range i,
      if scale M (j+1) ≤ F h then scale M j else 0 := by
    intro i
    induction i with
    | zero => simpa [scale] using hf h
    | succ i ih =>
      rw [sum_range_succ]
      split_ifs with hh
      · linarith [scale_pos hM (i+1)]
      · have hp : 0 ≤ ∑ j ∈ range i, if scale M (j+1) ≤ F h then scale M j else 0 :=
          sum_nonneg (fun j _ => by split <;> first | exact (scale_pos hM j).le | exact le_rfl)
        linarith
  apply (sum_le_sum (s:=range N) (fun i _ => h i J)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,level,le_refl]

lemma largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N≤M) (hM : 0<M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
    ∃ i < J, M*2^i ≤ 4*J*K^2*(level F N M i).card := by
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  dsimp only
  have hpos : 0<J := by
    by_contra! hh
    have ha : 1≤K^2 := by exact Nat.one_le_pow _ _ hk
    rw [show J=0 by omega] at hJ
    norm_num at hJ
    omega
  have hf (i : ℕ) : F i ≤ M :=
    (waveBound _ _).trans (by exact_mod_cast ((Nat.sub_le N i).trans hN))
  have hv := levelBound (N:=N) F hM hf J
  have h0 := triangleSum P N
  change ‖wave P N‖^2 ≤ 2 * ∑ i ∈ range N, F i at h0
  have h2 : (M:ℝ)^2 ≤ 2*(K:ℝ)^2 * (∑ i ∈ range N, F i) := by
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow] at h1
    linarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (K:ℝ))]
  have hb : 4*(K:ℝ)^2*(N*scale M J) ≤ M^2 := by
    unfold scale
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h3 : 4*(K:ℝ)^2 ≤ 2^J := by exact_mod_cast hJ
    calc
      _ ≤ (2:ℝ)^J * ((M:ℝ)*M) := by gcongr
      _ = _ := by ring
  by_contra! hh
  have ht : ∑ i ∈ range J, 4*(J:ℝ)*K^2*((level F N M i).card * scale M i)
      < ∑ _i ∈ range J, (M:ℝ)^2 := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hpos.ne')
    intro i hi
    have hi' : 4*(J:ℝ)*K^2*(level F N M i).card < M*2^i := by
      exact_mod_cast hh i (mem_range.mp hi)
    rw [← mul_assoc]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hi' (scale_pos hM i))
    unfold scale
    field_simp
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at ht
  have hsum : 4*(K:ℝ)^2*(∑ i ∈ range J, (level F N M i).card * scale M i) < M^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) J)
    linarith
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (K:ℝ))]

def Arc (α : ℝ) (M d D : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ Near (q*α) (D/(M:ℝ)^d)

lemma Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans ht⟩

lemma quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
    (hp : ∀ i, P i = α*i^2+β*i+γ) (hN : N≤M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (hM : 256*J*K^2<M) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    Arc α M 2 (256*J*K^2) := by
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  obtain ⟨i,hi,hL⟩ := largeLevel hN (by omega) hk hJ h
  let s := level F N M i
  let B := 4*J*K^2
  change M*2^i ≤ B*s.card at hL
  have hb : 0<B := by
    have : 0<J := by omega
    unfold B
    positivity
  have hBM : 64*B<M := by unfold B;linarith
  have hl : 64*2^i<s.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    apply lt_of_lt_of_le _ hL
    rw [← mul_assoc,mul_comm B]
    exact Nat.mul_lt_mul_of_pos_right hBM (by positivity)
  have hm : 0<M := by omega
  let ε := (2:ℝ)^(i+1)/M
  have hs : s ⊆ range M := (filter_subset _ _).trans (range_mono hN)
  have he (j : ℕ) (hj : j ∈ s) : Near (j*(2*α)) ε := by
    have hv : scale M (i+1) ≤ F j := (mem_filter.mp hj).2
    have hd (a) : delta P j a = j*(2*α)*a + (α*j^2+β*j) := by
      rw [delta,hp,hp,Nat.cast_add];ring
    have hw := linearBound hd (N-j)
    refine ⟨round (j*(2*α)),?_⟩
    apply le_of_mul_le_mul_left _ (scale_pos hm (i+1))
    apply (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans
    apply hw.trans
    unfold scale ε
    field_simp
    exact le_rfl
  have hsize : 32*M*ε < s.card := by
    rw [show 32*M*ε = (64:ℝ)*2^i by unfold ε; rw [pow_succ];field_simp;ring]
    exact_mod_cast hl
  obtain ⟨q,hq,hqs,hq'⟩ := concentration hs (by unfold ε;positivity)
    (by have : 1≤2^i := Nat.one_le_pow _ _ (by decide);omega) hsize he
  have hl1 : 0 < s.card := by omega
  have hqB : q ≤ 8*B := by
    apply Nat.le_of_mul_le_mul_right _ hl1
    rw [mul_assoc]
    apply hqs.trans
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_right M (by positivity : 0<2^i)).trans hL
  refine ⟨q*2,by omega,by unfold B at hqB;linarith,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  apply hq'.mono
  have hL' : (M:ℝ)*2^i ≤ B*(s.card:ℝ) := by exact_mod_cast hL
  unfold ε
  rw [pow_succ]
  push_cast
  field_simp
  unfold B at hL'
  push_cast at hL'
  linarith [show (0:ℝ) ≤ J*K^2*s.card by positivity]

def boost (B D : ℕ) := 64*B*D^2

lemma commonDenom {D : ℕ} (hD : 0<D) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ h ∈ s, 0<f h ∧ f h≤D) :
    ∃ q, 0<q ∧ q≤D ∧ s.card ≤ D*(s.filter (fun h => f h=q)).card := by
  let t := Icc 1 D
  let F (y) := (s.filter (fun h => f h=y)).card
  have ht : t.card=D := by rw [Nat.card_Icc];omega
  obtain ⟨q,hq,h⟩ := exists_max_image t F (nonempty_iff_ne_empty.mpr
    (by intro he;rw [he,card_empty] at ht;omega))
  refine ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,?_⟩
  have hcard := card_eq_sum_card_fiberwise (s:=s) (t:=t) (f:=f)
    (fun a ha => mem_Icc.mpr (hf a ha))
  rw [hcard,← ht]
  exact sum_le_card_nsmul t F _ h

lemma liftArc {α : ℝ} {B D M d : ℕ} (hD : 0<D) (hd : 0<d)
    (hM : boost B D < M) {s : Finset ℕ} (hs : s ⊆ range M) (hc : M ≤ B*s.card)
    (ha : ∀ h ∈ s, Arc (h*α) M d D) : Arc α M (d+1) (boost B D) := by
  choose! f hf hf' hg using ha
  obtain ⟨q,hq,hq',hsize⟩ := commonDenom hD s f (fun h hh => ⟨hf h hh,hf' h hh⟩)
  let t := s.filter (fun h => f h=q)
  have ht : M ≤ B*D*t.card := by rw [mul_assoc];exact hc.trans (Nat.mul_le_mul_left _ hsize)
  have htc : 64*D < t.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (B*D))
    exact lt_of_eq_of_lt (by unfold boost;ring : B*D*(64*D)=boost B D) (hM.trans_le ht)
  have hM' : 0<M := by omega
  have he (h : ℕ) (hh : h ∈ t) : Near (h*(q*α)) (D/(M:ℝ)^d) := by
    obtain ⟨hh,he⟩ := mem_filter.mp hh
    rw [← he,mul_left_comm]
    exact hg h hh
  have hl : 32*(M:ℝ)*(D/(M:ℝ)^d) < t.card := by
    have hp : (M:ℝ) ≤ (M:ℝ)^d := by exact_mod_cast Nat.le_self_pow hd.ne' M
    calc
      _ ≤ 32*(M:ℝ)*(D/(M:ℝ)) := by gcongr
      _ = 32*(D:ℝ) := by field_simp
      _ < _ := by exact_mod_cast (show 32*D<t.card by omega)
  obtain ⟨u,hu,hu',hu''⟩ := concentration (s:=t) ((filter_subset _ _).trans hs : t ⊆ range M)
    (by positivity) (by omega) hl he
  refine ⟨u*q,by positivity,?_,?_⟩
  · have hle : u ≤ 8*(B*D) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t.card)
      rw [mul_assoc]
      exact hu'.trans (Nat.mul_le_mul_left _ ht)
    exact (Nat.mul_le_mul hle hq').trans (by unfold boost; nlinarith [Nat.zero_le (B*D^2)])
  · rw [Nat.cast_mul,mul_assoc]
    apply hu''.mono
    have ht' : (M:ℝ) ≤ B*D*(t.card:ℝ) := by exact_mod_cast ht
    have ht0 : 0<t.card := by omega
    unfold boost
    push_cast
    rw [pow_succ (M:ℝ) d]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) D)]

lemma manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N≤M) (hm : 0<M)
    (h : (M:ℝ) ≤ K*‖wave P N‖) :
    ∃ s ⊆ range M, M ≤ 4*K^2*s.card ∧
      ∀ i ∈ s, (M:ℝ) ≤ (↑(4*K^2:ℕ):ℝ)*‖wave (delta P i) (N-i)‖ := by
  let B := 4*K^2
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  let s := (range N).filter (fun i => (M:ℝ) ≤ (B:ℝ)*F i)
  refine ⟨s,(filter_subset _ _).trans (range_mono hN),?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hle : ∑ i ∈ range N, (B:ℝ)*F i ≤ ∑ i ∈ range N,
      ((M:ℝ)+if (M:ℝ) ≤ (B:ℝ)*F i then (B:ℝ)*M else 0) := by
    refine sum_le_sum fun i hi => ?_
    split_ifs with h'
    · have hf : F i ≤ M := (waveBound _ _).trans (by exact_mod_cast ((Nat.sub_le N i).trans hN))
      exact (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg B)).trans (le_add_of_nonneg_left (by positivity))
    · linarith
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul] at hle
  change (B:ℝ)* (∑ i ∈ range N, F i) ≤ (N:ℝ)*M+s.card*((B:ℝ)*M) at hle
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at h2
  have h3 := triangleSum P N
  change ‖wave P N‖^2 ≤ 2 * ∑ i ∈ range N, F i at h3
  have h4 : (M:ℝ) ≤ B*(s.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<M by positivity)
    have hB : (B:ℝ)=4*(K:ℝ)^2 := by unfold B;push_cast;rfl
    rw [hB] at hle ⊢
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (K:ℝ)),
      mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ M by exact_mod_cast hN) (Nat.cast_nonneg (α:=ℝ) M)]
  exact_mod_cast h4

lemma boost_ge {B : ℕ} (hB : 0<B) (D : ℕ) : D ≤ boost B D := by
  unfold boost
  exact (Nat.le_self_pow (by decide : 2≠0) D).trans (Nat.le_mul_of_pos_left _ (by positivity))

def quarticScale (K J : ℕ) : ℕ :=
  let A := 4*K^2
  let B := 4*A^2
  boost A (boost B (256*J*B^2))

lemma quarticInverse {M K J : ℕ} {α : ℝ}
    (hk : 0<K) (hj : 0<J) (hJ : 4*(4*(4*K^2)^2)^2 ≤ 2^J)
    (hM : quarticScale K J < M)
    (h : (M:ℝ) ≤ K*‖wave (fun i => α*i^4) M‖) :
    Arc α M 4 (12*quarticScale K J) := by
  let A := 4*K^2
  let B := 4*A^2
  let D := 256*J*B^2
  let P (i : ℕ) := α*i^4
  have hA : 0<A := by unfold A;positivity
  have hB : 0<B := by unfold B;positivity
  have hD : 0<D := by unfold D;positivity
  have hD' := hD.trans_le (boost_ge hB _)
  have hM' := (boost_ge hA (boost B D)).trans_lt hM
  have hM'' := (boost_ge hB D).trans_lt hM'
  have h0 := hD.trans hM''
  have harc : Arc (12*α) M 4 (quarticScale K J) := by
    obtain ⟨s,hs,hc,ha⟩ := manyDiff (P:=P) le_rfl h0 h
    apply liftArc (B:=A) (d:=3) hD' (by decide) hM hs hc
    intro i hi
    obtain ⟨t,ht,hc',ha'⟩ := manyDiff (K:=A) (Nat.sub_le M i) h0 (ha i hi)
    apply liftArc (B:=B) (d:=2) hD (by decide) hM' ht hc'
    intro j hj'
    let β := 12*α*(i:ℝ)*j*(i+j:ℝ)
    let γ := α*((i+j:ℝ)^4-i^4-j^4)
    have he (k : ℕ) : delta (delta P i) j k =
        (j*(i*(12*α)))*k^2 + β*k+γ := by
      dsimp [delta,P,β,γ]
      push_cast
      ring
    exact quadraticInverse (K:=B) (J:=J) he
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hB hJ hM'' (ha' j hj')
  obtain ⟨q,hq,hq',hh⟩ := harc
  refine ⟨q*12,by omega,by omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact hh.mono (by gcongr;omega)

def freq (W b : ℕ) : ℝ := (b:ℝ)/W

lemma arcPiece {W q D : ℕ} (hq : 0<q) (hD : q≤D) (hW : 8*D<W) :
    ((range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))).card ≤ 38*D := by
  let s := (range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))
  have hW0 : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hs (b) (hb : b ∈ s) : ∃ a : ℤ, |q*freq W b - a| ≤ 8*(D:ℝ)/W :=
    (mem_filter.mp hb).2
  choose! a ha using hs
  let m (b) := ⌊(W:ℝ)*a b/q⌋
  let R := 8*(D:ℝ)/q + 1
  have h1 (b) (hb : b ∈ s) : a b ∈ Icc 0 (q:ℤ) := by
    have hx : 0 ≤ freq W b := by unfold freq;positivity
    have hy : freq W b < 1 := (div_lt_one hW0).mpr (by exact_mod_cast mem_range.mp (mem_filter.mp hb).1)
    have ht : 8*(D:ℝ)/W < 1 := (div_lt_one hW0).mpr (by exact_mod_cast hW)
    obtain ⟨hl,hu⟩ := abs_le.mp (ha b hb)
    have hh : -(1:ℝ) < a b := by linarith [mul_nonneg hq0.le hx]
    have hh' : (a b:ℝ) < q+1 := by linarith [mul_lt_mul_of_pos_left hy hq0]
    have : -(1:ℤ)<a b := by exact_mod_cast hh
    have : a b < (q:ℤ)+1 := by exact_mod_cast hh'
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 (b) (hb : b ∈ s) : (b:ℤ)-m b ∈ Icc (-⌊R⌋) ⌊R⌋ := by
    have hh : |(b:ℝ)-W*a b/q| ≤ 8*(D:ℝ)/q := by
      rw [← mul_div_cancel_left₀ (b:ℝ) hq0.ne',← sub_div,abs_div,abs_of_pos hq0]
      have he : (q:ℝ)*b - W*a b = (q*freq W b - a b)*W := by unfold freq;field_simp
      rw [he,abs_mul,abs_of_pos hW0]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hW0).mp (ha b hb)) hq0.le
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    simp only [Int.cast_abs,Int.cast_sub,Int.cast_natCast,m,R]
    rw [abs_le] at hh ⊢
    constructor <;> linarith [Int.floor_le ((W:ℝ)*a b/q),Int.lt_floor_add_one ((W:ℝ)*a b/q)]
  have hc : s.card ≤ (Icc 0 (q:ℤ)).card * (Icc (-⌊R⌋) ⌊R⌋).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun b => (a b,(b:ℤ)-m b))
    · exact fun b hb => mem_product.mpr ⟨h1 b hb,h2 b hb⟩
    · intro b _ c _ he
      have he1 : a b=a c := congrArg Prod.fst he
      have he2 : (b:ℤ)-m b=(c:ℤ)-m c := congrArg Prod.snd he
      unfold m at he2
      rw [he1] at he2
      omega
  apply hc.trans
  rw [show (Icc 0 (q:ℤ)).card=q+1 by rw [Int.card_Icc];omega]
  have hr : 0 ≤ R := by unfold R; positivity
  have hc' : (↑(q+1:ℕ):ℝ)*((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) ≤ 38*D := by
    calc
      _ ≤ 2*(q:ℝ)*(2*R+1) := mul_le_mul (by exact_mod_cast (show q+1≤2*q by omega))
        (integerCount R hr) (by positivity) (by positivity)
      _ = 32*D+6*(q:ℝ) := by unfold R;field_simp;ring
      _ ≤ _ := by linarith [show (q:ℝ) ≤ D by exact_mod_cast hD]
  exact_mod_cast hc'

lemma arcCount {W M d D : ℕ} (hW : W=8*M^d) :
    ((range W).filter (fun b => Arc (freq W b) M d D)).card ≤ 38*D^2 := by
  by_cases hsmall : W ≤ 8*D
  · exact (card_filter_le _ _).trans (by rw [card_range];nlinarith [Nat.le_self_pow (by decide : 2≠0) D])
  let S (q : ℕ) := (range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))
  have hs : (range W).filter (fun b => Arc (freq W b) M d D) ⊆ (Icc 1 D).biUnion S := by
    intro b hb
    obtain ⟨hb,q,hq,hq',hh⟩ := mem_filter.mp hb
    apply mem_biUnion.mpr
    refine ⟨q,mem_Icc.mpr ⟨hq,hq'⟩,mem_filter.mpr ⟨hb,?_⟩⟩
    rwa [show 8*(D:ℝ)/W = D/(M:ℝ)^d by rw [hW];push_cast;exact mul_div_mul_left _ _ (by norm_num)]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  have h := sum_le_sum (s:=Icc 1 D) (f:=fun q => (S q).card) (g:=fun _ => 38*D)
    (fun q hq => arcPiece (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 (lt_of_not_ge hsmall))
  apply h.trans
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]
  exact le_of_eq (by simp;ring)

def amp (P : ℕ → ℝ) (M : ℕ) : ℝ := ‖wave P M‖/M

lemma amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0<M) : amp P M ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold amp;positivity,(div_le_one (by positivity : (0:ℝ)<M)).mpr (waveBound P M)⟩

lemma amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0<M) (h : 1/(2:ℝ)^j ≤ amp P M) :
    (M:ℝ) ≤ (↑(2^j:ℕ):ℝ)*‖wave P M‖ := by
  rw [amp,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  push_cast; exact h

def rad (j : ℕ) := 2^(200*(j+1))

lemma scaleSmall (j : ℕ) : 12 * quarticScale (2^j) (14+8*j) ≤ rad j := by
  have hJ : 14+8*j ≤ 2^(14+8*j) := Nat.lt_two_pow_self.le
  unfold quarticScale boost rad
  dsimp
  apply le_trans (b:=16*(64*(4*(2^j)^2)*(64*(4*(4*(2^j)^2)^2)*
    (256*2^(14+8*j)*(4*(4*(2^j)^2)^2)^2)^2)^2)) (by gcongr;decide)
  rw [show 16 = 2^4 by decide,show 64 = 2^6 by decide,show 4 = 2^2 by decide,
    show 256 = 2^8 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma qlevel (j : ℕ) : 4*(4*(4*(2^j)^2)^2)^2 ≤ (2:ℕ)^(14+8*j) := by
  rw [show 4 = 2^2 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Xamp (H W b : ℕ) := amp (fun i => freq W b * i^4) H
def Qamp (c l M W b : ℕ) := amp (fun i => c*freq W b*i^2 + l*freq W b*i) M

lemma Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D≤E) :
    Arc α M d E := by
  obtain ⟨q,hq,hu,hh⟩ := h
  exact ⟨q,hq,hu.trans hle,hh.mono (by gcongr)⟩

lemma quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1/(2:ℝ)^j ≤ Xamp H W b) :
    Arc (freq W b) H 4 (rad j) := by
  have hD := scaleSmall j
  have hM : quarticScale (2^j) (14+8*j) < H := by omega
  exact (quarticInverse (by positivity) (by omega) (qlevel j) hM
    (amp_big (by omega) h)).increase hD

lemma quarticCount {H W : ℕ} (hW : W=8*H^4) (j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b)).card ≤ 2^(1000*(j+1)) := by
  by_cases hH : rad j < H
  · have hs : (range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b) ⊆
        (range W).filter (fun b => Arc (freq W b) H 4 (rad j)) :=
      fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,quarticArc hH (mem_filter.mp hb).2⟩
    apply ((card_le_card hs).trans (arcCount hW)).trans
    apply le_trans (Nat.mul_le_mul_right _ (by decide : 38 ≤ 2^6))
    rw [rad,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (card_filter_le _ _).trans
    rw [card_range,hW,show 8 = 2^3 by decide]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_gt hH) 4))
    rw [rad,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def qrad (j : ℕ) := 256*(2*(j+1))*(2^j)^2

lemma quadraticArc {c l M W b j : ℕ} (hc : 1≤c) (hc' : c≤2) (hM : qrad j < M)
    (h : 1/(2:ℝ)^j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2*qrad j) := by
  have hJ : 4*(2^j)^2 ≤ (2:ℕ)^(2*(j+1)) := by
    rw [show 4=2^2 by decide,← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : Arc (c*freq W b) M 2 (qrad j) := by
    apply quadraticInverse (P:=fun i => c*freq W b*i^2 + l*freq W b*i)
      (β:=l*freq W b) (γ:=0) (fun _ => by ring) le_rfl (by positivity) hJ hM
    exact amp_big (by omega) h
  obtain ⟨q,hq,hu,hh⟩ := ha
  refine ⟨q*c,by positivity,(Nat.mul_le_mul hu hc').trans_eq (mul_comm _ _),?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact hh.mono (by gcongr;omega)

lemma quadraticCount {M W c : ℕ} (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2) (l j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      2^26*(j+1)^2*(2^j)^4 := by
  have hb : ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      38*(2*qrad j)^2 := by
    by_cases hM : qrad j < M
    · apply le_trans _ (arcCount hW)
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,quadraticArc hc hc' hM (mem_filter.mp hb).2⟩
    · apply (card_filter_le _ _).trans
      rw [card_range,hW]
      gcongr <;> omega
  apply hb.trans
  calc
    _ = 39845888*(j+1)^2*(2^j)^4 := by unfold qrad;ring
    _ ≤ _ := by gcongr;decide

lemma layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1)
    (J m : ℕ) : ∑ b ∈ s, (F b)^m ≤ s.card*(1/(2:ℝ)^J)^m +
      ∑ i ∈ range J, ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ F b)).card:ℝ)*(1/(2:ℝ)^i)^m := by
  have h (b : ℕ) (hb : b ∈ s) : ∀ i, (F b)^m ≤ (1/(2:ℝ)^i)^m +
      ∑ j ∈ range i, if 1/(2:ℝ)^(j+1) ≤ F b then (1/(2:ℝ)^j)^m else 0 := by
    intro i
    induction i with
    | zero => simpa using pow_le_one₀ (hF b hb).1 (hF b hb).2 (n:=m)
    | succ i ih =>
      rw [sum_range_succ]
      split_ifs with hh
      · linarith [show 0 ≤ (1/(2:ℝ)^(i+1))^m by positivity]
      · have hp : 0 ≤ ∑ j ∈ range i, if 1/(2:ℝ)^(j+1) ≤ F b then (1/(2:ℝ)^j)^m else 0 :=
          sum_nonneg (fun j _ => by split <;> positivity)
        rw [add_zero]
        exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (hF b hb).1 (le_of_not_ge hh) _) hp
  apply (sum_le_sum (s:=s) (fun b hb => h b hb J)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,le_refl]

lemma fourthCancel {i J : ℕ} (hi : (i:ℝ)+1 ≤ J) :
    (↑(2^26*(i+1+1)^2*(2^(i+1))^4:ℕ):ℝ)*(1/(2:ℝ)^i)^4 ≤
      2^30*((J:ℝ)+1)^2 := by
  push_cast
  rw [pow_succ (2:ℝ) i]
  have h : (67108864:ℝ)*(i+1+1:ℝ)^2*(2^i*2)^4*(1/2^i)^4 =
      2^30*(i+1+1:ℝ)^2 := by field_simp; ring
  rw [h]
  have hx : (i:ℝ)+1+1 ≤ (J:ℝ)+1 := add_le_add hi le_rfl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) (by positivity)

lemma fourConst (x : ℝ) (hx : 0≤x) :
    1+250*(x+1)*(2^30*(250*(x+1)+1)^2) ≤ 2^56*(x+1)^3 := by
  linarith [sq_nonneg x,pow_nonneg hx 3]

lemma massConst {x t : ℝ} (y z : ℝ) (h1 : 0≤x) (h : x≤t) :
    x^2*y^2*z^2 ≤ t^2*(y^4+z^4) := by
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ h1 h _) (by
    linarith [sq_nonneg (y^2-z^2),sq_nonneg (y^2),sq_nonneg (z^2)]) (by positivity) (by positivity)

set_option maxRecDepth 4096 in
lemma fourthSmall {M W c : ℕ} (hM : 0<M) (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2)
    (l j : ℕ) {s : Finset ℕ} (hs : s ⊆ range W) (hs' : s.card ≤ 2^(1000*(j+1))) :
    ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ (2:ℝ)^56 * (j+1:ℝ)^3 := by
  let J := 250*(j+1)
  apply (layerMajor (Qamp c l M W) (fun i _ => amp_mem _ hM) J 4).trans
  have h1 : (s.card:ℝ)*(1/(2:ℝ)^J)^4 ≤ 1 := by
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    rw [show J*4 = 1000*(j+1) by dsimp [J];omega]
    exact_mod_cast hs'
  have h2 (i : ℕ) (hi : i ∈ range J) :
      ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ Qamp c l M W b)).card:ℝ)*(1/(2:ℝ)^i)^4 ≤
        2^30*((J:ℝ)+1)^2 := by
    have hi' : (i:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hi
    have hx := (card_le_card (filter_subset_filter (fun b => 1/(2:ℝ)^(i+1) ≤ Qamp c l M W b) hs)).trans
      (quadraticCount hW hc hc' l (i+1))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
    exact fourthCancel (J:=J) hi'
  apply (add_le_add h1 (sum_le_sum h2)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold J
  push_cast
  exact fourConst j (Nat.cast_nonneg _)

lemma polyScale (j : ℕ) : ((j:ℝ)+1+1)^3 ≤ 32*2^j := by
  by_cases h : j < 3
  · interval_cases j <;> norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  clear h
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [← add_assoc,pow_succ (2:ℝ) (3+k)]
    push_cast at ih ⊢
    linarith [show 0≤(k:ℝ)^3 by positivity,sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]

def mass (H W b : ℕ) := Xamp H W b ^ 2 * Qamp 1 0 (H^2) W b ^ 2 * Qamp 2 1 (H^2) W b ^ 2

lemma massNonneg (H W b : ℕ) : 0 ≤ mass H W b := by unfold mass; positivity

set_option maxRecDepth 4096 in
lemma massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0<H) (hW : W=8*H^4)
    (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j)
    (hl : ∀ b ∈ s, 1/(2:ℝ)^(j+1) ≤ Xamp H W b) :
    ∑ b ∈ s, mass H W b ≤ 2^62/2^j := by
  have hc : s.card ≤ 2^(1000*(j+1+1)) := by
    apply le_trans _ (quarticCount hW (j+1))
    exact card_le_card (fun b hb => mem_filter.mpr ⟨hs hb,hl b hb⟩)
  have hm : 0<H^2 := by positivity
  have hW' : W=8*(H^2)^2 := by rw [← pow_mul];exact hW
  have hy := fourthSmall hm hW' (c:=1) (by decide) (by decide) 0 (j+1) hs hc
  have hz := fourthSmall hm hW' (c:=2) (by decide) (by decide) 1 (j+1) hs hc
  let Y := Qamp 1 0 (H^2) W
  let Z := Qamp 2 1 (H^2) W
  have hp (b) (hb : b ∈ s) : mass H W b ≤ (1/(2:ℝ)^j)^2*(Y b ^4+Z b ^4) := by
    have h := hx b hb
    have h1 : 0 ≤ Xamp H W b := (amp_mem _ hH).1
    exact massConst (Y b) (Z b) h1 h
  apply (sum_le_sum hp).trans
  rw [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add hy hz) (by positivity)).trans
  push_cast
  field_simp
  linarith [polyScale j]

lemma massLe {H W b : ℕ} (hH : 0<H) : mass H W b ≤ Xamp H W b ^ 2 := by
  have h0 := pow_pos hH 2
  have hy : Qamp 1 0 (H^2) W b ∈ Set.Icc (0:ℝ) 1 := amp_mem _ h0
  have hz : Qamp 2 1 (H^2) W b ∈ Set.Icc (0:ℝ) 1 := amp_mem _ h0
  unfold mass
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.1 hz.2)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hy.1 hy.2))

lemma massTail {H W : ℕ} (hH : 0<H) (hW : W=8*H^4)
    (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j) :
    ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j := by
  suffices he : ∀ t j : ℕ, W≤2^(j+t) → ∀ s ⊆ range W, (∀ b ∈ s, Xamp H W b ≤ 1/2^j) →
      ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j from
    he W j ((Nat.lt_two_pow_self (n:=W)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))) s hs hx
  intro t
  induction t with
  | zero =>
    intro j hj s hs hx
    have hc : (s.card:ℝ) ≤ (2:ℝ)^j := by
      exact_mod_cast (card_le_card hs).trans ((card_range W).le.trans hj)
    have h (b) (hb : b ∈ s) : mass H W b ≤ (1/2^j)^2 :=
      (massLe hH).trans (pow_le_pow_left₀ (amp_mem _ hH).1 (hx b hb) _)
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    field_simp
    norm_num
  | succ t ih =>
    intro j hj s hs hx
    let f (b) := 1/(2:ℝ)^(j+1) ≤ Xamp H W b
    rw [← sum_filter_add_sum_filter_not s f]
    have h1 := massBand (j:=j) (s:=s.filter f) hH hW ((filter_subset _ _).trans hs)
      (fun b hb => hx b (mem_filter.mp hb).1) (fun b hb => (mem_filter.mp hb).2)
    have h2 := ih (j+1) (by rwa [show j+1+t=j+t.succ by omega])
      (s.filter (fun b => ¬f b)) ((filter_subset _ _).trans hs)
      (fun b hb => le_of_not_ge (mem_filter.mp hb).2)
    apply (add_le_add h1 h2).trans
    rw [pow_succ (2:ℝ) j]
    field_simp
    norm_num

lemma massTotal {H W : ℕ} (hH : 0<H) (hW : W=8*H^4) :
    ∑ b ∈ range W, mass H W b ≤ (2:ℝ)^63 := by
  have h := massTail hH hW 0 (range W) (Subset.refl _) (fun b _ => by
    simpa only [pow_zero,div_one] using (show Xamp H W b ≤ 1 from (amp_mem _ hH).2))
  simpa using h

def shiftCost (H W t b : ℕ) := mass H W b * ‖phase (t*freq W b)-1‖^2

def ShiftOK (H j t : ℕ) : Prop :=
    (∀ q, 0<q → q ≤ rad j → q ∣ t) ∧ t*(8*rad j*2^j) ≤ H^4

lemma phaseSmall {t H W b j : ℕ} (hH : rad j<H) (ht : ShiftOK H j t)
    (hb : 1/(2:ℝ)^j ≤ Xamp H W b) : ‖phase (t*freq W b)-1‖ ≤ 1/(2:ℝ)^j := by
  obtain ⟨q,hq,hu,a,ha⟩ := quarticArc hH hb
  obtain ⟨v,hv⟩ := ht.1 q hq hu
  let x := freq W b
  have he : phase (t*freq W b) = phase (v*(q*x-(a:ℝ))) := by
    have hh : (t:ℝ)*freq W b = v*(q*x-(a:ℝ))+((v*a:ℤ):ℝ) := by
      rw [hv];unfold x;push_cast;ring
    rw [hh,phase_add,phase_int,mul_one]
  rw [he]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul (v:ℝ),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v),abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hv' : v ≤ t := by rw [hv]; exact Nat.le_mul_of_pos_left v hq
  have hh : (t:ℝ)*(8*rad j*2^j) ≤ (H:ℝ)^4 := by exact_mod_cast ht.2
  have hH' : 0<H := by omega
  calc
    _ ≤ 8*((t:ℝ)*(rad j/(H:ℝ)^4)) := by
      apply mul_le_mul (by linarith [Real.pi_lt_four])
        (mul_le_mul (Nat.cast_le.mpr hv') ha (abs_nonneg _) (Nat.cast_nonneg t))
        (mul_nonneg (Nat.cast_nonneg v) (abs_nonneg _)) (by norm_num)
    _ ≤ _ := by field_simp;linarith

lemma shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W=8*H^4) (ht : ShiftOK H j t) :
    ∑ b ∈ range W, shiftCost H W t b ≤ (2:ℝ)^66/2^j := by
  have hpos : 0<H := by omega
  let f (b) := 1/(2:ℝ)^j ≤ Xamp H W b
  let s := (range W).filter (fun b => ¬ f b)
  have hx (b) : shiftCost H W t b ≤ mass H W b*(1/2^j) +
      if ¬ f b then 4*mass H W b else 0 := by
    unfold shiftCost
    have h0 := massNonneg H W b
    by_cases hb : ¬ f b
    · rw [if_pos hb]
      have h1 := norm_sub_le (phase (t*freq W b)) 1
      rw [phase_norm,norm_one] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 0 ≤ mass H W b*(1/2^j) := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 h0]
    · rw [if_neg hb,add_zero]
      have h1 := phaseSmall hH ht (not_not.mp hb)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 1/(2:ℝ)^j ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      exact mul_le_mul_of_nonneg_left (h2.trans (by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) h3)) h0
  apply (sum_le_sum (s:=range W) (fun b _ => hx b)).trans
  rw [sum_add_distrib,← sum_filter,← sum_mul,← mul_sum]
  have htail := massTail hpos hW j s (filter_subset _ _) (fun b hb => le_of_not_ge (mem_filter.mp hb).2)
  apply (add_le_add (mul_le_mul_of_nonneg_right (massTotal hpos hW) (by positivity))
    (mul_le_mul_of_nonneg_left htail (by positivity : (0:ℝ)≤4))).trans
  field_simp
  norm_num

lemma phaseScale (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) :
    phase x ≠ 1 := by
  intro h
  have h1 := phaseLower x
  rw [h,sub_self,norm_zero] at h1
  have h2 : x = (round x:ℝ) := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  have h3 : -(1:ℤ) < round x := by exact_mod_cast hx.trans_eq h2
  have h4 : round x < 1 := by exact_mod_cast h2.symm.trans_lt hx'
  rw [show round x=0 by omega,Int.cast_zero] at h2
  contradiction

lemma gridChar {W i j : ℕ} (hi : i<W) (hj : j<W) :
    ∑ b ∈ range W, phase (((i:ℝ)-j)*freq W b) = if i=j then (W:ℂ) else 0 := by
  by_cases he : i=j
  · subst j; simp [phase]
  rw [if_neg he]
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  let x := ((i:ℝ)-j)/W
  have hx : phase x ≠ 1 := by
    apply nontrivial
    · unfold x
      have hj' : (j:ℝ)<W := by exact_mod_cast hj
      exact (lt_div_iff₀ hw).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    · exact (div_lt_one hw).mpr (by
        linarith [show (i:ℝ)<W by exact_mod_cast hi,Nat.cast_nonneg (α:=ℝ) j])
    · exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) hw.ne'
  have h1 (b : ℕ) : phase (((i:ℝ)-j)*freq W b) = phase x ^ b := by
    rw [← phaseScale]
    dsimp [freq,x];congr 1;ring
  have h2 : phase x ^ W = 1 := by
    rw [← phaseScale,show (W:ℝ)*x = ((i:ℤ)-j:ℤ) by dsimp [x];push_cast;field_simp]
    exact phase_int _
  simp_rw [h1]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hx)
  rw [geom_sum_mul,h2,sub_self]

def spec (s : Finset ℕ) (W b : ℕ) := ∑ n ∈ s, phase (n*freq W b)

lemma specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) :
    ∑ b ∈ range W, ‖spec s W b‖^2 = (W:ℝ)*s.card := by
  have he (b : ℕ) : (↑(‖spec s W b‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, phase (((i:ℝ)-j)*freq W b) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [spec,map_sum,sum_mul,mul_sum,sub_mul,phase_sub]
    rw [sum_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ s, (W:ℂ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      trans ∑ j ∈ s, if i=j then (W:ℂ) else 0
      · exact sum_congr rfl (fun j hj => gridChar (mem_range.mp (hs hi)) (mem_range.mp (hs hj)))
      · simp [hi]
    _ = _ := by simp [mul_comm]

def triples (H : ℕ) := range H ×ˢ range (H^2) ×ˢ range (H^2)
def value (p : ℕ × ℕ × ℕ) := p.1^4+p.2.1^2+2*p.2.2^2+p.2.2
def series (H W b : ℕ) := ∑ p ∈ triples H, phase (value p*freq W b)

lemma seriesFactor (H W b : ℕ) :
    series H W b = wave (fun i => freq W b*i^4) H *
      wave (fun i => 1*freq W b*i^2+0*freq W b*i) (H^2) *
      wave (fun i => 2*freq W b*i^2+1*freq W b*i) (H^2) := by
  simp only [series,triples,sum_product,wave]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← phase_add,← phase_add]
  unfold value
  push_cast
  congr 1
  ring

lemma seriesNorm {H : ℕ} (hH : 0<H) (W b : ℕ) :
    ‖series H W b‖^2 = (H:ℝ)^10*mass H W b := by
  rw [seriesFactor,norm_mul,norm_mul]
  unfold mass Xamp Qamp amp
  push_cast
  field_simp

lemma valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5*H^4 := by
  obtain ⟨i,k,v⟩ := p
  simp only [triples,mem_product,mem_range] at h
  have hi := Nat.pow_lt_pow_left h.1 (by decide : 4≠0)
  have hk := Nat.pow_lt_pow_left h.2.1 (by decide : 2≠0)
  have hv := Nat.pow_lt_pow_left h.2.2 (by decide : 2≠0)
  rw [← pow_mul] at hk hv
  have hv' := Nat.le_self_pow (by decide : 2≠0) v
  dsimp [value]
  norm_num at hk hv
  omega

def visits (H t : ℕ) (s : Finset ℕ) :=
  ((triples H).filter (fun p => value p+t ∈ s)).card

lemma visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    (visits H t s:ℂ)*W =
      ∑ b ∈ range W, (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b) := by
  have he (b : ℕ) : (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b) =
      ∑ p ∈ triples H, ∑ n ∈ s, phase (((↑(value p+t:ℕ):ℝ)-n)*freq W b) := by
    rw [series,spec,map_sum]
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [← phase_add,Nat.cast_add,sub_mul,phase_sub,add_mul,add_comm]
  symm
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ triples H, if value p+t ∈ s then (W:ℂ) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
      have ht' : value p+t<W := by have := valueBound hp;omega
      trans ∑ n ∈ s, if value p+t=n then (W:ℂ) else 0
      · exact sum_congr rfl (fun n hn => gridChar ht' (mem_range.mp (hs hn)))
      · simp
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

lemma visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    ((visits H t s:ℂ)-visits H 0 s)*W =
      ∑ b ∈ range W, ((phase (t*freq W b)-1)*series H W b) * starRingEnd ℂ (spec s W b) := by
  rw [sub_mul,visitsEq hW ht hs,visitsEq hW (Nat.zero_le _) hs,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_zero,zero_mul,show phase 0=1 by simp [phase]]
  ring

lemma shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t≤H^4 :=
  le_trans (Nat.le_mul_of_pos_right t (by unfold rad;positivity)) ht.2

lemma visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j<H) (hW : W=8*H^4)
    (ht : ShiftOK H j t) (hs : s ⊆ range W) :
    ((visits H t s:ℝ)-visits H 0 s)^2 ≤ (H:ℝ)^10*(2^66/2^j) := by
  let F (b) := (phase (t*freq W b)-1)*series H W b
  let G := spec s W
  have hH0 : 0<H := by omega
  have hW0 : 0<W := by rw [hW];positivity
  have he (b : ℕ) : ‖F b‖^2 = (H:ℝ)^10 * shiftCost H W t b := by
    unfold F
    rw [norm_mul,mul_pow,seriesNorm hH0,shiftCost];ring
  have hF : ∑ b ∈ range W, ‖F b‖^2 ≤ (H:ℝ)^10*(2^66/2^j) := by
    simp_rw [he]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shiftBound hH hW ht) (by positivity)
  have hG : ∑ b ∈ range W, ‖G b‖^2 ≤ (W:ℝ)^2 := by
    rw [show (∑ b ∈ range W, ‖G b‖^2) = _ from specParseval hs,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((card_le_card hs).trans (card_range W).le))
      (by positivity)
  have hl : |(visits H t s:ℝ)-visits H 0 s| * W ≤ ∑ b ∈ range W, ‖F b‖*‖G b‖ := by
    have hh := congrArg (fun z : ℂ => ‖z‖) (visitsDiff hW (shiftSize ht) hs)
    rw [norm_mul,Complex.norm_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [hh]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,Complex.norm_conj,F,G,le_refl]
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,sq_abs] at hu
  apply le_of_mul_le_mul_right _ (show 0<(W:ℝ)^2 by positivity)
  exact hu.trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hF hG (by positivity) (by positivity)))
end
end Waves
end QuarticShift
