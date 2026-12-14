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
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 4) :
    ∑ p ∈ s, w p ≤ 16 := by
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hz2 : (0:ℝ) < (z:ℝ)^2 * Real.log z := by positivity
  apply le_of_mul_le_mul_right _ hz2
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 8*((↑(z^2/p):ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hzp,hpz,hw⟩ := hs p h
      have hn : z^2 ≤ 2*(z^2/p)*p := by
        have hh := Nat.lt_mul_div_succ (z^2) hp.pos
        have ha := Nat.le_div_iff_mul_le hp.pos |>.mpr (show 1*p ≤ z^2 by simpa using hpz)
        nlinarith
      have ht : (z:ℝ)^2 ≤ 2*(↑(z^2/p):ℝ)*p := by exact_mod_cast hn
      have hlog := Real.log_le_log (show (0:ℝ) < z by linarith) (Nat.cast_le.mpr hzp.le)
      have hh : w p * (z:ℝ)^2 ≤ 8*(↑(z^2/p):ℝ) := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp.pos)
        nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (z:ℝ))]
      calc
        _ = w p * (z:ℝ)^2 * Real.log z := by ring
        _ ≤ 8*(↑(z^2/p):ℝ)*Real.log p :=
          mul_le_mul hh hlog hl.le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      have h := logSum s (fun p h => (hs p h).1) (z^2)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      linarith

def T (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s with z < p, (1+6*w p)

def V (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-w p)

def Correct (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ z^2 ∧ 0 ≤ w p ∧ w p*p ≤ 4

lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192 := by
  have hsum := sumWeights (s := s.filter (z < ·)) hz w (fun p h => by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨hp,_,h3,_,h4⟩ := hs p h1
    exact ⟨hp,h2,h3,h4⟩)
  calc
    _ ≤ ∏ p ∈ s with z < p, Real.exp (6*w p) := by
      apply prod_le_prod
      · intro p h
        have := (hs p (mem_filter.mp h).1).2.2.2.1
        positivity
      · intro p _
        linarith [Real.add_one_le_exp (6*w p)]
    _ ≤ Real.exp 96 := by
      rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp];linarith
    _ ≤ 2^192 := by
      rw [show (96:ℝ) = ↑(96:ℕ)*1 by norm_num,Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le
        (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_d9]) 96
      exact h.trans_eq (by norm_num)

lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 := by
  obtain ⟨_,h,_,_,hw⟩ := hs p hp
  have h' : (11:ℝ) ≤ p := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by linarith)
  linarith

lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s :=
  prod_pos (fun _ hp => by linarith [half hs hp])

lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s := by
  apply prod_pos
  intro p hp
  have := (hs p (mem_filter.mp hp).1).2.2.2.1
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
        nlinarith [(hs p hp').2.2.2.1,half hs hp']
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
        linarith [(hs p (mem_filter.mp hp).1).2.2.2.1])
  have hm := mul_nonneg hX (vPos hs).le
  rw [abs_le] at h ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht hm,
      Nat.cast_nonneg (α := ℝ) (sift F u P).card]
  · linarith

lemma combine {x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : w ≤ 1/2) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+6*w)*T)*(X*((1-w)*V)) := by
  have hp : 0 ≤ 2*T*(X*V) := le_trans (by positivity) h1
  have hc : 1+2*w ≤ (1+6*w)*(1-w) := by nlinarith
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
      have ht : T w (b^2) (insert p s) = (1+6*w p)*T w (b^2) s := by
        rw [T,T,filter_insert,if_pos (lt_of_not_ge hsmall),prod_insert]
        simp [hp]
      have hv : V w (insert p s) = (1-w p)*V w s := prod_insert hp
      rw [ht,hv,siftDiff]
      exact combine h1 h2 hw (half hs (mem_insert_self _ _))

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
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ 4)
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
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ 4) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p := by
  have hh (p) (hp : p ∈ P) : Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧
      0 ≤ weight A p ∧ weight A p * p ≤ 4 := by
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
  have hs (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 11 ≤ p ∧ p ≤ Z ∧ (quarticSet n a p).card ≤ 4 := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),quarticCard n a p h2⟩
  obtain ⟨i,hi,h⟩ := avoidSet (quarticSet n a) hz (le_refl _) hs
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩) (quarticMem hp hl he hd)

def Allowed (A : Residues) (Z : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ 4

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

lemma extraCost {A : Residues} {P : Finset ℕ} {Z q : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ 4) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 8 * (Z:ℝ)^800 * V (weight A) P := by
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
  have hw4 : (q:ℝ)*w q ≤ 4 := by
    unfold w weight
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne_zero)]
    exact_mod_cast hb
  have h0 : 0 ≤ V w P := by
    apply prod_nonneg
    intro p h
    obtain ⟨h1,h2,_,h4⟩ := hs p h
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by exact_mod_cast h1.pos : (0:ℝ)<p)).mpr
    rw [one_mul]
    exact_mod_cast (show (A p).card ≤ p by omega)
  rw [← he]
  change 2*(1*((q:ℝ)*w q)*Z^800*V w P) ≤ _
  calc
    _ ≤ 2*(1*4*(Z:ℝ)^800*V w P) := by gcongr
    _ = _ := by unfold w;ring

lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ 4)
    (hsize : 16*E.card < Z) :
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
  have hbad : ((E.biUnion b).card:ℝ) ≤ E.card * (8*L) := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := E) (f := fun q => ((b q).card:ℝ)) (g := fun _ => 8*L)
        (fun q h => by
          obtain ⟨hp,hl,h4⟩ := hE q h
          unfold L
          rw [← mul_assoc]
          exact extraCost hz hs hp hl h4))
  have hlt : (E.biUnion b).card < s.card := by
    have hsc : (16:ℝ)*E.card < Z := by exact_mod_cast hsize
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
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),quarticCard n a p h2⟩
  have ht (p) (hp : p ∈ L) : Nat.Prime p ∧ Z < p ∧ (quarticSet n a p).card ≤ 4 := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
    exact ⟨h1,h2,quarticCard n a p h1⟩
  have hsize := lt_of_le_of_lt (Nat.mul_le_mul_left 16 (card_filter_le E _ : L.card ≤ E.card)) hE
  obtain ⟨i,hi,h⟩ := avoidMore (by omega) hs ht hsize
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  apply h p _ (quarticMem hp hl he hd)
  apply mem_union.mpr
  by_cases hsmall : p ≤ Z
  · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩)
  · exact .inr (mem_filter.mpr ⟨hZ.resolve_left hsmall,hp,by omega⟩)

set_option exponentiation.threshold 4096
def Stripped (n x Z : ℕ) : Prop :=
  ∃ r, n = x^4+r ∧ ¬IsSquare r ∧ ∀ p, Bad 2 (8*r+1) p → Z < p

lemma stripBlock {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + 385*Z^800)^4 ≤ n) :
    ∃ x, L ≤ x ∧ x < L+385*Z^800 ∧ Stripped n x Z := by
  have hs : ∀ p ∈ ({5,7} : Finset ℕ), Nat.Prime p ∧ (p%8=5 ∨ p%8=7) := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> decide
  obtain ⟨u,hu,h⟩ := siftClass _ hs n
  rw [show period {5,7} = 385 by decide] at hu h
  let a := L+((u+385-L%385)%385)
  have ha : L ≤ a ∧ a < L+385 := by unfold a; omega
  have hac : a ≡ u [MOD 385] := by unfold a Nat.ModEq; omega
  obtain ⟨i,hi,hr⟩ : ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1 := by
    rcases hz.eq_or_lt with h1|h1
    · subst Z; exact ⟨0,by simp,fun r _ p _ _ h => by omega⟩
    · exact roughProgression h1 n a
  have hx : a+385*i < L+385*Z^800 := by omega
  refine ⟨a+385*i,by omega,hx,?_⟩
  have he : a+385*i ≡ u [MOD 385] := by
    apply Nat.ModEq.trans _ hac
    simp [Nat.ModEq,Nat.add_mod]
  obtain ⟨r,hn,hns,hf⟩ := h _ ((Nat.pow_le_pow_left hx.le 4).trans hL) he
  refine ⟨r,hn,hns,?_⟩
  intro p hp
  by_contra! ht
  by_cases hlarge : 11 < p
  · exact hr r hn p hp.1 hlarge ht (bad_dvd hp)
  · have hm := bad_residue hp
    exact hf p (by simp;omega) (bad_dvd hp)

def Rough (n x : ℕ) : Prop :=
  ∃ r, n = x^4+r ∧ ¬IsSquare r ∧ ∀ p, Bad 2 (8*r+1) p → 8*n+1 < p^3230

lemma fromStrip {Z x n : ℕ} (hl : n < (770*(Z+1)^800)^4)
    (h : Stripped n x Z) : Rough n x := by
  obtain ⟨r,he,hs,hb⟩ := h
  refine ⟨r,he,hs,?_⟩
  intro p hp
  have hz := hb p hp
  have hm := bad_residue hp
  have h5 : 5 ≤ p := by omega
  have h2 : 9 ≤ p^2 := le_trans (by decide) (Nat.pow_le_pow_left h5 2)
  have h7 : 770 ≤ p^7 := le_trans (by decide) (Nat.pow_le_pow_left h5 7)
  calc
    _ < 9 * (770*(Z+1)^800)^4 := by omega
    _ ≤ p^2 * (p^7*p^800)^4 :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.mul_le_mul h7 (Nat.pow_le_pow_left hz 800)) 4)
    _ = _ := by rw [← pow_add,← pow_mul,← pow_add]

lemma twoRough (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x ≠ z ∧ Rough n x ∧ Rough n z := by
  by_cases h : n < 770^4
  · obtain ⟨x,z,hxz,hx,hz⟩ := siftMany ∅ (by simp) (n := n)
      (by rw [show period ∅ = 11 by decide];omega)
    have hh (y) (hy : Sifted ∅ n y) : Rough n y := by
      apply fromStrip (Z := 0) (by simpa using h)
      obtain ⟨r,he,hs,_⟩ := hy
      exact ⟨r,he,hs,fun _ hp => hp.1.pos⟩
    exact ⟨x,z,hxz,hh x hx,hh z hz⟩
  · let f (j : ℕ) := (770*(j+1)^800)^4
    obtain ⟨j,hj,hj'⟩ := greedy (n := n) (f := f) (fun i => by
      have h1 := Nat.le_self_pow (by decide : 800 ≠ 0) (i+1)
      have h2 := Nat.le_self_pow (by decide : 4 ≠ 0) (770*(i+1)^800)
      unfold f
      omega) (by simpa [f] using le_of_not_gt h)
    let Z := j+1
    change (770*Z^800)^4 ≤ n at hj
    change n < (770*(Z+1)^800)^4 at hj'
    obtain ⟨x,_,hx,hx'⟩ := stripBlock (Z := Z) (L := 0) (n := n) (Nat.succ_pos j)
      ((Nat.pow_le_pow_left (by omega) 4).trans hj)
    obtain ⟨z,hz,_,hz'⟩ := stripBlock (Z := Z) (L := 385*Z^800) (n := n) (Nat.succ_pos j)
      ((Nat.pow_le_pow_left (by omega) 4).trans hj)
    exact ⟨x,z,by omega,fromStrip hj' hx',fromStrip hj' hz'⟩


open scoped Classical
def trouble (r : ℕ) := (8*r+1).primeFactors.filter (Bad 2 (8*r+1))

lemma memTrouble {p r : ℕ} : p ∈ trouble r ↔ Bad 2 (8*r+1) p := by
  rw [trouble,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Nat.mem_primeFactors.mpr ⟨h.1,bad_dvd h,by omega⟩,h⟩⟩

def cost (r : ℕ) := ∑ p ∈ trouble r, (8*r+1).factorization p

lemma cardCost (r : ℕ) : (trouble r).card ≤ cost r := by
  apply le_trans (b := ∑ _p ∈ trouble r, (1:ℕ)) (by simp)
  apply sum_le_sum
  intro p hp
  have h := memTrouble.mp hp
  exact h.1.factorization_pos_of_dvd (by omega) (bad_dvd h)

lemma costBound {n x r : ℕ} (he : n = x^4+r)
    (hh : ∀ p, Bad 2 (8*r+1) p → 8*n+1 < p^3230) : cost r < 3230 := by
  rcases (trouble r).eq_empty_or_nonempty with h|h
  · simp [cost,h]
  let p := (trouble r).min' h
  have hp := memTrouble.mp ((trouble r).min'_mem h)
  have hpow : p^cost r ≤ 8*r+1 := by
    rw [cost,← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ q ∈ trouble r, q^(8*r+1).factorization q :=
        prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => Nat.pow_le_pow_left ((trouble r).min'_le q hq) _)
      _ ≤ ∏ q ∈ (8*r+1).primeFactors, q^(8*r+1).factorization q := by
        apply prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        intro q hq _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  exact (Nat.pow_lt_pow_iff_right hp.1.one_lt).mp
    (hpow.trans_lt (lt_of_le_of_lt (by omega) (hh p hp)))

lemma splitTrouble (r : ℕ) :
    ∃ a b : ℕ, 8*r+1 = (∏ p ∈ trouble r,p) * (a^2+2*b^2) := by
  let d := ∏ p ∈ trouble r,p
  have hd : d ∣ 8*r+1 := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd (8*r+1))
    exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  obtain ⟨k,hk⟩ := hd
  have hdo : d ≠ 0 := by intro h; rw [h,zero_mul] at hk;omega
  have hko : k%2=1 := by
    by_contra hh
    have : 2 ∣ 8*r+1 := hk ▸ dvd_mul_of_dvd_right (show 2 ∣ k by omega) _
    omega
  have hpr (p) (hp : p ∈ trouble r) := (memTrouble.mp hp).1
  have hdval (p : ℕ) : d.factorization p = if p ∈ trouble r then 1 else 0 := by
    unfold d
    rw [Nat.factorization_prod (fun q h => (hpr q h).ne_zero),Finsupp.finsetSum_apply]
    trans ∑ q ∈ trouble r, if q=p then (1:ℕ) else 0
    · apply sum_congr rfl
      intro q hq
      rw [(hpr q hq).factorization,Finsupp.single_apply]
    · rw [sum_ite_eq']
  have hclear (p) : ¬ Bad 2 k p := by
    rintro ⟨hp,hn,ho⟩
    have hv : (8*r+1).factorization p = d.factorization p + k.factorization p := by
      rw [hk,Nat.factorization_mul hdo (by omega),Finsupp.add_apply]
    by_cases hm : p ∈ trouble r
    · have hodd := (memTrouble.mp hm).2.2
      rw [hv,hdval,if_pos hm] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (Odd.add_odd odd_one ho)
    · apply hm
      apply memTrouble.mpr
      refine ⟨hp,hn,?_⟩
      rwa [hv,hdval,if_neg hm,zero_add]
  obtain ⟨a,b,he⟩ := normOfNoBad (.inl rfl) hko hclear
  exact ⟨a,b,hk.trans (congrArg (d * ·) he)⟩


lemma selected {n Z L : ℕ} (hz : 11 ≤ Z) (hL : (L + 385*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+385*Z^801 ∧ n=x^4+r ∧ ¬ IsSquare r ∧
      ∀ p ∈ trouble r, Z < p ∧ p ∉ E := by
  have hs : ∀ p ∈ ({5,7} : Finset ℕ), Nat.Prime p ∧ (p%8=5 ∨ p%8=7) := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> decide
  obtain ⟨u,hu,h⟩ := siftClass _ hs n
  rw [show period {5,7} = 385 by decide] at hu h
  let a := L+((u+385-L%385)%385)
  have ha : L ≤ a ∧ a < L+385 := by unfold a; omega
  have hac : a ≡ u [MOD 385] := by unfold a Nat.ModEq; omega
  obtain ⟨i,hi,hr⟩ := roughExtra hz n a E hE
  have hx : a+385*i < L+385*Z^801 := by omega
  have he : a+385*i ≡ u [MOD 385] := by
    apply Nat.ModEq.trans _ hac
    simp [Nat.ModEq,Nat.add_mod]
  obtain ⟨r,hn,hns,hf⟩ := h _ ((Nat.pow_le_pow_left hx.le 4).trans hL) he
  refine ⟨a+385*i,r,by omega,hx,hn,hns,?_⟩
  intro p hpt
  have hp := memTrouble.mp hpt
  have hl : 11 < p := by
    by_contra! hh
    have hm := bad_residue hp
    exact hf p (by simp;omega) (bad_dvd hp)
  have ht : ¬(p ≤ Z ∨ p ∈ E) := fun h => hr r hn p hp.1 hl h (bad_dvd hp)
  exact ⟨by omega,fun h => ht (.inr h)⟩

def Gap (n Z r : ℕ) : Prop :=
  (∃ x, n = x^4+r ∧ ∀ y, ¬ P n x y) ∧ ¬IsSquare r ∧
    1 < (trouble r).card ∧ cost r < 3230 ∧ ∀ p ∈ trouble r, Z < p

lemma gapOfMiss {n Z x r : ℕ} (hz : 11 ≤ Z) (hhi : n < (770*(Z+1)^801)^4)
    (he : n=x^4+r) (hs : ¬ IsSquare r) (hL : ∀ p ∈ trouble r, Z < p)
    (hf : ¬ ∃ y, P n x y) : Gap n Z r := by
  have hfail : ¬LocalNorm 2 (8*r+1) := by
    intro hl
    apply hf
    rw [he]
    exact squareP hl hs
  obtain ⟨p,q,hne,hp,hq⟩ := twoBad hfail
  refine ⟨⟨x,he,not_exists.mp hf⟩,hs,one_lt_card.mpr
    ⟨p,memTrouble.mpr hp,q,memTrouble.mpr hq,hne⟩,costBound he ?_,hL⟩
  intro t ht
  have hzt := hL t (memTrouble.mpr ht)
  have ht' : 12 ≤ t := by omega
  have h2 : 9 ≤ t^2 := le_trans (by decide) (Nat.pow_le_pow_left ht' 2)
  have h6 : 770 ≤ t^6 := le_trans (by decide) (Nat.pow_le_pow_left ht' 6)
  calc
    _ < 9 * (770*(Z+1)^801)^4 := by omega
    _ ≤ t^2 * (t^6*t^801)^4 :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.mul_le_mul h6 (Nat.pow_le_pow_left hzt 801)) 4)
    _ = _ := by rw [← pow_add,← pow_mul,← pow_add]

lemma newGap {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (E : Finset ℕ) (hE : 16 * E.card < Z) :
    ∃ r, Gap n Z r ∧ Disjoint (trouble r) E := by
  obtain ⟨x,r,_,hx,hr,hs,hb⟩ := selected (L := 0) hz ((Nat.pow_le_pow_left (by omega) 4).trans hlo) E hE
  obtain ⟨z,t,hz',_,ht,hs',hb'⟩ := selected (L := 385*Z^801) hz
    ((Nat.pow_le_pow_left (by omega) 4).trans hlo) E hE
  by_cases hy : ∃ y, P n x y
  · have hh : ¬ ∃ w, P n z w := by
      rintro ⟨w,hw⟩
      obtain ⟨y,hy⟩ := hy
      have hm : 1 < a n := (Set.one_lt_ncard_iff (finitePairs n)).mpr
        ⟨(x,y),(z,w),hy,hw,fun h => (show x ≠ z by omega) (congrArg Prod.fst h)⟩
      omega
    exact ⟨t,gapOfMiss hz hhi ht hs' (fun p h => (hb' p h).1) hh,
      disjoint_left.mpr (fun h => (hb' _ h).2)⟩
  · exact ⟨r,gapOfMiss hz hhi hr hs (fun p h => (hb p h).1) hy,
      disjoint_left.mpr (fun h => (hb _ h).2)⟩

lemma disjointGaps {n Z : ℕ} (hz : 11 ≤ Z) (hlo : (770*Z^801)^4 ≤ n)
    (hhi : n < (770*(Z+1)^801)^4) (hf : a n ≤ 1) (k : ℕ) (hk : 51680*k ≤ Z) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ r ∈ s, Gap n Z r) ∧
      ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (trouble r) (trouble t) := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨s,hc,hs,hd⟩ := ih (by omega)
    have hu : (s.biUnion trouble).card ≤ k*3230 := by
      apply card_biUnion_le.trans
      simpa [hc] using sum_le_sum (s := s) (f := fun r => (trouble r).card) (g := fun _ => 3230)
        (fun r hr => (cardCost r).trans (hs r hr).2.2.2.1.le)
    obtain ⟨r,hr,hdis⟩ := newGap hz hlo hhi hf (s.biUnion trouble) (by omega)
    have he (t) (ht : t ∈ s) : Disjoint (trouble r) (trouble t) :=
      hdis.mono_right (fun _ h => mem_biUnion.mpr ⟨t,ht,h⟩)
    have hnot : r ∉ s := by
      intro h
      have h0 := disjoint_self.mp (he r h)
      have hp := hr.2.2.1
      simp [h0] at hp
    refine ⟨insert r s,by rw [card_insert_of_notMem hnot,hc],?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht'
      · exact hr
      · exact hs t ht'
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
      · contradiction
      · exact he _ hy'
      · exact (he _ hx').symm
      · exact hd _ hx' _ hy' hne

end
end Sieve
