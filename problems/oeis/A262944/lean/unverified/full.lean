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

namespace Binary

def bases : ℕ → ℕ
  | 0 => 0
  | k+1 => bases k ||| (1 <<< (k^2)) ||| (1 <<< (k*(3*k-1)/2))

def join (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))

def shifts (a : ℕ × ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => join (shifts a f i) (a.1 <<< (f i), a.2 <<< (f i))

def tri (i : ℕ) := (i+1)*(i+2)/2

def cover (k y x : ℕ) := shifts (shifts (bases k,0) tri y) (· ^ 4) x

def exc : ℕ :=
  1 ||| (1 <<< 1) ||| (1 <<< 9) ||| (1 <<< 63) ||| (1 <<< 69) |||
    (1 <<< 489) ||| (1 <<< 714) ||| (1 <<< 1089)

def cert (k y x N : ℕ) : Bool :=
  let a := cover k y x
  let mask := (1 <<< N) - 1
  (((a.1 ||| 1) &&& mask) == mask) && (((a.2 ||| exc) &&& mask) == mask)

lemma base_sound {k n : ℕ} (h : (bases k).testBit n) :
    ∃ j : ℕ, j^2 = n ∨ j*(3*j-1)/2 = n := by
  induction k with
  | zero => simp [bases] at h
  | succ k ih =>
    simp only [bases,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact ih h
    · exact ⟨k,.inl h⟩
    · exact ⟨k,.inr h⟩

lemma first {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).1.testBit n) :
    ∃ i < m, ∃ r, f i + r = n ∧ a.1.testBit r := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts,join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hle,h⟩
    · obtain ⟨i,hi,r,hr,hb⟩ := ih h
      exact ⟨i,by omega,r,hr,hb⟩
    · exact ⟨m,by omega,n-f m,by omega,h⟩

lemma second {a : ℕ × ℕ} {f : ℕ → ℕ} {m n : ℕ}
    (h : (shifts a f m).2.testBit n) :
    (∃ i r, f i + r = n ∧ a.2.testBit r) ∨
    (∃ i j r s, i ≠ j ∧ f i + r = n ∧ f j + s = n ∧ a.1.testBit r ∧ a.1.testBit s) := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts,join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with (h|⟨hle,h⟩)|⟨hprev,hle,h⟩
    · exact ih h
    · exact .inl ⟨m,n-f m,by omega,h⟩
    · obtain ⟨i,hi,r,hr,hb⟩ := first hprev
      exact .inr ⟨i,m,r,n-f m,by omega,hr,by omega,hb,h⟩

lemma realize {x k i r n : ℕ} (he : x^4 + (tri i + r) = n) (hb : (bases k).testBit r) :
    P n x (i+1) := by
  obtain ⟨j,hj⟩ := base_sound hb
  refine ⟨by omega,j,?_⟩
  unfold tri at he
  rcases hj with h|h
  · exact .inl (by rw [add_assoc,h]; exact he)
  · exact .inr (by rw [add_assoc,h]; exact he)

lemma realizeTri {x k y r n : ℕ} (he : x^4+r = n)
    (hb : (shifts (bases k,0) tri y).1.testBit r) :
    ∃ i, P n x i := by
  obtain ⟨i,_,s,hs,h⟩ := first hb
  exact ⟨i+1,realize (by rw [hs]; exact he) h⟩

lemma positive {k y x n : ℕ} (h : (cover k y x).1.testBit n) : 0 < a n := by
  obtain ⟨u,_,r,hr,hb⟩ := first h
  obtain ⟨i,hi⟩ := realizeTri hr hb
  exact (Set.ncard_pos (finitePairs n)).mpr ⟨(u,i),hi⟩

lemma multiple {k y x n : ℕ} (h : (cover k y x).2.testBit n) : 1 < a n := by
  apply (Set.one_lt_ncard_iff (finitePairs n)).mpr
  rcases second h with ⟨u,r,hr,hb⟩ | ⟨u,v,r,s,huv,hr,hs,hb,hc⟩
  · rcases second hb with ⟨i,t,ht,hf⟩ | ⟨i,j,t,w,hij,ht,hw,htb,hwb⟩
    · simp at hf
    · refine ⟨(u,i+1),(u,j+1),realize (by rw [ht]; exact hr) htb,
        realize (by rw [hw]; exact hr) hwb,by simp [hij]⟩
  · obtain ⟨i,hi⟩ := realizeTri hr hb
    obtain ⟨j,hj⟩ := realizeTri hs hc
    exact ⟨(u,i),(v,j),hi,hj,by simp [huv]⟩

lemma cert_sound {k y x N : ℕ} (hc : cert k y x N) (n : ℕ) (hn : 0 < n) (hlt : n < N) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,Nat.one_shiftLeft] at hc
  have hbit (b : ℕ) (h : b &&& (2^N-1) = 2^N-1) : b.testBit n := by
    have ht := congrArg (fun z : ℕ => z.testBit n) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hlt] using ht
  constructor
  · intro _
    have ht := hbit _ hc.1
    rw [Nat.testBit_or,Nat.testBit_eq_false_of_lt
      (show 1 < 2^n from one_lt_pow₀ (by decide) hn.ne'),Bool.or_false] at ht
    exact positive ht
  · intro ha
    have ht := hbit _ hc.2
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact False.elim ((multiple ht).ne ha.symm)
    · simp only [exc,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
        Nat.testBit_two_pow,decide_eq_true_eq,Nat.testBit_eq_false_of_lt
        (show 1 < 2^n from one_lt_pow₀ (by decide) hn.ne')] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton]
      simp only [Bool.false_eq_true,false_or] at ht
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma checked : cert 1024 1448 32 1048576 := by decide +kernel

lemma prefixRange (n : ℕ) (hn : 0 < n) (hlt : n < 1048576) :
    (0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)) :=
  cert_sound checked n hn hlt

end Binary

lemma splits3 {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 1) :
    IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : p ≠ 2 := by omega
  have hsym : legendreSym 3 p = 1 := by
    have he : (p:ZMod 3) = 1 := by
      rw [← Nat.cast_one (R := ZMod 3),ZMod.natCast_eq_natCast_iff']
      exact h3
    exact (legendreSym.eq_one_iff' 3 (by rw [he]; decide)).mpr (by rw [he]; exact ⟨1,by simp⟩)
  by_contra hn
  have hh : legendreSym p (-3) = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa using hn)
  rw [legendreSym.at_neg h2] at hh
  have he := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) h2
  rw [hsym] at he
  rw [ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr h2)] at hh
  norm_num at he
  rw [he] at hh
  rw [← sq,← pow_mul,mul_comm,pow_mul] at hh
  norm_num at hh

def Clear3 (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p%3 = 2 → Even (m.factorization p)

def Clear2 (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p%8 = 5 ∨ p%8 = 7) → Even (m.factorization p)

lemma local3 {m : ℕ} (hm : m % 6 = 1) (h : Clear3 m) : LocalNorm 3 m := by
  apply (local_iff_norm (.inr rfl) (by omega)).mpr
  apply normOfNoBad (.inr rfl) (by omega)
  intro p hp
  have hnd : ¬ 3 ∣ p := fun hdiv => by
    have hd := dvd_trans hdiv (bad_dvd hp)
    omega
  have hn : p%3 ≠ 1 := fun h1 => hp.2.1 (by simpa using splits3 hp.1 h1)
  exact (Nat.not_even_iff_odd.mpr hp.2.2) (h p hp.1 (by omega))

lemma local2 {r : ℕ} (h : Clear2 (8*r+1)) : LocalNorm 2 (8*r+1) := by
  apply (local_iff_norm (.inl rfl) (by omega)).mpr
  apply normOfNoBad (.inl rfl) (by omega)
  intro p hp
  exact (Nat.not_even_iff_odd.mpr hp.2.2) (h p hp.1 (bad_residue hp))

def Sector (f : ℕ) : Prop :=
  f % 6 = 1 ∧ ∃ c b : ℤ, (f:ℤ) = c^2 + 3*b^2 ∧ c%3=1 ∧ |c| < 3*b

lemma sectorSigns {f : ℕ} (h : Sector f) (a : ℤ) :
    ∃ u v : ℤ, u^2+3*v^2 = 4*(f:ℤ) ∧ u%6=5 ∧ v%2=1 ∧ 0 ≤ u*a ∧ 0 ≤ v := by
  obtain ⟨hf,c,b,he,hc,hb⟩ := h
  have hp (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
  have hpc := hp c
  have hpb := hp b
  rw [abs_lt] at hb
  rcases le_total 0 a with ha|ha
  · refine ⟨-c+3*b,|c+b|,?_,by omega,?_,mul_nonneg (by omega) ha,abs_nonneg _⟩
    · rw [sq_abs]; linarith
    · rcases le_total 0 (c+b) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
  · refine ⟨-c-3*b,|c-b|,?_,by omega,?_,mul_nonneg_of_nonpos_of_nonpos (by omega) ha,abs_nonneg _⟩
    · rw [sq_abs]; linarith
    · rcases le_total 0 (c-b) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega

lemma sectorPent {r f m : ℕ} (he : 6*r+1 = f*m) (hf : Sector f)
    (hm : Clear3 m) (hns : ¬IsSquare (24*r+1)) : ∃ u v, PentOK r u v := by
  have hm6 : m%6=1 := by
    have h := congrArg (· % 6) he
    rw [Nat.mul_mod f m,hf.1,one_mul,Nat.mod_mod] at h
    omega
  obtain ⟨a,d,hmd,hd,ha,hpar⟩ := orient he hf.1 (local3 hm6 hm)
  obtain ⟨u,v,huv,hu,hv,hua,hv0⟩ := sectorSigns hf a
  zify at he
  have heq : (u*a+3*v*d)^2 + 3*(v*a-u*d)^2 = 4*(6*(r:ℤ)+1) := by
    rw [he, ← mul_assoc, ← huv, hmd]; ring
  have hcon : (u*a+3*v*d)%6=5 := by
    have h1 : u*a+3*v*d = 6*((u/6)*a+(v/2)*d)+5*a+3*d := by
      have hU : u = 6*(u/6)+5 := by omega
      have hV : v = 2*(v/2)+1 := by omega
      linear_combination a * hU + 3*d * hV
    omega
  have hpos := mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 3 by decide) hv0) hd
  refine ⟨_,_,heq,hcon,by omega,?_⟩
  let w := v*a-u*d
  have ho : w%2=1 := by
    by_contra hf'
    have h1 : u*a+3*v*d=2*((u*a+3*v*d)/2)+1 := by omega
    have h2 : v*a-u*d=2*((v*a-u*d)/2) := by unfold w at hf'; omega
    generalize (u*a+3*v*d)/2 = i at h1
    generalize (v*a-u*d)/2 = j at h2
    rw [h1,h2] at heq
    have : 1 = 4*(6*(r:ℤ)+1-i^2-i-3*j^2) := by linarith
    omega
  by_contra! hh
  rw [abs_lt] at hh
  have hw : (v*a-u*d)^2 = 1 := by
    unfold w at ho
    rcases show v*a-u*d = -1 ∨ v*a-u*d = 1 by omega with h|h <;> rw [h] <;> norm_num
  rw [hw] at heq
  apply hns
  refine ⟨(u*a+3*v*d).natAbs,?_⟩
  rw [← sq,← Int.natCast_inj, Nat.cast_pow, Int.natAbs_sq]
  push_cast
  linarith

def GoodShift (n x : ℕ) : Prop :=
  ∃ r, n = x^4+r ∧
    ((¬ IsSquare r ∧ Clear2 (8*r+1)) ∨
     (¬ IsSquare (24*r+1) ∧ ∃ f m, 6*r+1 = f*m ∧ Sector f ∧ Clear3 m))

lemma goodPair {n x : ℕ} (h : GoodShift n x) : ∃ y, P n x y := by
  obtain ⟨r,rfl,h⟩ := h
  rcases h with ⟨hr,hs⟩|⟨hn,f,m,he,hf,hm⟩
  · exact squareP (local2 hs) hr
  · obtain ⟨_,_,hu⟩ := sectorPent he hf hm hn
    obtain ⟨y,k,hy,_,hk⟩ := pentFromOK hu
    exact ⟨y,hy,k,.inr (by omega)⟩

namespace Density

open Finset

lemma fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ}
    (h : ∀ b ∈ t, ∀ v : Finset α, (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
    s.card ≤ t.card * B := by
  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo f ↑s ↑t from hm)]
  simpa using (Finset.sum_le_sum (s := t) (f := fun b => (s.filter (fun x => f x = b)).card)
    (g := fun _ => B) (fun b hb => h b hb _ (fun _ hx => Finset.mem_filter.mp hx)))

set_option maxHeartbeats 2000000 in
lemma vandermonde {x g a b c d e : ℕ} (ha : (g:ℤ) ∣ (a:ℤ)^4-x^4)
    (hb : (g:ℤ) ∣ (b:ℤ)^4-x^4) (hc : (g:ℤ) ∣ (c:ℤ)^4-x^4)
    (hd : (g:ℤ) ∣ (d:ℤ)^4-x^4) (he : (g:ℤ) ∣ (e:ℤ)^4-x^4) :
    (g:ℤ) ∣ ((b:ℤ)-a)*(c-a:ℤ)*(d-a:ℤ)*(e-a:ℤ)*(c-b:ℤ)*
      (d-b:ℤ)*(e-b:ℤ)*(d-c:ℤ)*(e-c:ℤ)*(e-d:ℤ) := by
  let v (i j k l : ℤ) := (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k)
  have ht := dvd_add (dvd_sub (dvd_add (dvd_sub
    (dvd_mul_of_dvd_left ha (v b c d e))
    (dvd_mul_of_dvd_left hb (v a c d e)))
    (dvd_mul_of_dvd_left hc (v a b d e)))
    (dvd_mul_of_dvd_left hd (v a b c e)))
    (dvd_mul_of_dvd_left he (v a b c d))
  convert ht using 1
  · rfl
  dsimp [v]
  ring

lemma fewRoots {g t x : ℕ} (hgt : t^10 ≤ g) (s : Finset ℕ) (j : ℕ)
    (hs : ∀ w ∈ s, w / t = j ∧ (g:ℤ) ∣ (w:ℤ)^4-x^4) (ht : 0 < t) :
    s.card ≤ 4 := by
  by_contra! hf
  have h5 : 5 ≤ s.card := hf
  let f := s.orderEmbOfCardLe h5
  have hw (i : Fin 5) := hs (f i) (s.orderEmbOfCardLe_mem h5 i)
  have hd := vandermonde (hw 0).2 (hw 1).2 (hw 2).2 (hw 3).2 (hw 4).2
  have hbound (i k : Fin 5) (hik : i < k) :
      0 < (f k:ℤ)-f i ∧ (f k:ℤ)-f i < t := by
    have := f.strictMono hik
    have hi := Nat.mul_div_le (f i) t
    have hk := Nat.lt_mul_div_succ (f k) ht
    rw [(hw i).1] at hi
    rw [(hw k).1,mul_add,mul_one] at hk
    omega
  have h0 := hbound 0 1 (by decide)
  have h1 := hbound 0 2 (by decide)
  have h2 := hbound 0 3 (by decide)
  have h3 := hbound 0 4 (by decide)
  have h4 := hbound 1 2 (by decide)
  have h5' := hbound 1 3 (by decide)
  have h6 := hbound 1 4 (by decide)
  have h7 := hbound 2 3 (by decide)
  have h8 := hbound 2 4 (by decide)
  have h9 := hbound 3 4 (by decide)
  have step {a b c : ℤ} (ha : 0 < a ∧ a < c) (hb : 0 < b ∧ b < t) :
      0 < a*b ∧ a*b < c*t :=
    ⟨mul_pos ha.1 hb.1,mul_lt_mul ha.2 hb.2.le hb.1 (ha.1.trans ha.2).le⟩
  have hp := step (step (step (step (step (step (step (step (step h0 h1) h2) h3) h4)
    h5') h6) h7) h8) h9
  have hu := Int.le_of_dvd hp.1 hd
  have he : (t:ℤ)*t*t*t*t*t*t*t*t*t ≤ g := by
    rw [show (t:ℤ)*t*t*t*t*t*t*t*t*t = (t:ℤ)^10 by ring]; exact_mod_cast hgt
  exact hp.2.not_ge (he.trans hu)

def roots (x g H : ℕ) : Finset ℕ :=
  (range H).filter (fun w => (g:ℤ) ∣ (w:ℤ)^4-x^4)

lemma rootBound {g t H : ℕ} (x : ℕ) (hgt : t^10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
    (roots x g H).card * t ≤ 8*H := by
  have h : (roots x g H).card ≤ (range (H/t+1)).card * 4 := by
    apply fibers (fun w => w/t)
    · intro w hw
      have h' := mem_range.mp (mem_filter.mp hw).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h'.le))
    · intro j _ s hs
      apply fewRoots (x := x) hgt s j _ ht
      intro w hw
      exact ⟨(hs w hw).2,(mem_filter.mp (hs w hw).1).2⟩
  rw [card_range] at h
  nlinarith [Nat.div_mul_le_self H t]

abbrev Point := ℕ × ℕ × ℕ
abbrev Pair := Point × Point

def F (p : Point) := p.1 ^ 4 + 9 * (p.2.1 ^ 2 + 2*p.2.2^2 + 3*p.2.2 + 1) + 1

lemma doubleF (p : Point) : 1 < a (F p) := by
  rcases p with ⟨x,u,v⟩
  have ht : (2*v+1)*(2*v+1+1)/2 = 2*v^2+3*v+1 := by
    rw [show (2*v+1)*(2*v+1+1) = (2*v^2+3*v+1)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h := doubleShift x (2*v+1) u (by omega)
  rw [ht,← add_assoc,← add_assoc] at h
  exact h

def U (p : Pair) : ℕ := p.1.2.1
def V (p : Pair) : ℕ := p.1.2.2
def I (p : Pair) : ℕ := p.2.2.1
def J (p : Pair) : ℕ := p.2.2.2
def W (p : Pair) : ℕ := p.2.1
def X (p : Pair) : ℕ := p.1.1

def Fits (M x : ℕ) (p : Pair) : Prop :=
  X p = x ∧ U p < M ∧ V p < M ∧ I p < M ∧ J p < M ∧ F p.1 = F p.2

def du (p : Pair) : ℤ := (U p:ℤ)-I p
def dv (p : Pair) : ℤ := (V p:ℤ)-J p
def G (p : Pair) := (du p).natAbs.gcd (dv p).natAbs
def A (p : Pair) : ℤ := du p / G p
def B (p : Pair) : ℤ := dv p / G p
def height (p : Pair) : ℕ := max (A p).natAbs (B p).natAbs

lemma coeffs (p : Pair) : (G p:ℤ) * A p = du p ∧ (G p:ℤ) * B p = dv p := by
  have hu : (G p:ℤ) ∣ du p := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _)
  have hv : (G p:ℤ) ∣ dv p := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _)
  exact ⟨by rw [mul_comm];exact Int.ediv_mul_cancel hu,
    by rw [mul_comm];exact Int.ediv_mul_cancel hv⟩

lemma cop (p : Pair) (hg : 0 < G p) : (A p).natAbs.Coprime (B p).natAbs := by
  have hu : (G p:ℤ) ∣ du p := ⟨_,(coeffs p).1.symm⟩
  have hv : (G p:ℤ) ∣ dv p := ⟨_,(coeffs p).2.symm⟩
  rw [A,B,Int.natAbs_ediv_of_dvd hu,Int.natAbs_ediv_of_dvd hv,Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd hg

lemma heightBounds {p : Pair} {M x : ℕ} (hp : Fits M x p) (hg : 0 < G p) :
    0 < height p ∧ height p * G p ≤ M := by
  have hc := cop p hg
  have ha := congrArg Int.natAbs (coeffs p).1
  have hb := congrArg Int.natAbs (coeffs p).2
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at ha hb
  obtain ⟨_,hu,hv,hi,hj,_⟩ := hp
  unfold height
  constructor
  · by_contra! hz
    rw [show (A p).natAbs = 0 by omega,show (B p).natAbs = 0 by omega] at hc
    simp at hc
  · rw [← max_mul_mul_right,ha,hb]
    unfold du dv
    omega

def linearPart (p : Pair) : ℤ :=
  A p * ((U p:ℤ)+I p) + B p * (2*((V p:ℤ)+J p)+3)

lemma collision {p : Pair} {M x : ℕ} (hp : Fits M x p) :
    (W p:ℤ)^4 - (x:ℤ)^4 = 9*(G p:ℤ)*linearPart p := by
  obtain ⟨hx,_,_,_,_,h⟩ := hp
  change X p ^ 4 + 9 * (U p ^ 2 + 2*V p^2 + 3*V p + 1) + 1 =
    W p ^ 4 + 9 * (I p ^ 2 + 2*J p^2 + 3*J p + 1) + 1 at h
  rw [hx] at h
  zify at h
  obtain ⟨ha,hb⟩ := coeffs p
  unfold du at ha
  unfold dv at hb
  unfold linearPart
  linear_combination -h - 9*((U p:ℤ)+I p) * ha - 9*(2*((V p:ℤ)+J p)+3) * hb

lemma collisionLine {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q) :
    A p * (2*(U p:ℤ)-2*U q) + B p * (4*(V p:ℤ)-4*V q) = 0 := by
  have he := collision hq
  rw [← hw,← hgg,collision hp] at he
  have hz := mul_left_cancel₀ (show (9:ℤ)*G p ≠ 0 by positivity) he
  have hu : du p = du q := by rw [← (coeffs p).1,hgg,ha,(coeffs q).1]
  have hv : dv p = dv q := by rw [← (coeffs p).2,hgg,hb,(coeffs q).2]
  unfold du at hu
  unfold dv at hv
  unfold linearPart at hz
  rw [← ha,← hb] at hz
  linear_combination hz + A p * hu + 2 * B p * hv

lemma extPair {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (hu : U p = U q) (hv : V p = V q) : p = q := by
  have hx := hp.1.trans hq.1.symm
  have h1 : du p = du q := by rw [← (coeffs p).1,hgg,ha,(coeffs q).1]
  have h2 : dv p = dv q := by rw [← (coeffs p).2,hgg,hb,(coeffs q).2]
  unfold du at h1
  unfold dv at h2
  exact Prod.ext (Prod.ext hx (Prod.ext hu hv))
    (Prod.ext hw (Prod.ext (show I p = I q by omega) (show J p = J q by omega)))

lemma copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs)
    (h : a*s+b*t = 0) : (a.natAbs:ℤ) ∣ t := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply hc.dvd_of_dvd_mul_left
  rw [← Int.natAbs_mul]
  apply Int.natAbs_dvd_natAbs.mpr
  exact ⟨-s,by linarith⟩

lemma divEqual {a b h : ℕ} (hd : (h:ℤ) ∣ (a:ℤ)-b) (he : a/h = b/h) : a = b := by
  have hc := Nat.modEq_iff_dvd.mpr hd
  change b % h = a % h at hc
  have hm := Nat.div_add_mod a h
  rw [he,← hc,Nat.div_add_mod] at hm
  exact hm.symm

noncomputable def strip (h : ℕ) : Finset (ℤ × ℤ) :=
  ({(h:ℤ),-(h:ℤ)} ×ˢ Icc (-(h:ℤ)) h) ∪ (Icc (-(h:ℤ)) h ×ˢ {(h:ℤ),-(h:ℤ)})

lemma strip_card {h : ℕ} (hh : 0 < h) : (strip h).card ≤ 12*h := by
  have h2 : ({(h:ℤ),-(h:ℤ)} : Finset ℤ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  unfold strip
  apply (card_union_le _ _).trans
  rw [card_product,card_product,Int.card_Icc]
  nlinarith [show ((h:ℤ)+1- -(h:ℤ)).toNat = 2*h+1 by omega]

lemma strip_mem (p : Pair) : (A p,B p) ∈ strip (height p) := by
  simp only [strip,mem_union,mem_product,mem_insert,mem_singleton,mem_Icc,
    ← Int.natAbs_eq_iff,height]
  omega

def slot (p : Pair) :=
  if (B p).natAbs ≤ (A p).natAbs then 4*V p/height p else 2*U p/height p

lemma slotInj {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (he : slot p = slot q) : p = q := by
  have hl := collisionLine hp hq hg hw hgg ha hb
  have hh := (heightBounds hp hg).1
  unfold slot height at he
  unfold height at hh
  rw [← ha,← hb] at he
  by_cases h : (B p).natAbs ≤ (A p).natAbs
  · rw [if_pos h,if_pos h,max_eq_left h] at he
    rw [max_eq_left h] at hh
    have hdiv := copDiv (cop p hg) hl
    have hv : 4*V p = 4*V q := divEqual (by push_cast only [Nat.cast_mul,Nat.cast_ofNat]; exact hdiv) he
    have hv' : V p = V q := by omega
    rw [hv',sub_self,mul_zero,add_zero] at hl
    have hu := (mul_eq_zero.mp hl).resolve_left (Int.natAbs_ne_zero.mp hh.ne')
    exact extPair hp hq hw hgg ha hb (by omega) hv'
  · rw [if_neg h,if_neg h,max_eq_right (le_of_not_ge h)] at he
    rw [max_eq_right (le_of_not_ge h)] at hh
    rw [add_comm] at hl
    have hdiv := copDiv (cop p hg).symm hl
    have hu : 2*U p = 2*U q := divEqual (by push_cast only [Nat.cast_mul,Nat.cast_ofNat]; exact hdiv) he
    have hu' : U p = U q := by omega
    rw [hu',sub_self,mul_zero,add_zero] at hl
    have hv := (mul_eq_zero.mp hl).resolve_left (Int.natAbs_ne_zero.mp hh.ne')
    exact extPair hp hq hw hgg ha hb hu' (by omega)

lemma heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
    (s : Finset Pair) (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g ∧ height p=h) :
    s.card ≤ 60*M := by
  let target := strip h ×ˢ range (4*M/h+1)
  have hle : s.card ≤ target.card := by
    apply card_le_card_of_injOn (fun p => ((A p,B p),slot p))
    · intro p hp
      obtain ⟨hfit,_,_,hht⟩ := hs p hp
      have hu := hfit.2.1
      have hv := hfit.2.2.1
      apply mem_product.mpr
      refine ⟨by rw [← hht]; exact strip_mem p,mem_range.mpr ?_⟩
      change slot p < _
      unfold slot
      rw [hht]
      split <;> exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro p hp q hq he
      obtain ⟨hp',hw,hgp,_⟩ := hs p hp
      obtain ⟨hq',hw',hgq,_⟩ := hs q hq
      simp only [Prod.mk.injEq] at he
      exact slotInj hp' hq' (by omega) (hw.trans hw'.symm) (hgp.trans hgq.symm)
        he.1.1 he.1.2 he.2
  apply hle.trans
  unfold target
  rw [card_product,card_range]
  exact (Nat.mul_le_mul_right _ (strip_card hh)).trans (by nlinarith [Nat.mul_div_le (4*M) h])

lemma fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset Pair)
    (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g) :
    s.card ≤ M/g * (60*M) := by
  have hh : ∀ p ∈ s, height p ∈ Icc 1 (M/g) := by
    intro p hp
    obtain ⟨hfit,_,hgp⟩ := hs p hp
    have hb := heightBounds hfit (hgp.symm ▸ hg)
    rw [hgp] at hb
    exact mem_Icc.mpr ⟨hb.1,(Nat.le_div_iff_mul_le hg).mpr hb.2⟩
  have hl : s.card ≤ (Icc 1 (M/g)).card * (60*M) := by
    apply fibers height hh
    intro h hmem v hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hmem
    apply heightCount (x := x) (w := w) hg h1 (h2.trans (Nat.div_le_self _ _))
    intro p hp
    obtain ⟨hs',hh'⟩ := hv p hp
    obtain ⟨hfit,hw,hgp⟩ := hs p hs'
    exact ⟨hfit,hw,hgp,hh'⟩
  simpa using hl

def Valid (H x : ℕ) (p : Pair) := Fits (H^2) x p ∧ W p < H

lemma chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t^10 ≤ g)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ G p=g) :
    s.card ≤ (8*H/t) * (H^2/t^10 * (60*H^2)) := by
  have ht10 : 0 < t^10 := by positivity
  have hg := ht10.trans_le htg
  have hw (p) (hp : p ∈ s) : W p ∈ roots x g H := by
    obtain ⟨⟨hfit,hw⟩,hgp⟩ := hs p hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr hw,?_⟩
    rw [collision hfit,hgp]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hr := (Nat.le_div_iff_mul_le ht).mpr (rootBound x htg ht htH)
  apply le_trans _ (Nat.mul_le_mul_right _ hr)
  apply fibers W hw
  intro w _ v hv
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.div_le_div_left htg ht10))
  apply fixedCount (x := x) (w := w) hg
  intro p hp
  obtain ⟨hsp,hwp⟩ := hv p hp
  exact ⟨(hs p hsp).1.1,hwp,(hs p hsp).2⟩

lemma bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p ∧ G p < (2*t)^10) :
    s.card * t ≤ 491520 * H^5 := by
  have hc : s.card ≤ (Ico (t^10) ((2*t)^10)).card * ((8*H/t) * (H^2/t^10 * (60*H^2))) := by
    apply fibers G (fun p hp => mem_Ico.mpr (hs p hp).2)
    intro g hmem v hv
    apply chunkCount (x := x) ht htH (mem_Ico.mp hmem).1
    intro p hp
    exact ⟨(hs p (hv p hp).1).1,(hv p hp).2⟩
  have hb : (Ico (t^10) ((2*t)^10)).card ≤ 1024*t^10 := by
    rw [Nat.card_Ico,mul_pow]; norm_num
  calc
    _ ≤ 1024*t^10 * ((8*H/t) * (H^2/t^10 * (60*H^2))) * t :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hb))
    _ = 1024 * (8*H/t*t) * (H^2/t^10*t^10) * (60*H^2) := by ring
    _ ≤ 1024 * (8*H) * H^2 * (60*H^2) := by
      gcongr 1024 * ?_ * ?_ * (60*H^2) <;> apply Nat.div_mul_le_self
    _ = _ := by ring

lemma offCount {H x t : ℕ} (ht : 0 < t)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p) :
    s.card * t ≤ 983040 * H^5 := by
  by_cases htH : t ≤ H
  · have ha : (s.filter (fun p => G p < (2*t)^10)).card * t ≤ 491520 * H^5 := by
      apply bandCount (x := x) ht htH
      intro p hp
      obtain ⟨hp',hg⟩ := mem_filter.mp hp
      exact ⟨(hs p hp').1,(hs p hp').2,hg⟩
    have hb : (s.filter (fun p => ¬G p < (2*t)^10)).card * (2*t) ≤ 983040 * H^5 := by
      apply offCount (x := x) (by omega)
      intro p hp
      obtain ⟨hp',hg⟩ := mem_filter.mp hp
      exact ⟨(hs p hp').1,le_of_not_gt hg⟩
    rw [← card_filter_add_card_filter_not (s := s) (fun p => G p < (2*t)^10)]
    linarith
  · have hem : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨⟨hf,_⟩,hg⟩ := hs p hp
      obtain ⟨hh,hm⟩ := heightBounds hf ((show 0 < t^10 by positivity).trans_le hg)
      have hle : G p ≤ H^2 := (Nat.le_mul_of_pos_left _ hh).trans hm
      have hlo := Nat.pow_lt_pow_left (lt_of_not_ge htH) (by decide : 2 ≠ 0)
      have ht2 : t^2 ≤ t^10 := Nat.pow_le_pow_right ht (by decide)
      omega
    simp [hem]
termination_by H + 1 - t
decreasing_by omega

lemma diagCount {H x : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, Valid H x p ∧ G p = 0) : s.card ≤ H^4 := by
  have he (p : Pair) (hp : p ∈ s) : U p = I p ∧ V p = J p ∧ W p = x := by
    obtain ⟨⟨hf,_⟩,hg⟩ := hs p hp
    have h := collision hf
    rw [hg] at h
    norm_num at h
    obtain ⟨hu,hv⟩ := Nat.gcd_eq_zero_iff.mp hg
    unfold du at hu
    unfold dv at hv
    refine ⟨by omega,by omega,?_⟩
    have hw : W p ^ 4 = x ^ 4 := by exact_mod_cast (sub_eq_zero.mp h)
    exact (Nat.pow_left_injective (by decide : 4 ≠ 0)) hw
  have hle : s.card ≤ (range (H^2) ×ˢ range (H^2)).card := by
    apply card_le_card_of_injOn (fun p => (U p,V p))
    · intro p hp
      have hf := (hs p hp).1.1
      exact mem_product.mpr ⟨mem_range.mpr hf.2.1,mem_range.mpr hf.2.2.1⟩
    · intro p hp q hq h
      obtain ⟨hup,hvp,hwp⟩ := he p hp
      obtain ⟨huq,hvq,hwq⟩ := he q hq
      have hx := (hs p hp).1.1.1.trans (hs q hq).1.1.1.symm
      have hu : U p = U q := congrArg Prod.fst h
      have hv : V p = V q := congrArg Prod.snd h
      exact Prod.ext (Prod.ext hx h) (Prod.ext (hwp.trans hwq.symm)
        (Prod.ext (hup.symm.trans (hu.trans huq)) (hvp.symm.trans (hv.trans hvq))))
  rw [card_product,card_range,← pow_add] at hle
  exact hle

lemma collisionCount {H : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, X p < H ∧ Valid H (X p) p) : s.card ≤ 983041 * H^6 := by
  have hle : s.card ≤ (range H).card * (983041 * H^5) := by
    apply fibers X (fun p hp => mem_range.mpr (hs p hp).1)
    intro x _ v hv
    have hh (p) (hp : p ∈ v) : Valid H x p := by
      obtain ⟨hp',hx⟩ := hv p hp
      rw [← hx];exact (hs p hp').2
    have hd := diagCount (x := x) (H := H) (v.filter (fun p => G p = 0))
      (fun p hp => ⟨hh p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
    have ho := offCount (x := x) (H := H) (t := 1) (by decide)
      (v.filter (fun p => G p ≠ 0))
      (fun p hp => ⟨hh p (mem_filter.mp hp).1,by
        have := (mem_filter.mp hp).2
        exact Nat.pos_of_ne_zero this⟩)
    have he := card_filter_add_card_filter_not (s := v) (fun p => G p = 0)
    have hpow : H^4 ≤ H^5 := by
      rcases H.eq_zero_or_pos with rfl|h
      · decide
      · exact Nat.pow_le_pow_right h (by decide)
    linarith
  rw [card_range] at hle
  exact hle.trans_eq (by ring)

lemma imageSquare (s : Finset Point) :
    s.card ^ 2 ≤ (s.image F).card * ((s ×ˢ s).filter (fun p => F p.1 = F p.2)).card := by
  let pairs := (s ×ˢ s).filter (fun p => F p.1 = F p.2)
  let fiber (i : ℕ) := s.filter (fun p => F p = i)
  have h1 : s.card = ∑ i ∈ s.image F, (fiber i).card :=
    card_eq_sum_card_fiberwise (f := F) (fun _ hp => mem_image_of_mem _ hp)
  have h2 : pairs.card = ∑ i ∈ s.image F, (fiber i).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Pair => F p.1) (t := s.image F)
      (s := pairs) (fun _ hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro i _
    have he : pairs.filter (fun p => F p.1 = i) = fiber i ×ˢ fiber i := by
      ext p
      simp only [pairs,fiber,mem_filter,mem_product]
      grind
    rw [he,card_product,sq]
  have hh := sum_mul_sq_le_sq_mul_sq (s.image F) (fun _ => (1:ℕ)) (fun i => (fiber i).card)
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← h1,← h2] using hh

def box (H : ℕ) : Finset Point := range H ×ˢ range (H^2) ×ˢ range (H^2)

lemma boxLower (H : ℕ) : H^4 ≤ 983041 * ((box H).image F).card := by
  rcases H.eq_zero_or_pos with rfl|hh
  · simp
  have hc : (((box H) ×ˢ (box H)).filter (fun p => F p.1 = F p.2)).card ≤ 983041*H^6 := by
    apply collisionCount
    intro p hp
    simp only [box,mem_filter,mem_product,mem_range] at hp
    obtain ⟨⟨⟨hx,hu,hv⟩,hw,hi,hj⟩,he⟩ := hp
    exact ⟨hx,⟨rfl,hu,hv,hi,hj,he⟩,hw⟩
  have hb := (imageSquare (box H)).trans (Nat.mul_le_mul_left _ hc)
  have hb' : (box H).card = H^5 := by simp [box]; ring
  rw [hb'] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^6 by positivity)
  calc
    H^4 * H^6 = (H^5)^2 := by ring
    _ ≤ _ := hb
    _ = _ := by ring

lemma boxUpper {H : ℕ} {p : Point} (hp : p ∈ box H) : F p < 64*H^4 := by
  rcases p with ⟨x,u,v⟩
  simp only [box,mem_product,mem_range] at hp
  obtain ⟨hx,hu,hv⟩ := hp
  have h1 := Nat.pow_lt_pow_left hx (by decide : 4 ≠ 0)
  have h2 := Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)
  have h3 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  rw [← pow_mul] at h2 h3
  have h4 := Nat.le_self_pow (by decide : 2 ≠ 0) v
  dsimp [F]
  norm_num at h2 h3
  omega

open scoped Classical in
lemma manyDouble (H : ℕ) :
    H^4 ≤ 983041 * ((range (64*H^4)).filter (fun n => 1 < a n)).card := by
  apply (boxLower H).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  exact mem_filter.mpr ⟨mem_range.mpr (boxUpper hp),doubleF p⟩

end Density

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

def LocalChoice (n p i : ℕ) : Prop :=
  ∀ x r : ℕ, n = x^4+r → x ≡ i [MOD p] →
    (p = 11 → ¬IsSquare r) ∧ (p = 19 → ¬IsSquare (24*r+1)) ∧
    (p = 7 → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1) ∧
    ¬Bad 2 (8*r+1) (if p=125 then 5 else p) ∧ ¬Bad 3 (6*r+1) (if p=125 then 5 else p)

def fiveTrial (t : ZMod 125) : ZMod 125 :=
  let k := t.val/5
  if t.val%5 = 4 then 1+5*((19*k+5*k^2 : ℕ) : ZMod 125) else if t.val%5 = 3 then 1 else 0

lemma fiveTable : ∀ t : ZMod 125,
      let u := fiveTrial t
      let A := 8*(t-u^4)+1
      let B := 6*(t-u^4)+1
      (A.val%5 ≠ 0 ∨ A.val = 25) ∧ B.val%5 ≠ 0 := by decide +kernel

lemma atFive (n : ℕ) : ∃ i, LocalChoice n 125 i := by
  let u := fiveTrial n
  have hu := fiveTable n
  refine ⟨u.val,?_⟩
  intro x r he hx
  have hu' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  rw [ZMod.natCast_zmod_val] at hu'
  have hr : (n:ZMod 125)-u^4 = r := by rw [← hu',he];push_cast;ring
  dsimp only at hu
  rw [hr] at hu
  have h1 : ((8*r+1:ℕ) : ZMod 125).val % 5 ≠ 0 ∨ ((8*r+1:ℕ) : ZMod 125).val = 25 := by
    push_cast; exact hu.1
  have h2 : ((6*r+1:ℕ) : ZMod 125).val % 5 ≠ 0 := by push_cast; exact hu.2
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 125)] at h1 h2
  clear hu hu' he hx hr
  simp only [show (125:ℕ) ≠ 11 by decide,show (125:ℕ) ≠ 19 by decide,
    show (125:ℕ) ≠ 7 by decide, false_implies,true_and,if_true]
  constructor
  · intro hf
    have hd := bad_dvd hf
    have h25' := h1.resolve_left (not_not.mpr (Nat.dvd_iff_mod_eq_zero.mp hd))
    have h25 : 25 ∣ 8*r+1 := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 125),h25']
    have hn : ¬125 ∣ 8*r+1 := by rw [Nat.dvd_iff_mod_eq_zero,h25'];decide
    have hlow := (hf.1.pow_dvd_iff_le_factorization (by omega : 8*r+1 ≠ 0)).mp
      (show 5^2 ∣ 8*r+1 from h25)
    have hhi : ¬ 3 ≤ (8*r+1).factorization 5 :=
      mt (hf.1.pow_dvd_iff_le_factorization (by omega : 8*r+1 ≠ 0)).mpr hn
    obtain ⟨k,hk⟩ := hf.2.2
    omega
  · intro hf
    exact h2 (Nat.dvd_iff_mod_eq_zero.mp (bad_dvd hf))

lemma atSeven (n : ℕ) : ∃ i, LocalChoice n 7 i := by
  have h : ∀ t : ZMod 7, ∃ u : ZMod 7,
      8*(t-u^4)+1 ≠ 0 ∧ ((∃ k : ZMod 7, t=k^4+1) → 6*(t-u^4)+1 = 0) := by decide
  obtain ⟨u,hu⟩ := h n
  refine ⟨u.val,?_⟩
  intro x r he hx
  have hu' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  rw [ZMod.natCast_zmod_val] at hu'
  have hr : (n:ZMod 7)-u^4 = r := by rw [← hu',he];push_cast;ring
  rw [hr] at hu
  refine ⟨fun h => by omega,fun h => by omega,?_,?_,?_⟩
  · rintro _ ⟨k,hk⟩
    have hk' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
    push_cast at hk'
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hu.2 ⟨k,hk'⟩
  · intro hbad
    have hd := (ZMod.natCast_eq_zero_iff _ 7).mpr (bad_dvd hbad)
    push_cast at hd
    exact hu.1 hd
  · intro hbad
    exact hbad.2.1 (by change IsSquare (-(↑(3:ℕ) : ZMod 7)); norm_num; exact splits3 (by decide) (by decide))

def Pass (p : ℕ) [NeZero p] : Prop := ∀ t : ZMod p, ∃ u : ZMod p,
    let r := t-u^4
    8*r+1 ≠ 0 ∧ 6*r+1 ≠ 0 ∧
    (p=11 → ∀ k : ZMod p, r ≠ k*k) ∧ (p=19 → ∀ k : ZMod p, 24*r+1 ≠ k*k)

lemma atOther {p : ℕ} [NeZero p] (h : Pass p) (h7 : p ≠ 7) (h125 : p ≠ 125) (n : ℕ) :
    ∃ i, LocalChoice n p i := by
  obtain ⟨u,hu⟩ := h n
  refine ⟨u.val,?_⟩
  intro x r he hx
  have hu' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  rw [ZMod.natCast_zmod_val] at hu'
  have hr : (n:ZMod p)-u^4 = r := by rw [← hu',he];push_cast;ring
  dsimp only at hu
  rw [hr] at hu
  rw [if_neg h125]
  refine ⟨?_,?_,fun h => (h7 h).elim,?_,?_⟩
  · rintro hp ⟨k,hk⟩
    apply hu.2.2.1 hp k
    rw [hk,Nat.cast_mul]
  · rintro hp ⟨k,hk⟩
    apply hu.2.2.2 hp k
    exact_mod_cast congrArg (fun m : ℕ => (m:ZMod p)) hk
  · intro hbad
    have hd := (ZMod.natCast_eq_zero_iff _ p).mpr (bad_dvd hbad)
    push_cast at hd
    exact hu.1 hd
  · intro hbad
    have hd := (ZMod.natCast_eq_zero_iff _ p).mpr (bad_dvd hbad)
    push_cast at hd
    exact hu.2.1 hd

def baseSet : Finset ℕ := {125,7,11,13,17,19,23,29,31,37}
def step : ℕ := 30919742228375

lemma baseChoice (n p : ℕ) (hp : p ∈ baseSet) : ∃ i, LocalChoice n p i := by
  simp only [baseSet,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atFive n
  · exact atSeven n
  all_goals exact atOther (by unfold Pass;decide +kernel) (by decide) (by decide) n

lemma stepProd : step = ∏ p ∈ baseSet, p := by decide

lemma stepNZ {p : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p) : (step:ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,stepProd,hp.prime.dvd_finsetProd_iff]
  rintro ⟨q,hq,h⟩
  by_cases he : q = 125
  · subst q
    have := hp.dvd_of_dvd_pow (show p ∣ 5^3 from h)
    have := Nat.le_of_dvd (by decide : 0 < 5) this
    omega
  · simp only [baseSet,mem_insert,mem_singleton] at hq
    have := Nat.le_of_dvd (by omega : 0 < q) h
    omega

def Base (n r : ℕ) : Prop := ¬IsSquare r ∧ ¬IsSquare (24*r+1) ∧
  ((∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1) ∧
  ∀ p : ℕ, p.Prime → p < 41 → ¬ Bad 2 (8*r+1) p ∧ ¬ Bad 3 (6*r+1) p

lemma baseProg (n : ℕ) :
    ∃ a < step, ∀ x r, n=x^4+r → x ≡ a [MOD step] → Base n r := by
  have he (p : ℕ) : ∃ i, p ∈ baseSet → LocalChoice n p i := by
    by_cases hp : p ∈ baseSet
    · obtain ⟨i,hi⟩ := baseChoice n p hp
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,by simp [hp]⟩
  choose f hf using he
  have hn : ∀ p ∈ baseSet, id p ≠ 0 := by decide
  have hc' : ∀ p ∈ baseSet, ∀ q ∈ baseSet, p ≠ q → Nat.Coprime p q := by decide
  have hc : (↑baseSet : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne => hc' p hp q hq hne
  let a := Nat.chineseRemainderOfFinset f id baseSet hn hc
  refine ⟨a.val,by rw [stepProd]; exact Nat.chineseRemainderOfFinset_lt_prod f id hn hc,?_⟩
  intro x r hxr hx
  rw [stepProd] at hx
  have choice (p) (hp : p ∈ baseSet) :=
    hf p hp x r hxr ((hx.of_dvd (dvd_prod_of_mem (fun t => t) hp)).trans (a.property p hp))
  refine ⟨(choice 11 (by decide)).1 rfl,(choice 19 (by decide)).2.1 rfl,
    (choice 7 (by decide)).2.2.1 rfl,?_⟩
  intro p hp hl
  have hall : ∀ i : Fin 41, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val ∈ baseSet := by decide
  rcases hall ⟨p,hl⟩ hp with h|h|h|h
  · change p=2 at h; subst p
    exact ⟨fun hb => by have := bad_dvd hb;omega,fun hb => by have := bad_dvd hb;omega⟩
  · change p=3 at h; subst p
    exact ⟨fun hb => by have := bad_residue hb;omega,fun hb => by have := bad_dvd hb;omega⟩
  · change p=5 at h; subst p
    exact (choice 125 (by decide)).2.2.2
  · simpa only [if_neg (show p ≠ 125 by omega)] using (choice p h).2.2.2

def quartic (n a c : ℕ) : Residues := fun p =>
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    (((X^4 - C (((c:ZMod p)*n+1)/c)).roots).toFinset).image
      (fun x => (x-a)/(step:ZMod p))
  else ∅

lemma quarticSize (n a c p : ℕ) (hp : Nat.Prime p) : (quartic n a c p).card ≤ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [quartic,dif_pos hp]
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C])))

lemma quarticContains {n a p i r c : ℕ} (hp : Nat.Prime p) (hl : 41 ≤ p)
    (hc : c = 6 ∨ c = 8) (he : n = (a+step*i)^4+r) (hd : p ∣ c*r+1) :
    (i:ZMod p) ∈ quartic n a c p := by
  let : Fact p.Prime := ⟨hp⟩
  have hc' : (c:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  rw [quartic,dif_pos hp]
  refine mem_image.mpr ⟨(a:ZMod p)+step*i,?_,?_⟩
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 4) _)]
    rw [Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff hc']
    have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [he]
    push_cast at hr ⊢
    linear_combination -hr
  · rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (stepNZ hp hl)]

def bothSets (n a : ℕ) : Residues := fun p => quartic n a 8 p ∪ quartic n a 6 p
lemma bothSize (n a p : ℕ) (hp : Nat.Prime p) : (bothSets n a p).card ≤ 8 :=
  (card_union_le _ _).trans (Nat.add_le_add (quarticSize _ _ _ _ hp) (quarticSize _ _ _ _ hp))

lemma roughBoth {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 32 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+step*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 41 ≤ p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 ∧ ¬p ∣ 6*r+1 := by
  let P := (range (Z+1)).filter (fun p => p.Prime ∧ 41 ≤ p)
  let L := E.filter (fun p => p.Prime ∧ Z < p ∧ 41 ≤ p)
  have hs : Allowed (bothSets n a) Z P := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    rw [width,if_neg (not_lt.mpr h3)]
    exact ⟨h2,by omega,Nat.le_of_lt_succ (mem_range.mp h1),bothSize n a p h2⟩
  have ht (p) (hp : p ∈ L) : p.Prime ∧ Z < p ∧ (bothSets n a p).card ≤ 8 := by
    obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hp
    exact ⟨h1,h2,bothSize n a p h1⟩
  have hsize := lt_of_le_of_lt (Nat.mul_le_mul_left 32 (card_filter_le E _ : L.card ≤ E.card)) hE
  obtain ⟨i,hi,h⟩ := avoidMore (R := 8) hz hs ht hsize
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ
  have hmem : p ∈ P ∪ L := by
    apply mem_union.mpr
    by_cases hsmall : p ≤ Z
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩)
    · exact .inr (mem_filter.mpr ⟨hZ.resolve_left hsmall,hp,by omega,hl⟩)
  exact ⟨fun hd => h p hmem (mem_union_left _ (quarticContains hp hl (.inr rfl) he hd)),
    fun hd => h p hmem (mem_union_right _ (quarticContains hp hl (.inl rfl) he hd))⟩

lemma pairedSelection {n Z L : ℕ} (hz : 1 ≤ Z) (hL : (L + step*Z^801)^4 ≤ n)
    (E : Finset ℕ) (hE : 32*E.card < Z) :
    ∃ x r, L ≤ x ∧ x < L+step*Z^801 ∧ n=x^4+r ∧ Base n r ∧
      ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p ∧ p ∉ E := by
  obtain ⟨u,hu,h⟩ := baseProg n
  let a := L+((u+step-L%step)%step)
  have ha : L ≤ a ∧ a < L+step := by unfold a step;omega
  have hac : a ≡ u [MOD step] := by unfold a Nat.ModEq step;omega
  obtain ⟨i,hi,hr⟩ : ∃ i < Z^801, ∀ r, n = (a+step*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 41 ≤ p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 ∧ ¬p ∣ 6*r+1 := by
    rcases hz.eq_or_lt with h1|h1
    · subst Z
      have he : E = ∅ := card_eq_zero.mp (by omega)
      subst E
      exact ⟨0,by simp,fun r _ p _ _ h => by simp at h;omega⟩
    · exact roughBoth h1 n a E hE
  have hx : a+step*i < L+step*Z^801 := by unfold step at *;omega
  have he : a+step*i ≡ u [MOD step] := by
    apply Nat.ModEq.trans _ hac
    simp [Nat.ModEq,Nat.add_mod]
  have hn : (a+step*i)^4 ≤ n := (Nat.pow_le_pow_left hx.le 4).trans hL
  obtain ⟨r,hr'⟩ := Nat.exists_eq_add_of_le hn
  have hb := h _ r hr' he
  refine ⟨a+step*i,r,by omega,hx,hr',hb,?_⟩
  intro p hp
  have hpp := hp.elim (fun h => h.1) (fun h => h.1)
  have hl : 41 ≤ p := by
    by_contra! ht
    exact (not_or.mpr (hb.2.2.2 _ hpp ht)) hp
  have ht : ¬(p ≤ Z ∨ p ∈ E) := by
    intro h'
    have hnd := hr r hr' p hpp hl h'
    exact hp.elim (fun hh => hnd.1 (bad_dvd hh)) (fun hh => hnd.2 (bad_dvd hh))
  exact ⟨by omega,fun h => ht (.inr h)⟩

lemma nineteen (n : ℕ) :
    ∃ x z : ℕ, x<19 ∧ z<19 ∧ x≠z ∧
    ∀ i r, (i=x ∨ i=z) → n=i^4+r → ¬IsSquare r ∧ ¬IsSquare (24*r+1) := by
  let test (t u : ZMod 19) := ∀ k : ZMod 19, t-u^4 ≠ k*k ∧ 24*(t-u^4)+1 ≠ k*k
  have ht : ∀ t : ZMod 19, ∃ x z : ZMod 19, x≠z ∧ test t x ∧ test t z := by
    unfold test
    decide +kernel
  obtain ⟨x,z,hne,hx,hz⟩ := ht n
  refine ⟨x.val,z.val,x.val_lt,z.val_lt,fun h => hne (ZMod.val_injective _ h),?_⟩
  intro i r hi he
  have h : test n i := by
    rcases hi with rfl|rfl <;> rw [ZMod.natCast_zmod_val] <;> assumption
  have hr : (n : ZMod 19)-i^4 = r := by rw [he];push_cast;ring
  unfold test at h
  rw [hr] at h
  constructor
  · rintro ⟨k,hk⟩
    apply (h k).1
    rw [hk,Nat.cast_mul]
  · rintro ⟨k,hk⟩
    apply (h k).2
    exact_mod_cast congrArg (fun m : ℕ => (m:ZMod 19)) hk

set_option exponentiation.threshold 4096

def Joint (n x : ℕ) : Prop :=
  ∃ r, n=x^4+r ∧ ¬IsSquare r ∧ ¬IsSquare (24*r+1) ∧
    ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1) ∧
    ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → 8*n+1 < p^3242

lemma jointFromBase {Z x n r : ℕ} (hl : n < (2*step*(Z+1)^801)^4)
    (he : n = x^4+r) (hb : Base n r)
    (h : ∀ p, Bad 2 (8*r+1) p ∨ Bad 3 (6*r+1) p → Z < p) : Joint n x := by
  refine ⟨r,he,hb.1,hb.2.1,fun _ => hb.2.2.1,?_⟩
  intro p hp
  have hz := h p hp
  have h41 : 41 ≤ p := by
    by_contra! ht
    exact (not_or.mpr (hb.2.2.2 _ (hp.elim (fun h => h.1) (fun h => h.1)) ht)) hp
  have h2 : 9 ≤ p^2 := le_trans (by decide) (Nat.pow_le_pow_left h41 2)
  have h9 : 2*step ≤ p^9 := le_trans (by decide) (Nat.pow_le_pow_left h41 9)
  calc
    _ < 9 * (2*step*(Z+1)^801)^4 := by omega
    _ ≤ p^2 * (p^9*p^801)^4 :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.mul_le_mul h9 (Nat.pow_le_pow_left hz 801)) 4)
    _ = _ := by rw [← pow_add,← pow_mul,← pow_add]

lemma twoJoint (n : ℕ) (hn : 1048576 ≤ n) : ∃ x z, x≠z ∧ Joint n x ∧ Joint n z := by
  by_cases h : n < (2*step)^4
  · obtain ⟨x,z,hx,hz,hxz,hh⟩ := nineteen n
    have works (i : ℕ) (hi : i = x ∨ i = z) : Joint n i := by
      have hi4 : i^4 ≤ n := (Nat.pow_le_pow_left (by omega : i ≤ 19) 4).trans (by omega)
      obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le hi4
      refine ⟨r,he,(hh i r hi he).1,(hh i r hi he).2,fun hl => (hl.not_gt h).elim,?_⟩
      intro p hp
      have h2 := (hp.elim (fun h => h.1) (fun h => h.1)).two_le
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left h2 3242)
      exact lt_of_lt_of_le (show 8*n+1 < 9*(2*step)^4 by omega) (by decide +kernel)
    exact ⟨x,z,hxz,works _ (.inl rfl),works _ (.inr rfl)⟩
  · let f (j : ℕ) := (2*step*(j+1)^801)^4
    obtain ⟨j,hj,hj'⟩ := greedy (n := n) (f := f) (fun i => by
      have h1 := Nat.le_self_pow (by decide : 801 ≠ 0) (i+1)
      have h2 := Nat.le_self_pow (by decide : 4 ≠ 0) (2*step*(i+1)^801)
      unfold f step at *
      omega) (by simpa [f] using le_of_not_gt h)
    let Z := j+1
    change (2*step*Z^801)^4 ≤ n at hj
    change n < (2*step*(Z+1)^801)^4 at hj'
    have hZ : 1 ≤ Z := Nat.succ_pos _
    have hE : 32*(∅ : Finset ℕ).card < Z := by simp; omega
    obtain ⟨x,r,_,hx,he,hb,hp⟩ := pairedSelection (L:=0) (n:=n) hZ
      ((Nat.pow_le_pow_left (by unfold step;omega) 4).trans hj) ∅ hE
    obtain ⟨z,t,hz,_,he',hb',hp'⟩ := pairedSelection (L:=step*Z^801) (n:=n) hZ
      ((Nat.pow_le_pow_left (by unfold step;omega) 4).trans hj) ∅ hE
    exact ⟨x,z,by omega,jointFromBase hj' he hb (fun _ h => (hp _ h).1),
      jointFromBase hj' he' hb' (fun _ h => (hp' _ h).1)⟩
open scoped Classical
def flaws (d m : ℕ) := m.primeFactors.filter (Bad d m)

lemma memFlaws {p d m : ℕ} : p ∈ flaws d m ↔ Bad d m p := by
  rw [flaws,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Nat.mem_primeFactors.mpr ⟨h.1,bad_dvd h,fun he => by have hh := h.2.2; simp [he] at hh⟩,h⟩⟩

def defects (d m : ℕ) := ∑ p ∈ flaws d m, m.factorization p

lemma cardDefects (d m : ℕ) : (flaws d m).card ≤ defects d m := by
  apply le_trans (b := ∑ _p ∈ flaws d m, (1:ℕ)) (by simp)
  apply sum_le_sum
  intro p hp
  have h := memFlaws.mp hp
  exact h.1.factorization_pos_of_dvd (fun he => by have hh := h.2.2; simp [he] at hh) (bad_dvd h)

lemma defectsBound {d m K : ℕ} (hm : 0 < m)
    (hh : ∀ p, Bad d m p → m < p^K) : defects d m < K ∨ K = 0 := by
  by_cases hk : K = 0
  · exact .inr hk
  left
  rcases (flaws d m).eq_empty_or_nonempty with h|h
  · simp [defects,h]; omega
  let p := (flaws d m).min' h
  have hp := memFlaws.mp ((flaws d m).min'_mem h)
  have hpow : p^defects d m ≤ m := by
    rw [defects,← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ q ∈ flaws d m, q^m.factorization q :=
        prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => Nat.pow_le_pow_left ((flaws d m).min'_le q hq) _)
      _ ≤ ∏ q ∈ m.primeFactors, q^m.factorization q := by
        apply prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        intro q hq _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  exact (Nat.pow_lt_pow_iff_right hp.1.one_lt).mp
    (hpow.trans_lt (lt_of_le_of_lt (by omega) (hh p hp)))

lemma stripFlaws {d m : ℕ} (hd0 : d=2 ∨ d=3) (hm : m%2=1) :
    ∃ a b : ℕ, m = (∏ p ∈ flaws d m,p) * (a^2+d*b^2) := by
  let t := ∏ p ∈ flaws d m,p
  have hd : t ∣ m := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd m)
    exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  obtain ⟨k,hk⟩ := hd
  have hdo : t ≠ 0 := by intro h; rw [h,zero_mul] at hk;omega
  have hko : k%2=1 := by
    by_contra hh
    have : 2 ∣ m := hk ▸ dvd_mul_of_dvd_right (show 2 ∣ k by omega) _
    omega
  have hpr (p) (hp : p ∈ flaws d m) := (memFlaws.mp hp).1
  have hdval (p : ℕ) : t.factorization p = if p ∈ flaws d m then 1 else 0 := by
    unfold t
    rw [Nat.factorization_prod (fun q h => (hpr q h).ne_zero),Finsupp.finsetSum_apply]
    trans ∑ q ∈ flaws d m, if q=p then (1:ℕ) else 0
    · apply sum_congr rfl
      intro q hq
      rw [(hpr q hq).factorization,Finsupp.single_apply]
    · rw [sum_ite_eq']
  have hclear (p) : ¬ Bad d k p := by
    rintro ⟨hp,hn,ho⟩
    have hv : m.factorization p = t.factorization p + k.factorization p := by
      rw [hk,Nat.factorization_mul hdo (by omega),Finsupp.add_apply]
    by_cases hm : p ∈ flaws d m
    · have hodd := (memFlaws.mp hm).2.2
      rw [hv,hdval,if_pos hm] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (Odd.add_odd odd_one ho)
    · apply hm
      apply memFlaws.mpr
      refine ⟨hp,hn,?_⟩
      rwa [hv,hdval,if_neg hm,zero_add]
  obtain ⟨a,b,he⟩ := normOfNoBad hd0 hko hclear
  exact ⟨a,b,hk.trans (congrArg (t * ·) he)⟩


lemma factorsParity (d m : ℕ) : defects d m % 2 = (flaws d m).card % 2 := by
  suffices h : ∀ s ⊆ flaws d m, (∑ p ∈ s, m.factorization p) % 2 = s.card % 2 from
    h _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hs
    rw [sum_insert hp,card_insert_of_notMem hp]
    have h := ih ((subset_insert p s).trans hs)
    obtain ⟨k,hk⟩ := (memFlaws.mp (hs (mem_insert_self _ _))).2.2
    omega

lemma even2 (r : ℕ) : (flaws 2 (8*r+1)).card % 2 = 0 := by
  have h (s : Finset ℕ) (hs : s ⊆ flaws 2 (8*r+1)) :
      let t := (∏ p ∈ s, p) % 8
      (s.card%2=0 ∧ (t=1 ∨ t=3)) ∨ (s.card%2=1 ∧ (t=5 ∨ t=7)) := by
    induction s using Finset.induction_on with
    | empty => decide
    | @insert p s hp ih =>
      have ht := ih ((subset_insert p s).trans hs)
      have hp' := bad_residue (memFlaws.mp (hs (mem_insert_self _ _)))
      dsimp only at ht ⊢
      rw [prod_insert hp,card_insert_of_notMem hp,Nat.mul_mod]
      rcases ht with ⟨hh,h1|h1⟩|⟨hh,h1|h1⟩ <;>
        rcases hp' with hh'|hh' <;> rw [h1,hh'] <;> omega
  obtain ⟨a,b,he⟩ := stripFlaws (m:=8*r+1) (.inl rfl) (by omega)
  have hm : (↑(∏ p ∈ flaws 2 (8*r+1), p) : ZMod 8) * ((a:ZMod 8)^2+2*(b:ZMod 8)^2) = 1 := by
    have hh := congrArg (fun z : ℕ => (z : ZMod 8)) he.symm
    push_cast at hh ⊢
    simpa only [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add] using hh
  have hh : ∀ t i j : ZMod 8, t*(i^2+2*j^2)=1 → t.val = 1 ∨ t.val = 3 := by decide
  have hh' := hh _ _ _ hm
  rw [ZMod.val_natCast] at hh'
  have h' := h _ (Subset.refl _)
  dsimp only at h'
  omega

lemma bad3residue {r p : ℕ} (hp : Bad 3 (6*r+1) p) : p%3=2 := by
  have hd := bad_dvd hp
  have hnd : ¬3 ∣ p := fun h => by have := dvd_trans h hd; omega
  have hn : p%3 ≠ 1 := fun h1 => hp.2.1 (by simpa using splits3 hp.1 h1)
  omega

lemma even3 (r : ℕ) : (flaws 3 (6*r+1)).card % 2 = 0 := by
  have h (s : Finset ℕ) (hs : s ⊆ flaws 3 (6*r+1)) :
      (∏ p ∈ s, p) % 3 = s.card%2+1 := by
    induction s using Finset.induction_on with
    | empty => decide
    | @insert p s hp ih =>
      have ht := ih ((subset_insert p s).trans hs)
      have hp' := bad3residue (memFlaws.mp (hs (mem_insert_self _ _)))
      rw [prod_insert hp,card_insert_of_notMem hp,Nat.mul_mod,ht,hp']
      rcases show s.card%2=0 ∨ s.card%2=1 by omega with he|he <;> rw [he] <;> omega
  obtain ⟨a,b,he⟩ := stripFlaws (m:=6*r+1) (.inr rfl) (by omega)
  have hm : (↑(∏ p ∈ flaws 3 (6*r+1), p) : ZMod 3) * ((a:ZMod 3)^2+3*(b:ZMod 3)^2) = 1 := by
    have hh := congrArg (fun z : ℕ => (z : ZMod 3)) he.symm
    push_cast at hh ⊢
    simpa only [show (6 : ZMod 3) = 0 by decide, zero_mul, zero_add] using hh
  have hh : ∀ t i j : ZMod 3, t*(i^2+3*j^2)=1 → t.val = 1 := by decide
  have hh' := hh _ _ _ hm
  rw [ZMod.val_natCast,h _ (Subset.refl _)] at hh'
  omega

lemma separate (r : ℕ) : Disjoint (flaws 2 (8*r+1)) (flaws 3 (6*r+1)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have h := memFlaws.mp hp
  have h1 := dvd_mul_of_dvd_right (bad_dvd h) 3
  have h2 := dvd_mul_of_dvd_right (bad_dvd (memFlaws.mp hq)) 4
  have h3 : p ∣ 1 := by rw [show 1 = 4*(6*r+1)-3*(8*r+1) by omega];exact Nat.dvd_sub h2 h1
  exact h.1.not_dvd_one h3

lemma zeroFlaws {m d : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1)
    (h : (flaws d m).card = 0) : LocalNorm d m := by
  apply (local_iff_norm hd hm).mpr
  apply normOfNoBad hd hm
  intro p hp
  have hh := memFlaws.mpr hp
  rw [card_eq_zero.mp h] at hh
  exact notMem_empty p hh

lemma sevenClear {r m : ℕ} (he : 6*r+1 = 7*m) (h : LocalNorm 3 (6*r+1)) :
    LocalNorm 3 m := by
  have hm : m%2=1 := by omega
  apply (local_iff_norm (.inr rfl) hm).mpr
  apply normOfNoBad (.inr rfl) hm
  rintro p ⟨hp,hn,ho⟩
  have hne : p ≠ 7 := by
    rintro rfl
    apply hn
    simpa using (splits3 (p := 7) (by decide) (by decide))
  apply noBad h (by omega) p
  refine ⟨hp,hn,?_⟩
  rwa [he,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 7 from
      mt (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hne),zero_add]

def Narrow (n x r : ℕ) : Prop :=
    n=x^4+r ∧ ¬IsSquare r ∧ ¬IsSquare (24*r+1) ∧
    Even (defects 2 (8*r+1)) ∧ Even (defects 3 (6*r+1)) ∧
    defects 2 (8*r+1) ≤ 3240 ∧ defects 3 (6*r+1) ≤ 3240 ∧
    (∀ p ∈ flaws 2 (8*r+1) ∪ flaws 3 (6*r+1), 8*n+1 < p^3242)

lemma narrowJoint {n x : ℕ} (hx : Joint n x) : ∃ r, Narrow n x r ∧
    ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 7 ∣ 6*r+1) := by
  obtain ⟨r,he,hs,ht,h7,hp⟩ := hx
  have h2 := (defectsBound (d:=2) (m:=8*r+1) (K:=3242) (by omega)
    (fun p h => lt_of_le_of_lt (by omega) (hp p (.inl h)))).resolve_right (by decide)
  have h3 := (defectsBound (d:=3) (m:=6*r+1) (K:=3242) (by omega)
    (fun p h => lt_of_le_of_lt (by omega) (hp p (.inr h)))).resolve_right (by decide)
  have e2 := (factorsParity 2 (8*r+1)).trans (even2 r)
  have e3 := (factorsParity 3 (6*r+1)).trans (even3 r)
  refine ⟨r,⟨he,hs,ht,Nat.even_iff.mpr e2,Nat.even_iff.mpr e3,by omega,by omega,?_⟩,h7⟩
  intro p h
  rw [mem_union,memFlaws,memFlaws] at h
  exact hp p h

lemma narrowObstruction {n : ℕ} (hn : 1048576 ≤ n) (hf : a n ≤ 1) :
    ∃ x r, (∀ y, ¬ P n x y) ∧ Narrow n x r ∧
      2 ≤ (flaws 2 (8*r+1)).card ∧
      ((2*step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) → 2 ≤ (flaws 3 (6*r+1)).card) := by
  obtain ⟨i,j,hne,hi,hj⟩ := twoJoint n hn
  obtain ⟨x,hx,hx'⟩ : ∃ x, (∀ y, ¬ P n x y) ∧ Joint n x := by
    by_cases h : ∃ y, P n i y
    · obtain ⟨y,hy⟩ := h
      refine ⟨j,?_,hj⟩
      intro k hk
      exact hf.not_gt ((Set.one_lt_ncard_iff (finitePairs n)).mpr
        ⟨(i,y),(j,k),hy,hk,fun he => hne (congrArg Prod.fst he)⟩)
    · exact ⟨i,not_exists.mp h,hi⟩
  obtain ⟨r,hr,h7⟩ := narrowJoint hx'
  have hmiss : ¬∃ y, P (x^4+r) x y := by rw [← hr.1]; exact not_exists.mpr hx
  refine ⟨x,r,hx,hr,?_,?_⟩
  · by_contra! h
    have := even2 r
    exact hmiss (squareP (zeroFlaws (.inl rfl) (by omega) (by omega)) hr.2.1)
  · intro hl h
    obtain ⟨m,he⟩ := h7 hl h
    by_contra! h'
    have := even3 r
    exact hmiss (sevenP he (sevenClear he (zeroFlaws (.inr rfl) (by omega) (by omega))))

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
      disjoint_left.mpr (fun {_} h => (hb' _ h).2)⟩
  · exact ⟨r,gapOfMiss hz hhi hr hs (fun p h => (hb p h).1) hy,
      disjoint_left.mpr (fun {_} h => (hb _ h).2)⟩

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
      · exact (hne rfl).elim
      · exact he _ hy'
      · exact (he _ hx').symm
      · exact hd _ hx' _ hy' hne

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

namespace Counts
open Finset
open scoped Classical
noncomputable section

abbrev Pt := ℤ × ℤ

def pts (d m : ℕ) : Finset Pt :=
  let I := Icc (-(m:ℤ)) (m:ℤ)
  (I ×ˢ I).filter (fun z => z.1^2+(d:ℤ)*z.2^2=m)

lemma coordBound {a : ℤ} {m : ℕ} (h : a^2 ≤ m) : a ∈ Icc (-(m:ℤ)) (m:ℤ) := by
  apply mem_Icc.mpr
  constructor <;> nlinarith [show (0:ℤ) ≤ a*(a-1) by
    rcases le_total a 0 with h1|h1
    · exact mul_nonneg_of_nonpos_of_nonpos h1 (by omega)
    · rcases h1.eq_or_lt with h|h
      · rw [← h];simp
      · exact mul_nonneg h.le (by omega),
    show (0:ℤ) ≤ a*(a+1) by
      rcases lt_or_ge a 0 with h1|h1
      · exact mul_nonneg_of_nonpos_of_nonpos h1.le (by omega)
      · exact mul_nonneg h1 (by omega)]

lemma memPts {d m : ℕ} (hd : 0<d) {z : Pt} :
    z ∈ pts d m ↔ z.1^2+(d:ℤ)*z.2^2=m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have h1 : (1:ℤ) ≤ d := by omega
  exact mem_product.mpr ⟨coordBound (by nlinarith [sq_nonneg z.2]),
    coordBound (by nlinarith [sq_nonneg z.1,sq_nonneg z.2])⟩

def C (d m : ℕ) := (pts d m).card
def rot (d : ℕ) (u v : ℤ) (z : Pt) : Pt :=
  (u*z.1-d*v*z.2,v*z.1+u*z.2)
def dil (p : ℕ) (z : Pt) : Pt := (p*z.1,p*z.2)

lemma rotNorm {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    (rot d u v z).1^2+(d:ℤ)*(rot d u v z).2^2 = (p:ℤ)*(z.1^2+(d:ℤ)*z.2^2) := by
  dsimp [rot];rw [← h];ring

lemma rotRot {d p : ℕ} {u v : ℤ} (h : u^2+(d:ℤ)*v^2=p) (z : Pt) :
    rot d u (-v) (rot d u v z) = dil p z := by
  dsimp [rot,dil];rw [← h];congr 1 <;> ring

lemma dilInj {p : ℕ} (hp : 0<p) : Function.Injective (dil p) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  have hp' : (p:ℤ) ≠ 0 := by omega
  simp only [dil,Prod.mk.injEq,mul_right_inj' hp'] at h
  exact Prod.ext h.1 h.2

lemma rotInj {d p : ℕ} {u v : ℤ} (hp : 0<p) (h : u^2+(d:ℤ)*v^2=p) :
    Function.Injective (rot d u v) := by
  intro z w e
  apply dilInj hp
  rw [← rotRot h z,← rotRot h w,e]

lemma unscale {d p m : ℕ} {z : Pt} (hd : 0<d) (hp : 0<p)
    (hz : z ∈ pts d (p*m)) (h : (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2) :
    ∃ k, m=p*k ∧ z ∈ (pts d k).image (dil p) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  have he := (memPts hd).mp hz
  rw [ha,hb,Nat.cast_mul] at he
  let k := a^2+(d:ℤ)*b^2
  have hk : 0≤k := by unfold k; positivity
  refine ⟨k.toNat,?_,mem_image.mpr ⟨(a,b),(memPts hd).mpr (Int.toNat_of_nonneg hk).symm,Prod.ext ha.symm hb.symm⟩⟩
  rw [← Int.natCast_inj,Nat.cast_mul,Int.toNat_of_nonneg hk]
  apply mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0)
  unfold k
  linear_combination -he

lemma memRot {d p m : ℕ} {u v : ℤ} (hd : 0<d) (hp : 0<p)
    (h : u^2+(d:ℤ)*v^2=p) {z : Pt} :
    z ∈ (pts d m).image (rot d u v) ↔ z ∈ pts d (p*m) ∧
      (p:ℤ) ∣ (rot d u (-v) z).1 ∧ (p:ℤ) ∣ (rot d u (-v) z).2 := by
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [rotRot h,memPts hd,rotNorm h,(memPts hd).mp hw,Nat.cast_mul]
    exact ⟨rfl,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨hz,⟨a,ha⟩,⟨b,hb⟩⟩
    have hn : u^2+(d:ℤ)*(-v)^2=p := by rwa [neg_sq]
    have he : rot d u v (a,b)=z := by
      apply rotInj hp hn
      rw [rotRot h]
      exact Prod.ext ha.symm hb.symm
    refine mem_image.mpr ⟨(a,b),?_,he⟩
    rw [memPts hd] at hz ⊢
    rw [← he,rotNorm h,Nat.cast_mul] at hz
    exact mul_left_cancel₀ (by omega : (p:ℤ)≠0) hz

def divBoth (p : ℕ) (z : Pt) := (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2

lemma splitData {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p ≠ 2) (hpd : ¬p ∣ d) (hr : IsSquare (-(d:ZMod p))) :
    ∃ u v : ℤ, u^2+(d:ℤ)*v^2=p ∧ (u:ZMod p) ≠ 0 := by
  obtain ⟨u,v,h⟩ := normOfRoot hd (hp.mod_two_eq_one_iff_ne_two.mpr ho) hr
  refine ⟨u,v,by exact_mod_cast h.symm,?_⟩
  rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
  intro hh
  by_cases hu : u = 0
  · rw [hu] at h
    simp only [zero_pow (by decide : 2≠0),zero_add] at h
    have hd' : Nat.Prime d := by rcases hd with rfl|rfl <;> decide
    have he := (Nat.prime_dvd_prime_iff_eq hd' hp).mp (show d ∣ p by rw [h];exact dvd_mul_right _ _)
    exact hpd (he ▸ dvd_refl p)
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hh
  have hp' := hp.one_lt
  nlinarith

lemma redEq {d p m : ℕ} {z : Pt} (hd : 0<d) (hz : z ∈ pts d (p*m)) :
    (z.1:ZMod p)^2+d*(z.2:ZMod p)^2=0 := by
  have he := congrArg (fun z : ℤ => (z:ZMod p)) ((memPts hd).mp hz)
  push_cast at he
  simpa using he

lemma preimage {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (z : Pt)
    (he : (u:ZMod p)*z.1+d*v*z.2=0) : divBoth p (rot d u (-v) z) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := congrArg (fun z : ℤ => (z:ZMod p)) h
  push_cast at hn
  rw [ZMod.natCast_self] at hn
  simp only [divBoth,rot,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · linear_combination he
  · apply mul_left_cancel₀ hu
    linear_combination -(v:ZMod p)*he + (z.2:ZMod p)*hn

lemma unionRot {d p : ℕ} {u v : ℤ} (hd : 0<d) (hp : Nat.Prime p)
    (h : u^2+(d:ℤ)*v^2=p) (hu : (u:ZMod p) ≠ 0) (m : ℕ) :
    (pts d m).image (rot d u v) ∪ (pts d m).image (rot d u (-v)) = pts d (p*m) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : u^2+(d:ℤ)*(-v)^2=p := by rwa [neg_sq]
  ext z
  rw [mem_union,memRot hd hp.pos h,memRot hd hp.pos hn]
  constructor
  · exact fun h => h.elim And.left And.left
  intro hz
  have h0 := congrArg (fun z : ℤ => (z:ZMod p)) h
  push_cast at h0
  rw [ZMod.natCast_self] at h0
  have he : ((u:ZMod p)*z.1+d*v*z.2)*((u:ZMod p)*z.1+d*(-v:ℤ)*z.2)=0 := by
    push_cast
    linear_combination (u:ZMod p)^2*(redEq hd hz) - (d:ZMod p)*z.2^2*h0
  rcases mul_eq_zero.mp he with he|he
  · exact .inl ⟨hz,preimage hp h hu z he⟩
  · exact .inr ⟨hz,preimage hp hn hu z he⟩

lemma rotBoth {d p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hu : (u:ZMod p) ≠ 0) (z : Pt) :
    divBoth p (rot d u (-v) z) ∧ divBoth p (rot d u (- -v) z) ↔ divBoth p z := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=2),Ne,ZMod.natCast_eq_zero_iff]
    exact mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ho
  simp only [divBoth,rot,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨⟨h1,h2'⟩,⟨h3,h4⟩⟩
    constructor
    · apply mul_left_cancel₀ (mul_ne_zero h2 hu)
      linear_combination h1+h3
    · apply mul_left_cancel₀ (mul_ne_zero h2 hu)
      linear_combination h2'+h4
  · rintro ⟨ha,hb⟩
    rw [ha,hb]
    simp

def common (d p m : ℕ) := (pts d (p*m)).filter (divBoth p)

lemma commonEmpty {d p m : ℕ} (hd : 0<d) (hp : 0<p) (h : ¬p ∣ m) :
    (common d p m).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ha,hb⟩ := mem_filter.mp hz
  obtain ⟨k,hk,_⟩ := unscale hd hp ha hb
  exact h ⟨k,hk⟩

lemma commonCard {d p : ℕ} (hd : 0<d) (hp : 0<p) (m : ℕ) :
    (common d p (p*m)).card = C d m := by
  have he : common d p (p*m) = (pts d m).image (dil p) := by
    ext z
    rw [common,mem_filter]
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨k,hk,hz⟩ := unscale hd hp ha hb
      rwa [Nat.eq_of_mul_eq_mul_left hp hk]
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      refine ⟨(memPts hd).mpr ?_,dvd_mul_right _ _,dvd_mul_right _ _⟩
      dsimp [dil]
      rw [← (memPts hd).mp hy]
      ring
  rw [he,card_image_of_injective _ (dilInj hp)];rfl

lemma splitRec {d p : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hr : IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) + (common d p m).card = 2*C d m := by
  obtain ⟨u,v,h,hu⟩ := splitData hd hp ho hpd hr
  have hn : u^2+(d:ℤ)*(-v)^2=p := by rwa [neg_sq]
  have hd' : 0<d := by omega
  have he : (pts d m).image (rot d u v) ∩ (pts d m).image (rot d u (-v)) = common d p m := by
    ext z
    rw [mem_inter,memRot hd' hp.pos h,memRot hd' hp.pos hn,common,mem_filter,
      ← rotBoth (d:=d) (v:=v) hp ho hu z]
    unfold divBoth
    tauto
  have hc := card_union_add_card_inter ((pts d m).image (rot d u v)) ((pts d m).image (rot d u (-v)))
  rw [unionRot hd' hp h hu,he,card_image_of_injective _ (rotInj hp.pos h),
    card_image_of_injective _ (rotInj hp.pos hn),← two_mul] at hc
  exact hc

lemma inertRec {d p : ℕ} (hd : 0<d) (hp : Nat.Prime p)
    (hr : ¬IsSquare (-(d:ZMod p))) (m : ℕ) :
    C d (p*m) = (common d p m).card := by
  have : Fact p.Prime := ⟨hp⟩
  unfold C common
  congr 1
  symm
  apply filter_true_of_mem
  intro z hz
  have hh := redEq hd hz
  have hb : (z.2:ZMod p)=0 := by
    by_contra hn
    apply hr
    refine ⟨z.1/(z.2:ZMod p),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hn)]
    linear_combination -hh
  rw [hb] at hh
  have ha : (z.1:ZMod p)=0 := by simpa using hh
  rwa [divBoth,← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hb,eq_self,and_true]

def factor (d p e : ℕ) : ℕ :=
  if IsSquare (-(d:ZMod p)) then e+1 else if e%2=0 then 1 else 0

lemma primePart {d p b : ℕ} (hd : d=2 ∨ d=3) (hp : Nat.Prime p)
    (ho : p≠2) (hpd : ¬ p ∣ d) (hb : ¬p ∣ b) (e : ℕ) :
    C d (p^e*b) = factor d p e * C d b := by
  have hd' : 0<d := by omega
  induction e using Nat.twoStepInduction with
  | zero => simp [factor]
  | one =>
    rw [pow_one,factor]
    by_cases hr : IsSquare (-(d:ZMod p))
    · have h := splitRec hd hp ho hpd hr b
      rw [commonEmpty hd' hp.pos hb,add_zero] at h
      rw [if_pos hr];exact h
    · rw [if_neg hr,inertRec hd' hp hr,commonEmpty hd' hp.pos hb];simp
  | more e ih ih' =>
    rw [pow_succ' p (e+1),mul_assoc,factor]
    by_cases hr : IsSquare (-(d:ZMod p))
    · have h := splitRec hd hp ho hpd hr (p^(e+1)*b)
      rw [ih',pow_succ' p e,mul_assoc,commonCard hd' hp.pos,ih,factor,if_pos hr,factor,if_pos hr] at h
      rw [if_pos hr,pow_succ' p e,mul_assoc p (p^e)]
      linarith
    · rw [if_neg hr,inertRec hd' hp hr,pow_succ' p e,mul_assoc,commonCard hd' hp.pos,
        ih,factor,if_neg hr,show (e+2)%2=e%2 by omega]

def mult (d m : ℕ) := ∏ p ∈ m.primeFactors, factor d p (m.factorization p)

lemma removeFactor {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hdiv : p ∣ m) (d : ℕ) :
    mult d m = factor d p (m.factorization p) * mult d (m/p^m.factorization p) := by
  let b := m/p^m.factorization p
  have hb := Nat.ordCompl_pos p hm.ne'
  have he := hp.factorization_pos_of_dvd hm.ne' hdiv
  have hmem : p ∉ b.primeFactors :=
    fun h => Nat.not_dvd_ordCompl hp hm.ne' (Nat.dvd_of_mem_primeFactors h)
  have hs : m.primeFactors = insert p b.primeFactors := by
    calc
      _ = (p^m.factorization p*b).primeFactors :=
        congrArg Nat.primeFactors (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      _ = _ := by
        rw [Nat.primeFactors_mul (by exact pow_ne_zero _ hp.ne_zero) hb.ne',
          Nat.primeFactors_prime_pow he.ne' hp,singleton_union]
  rw [mult,hs,prod_insert hmem,mult]
  congr 1
  apply prod_congr rfl
  intro q hq
  have hne : q ≠ p := fun h => hmem (h ▸ hq)
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne hne]

lemma countOne {d : ℕ} (hd : d=2 ∨ d=3) : C d 1 = 2 := by
  rcases hd with rfl|rfl <;> decide +kernel

lemma countFormula {d m : ℕ} (hd : d=2 ∨ d=3) (hm : m%2=1) (hc : m.Coprime d) :
    C d m = 2 * mult d m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m=1
    · subst m; simp [countOne hd,mult]
    have h0 : 0 < m := by omega
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd h1
    have ho : p≠2 := by rintro rfl;omega
    have hpd : ¬p ∣ d := fun h => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hdiv h)
    let e := m.factorization p
    let b := m/p^e
    have he : 0<e := hp.factorization_pos_of_dvd h0.ne' hdiv
    have hlt : b < m := Nat.div_lt_self h0 (one_lt_pow₀ hp.one_lt he.ne')
    have heq : p^e*b=m := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hdv : b ∣ m := ⟨p^e,by rw [mul_comm];exact heq.symm⟩
    have hodd : b%2=1 := by
      by_contra h
      have := dvd_trans (show 2 ∣ b by omega) hdv
      omega
    have hi := ih b hlt hodd (hc.coprime_dvd_left hdv)
    have h := primePart hd hp ho hpd (Nat.not_dvd_ordCompl hp h0.ne') e
    rw [heq,hi] at h
    rw [h,removeFactor hp h0 hdiv]
    unfold b e
    ring

def index (z : Pt) := z.1.natAbs/2
def base (r : ℕ) := (pts 2 (8*r+1)).image index
def squareY (r : ℕ) := (base r).erase 0

lemma signedNorm {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    8*r+1 = z.1.natAbs^2+2*z.2.natAbs^2 := by
  rw [← Int.natCast_inj]
  push_cast
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one, sq_abs] using ((memPts (by decide : 0<2)).mp h).symm

lemma characteristic {r : ℕ} {z : Pt} (h : z ∈ pts 2 (8*r+1)) :
    z.1.natAbs=2*index z+1 ∧ ∃ k, z.2.natAbs=2*k ∧ index z*(index z+1)/2+k^2=r := by
  have he := signedNorm h
  obtain ⟨ha,hb⟩ := parity2 he
  have hy : z.1.natAbs=2*index z+1 := by unfold index;omega
  have hk : z.2.natAbs=2*(z.2.natAbs/2) := by omega
  refine ⟨hy,_,hk,?_⟩
  have hh : 2*r=index z*(index z+1)+2*(z.2.natAbs/2)^2 := by
    rw [hy,hk] at he
    linarith
  omega

lemma signedPoint {r y k : ℕ} (h : y*(y+1)/2+k^2=r) :
    (↑(2*y+1:ℕ),↑(2*k:ℕ)) ∈ pts 2 (8*r+1) := by
  have hd := Nat.mul_div_cancel' (Nat.even_mul_succ_self y).two_dvd
  have he : (2*y+1)^2+2*(2*k)^2=8*r+1 := by linarith
  apply (memPts (by decide : 0<2)).mpr
  dsimp
  exact_mod_cast he

lemma memBase {r y : ℕ} : y ∈ base r ↔ ∃ k, y*(y+1)/2+k^2=r := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,hk⟩ := (characteristic hz).2
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    refine mem_image.mpr ⟨_,signedPoint hk,?_⟩
    simp [index];omega

lemma memSquareY {r y : ℕ} :
    y ∈ squareY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k^2=r := by
  rw [squareY,mem_erase,memBase,ne_eq,Nat.pos_iff_ne_zero]

def signs (n : ℕ) : Finset ℤ := {(n:ℤ),-(n:ℤ)}

lemma memSigns {z : ℤ} {n : ℕ} : z ∈ signs n ↔ z.natAbs=n := by
  rw [signs,mem_insert,mem_singleton]
  omega

lemma cardSigns {n : ℕ} (h : 0<n) : (signs n).card=2 := by
  rw [signs,card_insert_of_notMem (by rw [mem_singleton];omega),card_singleton]

def fiber (r y : ℕ) := (pts 2 (8*r+1)).filter (fun z => index z=y)

lemma fiberEq {r y k : ℕ} (hk : y*(y+1)/2+k^2=r) :
    fiber r y = signs (2*y+1) ×ˢ signs (2*k) := by
  ext z
  rw [fiber,mem_filter,mem_product,memSigns,memSigns]
  constructor
  · rintro ⟨hz,rfl⟩
    obtain ⟨hy,k',hk',h⟩ := characteristic hz
    have he : k'=k := Nat.pow_left_injective (by decide : 2≠0) (show k'^2=k^2 by omega)
    exact ⟨hy,by omega⟩
  · rintro ⟨ha,hb⟩
    have he := signedNorm (signedPoint hk)
    simp only [Int.natAbs_natCast] at he
    refine ⟨(memPts (by decide : 0<2)).mpr ?_,by unfold index;omega⟩
    have h0 : 8*r+1=z.1.natAbs^2+2*z.2.natAbs^2 := by rw [ha,hb]; exact he
    zify at h0 ⊢
    rw [sq_abs,sq_abs] at h0
    exact h0.symm

def boundary (r : ℕ) := (base r).filter (fun y => (2*y+1)^2=8*r+1)
def sqTag (m : ℕ) := if IsSquare m then 1 else 0

lemma boundarySize (r : ℕ) : (boundary r).card = sqTag (8*r+1) := by
  have hu : (boundary r).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy w hw
    have he := (mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm
    have := Nat.pow_left_injective (by decide : 2≠0) he
    omega
  rw [sqTag]
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    rw [← sq] at hk
    have hp := (parity2 (show 8*r+1=k^2+2*0^2 by simpa using hk)).1
    obtain ⟨y,hy⟩ : ∃ y, k=2*y+1 := ⟨k/2,by omega⟩
    rw [hy] at hk
    have he : 2*r=y*(y+1) := by linarith
    have hh : y ∈ boundary r :=
      mem_filter.mpr ⟨memBase.mpr ⟨0,by norm_num;omega⟩,hk.symm⟩
    exact le_antisymm hu (card_pos.mpr ⟨y,hh⟩)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy => h ⟨2*y+1,by rw [← sq]; exact (mem_filter.mp hy).2.symm⟩

lemma fiberSize {r y : ℕ} (hy : y ∈ base r) :
    (fiber r y).card + (if (2*y+1)^2=8*r+1 then 2 else 0) = 4 := by
  obtain ⟨k,hk⟩ := memBase.mp hy
  have he := signedNorm (signedPoint hk)
  simp only [Int.natAbs_natCast] at he
  rw [fiberEq hk,card_product,cardSigns (by omega : 0<2*y+1)]
  rcases k.eq_zero_or_pos with h|h
  · subst k
    norm_num at he
    simp [he,signs]
  · rw [cardSigns (by omega : 0<2*k),if_neg (by nlinarith)]
  
lemma countBase (r : ℕ) : 2*(base r).card = mult 2 (8*r+1)+sqTag (8*r+1) := by
  have hh := sum_congr (s₁:=base r) rfl (fun y hy => fiberSize hy)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have hf : C 2 (8*r+1) = ∑ y ∈ base r, (fiber r y).card :=
    card_eq_sum_card_fiberwise (f:=index) (fun _ h => mem_image_of_mem _ h)
  rw [← hf,countFormula (.inl rfl) (by omega : (8*r+1)%2=1)
    (by rw [Nat.coprime_two_right,Nat.odd_iff]; omega)] at hh
  change 2*mult 2 (8*r+1)+(boundary r).card*2=(base r).card*4 at hh
  rw [boundarySize] at hh
  omega

lemma squareCount (r : ℕ) :
    2*(squareY r).card + 2*sqTag r = mult 2 (8*r+1)+sqTag (8*r+1) := by
  have hz : 0 ∈ base r ↔ IsSquare r := by
    rw [memBase,isSquare_iff_exists_sq]
    simp [eq_comm]
  rw [← countBase,squareY,sqTag]
  split_ifs with h
  · have := card_erase_add_one (hz.mpr h)
    omega
  · rw [erase_eq_of_notMem (mt hz.mp h)]
    omega

def oriented (r : ℕ) := (pts 3 (6*r+1)).filter (fun z => z.1%3=1)
def opposite (z : Pt) : Pt := (-z.1,z.2)

lemma modThree {r : ℕ} {z : Pt} (hz : z ∈ pts 3 (6*r+1)) : z.1%3≠0 := by
  have he := (memPts (by decide : 0<3)).mp hz
  push_cast at he
  intro h
  have h1 : z.1 = 3*(z.1/3) := by omega
  rw [h1] at he
  generalize z.1/3=k at he
  have : 1=3*(3*k^2+z.2^2-2*(r:ℤ)) := by linarith
  omega

lemma orientedCount (r : ℕ) : (oriented r).card = mult 3 (6*r+1) := by
  have hin : Function.Injective opposite := by
    intro x y h
    simpa [opposite] using congrArg opposite h
  have hoop (z : Pt) : opposite z ∈ pts 3 (6*r+1) ↔ z ∈ pts 3 (6*r+1) := by
    rw [memPts (by decide),memPts (by decide)]
    dsimp [opposite];rw [neg_sq]
  have he : (oriented r).image opposite =
      (pts 3 (6*r+1)).filter (fun z => ¬z.1%3=1) := by
    ext z
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      exact ⟨(hoop _).mpr h1,by unfold opposite;dsimp;omega⟩
    · rintro ⟨h1,h2⟩
      have := modThree h1
      exact ⟨opposite z,mem_filter.mpr ⟨(hoop _).mpr h1,by dsimp [opposite];omega⟩,
        by simp [opposite]⟩
  have h := card_filter_add_card_filter_not (s:=pts 3 (6*r+1)) (fun z => z.1%3=1)
  rw [← he,card_image_of_injective _ hin] at h
  have h3 : (6*r+1).Coprime 3 := by
    apply Nat.Coprime.symm
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
  have hc := countFormula (.inr rfl) (by omega) h3
  change (oriented r).card + (oriented r).card = C 3 (6*r+1) at h
  omega

def u (z : Pt) := -z.1+3*z.2
def v (z : Pt) := z.1+z.2
def admit (z : Pt) := -1≤u z ∧ 3≤|v z|
def pentPts (r : ℕ) := (oriented r).filter admit
def pIndex (z : Pt) := (v z).natAbs/2
def pentY (r : ℕ) := (pentPts r).image pIndex
def missed (r : ℕ) := (oriented r).filter (fun z => ¬admit z)

lemma orientedEquiv {r : ℕ} {z : Pt} : z ∈ pentPts r ↔ PentOK r (u z) (v z) := by
  simp only [pentPts,oriented,mem_filter,memPts (by decide : 0<3),admit,PentOK,u,v]
  push_cast
  constructor
  · rintro ⟨⟨he,h3⟩,ha,hb⟩
    have hpar (x : ℤ) : x^2%2=x%2 := by
      rw [sq,Int.mul_emod]
      rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
    have hu := hpar z.1
    have hv := hpar z.2
    exact ⟨by linarith,by omega,ha,hb⟩
  · rintro ⟨he,h3,ha,hb⟩
    exact ⟨⟨by linarith,by omega⟩,ha,hb⟩

lemma pentSound {r : ℕ} {z : Pt} (hz : z ∈ pentPts r) :
    0<pIndex z ∧ ∃ k, pIndex z*(pIndex z+1)/2+k*(3*k-1)/2=r := by
  obtain ⟨y,k,hy,hv,he⟩ := pentFromOK (orientedEquiv.mp hz)
  have hh : pIndex z=y := by unfold pIndex;rw [← Int.natCast_natAbs] at hv;omega
  rw [hh]
  exact ⟨hy,k,he⟩

lemma recover {r y k : ℕ} (hy : 0<y)
    (h : y*(y+1)/2+k*(3*k-1)/2=r) : ∃ z ∈ pentPts r, pIndex z=y := by
  let U := 6*(k:ℤ)-1
  obtain ⟨V,hV,h4⟩ : ∃ V : ℤ, |V|=2*(y:ℤ)+1 ∧ (U+V)%4=0 := by
    by_cases hh : (U+(2*(y:ℤ)+1))%4=0
    · exact ⟨2*(y:ℤ)+1,abs_of_nonneg (by omega),hh⟩
    · exact ⟨-(2*(y:ℤ)+1),by rw [abs_neg,abs_of_nonneg (by omega)],by unfold U at *;omega⟩
  let z : Pt := (V-(U+V)/4,(U+V)/4)
  have hu : u z=U := by dsimp [u,z];omega
  have hv : v z=V := by dsimp [v,z];omega
  refine ⟨z,orientedEquiv.mpr ?_,?_⟩
  · rw [hu,hv]
    have he := triIdentity y
    rw [← hV,sq_abs] at he
    rw [← Int.natCast_inj,Nat.cast_add] at h
    unfold U PentOK
    exact ⟨by linarith [pentIdentity k],by omega,by omega,by omega⟩
  · unfold pIndex
    rw [hv]
    rw [← Int.natCast_natAbs] at hV
    omega

lemma memPentY {r y : ℕ} :
    y ∈ pentY r ↔ 0<y ∧ ∃ k, y*(y+1)/2+k*(3*k-1)/2=r := by
  rw [pentY,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact pentSound hz
  · rintro ⟨hy,k,hk⟩
    exact recover hy hk

lemma pentInjective (r : ℕ) : Set.InjOn pIndex ↑(pentPts r) := by
  intro z hz w hw hh
  obtain ⟨hz1,hz2,_,_⟩ := orientedEquiv.mp hz
  obtain ⟨hw1,hw2,_,_⟩ := orientedEquiv.mp hw
  have hz3 : u z+v z=4*z.2 := by dsimp [u,v];ring
  have hw3 : u w+v w=4*w.2 := by dsimp [u,v];ring
  unfold pIndex at hh
  have hv : |v z|=|v w| := by rw [← Int.natCast_natAbs,← Int.natCast_natAbs];omega
  have he := congrArg (fun t : ℤ => t^2) hv
  rw [sq_abs,sq_abs] at he
  have hu : u z^2=u w^2 := by linarith
  have huu : u z=u w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h <;> omega
  have hvv : v z=v w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> omega
  dsimp [u,v] at huu hvv
  exact Prod.ext (by omega) (by omega)

lemma pentCount (r : ℕ) : (pentY r).card+(missed r).card = mult 3 (6*r+1) := by
  rw [pentY,card_image_iff.mpr (pentInjective r),pentPts,missed,card_filter_add_card_filter_not,
    orientedCount]

def indices (r : ℕ) := squareY r ∪ pentY r

def gross (r : ℕ) := mult 2 (8*r+1) + sqTag (8*r+1) + 2*mult 3 (6*r+1)
def correction (r : ℕ) :=
  2*(sqTag r + (missed r).card + (squareY r ∩ pentY r).card)

lemma indexCount (r : ℕ) :
    2*(indices r).card + correction r = gross r := by
  unfold indices gross correction
  have := card_union_add_card_inter (squareY r) (pentY r)
  have := squareCount r
  have := pentCount r
  omega

lemma memIndices {x y r : ℕ} : y ∈ indices r ↔ P (x^4+r) x y := by
  rw [indices,mem_union,memSquareY,memPentY,P]
  constructor
  · rintro (⟨hy,k,hk⟩|⟨hy,k,hk⟩)
    · exact ⟨hy,k,.inl (by omega)⟩
    · exact ⟨hy,k,.inr (by omega)⟩
  · rintro ⟨hy,k,hk|hk⟩
    · exact .inl ⟨hy,k,by omega⟩
    · exact .inr ⟨hy,k,by omega⟩

def shifts (n : ℕ) := (range (n+1)).filter (fun x => x^4 ≤ n)
def pairs (n : ℕ) := (shifts n).biUnion (fun x => (indices (n-x^4)).image (Prod.mk x))

lemma memPairs {n x y : ℕ} : (x,y) ∈ pairs n ↔ P n x y := by
  rw [pairs,mem_biUnion]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hle := (mem_filter.mp ht).2
    simpa only [Nat.add_sub_of_le hle] using (memIndices (x:=t)).mp hz
  · intro h
    have hle : x^4 ≤ n := by obtain ⟨_,k,hk|hk⟩ := h <;> omega
    have hh : x ≤ n := (Nat.le_self_pow (by decide : 4≠0) x).trans hle
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),hle⟩,mem_image.mpr ⟨y,?_,rfl⟩⟩
    rwa [memIndices (x:=x),Nat.add_sub_of_le hle]

lemma countSum (n : ℕ) : a n = ∑ x ∈ shifts n, (indices (n-x^4)).card := by
  have he : {t : ℕ × ℕ | P n t.1 t.2} = (↑(pairs n) : Set (ℕ × ℕ)) := by
    ext ⟨x,y⟩;exact memPairs.symm
  rw [a,he,Set.ncard_coe_finset,pairs,card_biUnion]
  · apply sum_congr rfl
    intro x _
    exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro x _ y _ hxy
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he'⟩ := mem_image.mp hq
    exact hxy (Prod.mk.inj he').1.symm

lemma exactCount (n : ℕ) : 2*a n + (∑ x ∈ shifts n, correction (n-x^4)) =
    ∑ x ∈ shifts n, gross (n-x^4) := by
  rw [countSum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun x _ => indexCount _)

lemma oneIndex {n x r : ℕ} (he : n=x^4+r) : (indices r).card ≤ a n := by
  have hx : x ∈ shifts n := by
    have := Nat.le_self_pow (by decide : 4≠0) x
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  rw [countSum]
  have hh := single_le_sum (f:=fun i => (indices (n-i^4)).card) (fun i _ => Nat.zero_le _) hx
  rwa [show n-x^4=r by omega] at hh

lemma sqLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) :
    mult 2 (8*r+1) + sqTag (8*r+1) ≤ 2+2*sqTag r := by
  have h := (card_le_card (subset_union_left (s₁:=squareY r) (s₂:=pentY r))).trans
    ((oneIndex he).trans hn)
  rw [← squareCount];omega

def split (d p : ℕ) : Prop := IsSquare (-(d:ZMod p))

lemma oneIfInert {d m p : ℕ} (h : 0 < mult d m) (hp : p ∈ m.primeFactors)
    (hi : ¬split d p) : Even (m.factorization p) := by
  by_contra hn
  unfold split at hi
  have hh : mult d m=0 := by
    apply prod_eq_zero hp
    rw [factor,if_neg hi,if_neg (mt Nat.even_iff.mpr hn)]
  omega

lemma factorDv {m d p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    (m.factorization p+1) ∣ mult d m := by
  unfold split at hs
  rw [mult,← prod_erase_mul _ _ hp,factor,if_pos hs]
  exact dvd_mul_left _ _

lemma atMostOneSplit {m d : ℕ} (h : 0 < mult d m) (hl : mult d m≤2)
    {p : ℕ} (hp : p ∈ m.primeFactors) (hs : split d p) :
    m.factorization p = 1 ∧ ∀ q ∈ m.primeFactors, split d q → q=p := by
  have hpos (q) (hq : q ∈ m.primeFactors) : 0 < m.factorization q := by
    obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hq
    exact h1.factorization_pos_of_dvd h3 h2
  have hv := Nat.le_of_dvd h (factorDv hp hs)
  have he : m.factorization p = 1 := by have := hpos p hp;omega
  refine ⟨he,?_⟩
  intro q hq hsq
  by_contra hn
  have hq' := mem_erase.mpr ⟨hn,hq⟩
  let T := ∏ j ∈ m.primeFactors.erase p, factor d j (m.factorization j)
  unfold split at hs hsq
  have hT : mult d m=T*2 := by
    rw [mult,← prod_erase_mul _ _ hp,factor,if_pos hs,he]
  have hd : m.factorization q+1 ∣ T := by
    unfold T
    rw [← prod_erase_mul _ _ hq',factor,if_pos hsq]
    exact dvd_mul_left _ _
  have hv' := Nat.le_of_dvd (show 0<T by omega) hd
  have := hpos q hq
  omega

def inertSquare (d m : ℕ) : Prop :=
  ∃ s : ℕ, m=s^2 ∧ ∀ q ∈ s.primeFactors, ¬split d q

lemma allInert {m d : ℕ} (h : 0 < mult d m)
    (hi : ∀ p ∈ m.primeFactors, ¬split d p) (hm : 0 < m) : inertSquare d m := by
  let s := ∏ p ∈ m.primeFactors, p^(m.factorization p/2)
  have hs : m=s^2 := by
    unfold s
    rw [← prod_pow]
    apply (Nat.prod_primeFactors_pow_factorization hm.ne').trans
    apply prod_congr rfl
    intro p hp
    have hv := Nat.even_iff.mp (oneIfInert h hp (hi _ hp))
    rw [← pow_mul,show m.factorization p/2*2=m.factorization p by omega]
  refine ⟨s,hs,?_⟩
  intro q hq
  apply hi
  obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hp,hs ▸ dvd_pow hdiv (by decide),hm.ne'⟩

lemma smallMult {d m : ℕ} (hm : 0 < m) (h : 0 < mult d m) (hl : mult d m≤2) :
    inertSquare d m ∨ ∃ p t, Nat.Prime p ∧ split d p ∧ m=p*t ∧ inertSquare d t := by
  by_cases h0 : ∀ p ∈ m.primeFactors, ¬split d p
  · exact .inl (allInert h h0 hm)
  push Not at h0
  obtain ⟨p,hp,hs⟩ := h0
  obtain ⟨he,hu⟩ := atMostOneSplit h hl hp hs
  obtain ⟨hp',hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  let t := m/p^m.factorization p
  have ht := Nat.ordCompl_pos p hm.ne'
  have ht' : m=p*t := by
    have hh : p^m.factorization p*t=m := Nat.ordProj_mul_ordCompl_eq_self m p
    rwa [he,pow_one,eq_comm] at hh
  refine .inr ⟨p,t,hp',hs,ht',allInert ?_ ?_ ht⟩
  · rw [removeFactor hp' hm hdiv] at h
    exact pos_of_mul_pos_right h (Nat.zero_le _)
  · intro q hq hq'
    have hmem : q ∈ m.primeFactors := by
      obtain ⟨hq1,hq2,_⟩ := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hq1,dvd_trans hq2 ⟨p,by rw [ht',mul_comm]⟩,hm.ne'⟩
    have heq := hu q hmem hq'
    subst q
    exact Nat.not_dvd_ordCompl hp' hm.ne' (Nat.dvd_of_mem_primeFactors hq)

lemma multPos {d m : ℕ} (h : LocalNorm d m) (hm : 0 < m) : 0 < mult d m := by
  apply prod_pos
  intro p hp
  unfold factor
  split_ifs with hs he
  · omega
  · omega
  exact (noBad h hm p ⟨Nat.prime_of_mem_primeFactors hp,hs,
    Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he)⟩).elim

lemma onlyShift {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) (hr : ¬IsSquare r)
    (hc : LocalNorm 2 (8*r+1)) :
    inertSquare 2 (8*r+1) ∨ ∃ p t, Nat.Prime p ∧ split 2 p ∧ 8*r+1=p*t ∧ inertSquare 2 t := by
  have hl := sqLimit he hn
  rw [show sqTag r=0 by simp [sqTag,hr]] at hl
  exact smallMult (by omega) (multPos hc (by omega)) (by omega)

lemma primitiveSquare {r : ℕ} (hs : IsSquare r) :
    ∀ p ∈ (8*r+1).primeFactors, split 2 p := by
  obtain ⟨k,hk⟩ := hs
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hd := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mem_primeFactors hp)
  rw [hk] at hd
  push_cast at hd
  have he : 2*(2*(k:ZMod p))^2 = -1 := by linear_combination hd
  have hn : (2*(k:ZMod p)) ≠ 0 := by intro h;rw [h] at he; simp at he
  refine ⟨(2*(k:ZMod p))⁻¹,?_⟩
  rw [← sq,inv_pow,← one_div,eq_div_iff (pow_ne_zero _ hn)]
  push_cast
  linear_combination -he

lemma noInert {d m : ℕ} (hm : 0 < m) (h : inertSquare d m)
    (hs : ∀ p ∈ m.primeFactors, split d p) : m=1 := by
  obtain ⟨s,rfl,hh⟩ := h
  suffices hs' : s=1 by rw [hs'];norm_num
  by_contra hf
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd hf
  apply hh p (Nat.mem_primeFactors.mpr ⟨hp,hps,by intro he;rw [he] at hm;norm_num at hm⟩)
  exact hs p (Nat.mem_primeFactors.mpr ⟨hp,dvd_pow hps (by decide),hm.ne'⟩)

lemma squareMiss {r : ℕ} (hr : IsSquare r) (h : (squareY r).card=0) :
    8*r+1 = 1 ∨ Nat.Prime (8*r+1) := by
  have hloc : LocalNorm 2 (8*r+1) := by
    obtain ⟨k,hk⟩ := hr
    exact squareLocal ⟨0,k,by simpa [sq] using hk.symm⟩
  have hs := primitiveSquare hr
  have he := squareCount r
  rw [h,show sqTag r=1 by simp [sqTag,hr]] at he
  rcases smallMult (by omega) (multPos hloc (by omega)) (by omega) with h|⟨p,t,hp,_,ht,hi⟩
  · exact .inl (noInert (by omega) h hs)
  · have ht0 : 0<t := by by_contra! hn;rw [show t=0 by omega,mul_zero] at ht;omega
    have hh : t=1 := by
      apply noInert ht0 hi
      intro q hq
      obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
      exact hs q (Nat.mem_primeFactors.mpr ⟨hq',ht ▸ dvd_mul_of_dvd_right hd p,by omega⟩)
    rw [hh,mul_one] at ht
    exact .inr (ht.symm ▸ hp)

def flip (z : Pt) : Pt := (z.1,-z.2)
lemma flipInj : Function.Injective flip := by
  intro x y h
  simpa [flip] using congrArg flip h

lemma flipMem {s : ℕ} {z : Pt} (hz : z ∈ oriented s) : flip z ∈ oriented s := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨?_,h2⟩
  rw [memPts (by decide)] at h1 ⊢
  dsimp [flip]
  rwa [neg_sq]

lemma admitIf {r : ℕ} (hn : ¬IsSquare (24*r+1)) {z : Pt} (hz : z ∈ oriented r)
    (hu : 0 ≤ u z) : z ∈ pentPts r := by
  refine mem_filter.mpr ⟨hz,⟨by omega,?_⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hz
  rw [memPts (by decide)] at h1
  push_cast at h1
  have hpar (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
  by_contra! hf
  have hv : v z=1 ∨ v z= -1 := by
    have := hpar z.1
    have := hpar z.2
    unfold v at *
    rw [abs_lt] at hf
    omega
  have hsq : v z ^ 2=1 := by rcases hv with h|h <;> rw [h] <;> norm_num
  apply hn
  refine ⟨(u z).natAbs,?_⟩
  rw [← sq,← Int.natCast_inj,Nat.cast_pow,Int.natAbs_sq]
  push_cast
  unfold u v at *
  linarith

lemma orientRot {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) {z : Pt} (hz : z ∈ oriented s) :
    rot 3 c d z ∈ oriented r := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [memPts (by decide),rotNorm (p:=f) (by simpa using h),(memPts (by decide)).mp h1,
      he,Nat.cast_mul]
  · dsimp [rot]
    rw [Int.sub_emod,Int.mul_emod c, hc,h2]
    simp [Int.mul_emod]

lemma rotNonneg {c d : ℤ} (z : Pt) (h : 0 ≤ (-c+3*d)*z.1) :
    0 ≤ u (rot 3 c d z) ∨ 0 ≤ u (rot 3 c d (flip z)) := by
  unfold u
  dsimp [rot,flip]
  by_contra! hn
  linarith

def passed (r s : ℕ) (c d : ℤ) :=
  (oriented s).filter (fun z => rot 3 c d z ∈ pentPts r)

lemma coverFour {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*((passed r s c d).card+(passed r s c (-d)).card) := by
  let S := passed r s c d ∪ passed r s c (-d)
  have holds {b : ℤ} (hb : c^2+3*b^2=f) {z : Pt} (hz : z ∈ oriented s)
      (hpos : 0 ≤ (-c+3*b)*z.1) :
      z ∈ passed r s c b ∨ flip z ∈ passed r s c b := by
    rcases rotNonneg z hpos with h1|h1
    · exact .inl (mem_filter.mpr ⟨hz,admitIf hn (orientRot he hb hc hz) h1⟩)
    · exact .inr (mem_filter.mpr ⟨flipMem hz,admitIf hn (orientRot he hb hc (flipMem hz)) h1⟩)
  have hs : oriented s ⊆ S ∪ S.image flip := by
    intro z hz
    have h' : z ∈ S ∨ flip z ∈ S := by
      rw [abs_lt] at hd
      rcases le_total 0 z.1 with h1|h1
      · exact (holds h hz (mul_nonneg (by omega) h1)).imp (mem_union_left _) (mem_union_left _)
      · have h2 : c^2+3*(-d)^2=f := by rw [neg_sq,h]
        exact (holds h2 hz (mul_nonneg_of_nonpos_of_nonpos (by omega) h1)).imp
          (mem_union_right _) (mem_union_right _)
    rcases h' with h1|h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_image.mpr ⟨flip z,h1,by simp [flip]⟩)
  rw [← orientedCount]
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ flipInj] at h1
  exact h1.trans (by rw [two_mul];exact Nat.add_le_add (card_union_le _ _) (card_union_le _ _))

lemma passedSub (r s : ℕ) (c d : ℤ) :
    (passed r s c d).image (rot 3 c d) ⊆ pentPts r := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hw).2

lemma passedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (passed r s c d).card ≤ (pentY r).card := by
  have hh := card_le_card (passedSub r s c d)
  rw [card_image_of_injective _ (rotInj hf (by simpa using h))] at hh
  rw [pentY,card_image_iff.mpr (pentInjective r)]
  exact hh

lemma sectorCount {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    (hf : Sector f) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 4*(pentY r).card := by
  obtain ⟨h0,c,d,h,hc,hd⟩ := hf
  have h1 := coverFour he h.symm hc hd hn
  have h2 := passedBound (by omega : 0<f) h.symm r s
  have h3 := passedBound (c:=c) (d:=-d) (by omega : 0<f) (by rw [neg_sq,h]) r s
  omega

lemma sectorUnit {p : ℕ} (hp : p.Prime) {c d : ℤ}
    (h : c^2+3*d^2=p) (hc : c%3=1) : (c:ZMod p)≠0 := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have hl := Int.le_of_dvd (show 0 < |c| by exact abs_pos.mpr (by omega)) ((dvd_abs _ _).mpr hd)
  have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith [sq_abs c,sq_nonneg d]

lemma primeSectorCount {r s p : ℕ} (he : 6*r+1=p*(6*s+1))
    (hp : p.Prime) (hf : Sector p) (hnd : ¬p ∣ 6*s+1) (hn : ¬IsSquare (24*r+1)) :
    mult 3 (6*s+1) ≤ 2*(pentY r).card := by
  obtain ⟨h0,c,d,h,hc,hd⟩ := hf
  have hu := sectorUnit hp h.symm hc
  have h1 := coverFour he h.symm hc hd hn
  let A (v : ℤ) := (passed r s c v).image (rot 3 c v)
  have heq (v : ℤ) (hv : c^2+3*v^2=p) : (A v).card=(passed r s c v).card :=
    card_image_of_injective _ (rotInj hp.pos (by simpa using hv))
  have hsub (v : ℤ) : A v ⊆ (pts 3 (6*s+1)).image (rot 3 c v) :=
    image_mono (rot 3 c v) ((filter_subset _ _).trans (filter_subset _ _))
  have hdis : Disjoint (A d) (A (-d)) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨hz1,hz2⟩ := (memRot (d:=3) (by decide) hp.pos (by simpa using h.symm)).mp
      (hsub d hz)
    have hw' : c^2+(↑(3:ℕ):ℤ)*(-d)^2=p := by norm_num;rw [h]
    have hw2 := ((memRot (d:=3) (by decide) hp.pos hw').mp (hsub (-d) hw)).2
    have hboth := (rotBoth (d:=3) (v:=d) hp (by omega) hu z).mp ⟨hz2,hw2⟩
    obtain ⟨k,hk,_⟩ := unscale (by decide : 0<3) hp.pos hz1 hboth
    exact hnd ⟨k,hk⟩
  have hh : (A d ∪ A (-d)).card ≤ (pentPts r).card :=
    card_le_card (union_subset (passedSub _ _ _ _) (passedSub _ _ _ _))
  rw [card_union_of_disjoint hdis,heq d h.symm,heq (-d) (by rw [neg_sq,h])] at hh
  rw [pentY,card_image_iff.mpr (pentInjective r)]
  exact h1.trans (Nat.mul_le_mul_left 2 hh)

lemma pentLimit {n x r : ℕ} (he : n=x^4+r) (hn : a n≤1) : (pentY r).card ≤ 1 :=
  (card_le_card (subset_union_right (s₁:=squareY r) (s₂:=pentY r))).trans ((oneIndex he).trans hn)

lemma primeSectorSingle {n x r p s : ℕ} (he : n=x^4+r) (hn : a n≤1)
    (hf : 6*r+1=p*(6*s+1)) (hp : p.Prime) (hsec : Sector p)
    (hnd : ¬p ∣ 6*s+1) (hns : ¬IsSquare (24*r+1)) (hl : LocalNorm 3 (6*s+1)) :
    inertSquare 3 (6*s+1) ∨ ∃ q t, Nat.Prime q ∧ split 3 q ∧ 6*s+1=q*t ∧ inertSquare 3 t := by
  have h1 := primeSectorCount hf hp hsec hnd hns
  have h2 := pentLimit he hn
  exact smallMult (by omega) (multPos hl (by omega)) (by omega)

end
end Counts

namespace Boundary
noncomputable section
open Finset
open scoped Classical

def h3 (x y : ℝ) := (x+y)*(x^2+y^2)
def h2 (x y z : ℝ) := x*x+y*y+z*z+x*y+y*z+x*z
def slope (x y a b : ℝ) := (a-b)/(y-x)
def bend (x z u v : ℝ) := (v-u)/(z-x)

lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y := by
  have he : (y-x)*slope x y a b=a-b := mul_div_cancel₀ _ (sub_ne_zero.mpr hxy.ne')
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy.ne')
  unfold h3
  linear_combination (a+b)*he + hx - hy

lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v := by
  have he : (z-x)*bend x z u v=v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr hxz.ne')
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxz.ne')
  unfold h2
  unfold h3 at hu hv
  linear_combination (a+e)*he + hv - hu - v*hx - u*hy

lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q) := by
  unfold h2 at hi' hj'
  linear_combination hj'-hi'-j*hx-i*hz-q*hi-u*hj

lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34 := by
  have ht' : 0 < t := by linarith
  have hy' := hx.trans_lt hxy
  have hpos : 0 < c*h3 x y := by unfold h3;positivity
  have h0 : 0 < t^62 := by positivity
  have hu' : 0 < u := pos_of_mul_pos_right (hu.symm ▸ hpos) (by linarith)
  refine ⟨hu',?_⟩
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ (a+b)*u := mul_le_mul_of_nonneg_right (by linarith) hu'.le
    _ = c*h3 x y := hu
    _ ≤ 24*((t^32+t^32)*((t^32)^2+(t^32)^2)) := by
      unfold h3
      have := hxy.le.trans hy
      gcongr
    _ = _ := by ring

lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6 := by
  have ht' : 0 < t := by linarith
  have hy' := hx.trans_lt hxy
  have hz' := hy'.trans hyz
  have h0 : 0 < t^62 := by positivity
  have hpos : 0 < c*h2 x y z+u*v := by
    have := hu.1
    have := hv.1
    unfold h2;positivity
  have hi0 : 0 < i := pos_of_mul_pos_right (hi.symm ▸ hpos) (by linarith)
  refine ⟨hi0,?_⟩
  have h1 : h2 x y z ≤ h2 (t^32) (t^32) (t^32) := by
    have := hyz.le.trans hz
    have := hxy.le.trans this
    unfold h2
    gcongr
  have h2' : h2 x y z ≥ 0 := by unfold h2;positivity
  have h3 : t^64≤t^68 := pow_le_pow_right₀ ht (by decide)
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ (a+e)*i := mul_le_mul_of_nonneg_right (by linarith) hi0.le
    _ = _ := hi
    _ ≤ 24*h2 (t^32) (t^32) (t^32)+96*t^34*(96*t^34) :=
      add_le_add (mul_le_mul hc' h1 h2' (by norm_num))
        (mul_le_mul hu.2 hv.2 hv.1.le (by positivity))
    _ ≤ _ := by unfold h2;linarith

def det (x y z w : ℝ) := (y-x)*(z-y)*(w-z)*(z-x)*(w-y)

lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k := by
  let prod (x y z a b e : ℤ) := (y-x)*(b-e)-(z-y)*(a-b)
  refine ⟨((y:ℤ)-x)*(z-x)*prod y z w b e f - ((w:ℤ)-z)*(w-y)*prod x y z a b e,?_⟩
  dsimp [prod,det]
  push_cast
  have h1 : ((z:ℝ)-x)*(y-x:ℝ)*(z-y:ℝ)*i =
      (y-x:ℝ)*(b-e:ℝ)-(z-y:ℝ)*(a-b:ℝ) := by
    linear_combination (y-x:ℝ)*(z-y:ℝ)*hi+(y-x:ℝ)*hy-(z-y:ℝ)*hx
  have h2 : ((w:ℝ)-y)*(z-y:ℝ)*(w-z:ℝ)*j =
      (z-y:ℝ)*(e-f:ℝ)-(w-z:ℝ)*(b-e:ℝ) := by
    linear_combination (z-y:ℝ)*(w-z:ℝ)*hj+(z-y:ℝ)*hz-(w-z:ℝ)*hy
  linear_combination (y-x:ℝ)*(z-x:ℝ)*h2 - (w-z:ℝ)*(w-y:ℝ)*h1

lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False := by
  have ht' : 1≤t := by linarith
  have ht0 : 0 < t := by linarith
  have h0 : 0 < t^62 := by positivity
  have hy := hx.trans_lt h1
  have hz := hy.trans h2
  have hw' := hz.trans h3
  have hsub : 0 < w-x := by linarith
  obtain ⟨hi0,hi'⟩ := hi
  obtain ⟨hj0,hj'⟩ := hj
  obtain ⟨hu0,hu'⟩ := hu
  obtain ⟨hq0,hq'⟩ := hq
  have hpos : 0 < (w-x)*(c*(x+y+z+w)+u*j+i*q) := by positivity
  have hji : 0 < j-i := pos_of_mul_pos_right (he.symm ▸ hpos) (by linarith)
  have hd : 0 < det x y z w := by
    have := sub_pos.mpr (h1.trans h2)
    have := sub_pos.mpr (h2.trans h3)
    unfold det
    exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
      (sub_pos.mpr h3)) (sub_pos.mpr (h1.trans h2))) (sub_pos.mpr (h2.trans h3))
  have hd' : det x y z w ≤ t^5 := by
    have := sub_pos.mpr h1
    have := sub_pos.mpr h2
    have := sub_pos.mpr h3
    have := sub_pos.mpr (h1.trans h2)
    have := sub_pos.mpr (h2.trans h3)
    unfold det
    rw [show t^5=t*t*t*t*t by ring]
    gcongr <;> linarith
  obtain ⟨k,hk⟩ := hInt
  have hL : 1≤det x y z w*(j-i) := by
    have hkp : (0:ℝ)<k := hk ▸ mul_pos hd hji
    have hk' : 0 < k := by exact_mod_cast hkp
    rw [hk]; exact_mod_cast (show 1≤k by omega)
  have hS : c*(x+y+z+w)+u*j+i*q ≤ 1800000*t^40 := by
    have h4 : x+y+z+w ≤ 4*t^32 := by linarith
    have h5 := mul_le_mul hc' h4 (by positivity) (by norm_num)
    have h6 := mul_le_mul hu' hj' hj0.le (by positivity)
    have h7 := mul_le_mul hi' hq' hq0.le (by positivity)
    linarith [pow_le_pow_right₀ ht' (show 32 ≤ 40 by decide),show 0≤t^40 by positivity]
  have h8 : t^62 ≤ t^5*(t*(1800000*t^40)) := by
    calc
      _ ≤ (a+f)*(det x y z w*(j-i)) :=
        (show t^62≤a+f by linarith).trans (le_mul_of_one_le_right (by linarith) hL)
      _ = det x y z w*((w-x)*(c*(x+y+z+w)+u*j+i*q)) := by rw [← he];ring
      _ ≤ _ := mul_le_mul hd' (mul_le_mul hgap.le hS (by positivity) (by positivity))
        hpos.le (by positivity)
  have h9 : 1800000 < t^16 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 16)
  linarith [mul_lt_mul_of_pos_right h9 (show 0 < t^46 by positivity)]

lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False := by
  have hgap' : (w:ℝ)-x<t := sub_lt_iff_lt_add.mpr (by rw [add_comm];exact_mod_cast hgap)
  have h1' : (x:ℝ)<y := by exact_mod_cast h1
  have h2' : (y:ℝ)<z := by exact_mod_cast h2
  have h3' : (z:ℝ)<w := by exact_mod_cast h3
  have hw' : (w:ℝ)≤(t:ℝ)^32 := by exact_mod_cast hw
  have ht' : (4:ℝ)≤t := by exact_mod_cast ht
  have ht1 : (1:ℝ)≤t := by linarith
  have hc1 : (0:ℝ)<c := by exact_mod_cast hc
  have hc2 : (c:ℝ)≤24 := by exact_mod_cast hc'
  have hA : (t:ℝ)^62≤a := by exact_mod_cast ha
  have hB : (t:ℝ)^62≤b := by exact_mod_cast hb
  have hE : (t:ℝ)^62≤e := by exact_mod_cast he
  have hF : (t:ℝ)^62≤f := by exact_mod_cast hf
  have hx : (a:ℝ)^2+c*(x:ℝ)^4=A := by exact_mod_cast hx1
  have hy : (b:ℝ)^2+c*(y:ℝ)^4=A := by exact_mod_cast hy1
  have hz : (e:ℝ)^2+c*(z:ℝ)^4=A := by exact_mod_cast hz1
  have hww : (f:ℝ)^2+c*(w:ℝ)^4=A := by exact_mod_cast hw1
  obtain ⟨hu,hu'⟩ := slopeEq hx hy h1'
  obtain ⟨hv,hv'⟩ := slopeEq hy hz h2'
  obtain ⟨hq,hq'⟩ := slopeEq hz hww h3'
  obtain ⟨hi,hi'⟩ := bendEq hu hv hu' hv' (h1'.trans h2')
  obtain ⟨hj,hj'⟩ := bendEq hv hq hv' hq' (h2'.trans h3')
  have h4 := slopeBound (Nat.cast_nonneg _) h1' ((h2'.trans h3').le.trans hw') ht1 hA hB hc1 hc2 hu'
  have h5 := slopeBound (Nat.cast_nonneg _) h2' (h3'.le.trans hw') ht1 hB hE hc1 hc2 hv'
  have h6 := slopeBound (Nat.cast_nonneg _) h3' hw' ht1 hE hF hc1 hc2 hq'
  have h7 := bendBound (Nat.cast_nonneg _) h1' h2' (h3'.le.trans hw') ht1 hA hE hc1 hc2 h4 h5 hi'
  have h8 := bendBound (Nat.cast_nonneg _) h2' h3' hw' ht1 hB hF hc1 hc2 h5 h6 hj'
  exact thirdImpossible (Nat.cast_nonneg _) h1' h2' h3' hw' ht' hc1 hc2 hgap' hA hF
    h7 h8 h4 h6 (thirdEq hu hq hi hj hi' hj') (thirdInt hu hv hq hi hj)

lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3 := by
  by_contra! h
  let g := s.orderEmbOfCardLe (show 4 ≤ s.card from h)
  have hg (i : Fin 4) := hs (g i) (s.orderEmbOfCardLe_mem _ _)
  have he : g 3 < g 0+t := by
    have h1 := Nat.mul_div_le (g 0) t
    have h2 := Nat.lt_mul_div_succ (g 3) (by omega : 0 < t)
    rw [(hg 0).2.1] at h1
    rw [(hg 3).2.1,mul_add,mul_one] at h2
    omega
  exact fourSmall (g.strictMono (by decide : (0:Fin 4)<1))
    (g.strictMono (by decide : (1:Fin 4)<2)) (g.strictMono (by decide : (2:Fin 4)<3))
    (hg 3).1 ht hc hc' he (hg 0).2.2.1 (hg 1).2.2.1 (hg 2).2.2.1 (hg 3).2.2.1
    (hg 0).2.2.2 (hg 1).2.2.2 (hg 2).2.2.2 (hg 3).2.2.2

lemma farEnd {t c A : ℕ} (_ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let z := s.min' h
  obtain ⟨hz,hfz,he⟩ := hs z (s.min'_mem h)
  have hsub : s ⊆ Ico z (z+t^31) := by
    intro w hw
    have hwz := s.min'_le w hw
    change z ≤ w at hwz
    refine mem_Ico.mpr ⟨hwz,?_⟩
    by_contra! hf
    have hw' := Nat.pow_le_pow_left hf 4
    have hq : z^4+(t^62)^2 ≤ w^4 := by
      calc
        _ = z^4+(t^31)^4 := by ring
        _ ≤ (z+t^31)^4 := by
          linarith [Nat.zero_le (z^3*t^31),Nat.zero_le (z^2*t^62),Nat.zero_le (z*t^93)]
        _ ≤ _ := hw'
    have hh := Nat.mul_le_mul_left c hq
    have hf' := Nat.pow_lt_pow_left hfz (by decide : 2≠0)
    have hh' := Nat.le_mul_of_pos_left ((t^62)^2) hc
    linarith [(hs w hw).2.2,Nat.zero_le ((f w)^2)]
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico];omega)

lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3 := by
  let g (x : ℕ) := x/t
  have hg : Set.MapsTo g ↑s ↑(range (t^31+1)) := by
    intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.div_le_div_right (hs x hx).1).trans
    rw [show t^32 = t^31*t by ring, Nat.mul_div_cancel _ (by omega)]
  rw [card_eq_sum_card_fiberwise hg]
  have h1 (j : ℕ) : (s.filter (fun x => g x=j)).card ≤ 3 := by
    apply chunk (A:=A) ht hc hc' _ j f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨(hs x hx).1,he,(hs x hx).2⟩
  apply (sum_le_sum (s:=range (t^31+1)) (fun j _ => h1 j)).trans
  simp

lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31 := by
  choose! f hf using (show ∀ x ∈ s, ∃ y : ℕ, y^2+c*x^4=A from fun x hx => (hs x hx).2)
  let small := s.filter (fun x => f x<t^62)
  let big := s.filter (fun x => ¬f x<t^62)
  have hb : big.card ≤ (t^31+1)*3 := by
    apply highCount (A:=A) ht hc hc' _ f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨(hs x hx).1,le_of_not_gt he,hf x hx⟩
  have hl : (small.filter (· < t^31)).card ≤ t^31 := by
    exact (card_le_card (show small.filter (· < t^31) ⊆ range (t^31) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have hr : (small.filter (fun x => ¬x<t^31)).card ≤ t^31 := by
    apply farEnd (A:=A) ht hc _ f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    exact ⟨le_of_not_gt he,h1,hf x hx⟩
  have h1 := card_filter_add_card_filter_not (s:=small) (fun x => x<t^31)
  have h2 : small.card+big.card=s.card := card_filter_add_card_filter_not (s:=s) (fun x => f x<t^62)
  have h3 := Nat.le_self_pow (by decide : 31≠0) t
  omega

end
end Boundary

namespace Counts
open Finset
open scoped Classical
noncomputable section

def positivePts (r : ℕ) := (oriented r).filter (fun z => 0 ≤ u z)

lemma atEdge {r : ℕ} {z : Pt} (h : z ∈ positivePts r \ pentPts r) :
    v z ^ 2=1 ∧ u z ^ 2=24*(r:ℤ)+1 ∧ 0≤u z := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  obtain ⟨h1,h3⟩ := mem_filter.mp h1
  have h4 : |v z| < 3 := by
    by_contra! hh
    exact h2 (mem_filter.mpr ⟨h1,⟨by omega,hh⟩⟩)
  have h5 := (memPts (by decide : 0<3)).mp (mem_filter.mp h1).1
  push_cast at h5
  have hpar (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
  have hv : v z = 1 ∨ v z = -1 := by
    rw [abs_lt] at h4
    have := hpar z.1
    have := hpar z.2
    unfold v at *
    omega
  have hs : v z ^ 2 = 1 := by rcases hv with h|h <;> rw [h] <;> norm_num
  refine ⟨hs,?_,h3⟩
  unfold u v at *
  linarith

lemma edgeCard (r : ℕ) : (positivePts r \ pentPts r).card ≤ sqTag (24*r+1) := by
  rw [sqTag]
  split_ifs with h
  · apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨hv,hu,hu'⟩ := atEdge hz
    obtain ⟨hv1,hu1,hu1'⟩ := atEdge hw
    have he : u z=u w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hu1.symm) with h|h <;> omega
    have hi : v z=1 ∨ v z= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hv : v z^2=1^2)
    have hj : v w=1 ∨ v w= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hv1 : v w^2=1^2)
    unfold u v at *
    exact Prod.ext (by omega) (by omega)
  · apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    apply h
    refine ⟨(u z).natAbs,?_⟩
    rw [← sq,← Int.natCast_inj,Nat.cast_pow,Int.natAbs_sq]
    push_cast
    exact (atEdge hz).2.1.symm

lemma positiveBound (r : ℕ) : (positivePts r).card ≤ (pentY r).card + sqTag (24*r+1) := by
  rw [pentY,card_image_iff.mpr (pentInjective r)]
  have hh := card_le_card (show positivePts r ⊆ pentPts r ∪ (positivePts r \ pentPts r) by
    intro z hz;by_cases hh : z ∈ pentPts r <;> simp [hz,hh])
  exact (hh.trans (card_union_le _ _)).trans (Nat.add_le_add_left (edgeCard r) _)

def rawPassed (r s : ℕ) (c d : ℤ) :=
  (oriented s).filter (fun z => rot 3 c d z ∈ positivePts r)

lemma rawCover {r s f : ℕ} (he : 6*r+1=f*(6*s+1))
    {c d : ℤ} (h : c^2+3*d^2=f) (hc : c%3=1) (hd : |c| < 3*d)
    :
    mult 3 (6*s+1) ≤ 2*((rawPassed r s c d).card+(rawPassed r s c (-d)).card) := by
  let S := rawPassed r s c d ∪ rawPassed r s c (-d)
  have holds {b : ℤ} (hb : c^2+3*b^2=f) {z : Pt} (hz : z ∈ oriented s)
      (hpos : 0 ≤ (-c+3*b)*z.1) :
      z ∈ rawPassed r s c b ∨ flip z ∈ rawPassed r s c b := by
    rcases rotNonneg z hpos with h1|h1
    · exact .inl (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨orientRot he hb hc hz,h1⟩⟩)
    · exact .inr (mem_filter.mpr ⟨flipMem hz,mem_filter.mpr ⟨orientRot he hb hc (flipMem hz),h1⟩⟩)
  have hs : oriented s ⊆ S ∪ S.image flip := by
    intro z hz
    have h' : z ∈ S ∨ flip z ∈ S := by
      rw [abs_lt] at hd
      rcases le_total 0 z.1 with h1|h1
      · exact (holds h hz (mul_nonneg (by omega) h1)).imp (mem_union_left _) (mem_union_left _)
      · have h2 : c^2+3*(-d)^2=f := by rw [neg_sq,h]
        exact (holds h2 hz (mul_nonneg_of_nonpos_of_nonpos (by omega) h1)).imp
          (mem_union_right _) (mem_union_right _)
    rcases h' with h1|h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_image.mpr ⟨flip z,h1,by simp [flip]⟩)
  rw [← orientedCount]
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ flipInj] at h1
  exact h1.trans (by rw [two_mul];exact Nat.add_le_add (card_union_le _ _) (card_union_le _ _))

lemma rawPassedSub (r s : ℕ) (c d : ℤ) :
    (rawPassed r s c d).image (rot 3 c d) ⊆ positivePts r := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hw).2

lemma rawPassedBound {f : ℕ} {c d : ℤ} (hf : 0<f) (h : c^2+3*d^2=f) (r s : ℕ) :
    (rawPassed r s c d).card ≤ (positivePts r).card := by
  have hh := card_le_card (rawPassedSub r s c d)
  rw [card_image_of_injective _ (rotInj hf (by simpa using h))] at hh
  exact hh


lemma rawSector {r p : ℕ} (hp : p.Prime) (hf : Sector p) (hd : p ∣ 6*r+1) :
    mult 3 (6*r+1) ≤ 8*((pentY r).card + sqTag (24*r+1)) := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨h0,c,d,h,hc,hd⟩ := hf
  have hm6 : m%6=1 := by
    have he := congrArg (· % 6) hm
    rw [Nat.mul_mod p m,h0,one_mul,Nat.mod_mod] at he
    omega
  obtain ⟨s,hs⟩ : ∃ s, m=6*s+1 := ⟨m/6,by omega⟩
  subst m
  have h1 := rawCover hm h.symm hc hd
  have h2 := rawPassedBound hp.pos h.symm r s
  have h3 := rawPassedBound (c:=c) (d:=-d) hp.pos (by rw [neg_sq,h]) r s
  have h4 := positiveBound r
  have h5 : C 3 (6*r+1) ≤ 2*C 3 (6*s+1) := by
    have hnd : ¬p ∣ 3 := by
      intro he
      have h' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp he
      omega
    have hsp : IsSquare (-(↑(3:ℕ):ZMod p)) := by simpa using splits3 hp (by omega)
    have hh := splitRec (.inr rfl) hp (by omega) hnd hsp (6*s+1)
    rw [hm]
    omega
  have hc3 (a : ℕ) : C 3 (6*a+1)=2*mult 3 (6*a+1) := by
    apply countFormula (.inr rfl) (by omega)
    exact Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
  rw [hc3,hc3] at h5
  omega

def eligible (r : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ Sector p ∧ p ∣ 6*r+1
def weight (r : ℕ) := mult 2 (8*r+1) + if eligible r then mult 3 (6*r+1) else 0

lemma singleWeight (r : ℕ) : weight r ≤
    10*(indices r).card + 2*sqTag r + 8*sqTag (24*r+1) := by
  have h1 : (squareY r).card ≤ (indices r).card := card_le_card subset_union_left
  have h2 : (pentY r).card ≤ (indices r).card := card_le_card subset_union_right
  have h3 := squareCount r
  unfold weight
  split_ifs with he
  · obtain ⟨p,hp,hf,hd⟩ := he
    have := rawSector hp hf hd
    omega
  · omega

lemma squareLoss {t n c b : ℕ} (ht : 4≤t) (hn : n≤t^128) (hc : 0<c) (hc' : c≤24) :
    ∑ x ∈ shifts n, sqTag (c*(n-x^4)+b) ≤ 6*t^31 := by
  unfold sqTag
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  apply Boundary.sparse (A:=c*n+b) ht hc hc'
  intro x hx
  obtain ⟨hx,k,hk⟩ := mem_filter.mp hx
  have h := (mem_filter.mp hx).2
  have ht' : x ≤ t^32 := by
    by_contra! hf
    have h1 := Nat.pow_lt_pow_left hf (by decide : 4≠0)
    rw [← pow_mul] at h1
    norm_num at h1
    omega
  refine ⟨ht',k,?_⟩
  rw [sq,← hk]
  rw [add_right_comm,← mul_add,Nat.sub_add_cancel h]

def total (n : ℕ) := ∑ x ∈ shifts n, weight (n-x^4)

lemma totalBound {t n : ℕ} (ht : 4≤t) (hn : n≤t^128) :
    total n ≤ 10*a n + 60*t^31 := by
  have h1 := squareLoss (b:=0) ht hn (by decide : 0<1) (by decide)
  simp only [one_mul,add_zero] at h1
  have h2 := squareLoss (b:=1) ht hn (by decide : 0<24) (by decide)
  apply (sum_le_sum (s:=shifts n) (fun x _ => singleWeight (n-x^4))).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← countSum]
  omega

lemma sufficient {t n : ℕ} (ht : 4≤t) (hn : n≤t^128)
    (hl : 60*t^31+10 < total n) : 1<a n := by
  have := totalBound ht hn
  omega

end
end Counts
namespace Counts
open Finset
open scoped Classical
noncomputable section

def guaranteed (r : ℕ) : ℕ :=
  max ((mult 2 (8*r+1)+1)/2 - sqTag r)
    (((if eligible r then mult 3 (6*r+1) else 0)+7)/8 - sqTag (24*r+1))

lemma guaranteedLe (r : ℕ) : guaranteed r ≤ (indices r).card := by
  have h1 : (squareY r).card ≤ (indices r).card := card_le_card subset_union_left
  have h2 : (pentY r).card ≤ (indices r).card := card_le_card subset_union_right
  have h3 := squareCount r
  unfold guaranteed
  apply max_le
  · omega
  · split_ifs with he
    · obtain ⟨p,hp,hf,hd⟩ := he
      have := rawSector hp hf hd
      omega
    · omega

def lower (n : ℕ) := ∑ x ∈ shifts n, guaranteed (n-x^4)

lemma lowerLe (n : ℕ) : lower n ≤ a n := by
  rw [countSum]
  exact sum_le_sum (fun x _ => guaranteedLe _)

end
end Counts

lemma of_arithmetic (h : ∀ n : ℕ, 1048576 ≤ n → 2 ≤ Counts.lower n) :
    ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))) := by
  intro n hn
  rcases lt_or_ge n 1048576 with hl|hl
  · exact Binary.prefixRange n hn hl
  have ha := (h n hl).trans (Counts.lowerLe n)
  exact ⟨fun _ => by omega,fun h => by omega⟩


namespace Counts
lemma squareGuaranteed (r : ℕ) : (squareY r).card ≤ guaranteed r := by
  unfold guaranteed
  apply le_max_of_le_left
  have h := squareCount r
  have h1 : sqTag (8*r+1) ≤ 1 := by unfold sqTag; split <;> omega
  omega
end Counts


namespace LocalMany
open Progressions Finset
open scoped Classical
noncomputable section

def Ready (m n x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → Regular p n x

open Polynomial in
lemma startAt {p n x : ℕ} (hp : p.Prime) (hr : Regular p n x) :
    ∃ k v, R x k v ≡ n [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl|hp2
  · refine ⟨0,n+x^4,?_⟩
    unfold R Nat.ModEq
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := ZMod p),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (hp.mod_two_eq_one_iff_ne_two.mp hp2)
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨k,v,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_quadratic (b := (0 : ZMod p)) (c := 0) one_ne_zero)
    (degree_quadratic (b := 1) (c := (x:ZMod p)^4-n) h2)
    (by rw [ZMod.card]; exact hp2)
  refine ⟨k.val,v.val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold R
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simp at h
  linear_combination h

lemma fixedX (m n x : ℕ) (hm : 0 < m) (h : Ready m n x) :
    ∃ k v, R x k v ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    rcases e with _|e
    · exact ⟨0,0,by simp [Nat.ModEq,Nat.mod_one]⟩
    have hr := h p hp (dvd_pow_self _ (by omega))
    clear h hm
    induction e with
    | zero => simpa using startAt hp hr
    | succ e ih =>
      obtain ⟨k,v,hk⟩ := ih
      rw [pow_succ]
      exact liftOne hp hr (dvd_pow_self _ (by omega)) hk
  | coprime a b ha hb hab ia ib =>
    obtain ⟨k,v,hv⟩ := ia (by omega) (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
    obtain ⟨l,w,hw⟩ := ib (by omega) (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
    obtain ⟨i,hi,hi'⟩ := Nat.chineseRemainder hab k l
    obtain ⟨j,hj,hj'⟩ := Nat.chineseRemainder hab v w
    exact ⟨i,j,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(Rcongr (Nat.ModEq.refl x) hi hj).trans hv,(Rcongr (Nat.ModEq.refl x) hi' hj').trans hw⟩⟩

lemma unitOfAvoid {m k : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬p ∣ k) :
    IsUnit (k:ZMod m) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  by_contra hn
  obtain ⟨p,hp,hk,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact h p hp hm hk

lemma readyUnit {m n x k v : ℕ} (hr : Ready m n x) (h : R x k v ≡ n [MOD m]) :
    IsUnit ((4*(v:ZMod m)+1)^2+8*(k:ZMod m)^2) := by
  have hu : IsUnit (↑((4*v+1)^2+8*k^2:ℕ):ZMod m) := by
    apply unitOfAvoid
    intro p hp hd hk
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hd)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    apply hr p hp hd
    rw [← he]
    unfold R
    push_cast at hh ⊢
    linear_combination hh
  push_cast at hu
  exact hu

section
variable {A : Type*} [CommRing A]
def RatRotate (k v t K V : A) : Prop :=
  (1+8*t^2)*K = 2*t*(4*v+1)+(1-8*t^2)*k ∧
  (1+8*t^2)*V = (1-8*t^2)*v-4*t^2-4*t*k

lemma rotation {k v t : A} (ht : IsUnit (1+8*t^2)) : ∃ K V, RatRotate k v t K V := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ht
  refine ⟨u*(2*t*(4*v+1)+(1-8*t^2)*k),u*((1-8*t^2)*v-4*t^2-4*t*k),?_⟩
  unfold RatRotate
  rw [← mul_assoc (1+8*t^2) u,hu,one_mul,← mul_assoc (1+8*t^2) u,hu,one_mul]
  exact ⟨rfl,rfl⟩

lemma rotateEq {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    K^2+2*V^2+V = k^2+2*v^2+v := by
  apply (ht.pow 2).mul_right_inj.mp
  rw [show (1+8*t^2)^2*(K^2+2*V^2+V) = ((1+8*t^2)*K)^2 +
    2*((1+8*t^2)*V)^2+(1+8*t^2)*((1+8*t^2)*V) by ring,h.1,h.2]
  ring

def dot (k v K V : A) := (4*v+1)*(4*V+1)+8*k*K+((4*v+1)^2+8*k^2)

lemma rotateDot {k v t K V : A} (h : RatRotate k v t K V) :
    (1+8*t^2)*dot k v K V = 2*((4*v+1)^2+8*k^2) := by
  unfold dot
  linear_combination 8*k*h.1 + 4*(4*v+1)*h.2

lemma rotateDet {k v t K V : A} (ht : IsUnit (1+8*t^2)) (h : RatRotate k v t K V) :
    (4*v+1)*K-k*(4*V+1) = t*dot k v K V := by
  apply ht.mul_right_inj.mp
  linear_combination (4*v+1)*h.1 - 4*k*h.2 - t*(rotateDot h)

lemma rotationInj {k v t s K V : A} (hN : IsUnit ((4*v+1)^2+8*k^2))
    (ht : IsUnit (1+8*t^2)) (hs : IsUnit (1+8*s^2))
    (h : RatRotate k v t K V) (h' : RatRotate k v s K V) : 2*t=2*s := by
  have hd := (rotateDet ht h).symm.trans (rotateDet hs h')
  apply hN.mul_right_inj.mp
  linear_combination (1+8*t^2)*hd - (t-s)*(rotateDot h)
end

def solutions (m n : ℕ) := (range m ×ˢ range m ×ˢ range m).filter
  (fun p => R p.1 p.2.1 p.2.2 ≡ n [MOD m])

lemma countSolutions {m n : ℕ} (hm : 0 < m) (s r : Finset ℕ)
    (hx : ∀ x ∈ s, x < m ∧ Ready m n x)
    (ht : ∀ t ∈ r, 2*t < m ∧ IsUnit (1+8*(t:ZMod m)^2)) :
    s.card*r.card ≤ (solutions m n).card := by
  let : NeZero m := ⟨hm.ne'⟩
  have he (x) (h : x ∈ s) := fixedX m n x hm (hx x h).2
  choose! k v hkv using he
  have hr (p : ℕ × ℕ) (hp : p ∈ s ×ˢ r) : ∃ K V : ZMod m,
      RatRotate (k p.1:ZMod m) (v p.1) (p.2:ZMod m) K V :=
    rotation (ht p.2 (mem_product.mp hp).2).2
  choose! K V hrot using hr
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (p.1,(K p).val,(V p).val))
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hx _ h1).1,
      mem_product.mpr ⟨mem_range.mpr (K p).val_lt,mem_range.mpr (V p).val_lt⟩⟩,?_⟩
    have h := rotateEq (ht _ h2).2 (hrot p hp)
    apply Nat.ModEq.trans _ (hkv _ h1)
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp [R]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    linear_combination h
  · rintro ⟨x,t⟩ h ⟨y,u⟩ h' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,hK,hV⟩ := he
    have h1 := (mem_product.mp h).1
    have h2 := ht t (mem_product.mp h).2
    have h3 := ht u (mem_product.mp h').2
    have h4 := hrot (x,t) h
    rw [ZMod.val_injective _ hK,ZMod.val_injective _ hV] at h4
    have hu : 2*(t:ZMod m) = 2*(u:ZMod m) :=
      rotationInj (readyUnit (hx _ h1).2 (hkv _ h1)) h2.2 h3.2 h4 (hrot _ h')
    have htu : 2*t ≡ 2*u [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff];push_cast;exact hu
    unfold Nat.ModEq at htu
    rw [Nat.mod_eq_of_lt h2.1,Nat.mod_eq_of_lt h3.1] at htu
    exact Prod.ext rfl (by dsimp;omega)

open Sieve
lemma densityLower {w : ℕ → ℝ} {P : Finset ℕ} (r : ℕ) (hs : Correct w (2^(2^r)) P) :
    1 ≤ (2:ℝ)^(192*r)*V w P := by
  induction r generalizing P with
  | zero =>
    have he : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,h1,h2,_⟩ := hs p hp
      norm_num at h2
      omega
    simp [he,V]
  | succ r ih =>
    let z : ℕ := 2^(2^r)
    have hz : 2≤z := by
      unfold z; exact Nat.le_self_pow (by positivity) _
    rw [show 2^(2^(r+1))=z^2 by unfold z; rw [pow_succ, pow_mul]] at hs
    have hp : Correct w z (P.filter (· ≤ z^2)) := by
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨ha,hb,_,hc⟩ := hs p h1
      exact ⟨ha,hb,h2,hc⟩
    apply (ih hp).trans
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((compareV hs).trans
      (mul_le_mul_of_nonneg_right (tBound (hz.trans (Nat.le_self_pow (by decide) _)) hs)
        (vPos hs).le)) (by positivity)

open Polynomial
def roots (n : ℤ) (a c : ℕ) : Residues := fun p =>
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    ((X^c-C ((n:ZMod p)/8)).roots.toFinset).image (fun x => (x-a)/105)
  else ∅

lemma rootCount (n : ℤ) (a c p : ℕ) (hp : Nat.Prime p) : (roots n a c p).card ≤ c := by
  let : Fact p.Prime := ⟨hp⟩
  rw [roots,dif_pos hp]
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C])))

lemma rootContains {n : ℤ} {a p i c : ℕ} (hp : Nat.Prime p) (hl : 11 ≤ p) (hc : 0<c)
    (he : (8:ZMod p)*(↑(a+105*i:ℕ):ZMod p)^c = n) : (i:ZMod p) ∈ roots n a c p := by
  let : Fact p.Prime := ⟨hp⟩
  have h8 : (8:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=8),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd (by decide : 0 < 8) h).not_gt (by omega)
  have ha : (105:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=105),Ne,ZMod.natCast_eq_zero_iff]
    change ¬ p ∣ 3*5*7
    rw [hp.dvd_mul,hp.dvd_mul]
    rintro ((h|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega
  rw [roots,dif_pos hp]
  refine mem_image.mpr ⟨(↑(a+105*i:ℕ):ZMod p),?_,?_⟩
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_C_ne_zero hc _)]
    rw [Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff h8,mul_comm]
    exact he
  · push_cast;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ha]

def loss (r : ℕ) := 2^(192*r+1)
set_option exponentiation.threshold 4096 in
lemma manyAvoid {D U r c : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r))
    (hu : D^800 ≤ U) (hc : 0<c) (hc' : c≤4) (n : ℤ) (a : ℕ) :
    ∃ s : Finset ℕ, U ≤ loss r*s.card ∧
      ∀ x ∈ s, (∃ i<U, x=a+105*i) ∧
        ∀ p : ℕ, p.Prime → 11≤p → p≤D → (8:ZMod p)*(x:ZMod p)^c ≠ n := by
  let P := (range (D+1)).filter (fun p => p.Prime ∧ 11≤p)
  let A := roots n a c
  have hs : Allowed A D P := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3,Nat.le_of_lt_succ (mem_range.mp h1),
      (rootCount n a c p h2).trans (hc'.trans (width_ge p))⟩
  have hcorr : Correct (weight A) (2^(2^r)) P := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    refine ⟨h1,h2,h3.trans (hD.trans (Nat.le_self_pow (by decide) _)),by unfold weight;positivity,?_⟩
    rw [weight,div_mul_cancel₀ _ (by exact_mod_cast h1.ne_zero)]
    exact_mod_cast h4
  let t := sift (event A) (range U) P
  have hu' : 1*(D:ℝ)^800 ≤ U := by rw [one_mul];exact_mod_cast hu
  have hl := (relative hd hs zero_le_one hu' (approximation A _ _ (fun p hp => (hs p hp).1))).1
  have hh : (U:ℝ) ≤ (2:ℝ)^(192*r+1)*t.card := by
    calc
      _ ≤ (U:ℝ)*(2^(192*r)*V (weight A) P) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (densityLower r hcorr)
      _ = 2^(192*r)*((U:ℝ)*V (weight A) P) := by ring
      _ ≤ 2^(192*r)*(2*(t.card:ℝ)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by rw [pow_succ,mul_assoc]
  refine ⟨t.image (fun i => a+105*i),?_,?_⟩
  · rw [card_image_of_injective _ (by intro i j h;dsimp at h;omega)]
    unfold loss
    exact_mod_cast hh
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    refine ⟨⟨i,mem_range.mp hi,rfl⟩,?_⟩
    intro p hp h1 h2 he
    have hh' := hf p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h1⟩)
    exact of_decide_eq_false hh' (rootContains hp h1 hc he)

lemma baseRegular (n : ℕ) : ∃ a < 105, ∀ i p : ℕ, p.Prime → p < 11 → Regular p n (a+105*i) := by
  let S : Finset ℕ := {3,5,7}
  have hprime : ∀ p ∈ S, Nat.Prime p := by unfold S;decide
  have hn (p) (h : p ∈ S) : id p ≠ 0 := (hprime p h).ne_zero
  have hco : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
  let a := Nat.chineseRemainderOfFinset (trial n) id S hn hco
  refine ⟨a.val,?_,?_⟩
  · rw [show 105 = ∏ i ∈ S, i by unfold S;decide]
    exact Nat.chineseRemainderOfFinset_lt_prod (trial n) id hn hco
  intro i p hp hl
  by_cases he : p=2
  · subst p
    unfold Regular
    rw [show (8:ZMod 2)=0 by decide]
    simp
  have hmem : p ∈ S := (show ∀ t : Fin 11, t.val.Prime → t.val≠2 → t.val∈S by
    unfold S;decide) ⟨p,hl⟩ hp he
  have h105 : p ∣ 105 := by
    rw [show 105=∏ i ∈ S,i by unfold S;decide]
    exact dvd_prod_of_mem _ hmem
  have hcon : a.val+105*i ≡ trial n p [MOD p] := by
    simpa using (a.property p hmem).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h105 i))
  unfold Regular
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hcon]
  have h8 : (8:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=8),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)))
  unfold trial
  split_ifs with hh
  · have h' := (ZMod.natCast_eq_zero_iff _ p).mpr hh
    push_cast at h' ⊢
    intro hf
    apply h8
    linear_combination h'-hf
  · have h' := mt (ZMod.natCast_eq_zero_iff (8*n+1) p).mp hh
    push_cast at h' ⊢
    simpa using h'

set_option exponentiation.threshold 4096
def length (D : ℕ) := D.factorial * D^800
def modulus (D : ℕ) := 210*length D

lemma lengthBig {D : ℕ} (_hd : 0<D) : D^800 ≤ length D :=
  Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

lemma modulusPos {D : ℕ} (hd : 0<D) : 0 < modulus D :=
  Nat.mul_pos (by decide) ((pow_pos hd 800).trans_le (lengthBig hd))

lemma covers {D q : ℕ} (hq : 0<q) (h : q≤D) : q ∣ modulus D :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_factorial hq h) _) _

lemma boundedPrime {p D : ℕ} (hp : p.Prime) (hl : 11≤p) (h : p ∣ modulus D) (hD : 0<D) : p≤D := by
  unfold modulus length at h
  rw [hp.dvd_mul,hp.dvd_mul] at h
  rcases h with h | h | h
  · change p ∣ 2*3*5*7 at h
    rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at h
    rcases h with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · exact hp.dvd_factorial.mp h
  · exact Nat.le_of_dvd hD (hp.dvd_of_dvd_pow h)

lemma solLower {D r : ℕ} (hd : 2≤D) (hD : D ≤ 2^(2^r)) (n : ℕ) :
    (modulus D)^2 ≤ (210*loss r)^2*(solutions (modulus D) n).card := by
  have hD' : 0<D := by omega
  have hm := modulusPos hD'
  obtain ⟨a,ha,hreg⟩ := baseRegular n
  obtain ⟨s,hs,hs'⟩ := manyAvoid hd hD (lengthBig hD') (by decide : 0<4) le_rfl (8*n+1) a
  obtain ⟨t,ht,ht'⟩ := manyAvoid hd hD (lengthBig hD') (by decide : 0<2) (by decide) (-1) 0
  have hsx (x) (hx : x ∈ s) : x < modulus D ∧ Ready (modulus D) n x := by
    obtain ⟨⟨i,hi,rfl⟩,hr⟩ := hs' x hx
    refine ⟨by unfold modulus;omega,?_⟩
    intro p hp hpm
    by_cases hl : p<11
    · exact hreg i p hp hl
    intro hf
    apply hr p hp (by omega) (boundedPrime hp (by omega) hpm hD')
    unfold Regular at *
    push_cast at hf ⊢
    linear_combination -hf
  have htx (x) (hx : x ∈ t) : 2*x < modulus D ∧ IsUnit (1+8*(x:ZMod (modulus D))^2) := by
    obtain ⟨⟨i,hi,hx'⟩,hr⟩ := ht' x hx
    refine ⟨by unfold modulus;omega,?_⟩
    have hu : IsUnit (↑(1+8*x^2:ℕ):ZMod (modulus D)) := by
      apply unitOfAvoid
      intro p hp hpm hf
      by_cases hl : p<11
      · have hd : p ∣ 8*105 := (show ∀ p : Fin 11, p.val.Prime → p.val ∣ 8*105 by decide)
          ⟨p,hl⟩ hp
        have h1 : p ∣ 8*x^2 := by
          rw [hx',zero_add,show 8*(105*i)^2=8*105*(105*i^2) by ring]
          exact dvd_mul_of_dvd_left hd _
        exact hp.not_dvd_one ((Nat.dvd_add_left h1).mp hf)
      apply hr p hp (by omega) (boundedPrime hp (by omega) hpm hD')
      have h1 := (ZMod.natCast_eq_zero_iff _ p).mpr hf
      push_cast at h1 ⊢
      linear_combination h1
    push_cast at hu
    exact hu
  have hc := countSolutions hm s t hsx htx
  apply le_trans _ (Nat.mul_le_mul_left _ hc)
  calc
    _ = 210^2*(length D*length D) := by unfold modulus;ring
    _ ≤ 210^2*(loss r*s.card*(loss r*t.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs ht)
    _ = _ := by ring

end
end LocalMany

namespace LocalMany
open Progressions Waves Finset
open scoped Classical
noncomputable section

lemma blockLt {a m i X : ℕ} (ha : a < m) (hi : i<X) : a+m*i < m*X := by
  have := Nat.mul_le_mul_left m hi
  rw [Nat.mul_succ] at this
  omega

lemma blockEq {a b m i j : ℕ} (ha : a < m) (hb : b < m)
    (h : a+m*i=b+m*j) : a=b ∧ i=j := by
  have hh := congrArg (· % m) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hh
  exact ⟨hh,Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)⟩

lemma scaled {H x k : ℕ} (hx : 4*x≤H) (hk : 4*k≤H^2) :
    256*(x^4+k^2) ≤ 17*H^4 := by
  have h1 := Nat.pow_le_pow_left hx 4
  have h2 := Nat.pow_le_pow_left hk 2
  linarith

lemma room {H n x k m L : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*x ≤ H) (hk : 4*k ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    ∃ v, m*L ≤ v ∧ v < H^2 ∧ R x k v ≤ n ∧ n < R x k (v+1) := by
  have h1 := scaled hx hk
  have h2 : R x k (m*L) ≤ n := by
    have h3 := Nat.pow_le_pow_left hl 2
    have h4 := Nat.le_self_pow (by decide : 2≠0) (m*L)
    unfold R
    linarith
  obtain ⟨v,hv,hv'⟩ := greedy (f:=R x k) (n:=n) (fun i => by unfold R;omega)
    (by unfold R at h2 ⊢;norm_num;omega)
  have h3 : m*L ≤ v := by
    by_contra! hf
    have hsq := Nat.pow_le_pow_left hf 2
    change (v+1)^2 ≤ (m*L)^2 at hsq
    unfold R at h2 hv'
    omega
  have h4 : v<H^2 := by
    by_contra! hf
    have hsq := Nat.pow_le_pow_left hf 2
    unfold R at hv
    rw [← pow_mul] at hsq
    norm_num at hsq
    omega
  exact ⟨v,h3,h4,hv,hv'⟩

lemma inWindow {H n x k m L v w : ℕ} 
    (h1 : v<H^2) (h2 : R x k v ≤ n) (h3 : n<R x k (v+1))
    (hw : w≤v) (hw' : v+1≤w+m*L) (hc : R x k w ≡ n [MOD m]) :
    ∃ j<8*H^2*L, R x k w+j*m=n := by
  have hle : R x k w ≤ n := by
    have := Nat.pow_le_pow_left hw 2
    unfold R at h2 ⊢
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hle).mp hc
  have hbound : n-R x k w < 8*H^2*L*m := by
    have h : (v+1-w)*(2*(v+1+w)+1) ≤ m*L*(8*H^2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have he : R x k (v+1) = R x k w+(v+1-w)*(2*(v+1+w)+1) := by
      unfold R
      zify [show w≤v+1 by omega]
      ring
    rw [show 8*H^2*L*m=m*L*(8*H^2) by ring]
    omega
  rw [hj,mul_comm m] at hbound
  exact ⟨j,lt_of_mul_lt_mul_right hbound (Nat.zero_le _),by rw [mul_comm j];omega⟩

def hits (H m L n : ℕ) := (triples H).filter (fun p =>
    ∃ j<8*H^2*L, value p+j*m=n)

lemma lastWindow {M v i : ℕ} (hM : M ≤ v) (hi : i<M) :
    ∃ w ≤ v, v+1 ≤ w+M ∧ w%M=i := by
  let s := v+1-M
  let u := (i+M-s%M)%M
  have hpos : 0 < M := by omega
  have hu : u<M := Nat.mod_lt _ hpos
  refine ⟨s+u,by unfold s;omega,by unfold s;omega,?_⟩
  rw [Nat.add_mod]
  have hle : s%M ≤ i+M := by have := Nat.mod_lt s hpos;omega
  rw [Nat.mod_eq_of_lt hu,show s%M+u = s%M+(i+M-s%M)%M from rfl,
    Nat.add_mod_mod, Nat.add_sub_of_le hle,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

lemma getHit {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (p : ℕ × ℕ × ℕ) (hp : p ∈ solutions m n)
    (i j l : ℕ) (hi : i<X) (hj : j<K) (hl' : l<L) :
    ∃ w, (p.1+m*i,p.2.1+m*j,w) ∈ hits H m L n ∧ w%(m*L) = p.2.2+m*l := by
  obtain ⟨x,k,v⟩ := p
  simp only [solutions,mem_filter,mem_product,mem_range] at hp
  obtain ⟨⟨hx',hk',hv'⟩,hc⟩ := hp
  have h1 := blockLt hx' hi
  have h2 := blockLt hk' hj
  obtain ⟨z,hz,hz',h3,h4⟩ := room hn hn' (m:=m) (L:=L) (by omega : 4*(x+m*i)≤H)
    (by omega : 4*(k+m*j)≤H^2) hl
  obtain ⟨w,hw,hw',he⟩ := lastWindow hz (blockLt hv' hl')
  have he' : w ≡ v+m*l [MOD m*L] := he.trans (Nat.mod_eq_of_lt (blockLt hv' hl')).symm
  have h5 : R (x+m*i) (k+m*j) w ≡ n [MOD m] := by
    apply Nat.ModEq.trans _ hc
    exact Rcongr (by simp [Nat.ModEq]) (by simp [Nat.ModEq])
      ((he'.of_dvd (dvd_mul_right m L)).trans (by simp [Nat.ModEq]))
  exact ⟨w,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
    mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩⟩,
    inWindow hz' h3 h4 hw hw' h5⟩,he⟩

lemma hitsLower {H m L n X K : ℕ} (hn : H^4 ≤ 8*n) (hn' : n < 2*H^4)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2) :
    (solutions m n).card * (X*(K*L)) ≤ (hits H m L n).card := by
  choose! w hw hw' using getHit hn hn' hx hk hl
  rw [← card_range L,← card_range K,← card_range X,← card_product,← card_product,← card_product,card_range L]
  apply card_le_card_of_injOn (fun q => (q.1.1+m*q.2.1,q.1.2.1+m*q.2.2.1,w q.1 q.2.1 q.2.2.1 q.2.2.2))
  · rintro ⟨p,i,j,l⟩ h
    simp only [mem_coe,mem_product,mem_range] at h
    exact hw p h.1 i j l h.2.1 h.2.2.1 h.2.2.2
  · rintro ⟨⟨x,k,v⟩,i,j,l⟩ h ⟨⟨a,b,c⟩,d,e,f⟩ h' he
    simp only [mem_coe,mem_product,mem_range] at h h'
    have h1 := hw' _ h.1 _ _ _ h.2.1 h.2.2.1 h.2.2.2
    have h2 := hw' _ h'.1 _ _ _ h'.2.1 h'.2.2.1 h'.2.2.2
    simp only [Prod.mk.injEq] at he ⊢
    rw [he.2.2,h2] at h1
    simp only [solutions,mem_filter,mem_product,mem_range] at h h'
    obtain ⟨rfl,rfl⟩ := blockEq h.1.1.1 h'.1.1.1 he.1
    obtain ⟨rfl,rfl⟩ := blockEq h.1.1.2.1 h'.1.1.2.1 he.2.1
    obtain ⟨rfl,rfl⟩ := blockEq h'.1.1.2.2 h.1.1.2.2 h1
    simp

lemma compareHits (H m L : ℕ) (E : Finset ℕ) :
    ∑ n ∈ E, (hits H m L n).card ≤ ∑ j ∈ range (8*H^2*L), visits H (j*m) E := by
  have h (n : ℕ) : (hits H m L n).card ≤
      ∑ j ∈ range (8*H^2*L), ((triples H).filter (fun p => value p+j*m=n)).card := by
    apply le_trans _ card_biUnion_le
    apply card_le_card
    intro p hp
    obtain ⟨hp,j,hj,he⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨hp,he⟩⟩
  apply (sum_le_sum (s:=E) (fun n _ => h n)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  exact le_of_eq (sum_card_fiberwise_eq_card_filter _ _ (fun p => value p+j*m))

lemma zeroValues {H : ℕ} (E : Finset ℕ) :
    visits H 0 E ≤ H^3 + ∑ n ∈ E, Counts.lower n := by
  let s := (triples H).filter (fun p => value p+0 ∈ E)
  change s.card ≤ _
  have h0 : (s.filter (fun p => p.2.2=0)).card ≤ H^3 := by
    rw [show H^3=(range H ×ˢ range (H^2)).card by rw [card_product,card_range,card_range];ring]
    apply card_le_card_of_injOn (fun p => (p.1,p.2.1))
    · rintro ⟨x,k,v⟩ hp
      simp only [mem_coe,s,triples,mem_filter,mem_product] at hp
      exact mem_product.mpr ⟨hp.1.1.1,hp.1.1.2.1⟩
    · rintro ⟨x,k,v⟩ hp ⟨a,b,c⟩ hq hh
      simp only [mem_coe,mem_filter,Prod.mk.injEq] at hp hq hh ⊢
      exact ⟨hh.1,hh.2,hp.2.trans hq.2.symm⟩
  have h1 : (s.filter (fun p => ¬p.2.2=0)).card ≤ ∑ n ∈ E, Counts.lower n := by
    let S (n : ℕ) := (Counts.shifts n).sigma (fun x => Counts.squareY (n-x^4))
    have hc : (E.sigma S).card ≤ ∑ n ∈ E, Counts.lower n := by
      rw [card_sigma]
      apply sum_le_sum
      intro n _
      unfold S
      rw [card_sigma]
      apply sum_le_sum
      intro x _
      exact Counts.squareGuaranteed _
    apply le_trans _ hc
    apply card_le_card_of_injOn (fun p =>
      (⟨value p,⟨p.1,2*p.2.2⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ))
    · rintro ⟨x,k,v⟩ hp
      simp only [mem_coe,s,mem_filter,add_zero] at hp
      apply mem_sigma.mpr
      refine ⟨hp.1.2, mem_sigma.mpr ⟨?_,Counts.memSquareY.mpr ?_⟩⟩
      · have := Nat.le_self_pow (by decide : 4≠0) x
        dsimp [Counts.shifts,value]
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
      · refine ⟨by dsimp;omega,k,?_⟩
        have ht : 2*v*(2*v+1)/2 = 2*v^2+v := by
          rw [show 2*v*(2*v+1)=(2*v^2+v)*2 by ring,Nat.mul_div_cancel _ (by decide)]
        dsimp [value]; rw [ht];omega
    · rintro ⟨x,k,v⟩ hp ⟨z,l,w⟩ hq he
      have hh : value (x,k,v) = value (z,l,w) := congrArg Sigma.fst he
      have heq : (x,2*v) = (z,2*w) := 
        congrArg (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ => (p.2.1,p.2.2)) he
      simp only [Prod.mk.injEq] at heq ⊢
      obtain ⟨rfl,hv⟩ := heq
      have hv' : v=w := by omega
      subst w
      dsimp [value] at hh
      exact ⟨rfl,Nat.pow_left_injective (by decide : 2≠0) (show k^2=l^2 by omega),rfl⟩
  rw [← card_filter_add_card_filter_not (s:=s) (fun p => p.2.2=0)]
  exact Nat.add_le_add h0 h1

lemma visitsUpper {u H t : ℕ} {E : Finset ℕ} (hH : rad (2*u)<H) (hu : 2^u≤H)
    (ht : ShiftOK H (2*u) t) (hs : E ⊆ range (8*H^4)) (he : ∀ n ∈ E, 2^u*Counts.lower n ≤ H) :
    2^u * visits H t E ≤ 2^34*H^5 := by
  have h0 : 0<H := by omega
  have hv := visitsBound hH rfl ht hs
  let A : ℝ := (visits H t E:ℝ)-visits H 0 E
  have hab : (2:ℝ)^u*A ≤ 2^33*(H:ℝ)^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,show u*2=2*u by omega]
    apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    field_simp
    ring_nf;norm_num
  have hv' : 2^u * visits H t E ≤ 2^33*H^5 + 2^u*visits H 0 E := by
    unfold A at hab
    exact_mod_cast (show (2:ℝ)^u * visits H t E ≤ 2^33*H^5 + 2^u*visits H 0 E by linarith)
  have hc : E.card ≤ 8*H^4 := (card_le_card hs).trans (card_range _).le
  have hs1 : 2^u*(∑ n ∈ E, Counts.lower n) ≤ E.card*H := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=E) he
  have hz := Nat.mul_le_mul_left (2^u) (zeroValues (H:=H) E)
  rw [mul_add] at hz
  have hh : H^4 ≤ H^5 := Nat.pow_le_pow_right h0 (by decide)
  linarith [Nat.mul_le_mul_right H hc,Nat.mul_le_mul_right (H^3) hu,Nat.zero_le (H^5)]

lemma hitWeight {m H X K L C n : ℕ}
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hn : H^4≤8*n) (hn' : n<2*H^4) (h : m^2 ≤ C^2*(solutions m n).card) :
    H^3*L ≤ 64*C^2*(hits H m L n).card := by
  calc
    _ = H * H^2 * L := by ring
    _ ≤ 8*(m*X) * (8*(m*K))*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx' hk')
    _ = 64*m^2*(X*(K*L)) := by ring
    _ ≤ 64*(C^2*(solutions m n).card)*(X*(K*L)) := by gcongr
    _ = 64*C^2*((solutions m n).card*(X*(K*L))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hitsLower hn hn' hx hk hl)

lemma exceptionalBound {H u m L X K C : ℕ} {E : Finset ℕ}
    (hH : rad (2*u)<H) (hu : 2^u≤H)
    (hC : ∀ n, m^2 ≤ C^2*(solutions m n).card)
    (hx : 4*(m*X) ≤ H) (hk : 4*(m*K) ≤ H^2) (hl : 64*(m*L) ≤ H^2)
    (hx' : H ≤ 8*(m*X)) (hk' : H^2 ≤ 8*(m*K))
    (hL : 0<L) (ht : ∀ j<8*H^2*L, ShiftOK H (2*u) (j*m))
    (hE : ∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ 2^u*Counts.lower n ≤ H) :
    2^u*E.card ≤ 2^43*C^2*H^4 := by
  have h0 : 0<H := by omega
  have hs : E ⊆ range (8*H^4) := by
    intro n hn
    have := (hE n hn).2.1
    exact mem_range.mpr (by omega)
  have h1 : E.card*(H^3*L) ≤ 64*C^2*∑ j ∈ range (8*H^2*L), visits H (j*m) E := by
    apply le_trans _ (Nat.mul_le_mul_left _ (compareHits _ _ _ _))
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=E)
      (fun n hn => hitWeight hx hk hl hx' hk' (hE n hn).1 (hE n hn).2.1 (hC n))
  have h2 : 2^u*(∑ j ∈ range (8*H^2*L), visits H (j*m) E) ≤ 8*H^2*L*(2^34*H^5) := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_range] using sum_le_sum (s:=range (8*H^2*L))
      (fun j hj => visitsUpper hH hu (ht j (mem_range.mp hj)) hs (fun n hn => (hE n hn).2.2))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<H^3*L)
  rw [mul_assoc _ E.card]
  apply (Nat.mul_le_mul_left _ h1).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ h2).trans_eq (by ring)

lemma blocks {m H : ℕ} (hm : 0 < m) (h : 4*m≤H) :
    ∃ X, 4*(m*X) ≤ H ∧ H ≤ 8*(m*X) := by
  let X := H/(4*m)
  have hx : 4*m*X ≤ H := Nat.mul_div_le _ _
  have hx' : H < 4*m*(X+1) := Nat.lt_mul_div_succ H (by positivity)
  have hX : 1 ≤ X := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h)
  exact ⟨X,by linarith,by nlinarith⟩

lemma windowSize {H m j : ℕ} (hm : 0 < m)
    (h : 64*m*rad j*2^j ≤ H^2) (hd : ∀ q, 0<q → q≤rad j → q ∣ m) :
    ∃ L, 0<L ∧ 64*(m*L)≤H^2 ∧ ∀ i<8*H^2*L, ShiftOK H j (i*m) := by
  let d := 64*m*rad j*2^j
  have hd0 : 0<d := by unfold d rad;positivity
  let L := H^2/d
  have hl : d*L ≤ H^2 := Nat.mul_div_le _ _
  have hd' : 64*m ≤ d := (Nat.le_mul_of_pos_right _ (by unfold rad;positivity : 0<rad j)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨L,(Nat.le_div_iff_mul_le hd0).mpr (by simpa using h),?_,?_⟩
  · rw [← mul_assoc];exact (Nat.mul_le_mul_right _ hd').trans hl
  intro i hi
  refine ⟨fun q hq hq' => dvd_mul_of_dvd_right (hd q hq hq') i,?_⟩
  calc
    _ ≤ 8*H^2*L*m*(8*rad j*2^j) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi.le)
    _ = H^2*(d*L) := by unfold d;ring
    _ ≤ H^2*H^2 := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

lemma chooseScale (B : ℕ) :
    ∃ u r : ℕ, rad (2*u) ≤ 2^(2^r) ∧ B*(2^43*(210*loss r)^2) ≤ 2^u := by
  let z := B+16
  let u := 2^z
  let r := z+10
  refine ⟨u,r,?_,?_⟩
  · apply Nat.pow_le_pow_right (by decide : 0<2)
    rw [show 2^r = u*2^10 by unfold r u;rw [pow_add]]
    have hu : 0<u := by unfold u;positivity
    omega
  · have h : 65536*(B+1) ≤ u := by
      unfold u z
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_right (2^16) (Nat.lt_two_pow_self (n:=B))
    clear_value u
    have he : B+(43+(8+(192*r+1))*2) ≤ u := by unfold r z;linarith only [h,Nat.zero_le B]
    calc
      _ ≤ 2^B*(2^43*(2^8*loss r)^2) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 210 ≤ 2^8)) 2))
      _ = 2^(B+(43+(8+(192*r+1))*2)) := by
        rw [loss,← pow_add (2:ℕ) 8,← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he

lemma thinBand (B : ℕ) : ∃ D A : ℕ, 0 < D ∧ ∀ H : ℕ, A≤H → ∀ E : Finset ℕ,
    (∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ (Counts.lower n ≤ 1 ∨ D*Counts.lower n^4 ≤ n)) → B*E.card ≤ H^4 := by
  obtain ⟨u,r,hD,hB⟩ := chooseScale B
  let D := rad (2*u)
  have hd : 2≤D := Nat.le_self_pow (by omega : 200*(2*u+1)≠0) _
  let m := modulus D
  have hm : 0 < m := modulusPos (by omega : 0<D)
  refine ⟨2*(2^u)^4,D+1+2^u+4*m+64*m*D*2^(2*u),by positivity,?_⟩
  intro H hH E hE
  have hH' := Nat.le_self_pow (by decide : 2≠0) H
  obtain ⟨X,hx,hx'⟩ := blocks hm (by omega : 4*m≤H)
  obtain ⟨K,hk,hk'⟩ := blocks hm (by omega : 4*m≤H^2)
  obtain ⟨L,hL,hl,ht⟩ := windowSize (j:=2*u) (H:=H) hm
    (by change 64*m*D*2^(2*u)≤H^2;omega) (fun q hq hq' => covers hq hq')
  have he : ∀ n ∈ E, H^4≤8*n ∧ n<2*H^4 ∧ 2^u*Counts.lower n ≤ H := by
    intro n hn
    obtain ⟨h1,h2,h3⟩ := hE n hn
    refine ⟨h1,h2,?_⟩
    rcases h3 with h3|h3
    · have := Nat.mul_le_mul_left (2^u) h3
      omega
    · by_contra! hh
      have h4 := Nat.pow_le_pow_left hh.le 4
      rw [mul_pow] at h4
      rw [mul_assoc] at h3
      omega
  have h := exceptionalBound (H:=H) (u:=u) (by change D<H;omega) (by omega)
    (solLower hd hD) hx hk hl hx' hk' hL ht he
  have hpos : 0<2^43*(210*loss r)^2 := by unfold loss;positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,mul_comm _ B]
  exact (Nat.mul_le_mul_right E.card hB).trans h

def exceptional (D N : ℕ) := (range N).filter (fun n => Counts.lower n ≤ 1 ∨ D*Counts.lower n^4 ≤ n)

lemma excMono {D N M : ℕ} (hn : N ≤ M) : exceptional D N ⊆ exceptional D M :=
  filter_subset_filter _ (range_mono hn)

lemma excSmall (D N : ℕ) : (exceptional D N).card ≤ N :=
  (card_filter_le _ _).trans (card_range _).le

def limitBox (k : ℕ) := 2*(2^k)^4

lemma prefixBounded (B : ℕ) : ∃ D C : ℕ, 0<D ∧ ∀ k, B*(exceptional D (limitBox k)).card ≤ limitBox k+C := by
  obtain ⟨D,A,hD,ha⟩ := thinBand B
  let C := B*(2*(A+1)^4)
  have small (k) (hk : 2^k ≤ A+1) : B*(exceptional D (limitBox k)).card ≤ limitBox k+C := by
    apply le_add_left
    exact Nat.mul_le_mul_left _ ((excSmall D _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 4)))
  refine ⟨D,C,hD,?_⟩
  intro k
  induction k with
  | zero => exact small _ (by simp)
  | succ k ih =>
    by_cases hk : 2^(k+1) ≤ A+1
    · exact small _ hk
    let H := 2^(k+1)
    let E := exceptional D (limitBox (k+1)) \ exceptional D (limitBox k)
    have h1 : H^4 = 8*limitBox k := by dsimp [H,limitBox];rw [pow_succ];ring
    have h2 : limitBox (k+1) = 2*H^4 := rfl
    have hE : B*E.card ≤ H^4 := by
      apply ha H (by unfold H;omega)
      intro n hn
      simp only [E,exceptional,mem_sdiff,mem_filter,mem_range] at hn
      exact ⟨by omega,by omega,hn.1.2⟩
    have hc : (exceptional D (limitBox (k+1))).card =
        E.card+(exceptional D (limitBox k)).card :=
      (card_sdiff_add_card_eq_card (excMono (by omega : limitBox k ≤ limitBox (k+1)))).symm
    rw [hc,mul_add]
    omega

lemma limitCover {N : ℕ} (hN : 2≤N) : ∃ k, N ≤ limitBox k ∧ limitBox k ≤ 16*N := by
  have he : ∃ k, N ≤ limitBox k := by
    refine ⟨N,?_⟩
    have h := Nat.lt_two_pow_self (n:=N)
    have ht := Nat.le_self_pow (by decide : 4≠0) (2^N)
    unfold limitBox
    omega
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hk : Nat.find he with
  | zero => unfold limitBox; norm_num;omega
  | succ k =>
    have hh := Nat.find_min he (show k<Nat.find he by omega)
    rw [show limitBox (k+1) = 16*limitBox k by unfold limitBox;rw [pow_succ];ring]
    omega

lemma lowerGrowth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*(exceptional D X).card ≤ X := by
  obtain ⟨D,C,hD,h⟩ := prefixBounded (17*B)
  refine ⟨D,C+2,hD,?_⟩
  intro X hx
  obtain ⟨k,hk,hk'⟩ := limitCover (show 2≤X by omega)
  have hh := (Nat.mul_le_mul_left (17*B) (card_le_card (excMono (D:=D) hk))).trans (h k)
  rw [mul_assoc] at hh
  change B*(exceptional D X).card ≤ X
  omega

lemma growth (B : ℕ) : ∃ D N : ℕ, 0<D ∧ ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1 ∨ D*a n^4 ≤ n)).card ≤ X := by
  obtain ⟨D,N,hd,h⟩ := lowerGrowth B
  refine ⟨D,N,hd,fun X hx => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h X hx)⟩
  intro n hn
  obtain ⟨hn,h1|h2⟩ := mem_filter.mp hn
  · exact mem_filter.mpr ⟨hn,.inl ((Counts.lowerLe n).trans h1)⟩
  · exact mem_filter.mpr ⟨hn,.inr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Counts.lowerLe n) 4)).trans h2)⟩

lemma densityZero (B : ℕ) : ∃ N, ∀ X : ℕ, N ≤ X →
    B*((range X).filter (fun n => a n ≤ 1)).card ≤ X := by
  obtain ⟨D,N,_,h⟩ := growth B
  refine ⟨N,fun X hx => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h X hx)⟩
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,Or.inl (mem_filter.mp hn).2⟩

end
end LocalMany

open scoped Classical
open Finset

def Candidate (n : ℕ) : Prop :=
  1048576 ≤ n ∧ Counts.lower n ≤ 1 ∧
    ∃ x r, Sieve.Narrow n x r ∧ 2 ≤ (Sieve.flaws 2 (8*r+1)).card ∧
      ((2*Sieve.step)^4 ≤ n → (∃ k : ℕ, n ≡ k^4+1 [MOD 7]) →
        2 ≤ (Sieve.flaws 3 (6*r+1)).card)

lemma candidateOfSmall {n : ℕ} (hn : 1048576 ≤ n) (ha : a n ≤ 1) : Candidate n := by
  obtain ⟨x,r,_,h⟩ := Sieve.narrowObstruction hn ha
  exact ⟨hn,(Counts.lowerLe _).trans ha,x,r,h⟩

lemma rare (B : ℕ) : ∃ N, ∀ X : ℕ, N ≤ X →
    B*((range X).filter Candidate).card ≤ X := by
  obtain ⟨D,N,_,h⟩ := LocalMany.lowerGrowth B
  refine ⟨N,fun X hx => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h X hx)⟩
  intro n hn
  obtain ⟨hn,hc⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,.inl hc.2.1⟩

def Remaining : Prop := ∀ n, Candidate n →
    4 + (∑ x ∈ Counts.shifts n, Counts.correction (n-x^4)) ≤
      ∑ x ∈ Counts.shifts n, Counts.gross (n-x^4)

lemma exactReduction : (∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ)))) ↔ Remaining := by
  constructor
  · intro h n hc
    have hn := hc.1
    have hp : 0 < n := by omega
    obtain ⟨h1,h2⟩ := h n hp
    have ha := h1 hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at h2
    rw [← Counts.exactCount]
    omega
  · intro h n hn
    rcases lt_or_ge n 1048576 with h1|h1
    · exact Binary.prefixRange n hn h1
    have ha : 1 < a n := by
      by_contra! hs
      have hh := h n (candidateOfSmall h1 hs)
      rw [← Counts.exactCount] at hh
      omega
    exact ⟨fun _ => by omega,fun h => by omega⟩


def TailCover : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → ∃ x z, x ≠ z ∧ GoodShift n x ∧ GoodShift n z

lemma of_cover (ht : TailCover) : ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))) := by
  intro n hn
  rcases lt_or_ge n 1048576 with hl|hl
  · exact Binary.prefixRange n hn hl
  obtain ⟨x,z,hne,hx,hz⟩ := ht n hl
  obtain ⟨y,hy⟩ := goodPair hx
  obtain ⟨w,hw⟩ := goodPair hz
  have hm : 1 < a n := (Set.one_lt_ncard_iff (finitePairs n)).mpr
    ⟨(x,y),(z,w),hy,hw,fun he => hne (congrArg Prod.fst he)⟩
  exact ⟨fun _ => by omega,fun h => by omega⟩

end QuarticShift
#print axioms QuarticShift.of_cover
#print axioms QuarticShift.exactReduction
#print axioms QuarticShift.rare
#print axioms QuarticShift.of_arithmetic
#print axioms QuarticShift.Counts.sufficient
#print axioms QuarticShift.Boundary.sparse
#print axioms QuarticShift.Counts.exactCount
#print axioms QuarticShift.Counts.onlyShift
#print axioms QuarticShift.Counts.squareMiss
#print axioms QuarticShift.Counts.primeSectorSingle
#print axioms QuarticShift.unboundedShift
#print axioms QuarticShift.nearDouble
#print axioms QuarticShift.Sieve.twoRough
#print axioms QuarticShift.Sieve.narrowObstruction
#print axioms QuarticShift.Sieve.separate
#print axioms QuarticShift.Waves.visitsBound
#print axioms QuarticShift.LocalMany.densityZero
#print axioms QuarticShift.LocalMany.growth
#print axioms QuarticShift.LocalMany.lowerGrowth
#print axioms QuarticShift.Sieve.disjointGaps
#print axioms QuarticShift.Sieve.costBound
#print axioms QuarticShift.Sieve.splitTrouble
#print axioms QuarticShift.Progressions.residueDouble
#print axioms QuarticShift.Progressions.frequentDouble
#print axioms QuarticShift.Density.manyDouble
#print axioms QuarticShift.tail_obstruction
