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
      linear_combination a * (show u = 6*(u/6)+5 by omega) +
        3*d * (show v = 2*(v/2)+1 by omega)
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
