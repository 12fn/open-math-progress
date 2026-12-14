import QuarticBase
open OMA.S_oeis_a262944
namespace QuarticShift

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
