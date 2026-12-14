import Stars
import Alternative
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e d r s t : ℕ}

def AboveRatio (U i : ℕ) : Prop :=
  2 ≤ i ∧ (a i).minFac ≤ U ∧ (a i).minFac * U < a (i+1) ∧
    (a i ≤ U ∨ ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ d ≤ U, a i = r*d)

lemma factor_limit (_hu : 35 ≤ U) (hi : 2 ≤ i)
    (h : a i ≤ U ∨ ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ d ≤ U, a i = r*d)
    (hp : r.Prime) (hd : r ∣ a i) : r ≤ U := by
  have hg := (a_odd_and_ge_35 hi).2
  rcases h with hle|⟨s,hsp,hs,v,hv,he⟩
  · exact (Nat.le_of_dvd (by omega) hd).trans hle
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with hr | hr
  · exact ((Nat.prime_dvd_prime_iff_eq hp hsp).mp hr).le.trans hs
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at he; omega)
  exact (Nat.le_of_dvd hvp hr).trans hv

lemma ratio_before (hu : 35 ≤ U) (huv : U ≤ V) (hc : Control U V)
    (hj : 2 ≤ j) (hh : V < a j) :
    ∃ i, AboveRatio U i ∧ i < j ∧ ∀ k, i < k → k ≤ j → U < a k := by
  classical
  have hj' : 2 < j := by
    rcases hj.eq_or_lt with he|hl
    · subst j; exact (hh.not_ge (hu.trans huv)).elim
    exact hl
  obtain ⟨t,ht,htj,hat,hrest⟩ := final_before (P := fun x => a x ≤ U)
    (i := 2) hu hj'
  have claim (u : ℕ) (htu : t ≤ u) (hu' : u ≤ j-1)
      (h : a u ≤ U ∨ ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ d ≤ U, a u = r*d) :
      ∃ i, t ≤ i ∧ AboveRatio U i ∧ i < j := by
    induction hu' using Nat.decreasingInduction with
    | self =>
      obtain ⟨s,hsi,hsp,hsd,_⟩ := has_shared _ (by omega : 2 ≤ j-1)
      have hb := hc _ hsi s hsp hsd (factor_limit hu hsi h hsp hsd)
      rw [Nat.sub_add_cancel (by omega)] at hb
      exact (hh.not_ge hb).elim
    | of_succ u hul ih =>
      have hi : 2 ≤ u := by omega
      have hg := (a_odd_and_ge_35 hi).2
      have hm := factor_limit hu hi h (Nat.minFac_prime (by omega : a u ≠ 1)) (Nat.minFac_dvd _)
      by_cases hb : (a u).minFac * U < a (u+1)
      · exact ⟨u,htu,⟨hi,hm,hb,h⟩,hul.trans_le (Nat.sub_le j 1)⟩
      obtain ⟨r,_,hr,hd,⟨d,he⟩⟩ := has_shared u hi
      have hru := factor_limit hu hi h hr hd
      have hle := Nat.minFac_le_of_dvd hr.two_le hd
      have hd' : d ≤ U := Nat.le_of_mul_le_mul_left
        (he.ge.trans ((le_of_not_gt hb).trans (Nat.mul_le_mul_right _ hle))) hr.pos
      exact ih (by omega) (Or.inr ⟨r,hr,hru,d,hd',he⟩)
  obtain ⟨i,hti,h,hij⟩ := claim t le_rfl (by omega) (Or.inl hat)
  refine ⟨i,h,hij,?_⟩
  intro k hik hkj
  rcases hkj.eq_or_lt with rfl|hl
  · exact huv.trans_lt hh
  exact lt_of_not_ge (hrest k (by omega) hl)



lemma ratio_small (hi : AboveRatio U i) (hq : q = (a i).minFac)
    (hh : q * U < a i) : q^2 ≤ U := by
  have hg := (a_odd_and_ge_35 hi.1).2
  have hp : q.Prime := hq.symm ▸ Nat.minFac_prime (by omega : a i ≠ 1)
  have hd : q ∣ a i := hq.symm ▸ Nat.minFac_dvd _
  rcases hi.2.2.2 with hle|⟨r,hr,hru,d,hdu,he⟩
  · exact (hh.not_ge (hle.trans (Nat.le_mul_of_pos_left _ hp.pos))).elim
  rw [he] at hh hd
  have hqr : q < r := lt_of_not_ge (fun hle => hh.not_ge (Nat.mul_le_mul hle hdu))
  have hdq := (hp.dvd_mul.mp hd).resolve_left (fun h =>
    hqr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
  obtain ⟨v,rfl⟩ := hdq
  have hv : v ≠ 1 := by
    rintro rfl
    rw [mul_one,mul_comm r q] at hh
    exact hh.not_ge (Nat.mul_le_mul_left _ hru)
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero,mul_zero] at he; omega)
  have hdv : v.minFac ∣ a i := by
    rw [he]
    exact ((Nat.minFac_dvd _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hqv := hq.le.trans ((Nat.minFac_le_of_dvd (Nat.minFac_prime hv).two_le hdv).trans
    (Nat.minFac_le hvp))
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ hqv).trans hdu


def CubeFree (B : ℕ) : Prop :=
  ∀ i ≥ 2, ∀ q : ℕ, B < q → q.Prime → q ∣ a i → a (i+1) ≤ q^3

lemma ratio_gate (hc : Control A U) (h : AboveRatio U i) :
    A < (a i).minFac ∧ (a i).minFac ≤ U ∧ (a i).minFac.Prime ∧
      Departs U (a i).minFac := by
  have hg := (a_odd_and_ge_35 h.1).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hlt := h.2.2.1
  refine ⟨?_,h.2.1,hp,i,h.1,hp,Nat.minFac_dvd _,hlt⟩
  exact lt_of_not_ge (fun hle => hlt.not_ge ((hc _ h.1 _ hp (Nat.minFac_dvd _) hle).trans
    (Nat.le_mul_of_pos_left _ hp.pos)))

lemma ratio_low (hf : CubeFree B) (hba : B ≤ A) (hc : Control A U) (h : AboveRatio U i) :
    a i ≤ (a i).minFac * U := by
  by_contra! hgt
  obtain ⟨hq,_,hp,_⟩ := ratio_gate hc h
  have hsmall := ratio_small h rfl hgt
  have hle := hf _ h.1 _ (hba.trans_lt hq) hp (Nat.minFac_dvd _)
  rw [pow_succ, mul_comm] at hle
  exact h.2.2.1.not_ge (hle.trans (Nat.mul_le_mul_left _ hsmall))

lemma ratio_inj (hf : CubeFree B) (hba : B ≤ A) (hc : Control A U)
    (hx : AboveRatio U i) (hy : AboveRatio U j)
    (he : (a i).minFac = (a j).minFac) : i = j := by
  have hp := (ratio_gate hc hx).2.2.1
  have hd : (a i).minFac ∣ a j := he.symm ▸ Nat.minFac_dvd _
  rcases lt_trichotomy i j with hl|hl|hl
  · have hle := ratio_low hf hba hc hy
    rw [← he] at hle
    exact (hx.2.2.1.not_ge ((later_ge hx.1 hl hp (Nat.minFac_dvd _) hd).trans hle)).elim
  · exact hl
  have hle := ratio_low hf hba hc hx
  rw [he] at hle
  exact (hy.2.2.1.not_ge ((later_ge hy.1 hl hp hd (Nat.minFac_dvd _)).trans hle)).elim


lemma count_ratios (hf : CubeFree B) (hba : B ≤ A) (h : Scale A U V W) :
    ∃ S : Finset ℕ, Nat.card (Returns U V)+1 ≤ S.card ∧ ∀ q ∈ S, A < q ∧ q ≤ U ∧ q.Prime ∧ Departs U q := by
  classical
  have ex (x : Returns U V) := ratio_before (h.start.trans h.nu) h.uv h.c2
    x.property.1 x.property.2.1
  choose i hi using ex
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  obtain ⟨j,hj,hjm,hafter⟩ := ratio_before (h.start.trans h.nu) h.uv h.c2
    (Nat.le_succ_of_le hm.1) hm.2.2.1
  have hsep (x y : Returns U V) (hlt : x.val < y.val) : i x ≠ i y := by
    intro he
    have hlow := x.property.2.2.2.trans h.uv
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact hh.not_ge hlow
    exact ((hi y).2.2 (x.val+2) (by have := (hi x).2.1; omega) ht).not_ge x.property.2.2.2
  have hne (x : Returns U V) : i x ≠ j := by
    intro he
    have hlt := (hi x).2.1
    have hlow := x.property.2.2.2
    rcases le_or_gt (x.val+2) (m+1) with hx|hx
    · exact (hafter _ (by omega) hx).not_ge hlow
    exact (hl (x.val+2) (by omega)).not_ge (hlow.trans h.uv)
  let J : Option (Returns U V) → ℕ := fun x => x.elim j i
  have hh (x : Option (Returns U V)) : AboveRatio U (J x) := by
    cases x with
    | none => exact hj
    | some x => exact (hi x).1
  have hJ : Function.Injective J := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hne _ hxy.symm).elim
    · exact (hne _ hxy).elim
    rename_i x y
    rcases lt_trichotomy x.val y.val with hlt|he|hlt
    · exact (hsep x y hlt hxy).elim
    · exact congrArg some (Subtype.ext he)
    exact (hsep y x hlt hxy.symm).elim
  let _ := Fintype.ofFinite (Returns U V)
  let F := fun x => (a (J x)).minFac
  have hinj : Function.Injective F :=
    fun x y he => hJ (ratio_inj hf hba h.c1 (hh x) (hh y) he)
  refine ⟨Finset.univ.image F,?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ,Fintype.card_option,
      Nat.card_eq_fintype_card]
  intro q hq
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
  exact ratio_gate h.c1 (hh x)



lemma same_return {r z : ℕ} (hp : q.Prime) (hp' : r.Prime) (hz : 0 < z)
    (hd : q ∣ z) (hd' : r ∣ z) (hq : z ≤ q^2) (hr : z ≤ r^2) : q = r := by
  by_contra hn
  have hle := Nat.le_of_dvd hz (((Nat.coprime_primes hp hp').mpr hn).mul_dvd_of_dvd_of_dvd hd hd')
  rw [pow_two] at hq hr
  exact hn (le_antisymm (Nat.le_of_mul_le_mul_right (hle.trans hr) hp'.pos)
    (Nat.le_of_mul_le_mul_left (hle.trans hq) hp.pos))

lemma count_sq_spoiled (S : Finset ℕ)
    (h : ∀ q ∈ S, Nat.Prime q ∧ Spoiled U V 2 q) : S.card ≤ Nat.card (Returns U V) := by
  classical
  have hh (x : ↥S) : Spoiled U V 2 x.val := (h _ x.property).2
  unfold Spoiled at hh
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro x y he
    obtain ⟨hd,hle⟩ := hf x
    rw [he] at hd hle
    apply Subtype.ext
    exact same_return (h _ x.property).1 (h _ y.property).1
      (Nat.zero_lt_of_lt (f y).property.2.2.1) hd (hf y).1 hle (hf y).2
  let _ := Fintype.ofFinite (Returns U V)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hinj


lemma ratio_clean (sc : Scale A U V W) (hw : W < q)
    (hp : q.Prime) (hd : Departs X q) (hx : q ≤ X)
    (hno : ¬Spoiled U V 2 q) : ClearTo A q (q^2) := by
  obtain ⟨i,hi,_,hd,hbig⟩ := hd
  have hb : q^2 ≤ a (i+1) := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ hx).trans hbig.le
  intro p hpp hpd hple hps
  obtain ⟨k,hk,hke⟩ := saturated_incl hi hp hd hpp hpd (hple.trans hb)
  have hh : W < a k := by
    rw [hke]
    exact hw.trans_le (Nat.le_of_dvd (by omega) hpd)
  obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hps)
  exact hno ⟨j,by rw [hj,hke]; exact hpd,by rw [hj,hke]; exact hple⟩

def BareSquare (l : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^4) ∧ q.Prime ∧ ClearTo A q (q^2)

lemma cube_free_square (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hf : CubeFree B) : BareSquare l := by
  classical
  intro D
  let P (m : ℕ) := ∃ X ≥ max 35 (max B D), retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  let W := A^(l^3)
  have haw : A ≤ W := sc.nu.trans (sc.uv.trans sc.vw)
  have hmin : retCount l A ≤ retCount l W :=
    he.le.trans (Nat.find_min' hex ⟨W,ha.trans haw,rfl⟩)
  have sw := power_scale (sc.start.trans haw) (fun n hn => hC n (haw.trans hn))
  obtain ⟨S,hs,hp⟩ := count_ratios hf (by omega : B ≤ W) sw
  change retCount l W+1 ≤ S.card at hs
  have hex' : ∃ q ∈ S, ¬Spoiled (A^l) ((A^l)^l) 2 q := by
    by_contra! hall
    have hle := count_sq_spoiled S (fun q hq => ⟨(hp q hq).2.2.1,hall q hq⟩)
    change S.card ≤ retCount l A at hle
    omega
  obtain ⟨q,hq,hno⟩ := hex'
  obtain ⟨h1,h2,h3,h4⟩ := hp q hq
  refine ⟨A,by omega,sc.start,q,h1,?_,h3,ratio_clean sc h1 h3 h4 h2 hno⟩
  rw [show (4:ℕ) = 3+1 by decide,pow_succ l 3,pow_mul A]
  exact h2


lemma cube_of_limit (h : ¬Perm) {b : ℕ} (hb : 3 ≤ b) (hg : ¬LargeGaps b 1) :
    ∃ B ≥ 35, CubeFree B ∧ ∀ X ≥ B, X ≤ X^3 ∧ Control X (X^3) := by
  unfold LargeGaps at hg
  push Not at hg
  obtain ⟨D,hD⟩ := hg
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let E := max 35 (max D M)
  have hf : CubeFree E := by
    intro i hi q hq hp hd
    unfold E at hq
    obtain ⟨p,hpp,hpd,hps,hh⟩ := hD q (by omega) hp ((a_odd_and_ge_35 hi).1.of_dvd_nat hd)
    rw [pow_one] at hh
    have hcl := clear_departure hM hi hp hd (by omega)
    exact (lt_of_not_ge (fun hle => hcl p hpp hpd hle hps)).le.trans hh
  obtain ⟨C,hC⟩ := control_of_majorant h b
  obtain ⟨T,ht⟩ := majorant_exists hb (max C E)
  refine ⟨T,(le_trans (by unfold E; omega : 35 ≤ max C E) ht.1),?_,?_⟩
  · intro i hi q hq
    exact hf i hi q ((le_max_right C E).trans_lt (ht.1.trans_lt hq))
  intro X hx
  have hx' := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) X
  refine ⟨hx',?_⟩
  intro i hi q hp hd hq
  rcases le_or_gt q E with hle|hgt
  · exact (hC _ (le_max_left C E) _ ht i hi _ hp hd (hle.trans (le_max_right _ _))).trans
      (hx.trans hx')
  exact (hf _ hi q hgt hp hd).trans (Nat.pow_le_pow_left hq _)

theorem cubic_or_square (h : ¬Perm) :
    (∀ b ≥ 3, LargeGaps b 1) ∨ BareSquare 3 := by
  by_cases hc : ∀ b ≥ 3, LargeGaps b 1
  · exact Or.inl hc
  push Not at hc
  obtain ⟨b,hb,hg⟩ := hc
  obtain ⟨B,_,hf,hC⟩ := cube_of_limit h hb hg
  exact Or.inr (cube_free_square hC hf)

#print axioms cubic_or_square

