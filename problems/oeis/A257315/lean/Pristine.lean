import Bridges
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {G H J : ℕ → ℕ} {R b : ℕ}

def PureCut (A R U q : ℕ) : Prop :=
  q.Prime ∧ ∃ s r, A < s ∧ s ≤ U ∧ U < r ∧ r ≤ R ∧ s ≠ q ∧ r ≠ q ∧
    s.Prime ∧ r.Prime ∧ (q*s-32).Prime ∧ (q*r-32).Prime ∧
      ∀ c ≥ 2, c ≤ r → (q*c-32).Prime → A < c ∧ c.Prime

lemma Ramp.shoulder_cut (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : H V ≤ R)
    (hx : H (H A) ≤ X) (hxq : X < q) (hqv : q ≤ H X)
    (hv' : H X ≤ V) (h : Shoulder G X q) (hno : ¬Stained G H A R q) :
    PureCut A R X q := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hlow := w.low
  have hah := w.grows A
  have hhh := w.grows (H A)
  have hv := w.grows V
  obtain ⟨hcl,s,hsx,hsp,hsp'⟩ := h
  obtain ⟨i,hsh,hdep,t,ht,hpt,hne,hdv⟩ := w.ascending hcl
  have hqp := hsh.2.1
  obtain ⟨r,he⟩ := hsh.2.2.2
  have hxr : X < r := Nat.lt_of_mul_lt_mul_left (he ▸ hdep : q*X < q*r)
  have hrv : r ≤ R := by
    have hb := w.bound V (by omega) i hsh.1 q hqp hsh.2.2.1 (by omega)
    rw [he] at hb
    exact (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hb)).trans hr
  have hi := hsh.1
  obtain ⟨p,hp',hep⟩ := a_prime_sub_32 (by omega : 1 ≤ i+1)
  have hpr : (q*r-32).Prime := by rw [← he,hep,Nat.add_sub_cancel]; exact hp'
  have hgood (c : ℕ) (hc : 2 ≤ c) (hcr : c ≤ r) (hprime : (q*c-32).Prime) :
      A < c ∧ c.Prime := by
    have hex : ∃ k ≥ 1, a k = q*c := by
      rcases hcr.eq_or_lt with rfl|hl
      · exact ⟨i+1,by omega,he⟩
      have hg := hprime.two_le
      have heq : q*c-32+32 = q*c := by omega
      obtain ⟨k,hk,_,hak⟩ := saturated hi hqp hsh.2.2.1 hprime
        (by rw [heq]; exact dvd_mul_right _ _)
        (by rw [heq,he]; exact Nat.mul_lt_mul_of_pos_left hl hqp.pos)
      exact ⟨k,hk,hak.trans heq⟩
    obtain ⟨k,hk,hak⟩ := hex
    have hge := (Nat.le_mul_of_pos_right q (by omega : 0 < c)).trans hak.ge
    have hk3 : 3 ≤ k := by
      by_contra! hbad
      rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · have : a 1 = 34 := rfl
        omega
      · have : a 2 = 35 := rfl
        omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    by_contra hbad
    have hf := w.composite_fall hd hp ha hA hqp (hx.trans_lt hxq)
      (by omega : 2 ≤ j) hak hc (hcr.trans hrv) hbad
    exact hno ⟨⟨j,by omega,hf⟩,c,hcr.trans hrv,hak⟩
  have hsr := hsx.trans_lt hxr
  have hrp := (hgood r (by omega) le_rfl hpr).2
  have hne' : r ≠ q := by
    have hdiv : t ∣ q*r := he ▸ dvd_of_mul_left_dvd hdv
    have htr := (Nat.prime_dvd_prime_iff_eq hpt hrp).mp
      ((hpt.dvd_mul.mp hdiv).resolve_left (fun h => hne
        ((Nat.prime_dvd_prime_iff_eq hpt hqp).mp h).symm))
    exact htr ▸ hne.symm
  exact ⟨hqp,s,r,(hgood s hsp.two_le hsr.le hsp').1,hsx,hxr,hrv,
    (hsx.trans_lt hxq).ne,hne',hsp,hrp,hsp',hpr,hgood⟩

lemma Ramp.launch_cut (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hr : H V ≤ R)
    (hx : H (H A) ≤ X) (hxq : X < q) (hqv : q ≤ H X)
    (hv' : H X ≤ V) (h : LaunchLow (H X) q) (hno : ¬Stained G H A R q) :
    PureCut A R (H X) q := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hlow := w.low
  have hah := w.grows A
  have hhh := w.grows (H A)
  have hv := w.grows V
  obtain ⟨i,hsh,hstart,hdep,k,s,hsk,hne,hsx,hks,hdq,hdq'⟩ := h
  have hqp := hsh.2.1
  obtain ⟨r,he⟩ := hsh.2.2.2
  have hxr : H X < r := Nat.lt_of_mul_lt_mul_left (he ▸ hdep : q*H X < q*r)
  have hrv : r ≤ R := by
    have hb := w.bound V (by omega) i hsh.1 q hqp hsh.2.2.1 (by omega)
    rw [he] at hb
    exact (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hb)).trans hr
  have hi := hsh.1
  obtain ⟨p,hp',hep⟩ := a_prime_sub_32 (by omega : 1 ≤ i+1)
  have hpr : (q*r-32).Prime := by rw [← he,hep,Nat.add_sub_cancel]; exact hp'
  have hgood (c : ℕ) (hc : 2 ≤ c) (hcr : c ≤ r) (hprime : (q*c-32).Prime) :
      A < c ∧ c.Prime := by
    have hex : ∃ k ≥ 1, a k = q*c := by
      rcases hcr.eq_or_lt with rfl|hl
      · exact ⟨i+1,by omega,he⟩
      have hg := hprime.two_le
      have heq : q*c-32+32 = q*c := by omega
      obtain ⟨k,hk,_,hak⟩ := saturated hi hqp hsh.2.2.1 hprime
        (by rw [heq]; exact dvd_mul_right _ _)
        (by rw [heq,he]; exact Nat.mul_lt_mul_of_pos_left hl hqp.pos)
      exact ⟨k,hk,hak.trans heq⟩
    obtain ⟨k,hk,hak⟩ := hex
    have hge := (Nat.le_mul_of_pos_right q (by omega : 0 < c)).trans hak.ge
    have hk3 : 3 ≤ k := by
      by_contra! hbad
      rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · have : a 1 = 34 := rfl
        omega
      · have : a 2 = 35 := rfl
        omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    by_contra hbad
    have hf := w.composite_fall hd hp ha hA hqp (hx.trans_lt hxq)
      (by omega : 2 ≤ j) hak hc (hcr.trans hrv) hbad
    exact hno ⟨⟨j,by omega,hf⟩,c,hcr.trans hrv,hak⟩
  have hsp := hsk.2.1
  have hdiv := ((Nat.coprime_primes hqp hsp).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd
    hdq hsk.2.2.2
  obtain ⟨u,hu⟩ := hdiv
  have hqu : q*u ≤ H X := by
    rw [hu,mul_comm q s,mul_assoc] at hks
    exact Nat.le_of_mul_le_mul_left hks hsp.pos
  have hks' := hsk.1
  have hug := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  have hu1 : u = 1 := by
    by_contra hne'
    have hu2 : 2 ≤ u := by
      have hu0 : u ≠ 0 := by intro hz; rw [hz,mul_zero] at hu; omega
      omega
    have hu4 := small_cofactor (by omega : 1 ≤ A) hA
      (by omega : A < q) (hqu.trans (hv'.trans (hv.trans hr)))
    have hud : u ∣ a (k+1) := by rw [hu]; exact dvd_mul_left _ _
    have hlow' := w.tiny hd hp ha (by omega : 2 ≤ k+1) hu2 hud hu4
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ k+2)).2
    have hqa := (Nat.le_of_dvd (by omega : 0 < a (k+2)) hdq').trans hlow'
    omega
  rw [hu1,mul_one] at hu
  have hps : (q*s-32).Prime := by
    rw [← hu]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos k))
  have hsr := hsx.trans_lt hxr
  exact ⟨hqp,s,r,(hgood s hsp.two_le hsr.le hps).1,hsx,hxr,hrv,hne,
    (hqv.trans_lt hxr).ne.symm,hsp,(hgood r (by omega) le_rfl hpr).2,hps,hpr,hgood⟩

def BothCuts (A R d U : ℕ) : Prop :=
  ∃ V, U ≤ V ∧ V^d ≤ U^(d+1) ∧
  (∃ q, U < q ∧ q ≤ V ∧ PureCut A R U q) ∧
  (∃ q, U < q ∧ q ≤ V ∧ PureCut A R V q)

noncomputable def pairedCount (G H : ℕ → ℕ) (U : ℕ) :=
  min (supply G H U) (upCount H U)

lemma Ramp.failed_cut (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hx : H (H A) ≤ X) (hr : H (H X) ≤ R)
    (hfail : ¬BothCuts A R d X) :
    ∃ S : Finset ℕ, pairedCount G H X ≤ S.card ∧
      ∀ q ∈ S, X < q ∧ q ≤ H X ∧ q.Prime ∧ Stained G H A R q := by
  classical
  by_cases hu : ∃ q, X < q ∧ q ≤ H X ∧ PureCut A R X q
  · let _ := Fintype.ofFinite (Upward H X)
    let f (x : Upward H X) := x.val
    refine ⟨Finset.univ.image f,?_,?_⟩
    · rw [Finset.card_image_of_injective _ (show Function.Injective f from
        Subtype.val_injective),Finset.card_univ,← Nat.card_eq_fintype_card]
      exact min_le_right _ _
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h1,h2,h3⟩ := x.property
    have hpr : (f x).Prime := by
      obtain ⟨_,hs,_⟩ := h3
      exact hs.2.1
    refine ⟨h1,h2,hpr,?_⟩
    by_contra hno
    exact hfail ⟨H X,w.grows X,hp X,hu,f x,h1,h2,
      w.launch_cut hd hp ha hA hr hx h1 h2 le_rfl h3 hno⟩
  let _ := Fintype.ofFinite (Bridge G H X)
  let f (x : Bridge G H X) := x.val
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective f from
      Subtype.val_injective),Finset.card_univ,← Nat.card_eq_fintype_card]
    exact min_le_left _ _
  intro q hq
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨h1,h2,h3⟩ := x.property
  obtain ⟨i,hs,_⟩ := w.ascending h3.1
  refine ⟨h1,h2,hs.2.1,?_⟩
  by_contra hno
  exact hu ⟨f x,h1,h2,w.shoulder_cut hd hp ha hA hr hx h1 h2 le_rfl h3 hno⟩

