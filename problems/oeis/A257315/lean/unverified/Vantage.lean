import Local
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {b d T C U V q c k m A n R : ℕ} {H G : ℕ → ℕ}

def Shoulder (G : ℕ → ℕ) (U q : ℕ) : Prop :=
  Climbs G U q ∧ ∃ s ≤ U, s.Prime ∧ (q*s-32).Prime

def Bridge (G H : ℕ → ℕ) (U : ℕ) := {q : ℕ // U < q ∧ q ≤ H U ∧ Shoulder G U q}

def Falls (G H : ℕ → ℕ) (A : ℕ) :=
  {j : ℕ // 2 ≤ j ∧ H A < G j ∧ G (j+1) ≤ A}

instance finite_bridge (G H : ℕ → ℕ) (U : ℕ) : Finite (Bridge G H U) :=
  Finite.of_injective (fun x : Bridge G H U =>
    (⟨x.val,Nat.lt_succ_of_le x.property.2.1⟩ : Fin (H U+1)))
    fun _ _ he => Subtype.ext (congrArg Fin.val he)

noncomputable def supply (G H : ℕ → ℕ) (U : ℕ) := Nat.card (Bridge G H U)

lemma Ramp.rise_shoulder (w : Ramp G H C) (hu : C ≤ U) {j : ℕ}
    (hj : 2 ≤ j) (hg : H U < G j) :
    ∃ i, RiseAt G U j i ∧ U < G (i+1) ∧ G (i+1) ≤ H U ∧ Shoulder G U (G (i+1)) := by
  obtain ⟨i,hr,h1,h2,h3⟩ := w.rise hu hj hg
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (Nat.succ_pos i)
  refine ⟨i,hr,h1,h2,h3,G i,hr.2.2.1,(w.common i hr.1).2.1,?_⟩
  rw [mul_comm,← hr.2.2.2.2.1,he,Nat.add_sub_cancel]
  exact hp

lemma Ramp.supply_pos (w : Ramp G H C) (hu : C ≤ U) : 0 < supply G H U := by
  obtain ⟨M,hM⟩ := w.escapes (H U)
  obtain ⟨i,_,hh⟩ := w.rise_shoulder hu (by omega : 2 ≤ M+2) (hM _ (by omega))
  let _ : Nonempty (Bridge G H U) := ⟨⟨G (i+1),hh⟩⟩
  exact Nat.card_pos

lemma Ramp.falls_injection (w : Ramp G H C) (hu : C ≤ U) :
    Nonempty (Falls G H U ↪ Bridge G H U) := by
  have hr (x : Falls G H U) := w.rise_shoulder hu x.property.1 x.property.2.1
  choose i hi using hr
  let f (x : Falls G H U) : Bridge G H U := ⟨G (i x+1),(hi x).2⟩
  refine ⟨⟨f,?_⟩⟩
  intro x y he
  have hx : G (i x+1) = G (i y+1) := congrArg Subtype.val he
  rcases lt_trichotomy x.val y.val with hl | he' | hg
  · exact (w.distinct (hi x).1 (hi y).1 x.property.2.2 hl hx).elim
  · exact Subtype.ext he'
  exact (w.distinct (hi y).1 (hi x).1 y.property.2.2 hg hx.symm).elim

def Covered (G H : ℕ → ℕ) (U V q : ℕ) : Prop :=
  ∃ X, U ≤ X ∧ H X ≤ V ∧ X < q ∧ q ≤ H X ∧ Shoulder G X q

lemma Ramp.sample_bridges (w : Ramp G H C) (hmin : ∀ V ≥ U, m ≤ supply G H V)
    (n : ℕ) :
    ∃ S : Finset ℕ, n*m ≤ S.card ∧ ∀ q ∈ S, Covered G H U (H^[n] U) q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih
    let V := H^[n] U
    have huv : U ≤ V := w.iter_le U n
    let _ := Fintype.ofFinite (Bridge G H V)
    let f (x : Bridge G H V) := x.val
    let T := Finset.univ.image f
    have ht : T.card = supply G H V := by
      rw [show T = _ from rfl, Finset.card_image_of_injOn (show Function.Injective f from
        Subtype.val_injective).injOn,Finset.card_univ]
      exact Nat.card_eq_fintype_card.symm
    have hm (q : ℕ) (hq : q ∈ T) : V < q ∧ q ≤ H V ∧ Shoulder G V q := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
      exact x.property
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨_,_,hle,_,hqv,_⟩ := h q hq
      exact (hm q hq').1.not_ge (hqv.trans hle)
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,ht,add_mul,one_mul]
      exact Nat.add_le_add hs (hmin V huv)
    intro q hq
    rw [Function.iterate_succ_apply']
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨X,hx,hx',hs⟩ := h q hq
      exact ⟨X,hx,hx'.trans (w.grows V),hs⟩
    exact ⟨V,huv,le_rfl,hm q hq⟩


lemma weak_square_limit (hd : 1 ≤ d) (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1))
    {X : ℕ} (hx : 0 < X) : H X ≤ X^2 := by
  by_contra! hgt
  apply (Nat.pow_lt_pow_left hgt (by omega : d ≠ 0)).not_ge
  rw [← pow_mul]
  exact (hp X).trans (Nat.pow_le_pow_right hx (by omega))

lemma Ramp.tiny (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    {j u : ℕ} (hj : 2 ≤ j) (hu : 2 ≤ u) (hud : u ∣ a j)
    (hua : u^4 ≤ A) : a (j+1) ≤ A := by
  let t := max C u
  have ht : 35 ≤ t := w.low.trans (le_max_left _ _)
  have hta : t^4 ≤ A := by
    unfold t
    rcases le_total C u with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hle : u.minFac ≤ t := (Nat.minFac_le (by omega)).trans (le_max_right _ _)
  have h1 := w.bound t (le_max_left _ _) j hj _ (Nat.minFac_prime (by omega))
    ((Nat.minFac_dvd u).trans hud) hle
  have h2 := weak_square_limit hd hp (by omega : 0 < t)
  have h3 : t^2+1 ≤ t^3 := by rw [pow_succ t 2]; nlinarith [show 1 ≤ t^2 from Nat.one_le_pow _ _ (by omega)]
  exact h1.le.trans ((Nat.mul_le_mul hle (by omega : H t + 1 ≤ t^3)).trans
    ((by rw [← pow_succ'] : t*t^3 ≤ t^4).trans hta))

lemma small_cofactor (ha : 1 ≤ A) (hA : R^4 ≤ A^5) {u s : ℕ}
    (hs : A < s) (hu : s*u ≤ R) : u^4 ≤ A := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 4)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left ((Nat.mul_le_mul_right u hs.le).trans hu) 4).trans
    (by rw [← pow_succ]; exact hA)

lemma Ramp.composite_fall (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hqp : q.Prime) (hq : H (H A) < q)
    {j : ℕ} (hj : 2 ≤ j) (he : a (j+1) = q*c)
    (hc : 2 ≤ c) (hcr : c ≤ R) (hbad : ¬ (A < c ∧ c.Prime)) :
    H A < G j ∧ G (j+1) ≤ A := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  have hlow := w.low
  have hah := w.grows A
  have hhh := w.grows (H A)
  have hs := w.common j hj
  have hr := w.common (j+1) (by omega)
  have hq' : G j ∣ q*c := he ▸ hs.2.2.2
  have hload : H A < G j := by
    by_contra! hle
    rcases hs.2.1.dvd_mul.mp hq' with h|h
    · have hh := (Nat.prime_dvd_prime_iff_eq hs.2.1 hqp).mp h
      omega
    have hsmall := w.bound _ (hca.trans hah) j hj _ hs.2.1 hs.2.2.1 hle
    rw [he,mul_comm q] at hsmall
    exact hsmall.not_ge (Nat.mul_le_mul (Nat.le_of_dvd (by omega : 0 < c) h) hq)
  refine ⟨hload,?_⟩
  by_cases hsml : ∀ s : ℕ, s.Prime → s ∣ c → s ≤ A
  · have hqj : G j = q := by
      rcases hs.2.1.dvd_mul.mp hq' with h|h
      · exact (Nat.prime_dvd_prime_iff_eq hs.2.1 hqp).mp h
      exact (hload.not_ge ((hsml _ hs.2.1 h).trans hah)).elim
    have hdm : c.minFac ∣ a (j+1) := by
      rw [he]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
    have hpr := Nat.minFac_prime (by omega : c ≠ 1)
    have hsmall := w.bound A hca (j+1) hr.1 _ hpr hdm (hsml _ hpr (Nat.minFac_dvd c))
    have hlt : a (j+1+1) < a (j+1) := by
      refine hsmall.trans_le ?_
      rw [he,mul_comm q]
      exact Nat.mul_le_mul (Nat.minFac_le (by omega)) (by omega)
    have hdiv : G (j+1) ∣ q*c := he ▸ hr.2.2.1
    rcases hr.2.1.dvd_mul.mp hdiv with h|h
    · have hh := (Nat.prime_dvd_prime_iff_eq hr.2.1 hqp).mp h
      have hd' : G j ∣ a (j+1+1) := by rw [hqj,← hh]; exact hr.2.2.2
      exact (hlt.not_ge (later_ge hj (by omega : j+1 ≤ j+1+1) hs.2.1 hs.2.2.1 hd')).elim
    exact hsml _ hr.2.1 h
  push Not at hsml
  obtain ⟨s,hsp,⟨u,hcu⟩,hsA⟩ := hsml
  have hu : 2 ≤ u := by
    by_contra! hu'
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
    · simp at hcu; omega
    simp only [mul_one] at hcu
    exact hbad (hcu.symm ▸ And.intro hsA hsp)
  have hud : u ∣ a (j+1) := by rw [he,hcu]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ht := w.tiny hd hp ha hr.1 hu hud
    (small_cofactor (by omega) hA hsA (hcu ▸ hcr))
  have hg := (a_odd_and_ge_35 (by omega : 2 ≤ j+1+1)).2
  exact (Nat.le_of_dvd (by omega) hr.2.2.2).trans ht

