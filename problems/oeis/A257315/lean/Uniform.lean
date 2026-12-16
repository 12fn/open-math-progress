import Many
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

structure Limitation (l B K : ℕ) : Prop where
  power : 2 ≤ l
  big : 35 ≤ B
  ctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)
  scarce : ∀ A ≥ B, ∀ S : Finset ℕ, K ≤ S.card →
    ¬∀ q ∈ S, A < q ∧ q ≤ A^(l^11) ∧ q.Prime ∧ Desert (l^11) q

variable {l B K A N X : ℕ}

lemma Limitation.capacity (h : Limitation l B K) (ha : B ≤ A)
    {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    (hh : ∀ x, (A^l)^l < f x ∧ f x ≤ A^(l^11) ∧ (f x).Prime ∧ Launches A (f x)) :
    Fintype.card α < K + nrec l A := by
  by_contra! hle
  obtain ⟨hu,hc⟩ := h.ctrl A ha
  have hv := (h.ctrl _ (ha.trans hu)).1
  have hl := h.power
  obtain ⟨S,hs,hm⟩ := count_missing (pow_pos (by omega : 0 < l) 11)
    (h.big.trans ha) hu hv hc f hf hh hle
  exact h.scarce A ha S hs hm

lemma Limitation.compare (h : Limitation l B K) (ha : B ≤ A)
    (hn : A^(l^5) ≤ N) (hn' : N ≤ A^(l^8)) : nrec l N ≤ max (nrec l A) (2*K) := by
  let Y := (A^l)^l
  let Z := ((Y^l)^l)^l
  have hl := h.power
  have h0 : 0 < l := by omega
  have h1 := h.big.trans ha
  have hpos : 0 < A := by omega
  have hstep (n : ℕ) := Nat.le_self_pow h0.ne' n
  have hay : A ≤ Y := (hstep A).trans (hstep _)
  have hyz : Y ≤ Z := (hstep Y).trans ((hstep _).trans (hstep _))
  have hzn : Z ≤ N := by
    unfold Z Y
    simp only [← pow_mul]
    convert hn using 1
    ring_nf
  have hyn := hyz.trans hzn
  have hwy : (Y^l)^l ≤ N := ((hstep _).trans hzn)
  have hw : ((N^l)^l)^l ≤ A^(l^11) := by
    calc
      _ ≤ (((A^(l^8))^l)^l)^l :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn' _) _) _
      _ = _ := by simp only [← pow_mul]; congr 1
  obtain ⟨f,hf,hf'⟩ := sample_above h0 h.big h.ctrl (ha.trans hay) (le_refl _)
  obtain ⟨g,hg,hg'⟩ := sample_above h0 h.big h.ctrl ((ha.trans hay).trans hyn) (le_refl _)
  have hsecond : nrec l N+1 < K+nrec l Y := by
    have hm := h.capacity (ha.trans hay) g hg (fun y =>
      ⟨hwy.trans_lt (hg' y).1,(hg' y).2.1.trans (hw.trans (Nat.pow_le_pow_left hay _)),
        (hg' y).2.2.1,(hg' y).2.2.2.lower hyn⟩)
    rwa [Fintype.card_fin] at hm
  let F : Fin (nrec l Y+1) ⊕ Fin (nrec l N+1) → ℕ := Sum.elim f g
  have hsep (x y) : f x < g y := ((hf' x).2.1.trans hzn).trans_lt (hg' y).1
  have hinj : Function.Injective F := by
    rintro (x|x) (y|y) hxy
    · exact congrArg Sum.inl (hf hxy)
    · exact ((hsep x y).ne hxy).elim
    · exact ((hsep y x).ne hxy.symm).elim
    exact congrArg Sum.inr (hg hxy)
  have htot : Fintype.card (Fin (nrec l Y+1) ⊕ Fin (nrec l N+1)) < K+nrec l A := by
    apply h.capacity ha F hinj
    rintro (x|y)
    · have hnw : N ≤ ((N^l)^l)^l := (hstep N).trans ((hstep _).trans (hstep _))
      exact ⟨(hf' x).1,((hf' x).2.1.trans hzn).trans (hnw.trans hw),
        (hf' x).2.2.1,(hf' x).2.2.2.lower hay⟩
    exact ⟨hyn.trans_lt (hg' y).1,(hg' y).2.1.trans hw,
      (hg' y).2.2.1,(hg' y).2.2.2.lower (hay.trans hyn)⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at htot
  omega


lemma root_cut {j : ℕ} (hl : 2 ≤ l) (hb : 35 ≤ B)
    (hj : 1 ≤ j) (hx : B^(l^j) ≤ X) :
    ∃ A ≥ B, A < X ∧ A^(l^j) ≤ X ∧ X ≤ A^(l^(j+1)) := by
  let S : Set ℕ := {n | n^(l^j) ≤ X}
  have hp : 0 < l^j := pow_pos (by omega) _
  have hmem : B ∈ S := hx
  have hupper : BddAbove S :=
    ⟨X,fun n hn => (Nat.le_self_pow hp.ne' n).trans hn⟩
  let A := sSup S
  have hba : B ≤ A := le_csSup hupper hmem
  have ha : A^(l^j) ≤ X := Nat.sSup_mem ⟨B,hmem⟩ hupper
  have hmax : X < (A+1)^(l^j) :=
    lt_of_not_ge fun he => (Nat.lt_succ_self A).not_ge
      (le_csSup hupper (show A+1 ∈ S from he))
  have haj : 2 ≤ l^j := hl.trans (Nat.le_self_pow (by omega) l)
  have hstep : A+1 ≤ A^2 := by nlinarith
  have hapos : 0 < A := by omega
  have hle : A+1 ≤ X := (hstep.trans (Nat.pow_le_pow_right hapos haj)).trans ha
  refine ⟨A,hba,hle,ha,?_⟩
  rw [pow_succ l j,mul_comm (l^j),pow_mul]
  exact hmax.le.trans (Nat.pow_le_pow_left (hstep.trans (Nat.pow_le_pow_right hapos hl)) _)

lemma Limitation.uniform (h : Limitation l B K) :
    ∃ C, ∀ X, nrec l X ≤ C := by
  let D := B^(l^5)
  let M := ∑ i ∈ Finset.range D, nrec l i
  refine ⟨max M (2*K),?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    rcases lt_or_ge X D with hlt | hge
    · exact (Finset.single_le_sum (f := nrec l) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hlt)).trans (le_max_left M _)
    obtain ⟨A,ha,hax,hw,hw'⟩ :=
      root_cut h.power h.big (by decide : 1 ≤ 5) hge
    have hl := h.power
    have hA := h.big.trans ha
    have hu := hw'.trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by omega) (by decide : 5+1 ≤ 8)))
    exact (h.compare ha hw hu).trans (max_le (ih A hax) (le_max_right _ _))

def Upwards (Q : ℕ → ℕ) (X : ℕ) := {i : ℕ // Q i ≤ X ∧ X < Q (i+1)}

instance finite_upwards {Q : ℕ → ℕ} [Fact (Function.Injective Q)] (X : ℕ) :
    Finite (Upwards Q X) :=
  Finite.of_injective (fun i : Upwards Q X =>
    (⟨Q i.val,Nat.lt_succ_of_le i.property.1⟩ : Fin (X+1)))
      fun _ _ he => Subtype.ext ((Fact.out : Function.Injective Q) (congrArg Fin.val he))


lemma Limitation.bounded_crossings (h : Limitation l B K) :
    ∃ C, ∀ b : ℕ, ∀ Q, ControlledPath b l B Q →
      ∀ X ≥ B^(l^3), Nat.card (Upwards Q X) ≤ C := by
  obtain ⟨C,hC⟩ := h.uniform
  refine ⟨K+C,?_⟩
  intro b Q hp X hx
  let _ : Fact (Function.Injective Q) := ⟨hp.inj⟩
  let _ := Fintype.ofFinite (Upwards Q X)
  obtain ⟨A,ha,hax,hw,hw'⟩ := root_cut h.power h.big (by decide : 1 ≤ 3) hx
  let f (i : Upwards Q X) := Q i.val
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (hp.inj he)
  have hl := h.power
  have hb := h.big.trans ha
  have hu := (h.ctrl A ha).1
  have hv := (h.ctrl _ (ha.trans hu)).1
  have ha' : ((A^l)^l)^l ≤ X := by
    simpa only [pow_succ l 2,pow_two,pow_mul] using hw
  have hsub : X ≤ A^(l^11) :=
    hw'.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by decide)))
  have hgood (i : Upwards Q X) : (A^l)^l < f i ∧ f i ≤ A^(l^11) ∧
      (f i).Prime ∧ Launches A (f i) := by
    have hg : (A^l)^l < Q i.val := by
      by_contra! hle
      exact i.property.2.not_ge ((hp.bound _ _ (ha.trans (hu.trans hv)) hle).trans ha')
    exact ⟨hg,i.property.1.trans hsub,(hp.edge _).1,
      hp.launches _ _ (hax.trans i.property.2)⟩
  rw [Nat.card_eq_fintype_card]
  exact (h.capacity ha f hf hgood).le.trans (Nat.add_le_add_left (hC A) K)

def Narrow (l C D : ℕ) : Prop :=
  ∀ b : ℕ, ∃ Q : ℕ → ℕ, Function.Injective Q ∧
    (∀ i, Edge b (Q i) (Q (i+1))) ∧
    (∀ i, Q (i+1) ≤ (max D (Q i))^l) ∧
    ∀ X ≥ D, Nat.card (Upwards Q X) ≤ C

lemma limitation_or_many (h : ¬Perm) :
    ∃ l : ℕ, 2 ≤ l ∧ (Unlimited (l^11) ∨ ∃ B K, Limitation l B K) := by
  obtain ⟨L,hL,hc⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hc h
  let l := L+1
  refine ⟨l,by unfold l; omega,?_⟩
  by_cases hu : Unlimited (l^11)
  · exact Or.inl hu
  unfold Unlimited at hu
  push Not at hu
  obtain ⟨D,K,hscarce⟩ := hu
  right
  refine ⟨max B (max D 35),K,by unfold l; omega,by omega,?_,?_⟩
  · intro n hn
    obtain ⟨hle,hctrl⟩ := hB n (by omega)
    have hpow : n^L ≤ n^l := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    exact ⟨hle.trans hpow,fun i hi d hp hd hdn => (hctrl i hi d hp hd hdn).trans hpow⟩
  intro A ha S hs hgood
  obtain ⟨q,hq,hbad⟩ := hscarce A (by omega) S hs
  obtain ⟨h1,h2,h3,h4⟩ := hgood q hq
  exact hbad h1 h2 h3 h4

theorem narrow_or_many (h : ¬Perm) :
    ∃ l : ℕ, 2 ≤ l ∧ (Unlimited (l^11) ∨ ∃ C D, Narrow l C D) := by
  obtain ⟨l,hl,hc⟩ := limitation_or_many h
  refine ⟨l,hl,?_⟩
  rcases hc with hu | ⟨B,K,hh⟩
  · exact Or.inl hu
  obtain ⟨C,hC⟩ := hh.bounded_crossings
  have hb : B ≤ B^(l^3) := Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _
  right
  refine ⟨C,B^(l^3),?_⟩
  intro b
  obtain ⟨Q,hp⟩ := controlled_path h hh.ctrl b
  exact ⟨Q,hp.inj,hp.edge,fun i => hp.bound i _ (hb.trans (le_max_left _ _))
    (le_max_right _ _),hC b Q hp⟩

#print axioms narrow_or_many

