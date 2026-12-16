import Walk
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {G : ℕ → ℕ} {C U i j i' j' : ℕ}

lemma large_departure (w : Walk G C) (h : CrossBefore G U j i)
    (hbig : U^3 < G j) : ∃ z, 2 ≤ z ∧ z < j ∧ Shared (G (i+1)) z ∧
      G (i+1)*U < a (z+1) := by
  obtain ⟨hi,hij,hgi,ht,_,_,hlim⟩ := h
  have hlt : i+1 < j := by
    by_contra! he
    rw [show j = i+1 by omega] at hbig
    omega
  obtain ⟨z,hiz,hzj,hz,hne⟩ :=
    final_before (P := fun k => G k = G (i+1)) rfl hlt
  have hneq : G (z+1) ≠ G (i+1) := by
    rcases (show z+1 ≤ j from hzj).eq_or_lt with he | hl
    · rw [he]
      omega
    exact hne (z+1) (by omega) hl
  have hs := w.common z (by omega)
  rw [hz] at hs
  have hr := w.common (z+1) (by omega)
  have hd := ((Nat.coprime_primes hs.2.1 hr.2.1).mpr hneq.symm).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 hr.2.2.1
  have hg := (a_odd_and_ge_35 hr.1).2
  exact ⟨z,by omega,hzj,hs,(Nat.mul_lt_mul_of_pos_left
    (ht (z+1) (by omega) hzj) hs.2.1.pos).trans_le (Nat.le_of_dvd (by omega) hd)⟩

lemma no_repeat (w : Walk G C) (hu : C ≤ U)
    (h : CrossBefore G U j i) (h' : CrossBefore G U j' i')
    (hbig : U^3 < G j) (hd : G (j+1) ≤ U)
    (hgt : j < j') : G (i+1) ≠ G (i'+1) := by
  intro he
  have hji : j < i' := by
    by_contra! hle
    exact hd.not_gt (h'.2.2.2.1 (j+1) (by omega) hgt)
  obtain ⟨z,hz,hzj,hs,hlarge⟩ := large_departure w h hbig
  have hsm := w.cross U hu i' h'.1 h'.2.2.1 (h'.2.2.2.1 _ (by omega) h'.2.1)
  rw [← he] at hsm
  have hd' : G (i+1) ∣ a (i'+1) := by rw [hsm]; exact dvd_mul_left _ _
  apply hlarge.not_ge
  exact (later_ge hz (by omega : z+1 ≤ i'+1) hs.2.1 hs.2.2.1 hd').trans
    (by rw [hsm,mul_comm]; exact Nat.mul_le_mul_left _ h'.2.2.1)

def Band (G : ℕ → ℕ) (U : ℕ) := {q : ℕ // Active G q ∧ U < q ∧ q ≤ U^3}

instance finite_band (G : ℕ → ℕ) (U : ℕ) : Finite (Band G U) :=
  Finite.of_injective (fun p : Band G U =>
    (⟨p.val,Nat.lt_succ_of_le p.property.2.2⟩ : Fin (U^3+1)))
    (fun _ _ he => Subtype.ext (congrArg Fin.val he))

theorem target_injection (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U) :
    Nonempty (Drop G U ↪ Band G U) := by
  have hd (p : Drop G U) := drop_of_makes w hu hu' p.property.1
    p.property.2.1 p.property.2.2.1 p.property.2.2.2
  choose j hj using hd
  have hbig (p : Drop G U) : U^3 < G (j p) := by
    rw [(hj p).2.1]
    exact p.property.2.1
  have hx (p : Drop G U) := cross_before w hu (hj p).1 (hbig p)
  choose i hi using hx
  let f (p : Drop G U) : Band G U :=
    ⟨G (i p+1),(hi p).2.2.2.2.2.1,(hi p).2.2.2.1 _ (by omega) (hi p).2.1,
      (hi p).2.2.2.2.2.2⟩
  refine ⟨⟨f,?_⟩⟩
  intro p p' he
  have hix : G (i p+1) = G (i p'+1) := congrArg Subtype.val he
  have hjx : j p = j p' := by
    rcases lt_trichotomy (j p) (j p') with hl | he | hg
    · exact (no_repeat w hu (hi p) (hi p') (hbig p) (hj p).2.2.1 hl hix).elim
    · exact he
    exact (no_repeat w hu (hi p') (hi p) (hbig p') (hj p').2.2.1 hg hix.symm).elim
  have heq := (hj p).2.1.symm.trans ((congrArg G hjx).trans (hj p').2.1)
  apply Subtype.ext
  apply Prod.ext heq
  apply Nat.eq_of_mul_eq_mul_left (active_prime w p.property.1).1.pos
  rw [← (hj p).2.2.2,hjx,(hj p').2.2.2,heq]


lemma band_decrease (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U)
    (hs : ∀ q, Active G q → U^3 < q → q ≤ U^27 → ∃ c ≤ U, Makes q c) :
    Nat.card (Band G (U^3)) < Nat.card (Band G U) := by
  have hu1 : 0 < U := by omega
  have h39 : U^3 ≤ U^9 := Nat.pow_le_pow_right hu1 (by decide)
  have h927 : U^9 ≤ U^27 := Nat.pow_le_pow_right hu1 (by decide)
  have hu9 := Nat.le_self_pow (by decide : 9 ≠ 0) U
  obtain ⟨r,har,hr,hr'⟩ := active_in_band w (hu.trans hu9)
  rw [← pow_mul U 9 3] at hr'
  let S := {q : ℕ // Active G q ∧ U^3 < q ∧ q ≤ U^27}
  have hb (p : Band G (U^3)) : p.val ≤ U^9 := by
    have hh := p.property.2.2
    exact hh.trans (le_of_eq (pow_mul U 3 3).symm)
  let f : Option (Band G (U^3)) → S
    | none => ⟨r,har,h39.trans_lt hr,hr'⟩
    | some p => ⟨p.val,p.property.1,p.property.2.1,(hb p).trans h927⟩
  have hf : Function.Injective f := by
    intro x y hh
    have he := congrArg Subtype.val hh
    cases x <;> cases y
    · rfl
    · rename_i p
      exact (hr.not_ge (le_trans (le_of_eq he) (hb p))).elim
    · rename_i p
      exact (hr.not_ge (le_trans (le_of_eq he.symm) (hb p))).elim
    exact congrArg some (Subtype.ext he)
  have hex (p : S) := hs p.val p.property.1 p.property.2.1 p.property.2.2
  choose c hc using hex
  let g (p : S) : Drop G U := ⟨(p.val,c p),p.property.1,p.property.2.1,(hc p).1,(hc p).2⟩
  have hg : Function.Injective g :=
    fun _ _ he => Subtype.ext (congrArg (fun p => p.val.1) he)
  obtain ⟨e⟩ := target_injection w hu hu'
  have hcard := Nat.card_le_card_of_injective _ (e.injective.comp (hg.comp hf))
  let _ := Fintype.ofFinite (Band G U)
  let _ := Fintype.ofFinite (Band G (U^3))
  simp only [Nat.card_eq_fintype_card,Fintype.card_option] at hcard ⊢
  omega

theorem empty_interval (w : Walk G C) (D : ℕ) :
    ∃ q > D, Active G q ∧ ∀ c, c^27 ≤ q → ¬Makes q c := by
  classical
  let P (k : ℕ) := ∃ U ≥ max C (max 35 D), Nat.card (Band G U) = k
  have hex : ∃ k, P k := ⟨_,max C (max 35 D),le_rfl,rfl⟩
  obtain ⟨U,hU,he⟩ := Nat.find_spec hex
  have hU3 := Nat.le_self_pow (by decide : 3 ≠ 0) U
  by_contra! h
  have hs : ∀ q, Active G q → U^3 < q → q ≤ U^27 → ∃ c ≤ U, Makes q c := by
    intro q ha hlo hhi
    obtain ⟨c,hc,hm⟩ := h q (by omega) ha
    exact ⟨c,le_of_not_gt fun hlt =>
      (Nat.pow_lt_pow_left hlt (by decide : 27 ≠ 0)).not_ge (hc.trans hhi),hm⟩
  have hlt := band_decrease w (by omega : C ≤ U) (by omega) hs
  exact hlt.not_ge (he.le.trans (Nat.find_min' hex ⟨U^3,by omega,rfl⟩))

theorem empty_ap (h : ¬Perm) {B A : ℕ} (hb : Bound12 B A) (D : ℕ) :
    ∃ q > D, q.Prime ∧ Odd q ∧ ∀ c, 2 ≤ c → c^27 ≤ q → ¬(q*c-32).Prime := by
  obtain ⟨G,C,w⟩ := exists_walk h hb
  obtain ⟨q,hq,ha,hem⟩ := empty_interval w D
  obtain ⟨hp,ho⟩ := active_prime w ha
  refine ⟨q,hq,hp,ho,?_⟩
  intro c hc hl hcq
  have := hcq.two_le
  exact hem c hl ⟨hc,q*c-32,hcq,by omega⟩

theorem perm_of_one_short {B A D : ℕ} (hb : Bound12 B A)
    (hs : ∀ q > D, q.Prime → Odd q → ∃ c ≥ 2, c^27 ≤ q ∧ (q*c-32).Prime) :
    Perm := by
  by_contra h
  obtain ⟨q,hq,hp,ho,hem⟩ := empty_ap h hb D
  obtain ⟨c,hc,hl,hpc⟩ := hs q hq hp ho
  exact hem c hc hl hpc
