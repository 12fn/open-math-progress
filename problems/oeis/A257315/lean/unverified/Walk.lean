import Block
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

structure Walk (G : ℕ → ℕ) (C : ℕ) : Prop where
  common : ∀ i ≥ 2, Shared (G i) i
  escapes : ∀ X, ∃ N, ∀ i ≥ N, X < G i
  initial : G 2 ≤ C
  height : ∀ U ≥ C, ∀ i ≥ 2, ∀ d : ℕ, d.Prime → d ∣ a i → d ≤ U → a (i+1) ≤ U^3
  cross : ∀ U ≥ C, ∀ i ≥ 2, G i ≤ U → U < G (i+1) → a (i+1) = G i * G (i+1)

lemma regular_tail (h : ¬Perm) (B : ℕ) : ∃ N ≥ 2, Regular B N := by
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,hn,ht⟩ := tail h M
  exact ⟨N,hn,fun i hi d hd hdi => clear_departure hm (hn.trans hi) hd hdi
    ((ht i hi).trans_le (Nat.minFac_le_of_dvd hd.two_le hdi))⟩

lemma cubic_height {B A N i U d : ℕ} (hb : Bound12 B A) (hr : Regular B N)
    (ha : A ≤ U) (hN : (L N).sum ≤ U) (hu : 1 ≤ U) (hi : 2 ≤ i)
    (hd : d.Prime) (hdi : d ∣ a i) (hdU : d ≤ U) : a (i+1) ≤ U^3 := by
  have hpow : U ≤ U^3 := Nat.le_self_pow (by decide) U
  rcases le_or_gt i N with hle | hgt
  · exact (List.le_sum_of_mem ((mem_L_iff_exists_a N _).mpr
      ⟨i+1,by omega,by omega,rfl⟩)).trans (hN.trans hpow)
  by_contra! hbad
  have h1 := hb d (a (i+1)) hd ((a_odd_and_ge_35 hi).1.of_dvd_nat hdi)
    (by omega) (hr i hgt.le d hd hdi)
  apply (Nat.pow_lt_pow_left hbad (by decide : 5 ≠ 0)).not_ge
  exact h1.trans ((Nat.pow_le_pow_left hdU _).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hu (by decide)))

lemma cross_product {B A N i U q r : ℕ} (hb : Bound12 B A) (hreg : Regular B N)
    (ha : A ≤ U) (hN : (L N).sum ≤ U)
    (hq : Shared q i) (hr : Shared r (i+1)) (hqu : q ≤ U) (hur : U < r) :
    a (i+1) = q*r := by
  obtain ⟨hi,hqp,hqd,hqd'⟩ := hq
  obtain ⟨hi',hrp,hrd,hrd'⟩ := hr
  obtain ⟨ho,hge⟩ := a_odd_and_ge_35 hi'
  have hrm := Nat.le_of_dvd (by omega) hrd
  have hni : N ≤ i := by
    by_contra! hlt
    have hsum := List.le_sum_of_mem ((mem_L_iff_exists_a N (a (i+1))).mpr
      ⟨i+1,by omega,by omega,rfl⟩)
    omega
  have hqr := ((Nat.coprime_primes hqp hrp).mpr (by omega)).mul_dvd_of_dvd_of_dvd hqd' hrd
  obtain ⟨k,hk⟩ := hqr
  have hk1 : k = 1 := by
    by_contra hne
    have hkp := Nat.minFac_prime hne
    have hdiv : q*r*k.minFac ∣ a (i+1) := by
      rw [hk]; exact Nat.mul_dvd_mul_left (q*r) (Nat.minFac_dvd k)
    have hd := dvd_of_mul_left_dvd hdiv
    have hg := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
    have hcl := (hreg (i+1) (by omega) k.minFac hkp hd).mono (Nat.le_of_dvd (by omega) hrd')
    exact product_bound hqp.pos (by omega : q < r) (Nat.le_of_dvd (by omega) hdiv)
      (hb q _ hqp (ho.of_dvd_nat hqd') (by omega) (hreg i hni q hqp hqd))
      (hb _ _ hkp (ho.of_dvd_nat hd) (by omega) hcl)
  simpa [hk1] using hk

theorem exists_walk (h : ¬Perm) {B A : ℕ} (hb : Bound12 B A) :
    ∃ G C, Walk G C := by
  obtain ⟨N,hn,hreg⟩ := regular_tail h B
  have hex (i : ℕ) : ∃ q, 2 ≤ i → Shared q i := by
    by_cases hi : 2 ≤ i
    · obtain ⟨q,hq⟩ := has_shared i hi
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun hg => (hi hg).elim⟩
  choose G hg using hex
  refine ⟨G,max (G 2) (max 2 (max A (L N).sum)),hg,?_,by omega,?_,?_⟩
  · intro X
    obtain ⟨K,hK,ht⟩ := tail h X
    refine ⟨K,?_⟩
    intro i hi
    have hs := hg i (hK.trans hi)
    exact (ht i hi).trans_le (Nat.minFac_le_of_dvd hs.2.1.two_le hs.2.2.1)
  · intro U hu i hi d hd hdi hdu
    exact cubic_height hb hreg (by omega) (by omega) (by omega) hi hd hdi hdu
  · intro U hu i hi hqu hur
    exact cross_product hb hreg (by omega) (by omega) (hg i hi)
      (hg (i+1) (by omega)) hqu hur

def Active (G : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ i ≥ 2, G i = q ∧ G (i+1) ≠ q ∧ q < G (i+1)^3

def Makes (q c : ℕ) : Prop := 2 ≤ c ∧ ∃ p : ℕ, p.Prime ∧ q*c = p+32

variable {G : ℕ → ℕ} {C U q c : ℕ}

lemma active_prime (w : Walk G C) (ha : Active G q) : q.Prime ∧ Odd q := by
  obtain ⟨i,hi,rfl,_⟩ := ha
  have hs := w.common i hi
  exact ⟨hs.2.1,(a_odd_and_ge_35 hi).1.of_dvd_nat hs.2.2.1⟩

lemma drop_of_makes (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U)
    (ha : Active G q) (hqu : U^3 < q) (hc : c ≤ U) (hp : Makes q c) :
    ∃ j ≥ 2, G j = q ∧ G (j+1) ≤ U ∧ a (j+1) = q*c := by
  have hu3 := Nat.le_self_pow (by decide : 3 ≠ 0) U
  obtain ⟨hc2,p,hp,he⟩ := hp
  obtain ⟨i,hi,hgi,hne,hg⟩ := ha
  have hrg : U < G (i+1) := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have hs := w.common i hi
  rw [hgi] at hs
  have ht := w.common (i+1) (by omega)
  have hd := ((Nat.coprime_primes hs.2.1 ht.2.1).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 ht.2.2.1
  have hge := (a_odd_and_ge_35 ht.1).2
  have hlt : p+32 < a (i+1) := by
    rw [← he]
    exact (Nat.mul_lt_mul_of_pos_left (by omega : c < G (i+1)) hs.2.1.pos).trans_le
      (Nat.le_of_dvd (by omega) hd)
  obtain ⟨k,hk,_,hak⟩ := saturated hi hs.2.1 hs.2.2.1 hp
    (by rw [← he]; exact dvd_mul_right _ _) hlt
  have hkc := hak.trans he.symm
  have hqk : q ≤ a k := by rw [hkc]; exact Nat.le_mul_of_pos_right q (by omega)
  have hk3 : 3 ≤ k := by
    by_contra! hbad
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hj := w.common j (by omega)
  have hj' := w.common (j+1) (by omega)
  have hh := hj.2.2.2
  have hh' := hj'.2.2.1
  rw [hkc] at hh hh'
  refine ⟨j,by omega,?_,?_,hkc⟩
  · rcases hj.2.1.dvd_mul.mp hh with hdq | hdc
    · exact (Nat.prime_dvd_prime_iff_eq hj.2.1 hs.2.1).mp hdq
    have hgc := Nat.le_of_dvd (by omega) hdc
    have := w.height U hu j hj.1 _ hj.2.1 hj.2.2.1 (by omega)
    omega
  · rcases hj'.2.1.dvd_mul.mp hh' with hdq | hdc
    · have heq := (Nat.prime_dvd_prime_iff_eq hj'.2.1 hs.2.1).mp hdq
      have hdp := Nat.minFac_prime (by omega : c ≠ 1)
      have hdm : c.minFac ∣ a (j+1) := by
        rw [hkc]
        exact (Nat.minFac_dvd c).trans (dvd_mul_left _ _)
      have hl := w.height U hu (j+1) hj'.1 _ hdp hdm
        ((Nat.minFac_le (by omega)).trans hc)
      have hge' := (a_odd_and_ge_35 (by omega : 2 ≤ j+1+1)).2
      have := Nat.le_of_dvd (by omega) hj'.2.2.2
      omega
    exact (Nat.le_of_dvd (by omega) hdc).trans hc

lemma final_before {P : ℕ → Prop} {i j : ℕ} (hi : P i) (hij : i < j) :
    ∃ s, i ≤ s ∧ s < j ∧ P s ∧ ∀ t, s < t → t < j → ¬P t := by
  let S : Set ℕ := {s | P s ∧ s < j}
  have hmem : i ∈ S := ⟨hi,hij⟩
  have hb : BddAbove S := ⟨j,fun _ hs => hs.2.le⟩
  have h := Nat.sSup_mem (show S.Nonempty from ⟨_,hmem⟩) hb
  exact ⟨_,le_csSup hb hmem,h.2,h.1,
    fun _ ht hlt hp => ht.not_ge (le_csSup hb (show _ ∈ S from ⟨hp,hlt⟩))⟩

def CrossBefore (G : ℕ → ℕ) (U j i : ℕ) : Prop :=
  2 ≤ i ∧ i < j ∧ G i ≤ U ∧ (∀ t, i < t → t ≤ j → U < G t) ∧
    Active G (G i) ∧ Active G (G (i+1)) ∧ G (i+1) ≤ U^3

lemma cross_before (w : Walk G C) (hu : C ≤ U) {j : ℕ}
    (hj : 2 ≤ j) (hg : U^3 < G j) : ∃ i, CrossBefore G U j i := by
  have hu3 : U ≤ U^3 := Nat.le_self_pow (by decide) U
  have hi2 := w.initial
  have hj' : 2 < j := by
    by_contra! hle
    have : j = 2 := by omega
    subst j
    omega
  obtain ⟨i,hi,hij,hle,hnext⟩ :=
    final_before (P := fun k => G k ≤ U) (hi2.trans hu) hj'
  have ht (t : ℕ) (hit : i < t) (htj : t ≤ j) : U < G t := by
    rcases htj.eq_or_lt with rfl | hl
    · omega
    exact lt_of_not_ge (hnext t hit hl)
  have hr := ht (i+1) (by omega) hij
  have hs := w.common i hi
  have hsr := w.common (i+1) (by omega)
  have hsize := w.height U hu i hi _ hs.2.1 hs.2.2.1 hle
  have hge := (a_odd_and_ge_35 hsr.1).2
  have hr3 := (Nat.le_of_dvd (by omega) hsr.2.2.1).trans hsize
  refine ⟨i,hi,hij,hle,ht,⟨i,hi,rfl,by omega,?_⟩,?_,hr3⟩
  · exact (hle.trans_lt hr).trans_le (Nat.le_self_pow (by decide) _)
  have hij' : i+1 < j := by
    by_contra! hb
    have he : j = i+1 := by omega
    rw [he] at hg
    omega
  obtain ⟨z,hiz,hzj,hz,hne⟩ :=
    final_before (P := fun k => G k = G (i+1)) rfl hij'
  have hgr := ht (z+1) (by omega) hzj
  refine ⟨z,by omega,hz,?_,hr3.trans_lt (Nat.pow_lt_pow_left hgr (by decide))⟩
  rcases (show z+1 ≤ j from hzj).eq_or_lt with he | hl
  · rw [he]
    omega
  exact hne (z+1) (by omega) hl

lemma active_in_band (w : Walk G C) (hu : C ≤ U) :
    ∃ r, Active G r ∧ U < r ∧ r ≤ U^3 := by
  obtain ⟨N,hN⟩ := w.escapes (U^3)
  obtain ⟨i,_,hij,_,ht,_,ha,hle⟩ := cross_before w hu
    (by omega : 2 ≤ N+2) (hN _ (by omega))
  exact ⟨G (i+1),ha,ht _ (by omega) hij,hle⟩

def Live (G : ℕ → ℕ) (z : ℕ) := {q : ℕ // Active G q ∧ q ≤ z}

def Drop (G : ℕ → ℕ) (U : ℕ) := {p : ℕ × ℕ //
  Active G p.1 ∧ U^3 < p.1 ∧ p.2 ≤ U ∧ Makes p.1 p.2}

lemma same_cross (w : Walk G C) (hu : C ≤ U) {i i' j j' : ℕ}
    (h : CrossBefore G U j i) (h' : CrossBefore G U j' i')
    (h1 : G i = G i') (h2 : G (i+1) = G (i'+1)) : i = i' := by
  have he := w.cross U hu i h.1 h.2.2.1 (h.2.2.2.1 _ (by omega) h.2.1)
  have he' := w.cross U hu i' h'.1 h'.2.2.1 (h'.2.2.2.1 _ (by omega) h'.2.1)
  have hidx : i+1 = i'+1 :=
    a_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      (by rw [he,he',h1,h2])
  omega

lemma same_drop {i j j' : ℕ} (h : CrossBefore G U j i) (h' : CrossBefore G U j' i)
    (hd : G (j+1) ≤ U) : j' ≤ j := by
  by_contra! hlt
  exact hd.not_gt (h'.2.2.2.1 (j+1) (Nat.lt_succ_of_lt h.2.1) hlt)

theorem drop_injection (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U) :
    Nonempty (Drop G U ↪ Live G (U^3) × Live G (U^3)) := by
  have hd (p : Drop G U) := drop_of_makes w hu hu' p.property.1
    p.property.2.1 p.property.2.2.1 p.property.2.2.2
  choose j hj using hd
  have hx (p : Drop G U) := cross_before w hu (hj p).1
    (show U^3 < G (j p) by rw [(hj p).2.1]; exact p.property.2.1)
  choose i hi using hx
  let f (p : Drop G U) : Live G (U^3) × Live G (U^3) :=
    (⟨G (i p),(hi p).2.2.2.2.1,(hi p).2.2.1.trans (Nat.le_self_pow (by decide) _)⟩,
      ⟨G (i p+1),(hi p).2.2.2.2.2.1,(hi p).2.2.2.2.2.2⟩)
  refine ⟨⟨f,?_⟩⟩
  intro p p' he
  have hix := same_cross w hu (hi p) (hi p')
    (congrArg (fun u => u.1.val) he) (congrArg (fun u => u.2.val) he)
  have hi' : CrossBefore G U (j p') (i p) := hix.symm ▸ hi p'
  have hjx := le_antisymm (same_drop hi' (hi p) (hj p').2.2.1)
    (same_drop (hi p) hi' (hj p).2.2.1)
  have heq := (hj p).2.1.symm.trans ((congrArg G hjx).trans (hj p').2.1)
  apply Subtype.ext
  apply Prod.ext heq
  have hqp := (active_prime w p.property.1).1.pos
  apply Nat.eq_of_mul_eq_mul_left hqp
  rw [← (hj p).2.2.2,hjx,(hj p').2.2.2,heq]

def early (q : ℕ) := {c : ℕ // Makes q c ∧ c^9 ≤ q}

noncomputable def Degree (q : ℕ) := Nat.card (early q)
noncomputable def population (G : ℕ → ℕ) (z : ℕ) := Nat.card (Live G z)

instance live_finite (G : ℕ → ℕ) (z : ℕ) : Finite (Live G z) :=
  Finite.of_injective (fun p : Live G z => (⟨p.val,Nat.lt_succ_of_le p.property.2⟩ : Fin (z+1)))
    (fun _ _ he => Subtype.ext (congrArg Fin.val he))

lemma population_bound (G : ℕ → ℕ) (z : ℕ) : population G z ≤ z+1 := by
  let f : Live G z → Fin (z+1) := fun p => ⟨p.val,Nat.lt_succ_of_le p.property.2⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  simpa [population] using Nat.card_le_card_of_injective f hi

lemma slot_injection (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U) :
    ∃ f : Drop G U → Live G (U^3) × Live G (U^3), Function.Injective f := by
  obtain ⟨f⟩ := drop_injection w hu hu'
  exact ⟨f,f.injective⟩

def toDrop (ha : Active G q) (hlo : U^3 < q) (hhi : q ≤ U^9) (c : early q) : Drop G U :=
  ⟨(q,c.val),ha,hlo,le_of_not_gt fun hgt =>
    (Nat.pow_lt_pow_left hgt (by decide : 9 ≠ 0)).not_ge (c.property.2.trans hhi),
    c.property.1⟩

lemma degree_bound (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U) (ha : Active G q)
    (hlo : U^3 < q) (hhi : q ≤ U^9) :
    Degree q ≤ population G (U^3)^2 := by
  obtain ⟨f,hf⟩ := slot_injection w hu hu'
  have hi : Function.Injective (toDrop ha hlo hhi) :=
    fun _ _ he => Subtype.ext (congrArg (fun p => p.val.2) he)
  have hcard := Nat.card_le_card_of_injective _ (hf.comp hi)
  rw [Nat.card_prod] at hcard
  simpa only [Degree,population,pow_two] using hcard

lemma growth (w : Walk G C) (hu : C ≤ U) (hu' : 35 ≤ U)
    (hex : ∀ q, Active G q → U^3 < q → q ≤ U^9 → Nonempty (early q)) :
    population G (U^9) + 1 ≤ (population G (U^3) + 1)^2 := by
  classical
  obtain ⟨f,hf⟩ := slot_injection w hu hu'
  let S := Live G (U^3)
  let g : Live G (U^9) → S ⊕ (S × S) := fun p =>
    if h : p.val ≤ U^3 then Sum.inl ⟨p.val,p.property.1,h⟩
    else Sum.inr (f (toDrop p.property.1 (lt_of_not_ge h) p.property.2
      (Classical.choice (hex p.val p.property.1 (lt_of_not_ge h) p.property.2))))
  have hi : Function.Injective g := by
    intro u v he
    unfold g at he
    split at he <;> split at he
    · exact Subtype.ext (congrArg (fun p : S => p.val) (Sum.inl.inj he))
    · contradiction
    · contradiction
    exact Subtype.ext (congrArg (fun p => p.val.1) (hf (Sum.inr.inj he)))
  have hc := Nat.card_le_card_of_injective g hi
  dsimp only [S] at hc
  rw [Nat.card_sum,Nat.card_prod] at hc
  unfold population
  nlinarith


lemma pow_population (w : Walk G C) {V : ℕ} (hV : C ≤ V) (hv : 35 ≤ V)
    (hex : ∀ q, Active G q → V < q → Nonempty (early q)) (j : ℕ) :
    population G ((V^(3^j))^3) + 1 ≤ (V^4)^(2^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,pow_one]
    calc
      population G (V^3) + 1 ≤ V^3+1+1 := Nat.add_le_add_right (population_bound _ _) _
      _ ≤ V^3*2 := by have := Nat.le_self_pow (by decide : 3 ≠ 0) V; omega
      _ ≤ V^3*V := Nat.mul_le_mul_left _ (by omega)
      _ = V^4 := (pow_succ V 3).symm
  | succ j ih =>
    let U := V^(3^j)
    have hVU : V ≤ U := Nat.le_self_pow (by positivity) V
    have hU := Nat.le_self_pow (by decide : 3 ≠ 0) U
    have hg := growth w (hV.trans hVU) (hv.trans hVU)
      (fun q ha hq _ => hex q ha (by omega))
    rw [pow_succ 3 j,pow_mul V _ 3,← pow_mul (V^(3^j)) 3 3,
        pow_succ 2 j,pow_mul (V^4) _ 2]
    exact hg.trans (Nat.pow_le_pow_left ih 2)

lemma beats_double (K : ℕ) : ∃ j : ℕ, 8*K*2^j ≤ 3^j := by
  have hh (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ 2 n,pow_succ 3 n]
      nlinarith [Nat.zero_le (n*2^n)]
  refine ⟨16*K,?_⟩
  have h := hh (16*K)
  nlinarith [Nat.zero_le (2^(16*K))]

theorem sparse_active (w : Walk G C) {K : ℕ} (hK : 0 < K) (D : ℕ) :
    ∃ q > D, Active G q ∧ Degree q ^ K < q := by
  by_contra! h
  let V := max C (max D 35)
  have hV : C ≤ V := le_max_left _ _
  have hv : 35 ≤ V := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD : D ≤ V := le_trans (le_max_left _ _) (le_max_right _ _)
  have hex (q : ℕ) (ha : Active G q) (hq : V < q) : Nonempty (early q) := by
    have hle := h q (by omega) ha
    have hp : 0 < Degree q := by
      by_contra! h0
      rw [show Degree q = 0 by omega,zero_pow hK.ne'] at hle
      omega
    exact (Nat.card_pos_iff.mp hp).1
  obtain ⟨j,hj⟩ := beats_double K
  let U := V^(3^j)
  have hVU : V ≤ U := Nat.le_self_pow (by positivity) V
  have hu : U ≤ U^3 := Nat.le_self_pow (by decide) U
  obtain ⟨q,ha,hlo,hhi⟩ := active_in_band w (hV.trans (hVU.trans hu))
  rw [← pow_mul U 3 3] at hhi
  have hc := degree_bound w (hV.trans hVU) (hv.trans hVU) ha hlo hhi
  have hpop := pow_population w hV hv hex j
  have hup : population G (U^3) ≤ (V^4)^(2^j) :=
    le_trans (Nat.le_succ _) hpop
  apply (hu.trans_lt hlo).not_ge
  calc
    q ≤ Degree q ^ K := h q (by omega) ha
    _ ≤ (population G (U^3)^2)^K := Nat.pow_le_pow_left hc K
    _ ≤ (((V^4)^(2^j))^2)^K := Nat.pow_le_pow_left (Nat.pow_le_pow_left hup _) _
    _ = V^(8*K*2^j) := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      congr 1
      ring
    _ ≤ U := Nat.pow_le_pow_right (by omega : 0 < V) hj

theorem sparse_primes (h : ¬Perm) {B A : ℕ} (hb : Bound12 B A)
    {K : ℕ} (hK : 0 < K) (D : ℕ) :
    ∃ q > D, q.Prime ∧ Odd q ∧ Degree q ^ K < q := by
  obtain ⟨G,C,w⟩ := exists_walk h hb
  obtain ⟨q,hq,ha,hle⟩ := sparse_active w hK D
  exact ⟨q,hq,(active_prime w ha).1,(active_prime w ha).2,hle⟩

theorem perm_of_short_counts {B A K D : ℕ} (hb : Bound12 B A) (hK : 0 < K)
    (hc : ∀ q > D, q.Prime → Odd q → q ≤ Degree q ^ K) : Perm := by
  by_contra h
  obtain ⟨q,hq,hp,ho,hl⟩ := sparse_primes h hb hK D
  exact hl.not_ge (hc q hq hp ho)

