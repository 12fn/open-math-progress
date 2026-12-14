import Alternative
import Traffic
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

variable {b d T C U V q c : ℕ} {H G : ℕ → ℕ}

def PowerLimit (b d T : ℕ) : Prop :=
  ∀ s y : ℕ, s.Prime → Odd s → T < y → ClearTo b s y → y^d ≤ s^(2*d+1)

lemma limit_of_no_gaps (hb : 3 ≤ b) (h : ¬ LargeGaps b d) : ∃ T, PowerLimit b d T := by
  unfold LargeGaps at h
  push Not at h
  obtain ⟨D,hD⟩ := h
  obtain ⟨T,hT⟩ := uniform_dirichlet 0 D
  refine ⟨T,?_⟩
  intro s y hs ho hy hclear
  rcases le_or_gt s D with hle | hgt
  · obtain ⟨p,hp,_,hd,h3,hb'⟩ := hT s hle ho
    exact (hclear p hp hd (hb'.trans hy.le) ⟨3,Nat.prime_three,hb,h3⟩).elim
  obtain ⟨p,hp,hd,hm,hb'⟩ := hD s hgt hs ho
  have hlt := lt_of_not_ge fun hle => hclear p hp hd hle hm
  exact (Nat.pow_le_pow_left hlt.le _).trans hb'

lemma PowerLimit.toBound (h : PowerLimit b d T) (hd : 3 ≤ d) : Bound12 b T := by
  intro s y hs ho hy hc
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : d ≠ 0)).not_ge
  calc
    (y^5)^d = (y^d)^5 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 5]
    _ ≤ (s^(2*d+1))^5 := Nat.pow_le_pow_left (h s y hs ho hy hc) _
    _ ≤ (s^12)^d := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hs.pos (by omega)

lemma floor_scale (hd : 3 ≤ d) :
    ∃ H : ℕ → ℕ, ∀ U, U ≤ H U ∧ H U ^ d ≤ U^(d+1) ∧ U^(d+1) < (H U + 1)^d := by
  have hf (U : ℕ) : ∃ V, U ≤ V ∧ V^d ≤ U^(d+1) ∧ U^(d+1) < (V + 1)^d := by
    let S : Set ℕ := {t | t ^ d ≤ U^(d+1)}
    have hU : U ∈ S := by
      by_cases hu : U = 0
      · simp [S,hu,show d ≠ 0 by omega]
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hu) (by omega)
    have hb : BddAbove S :=
      ⟨U^(d+1),fun n hn => (Nat.le_self_pow (by omega : d ≠ 0) n).trans hn⟩
    refine ⟨sSup S,le_csSup hb hU,Nat.sSup_mem ⟨_,hU⟩ hb,?_⟩
    exact lt_of_not_ge fun hle => (Nat.lt_succ_self _).not_ge
      (le_csSup hb (show sSup S+1 ∈ S from hle))
  choose H hH using hf
  exact ⟨H,hH⟩

structure Ramp (G H : ℕ → ℕ) (C : ℕ) : Prop where
  low : 35 ≤ C
  grows : ∀ U, U ≤ H U
  common : ∀ i ≥ 2, Shared (G i) i
  escapes : ∀ X, ∃ N, ∀ i ≥ N, X < G i
  initial : G 2 ≤ C
  bound : ∀ U ≥ C, ∀ i ≥ 2, ∀ s : ℕ, s.Prime → s ∣ a i → s ≤ U →
    a (i+1) < s*(H U + 1)
  cross : ∀ U ≥ C, ∀ i ≥ 2, G i ≤ U → U < G (i+1) → a (i+1) = G i * G (i+1)

lemma make_ramp (h : ¬Perm) (hd : 3 ≤ d) (hm : PowerLimit b d T) :
    ∃ G H C, Ramp G H C ∧ ∀ U : ℕ, H U ^ d ≤ U^(d+1) := by
  obtain ⟨G,M,w⟩ := exists_walk h (hm.toBound hd)
  obtain ⟨N,_,hreg⟩ := regular_tail h b
  obtain ⟨H,hH⟩ := floor_scale hd
  let C := max 35 (max M (max T (L N).sum))
  have hc : M ≤ C := by unfold C; omega
  refine ⟨G,H,C,⟨by unfold C; omega,fun U => (hH U).1,w.common,w.escapes,w.initial.trans hc,
    ?_,fun U hu => w.cross U (hc.trans hu)⟩,fun U => (hH U).2.1⟩
  intro U hu i hi s hs hsi hsu
  have ht : T ≤ U := by unfold C at hu; omega
  have hsmall : U < s*(H U+1) := (Nat.lt_succ_of_le (hH U).1).trans_le
    (Nat.le_mul_of_pos_left _ hs.pos)
  rcases le_or_gt i N with hle|hgt
  · have hb := List.le_sum_of_mem ((mem_L_iff_exists_a N _).mpr
      ⟨i+1,by omega,by omega,rfl⟩)
    unfold C at hu
    omega
  rcases le_or_gt (a (i+1)) T with hle|hgt'
  · omega
  have hsub := hm s _ hs ((a_odd_and_ge_35 hi).1.of_dvd_nat hsi) hgt'
    (hreg i hgt.le s hs hsi)
  by_contra! hge
  apply (Nat.pow_le_pow_left hge d).not_gt
  calc
    a (i+1)^d ≤ s^(2*d+1) := hsub
    _ = s^d * s^(d+1) := by rw [← pow_add]; congr 1; omega
    _ < s^d * (H U+1)^d := Nat.mul_lt_mul_of_pos_left
      ((Nat.pow_le_pow_left hsu _).trans_lt (hH U).2.2) (pow_pos hs.pos _)
    _ = _ := (mul_pow _ _ _).symm


def Climbs (G : ℕ → ℕ) (U q : ℕ) : Prop :=
  ∃ i ≥ 2, G i = q ∧ U < G (i+1) ∧ G (i+1) ≠ q

def Layer (G H : ℕ → ℕ) (U : ℕ) :=
  {q : ℕ // U < q ∧ q ≤ H U ∧ Climbs G U q}

instance finite_layer (G H : ℕ → ℕ) (U : ℕ) : Finite (Layer G H U) :=
  Finite.of_injective (fun x : Layer G H U =>
    (⟨x.val,Nat.lt_succ_of_le x.property.2.1⟩ : Fin (H U+1)))
    fun _ _ he => Subtype.ext (congrArg Fin.val he)

lemma Climbs.lower (hc : Climbs G V q) (hle : U ≤ V) : Climbs G U q := by
  obtain ⟨i,hi,he,hg,hne⟩ := hc
  exact ⟨i,hi,he,hle.trans_lt hg,hne⟩

lemma Ramp.ascending (w : Ramp G H C) (hc : Climbs G U q) :
    ∃ i, Shared q i ∧ q*U < a (i+1) ∧ ∃ r > U, r.Prime ∧ q ≠ r ∧ q*r ∣ a (i+1) := by
  obtain ⟨i,hi,rfl,hg,hne⟩ := hc
  have hs := w.common i hi
  have hr := w.common (i+1) (by omega)
  have hd := ((Nat.coprime_primes hs.2.1 hr.2.1).mpr hne.symm).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 hr.2.2.1
  have ha := (a_odd_and_ge_35 hr.1).2
  exact ⟨i,hs,(Nat.mul_lt_mul_of_pos_left hg hs.2.1.pos).trans_le
    (Nat.le_of_dvd (by omega) hd),_,hg,hr.2.1,hne.symm,hd⟩

lemma Ramp.drop (w : Ramp G H C) (hu : C ≤ U) (hcl : Climbs G U q)
    (hqu : H U < q) (hc : c ≤ U) (hmc : Makes q c) :
    ∃ j ≥ 2, G j = q ∧ G (j+1) ≤ U ∧ a (j+1) = q*c := by
  obtain ⟨i,hs,hlarge,_⟩ := w.ascending hcl
  obtain ⟨hc2,p,hp,he⟩ := hmc
  obtain ⟨k,hk,_,hak⟩ := saturated hs.1 hs.2.1 hs.2.2.1 hp
    (by rw [← he]; exact dvd_mul_right _ _)
    (by rw [← he]; exact (Nat.mul_le_mul_left _ hc).trans_lt hlarge)
  have hkc := hak.trans he.symm
  have hqk : q ≤ a k := by rw [hkc]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hu' := w.low
  have huH := w.grows U
  have hk3 : 3 ≤ k := by
    by_contra! hbad
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hj := w.common j (by omega)
  have hj' := w.common (j+1) (by omega)
  have hsmall (z s : ℕ) (hz : 2 ≤ z) (hp : s.Prime) (hd : s ∣ a z) (hsc : s ∣ c) :
      a (z+1) < a (j+1) := by
    have hle := Nat.le_of_dvd (by omega : 0 < c) hsc
    refine (w.bound U hu z hz s hp hd (hle.trans hc)).trans_le ?_
    rw [hkc,Nat.mul_comm q]
    exact Nat.mul_le_mul hle hqu
  have hh := hj.2.2.2
  have hh' := hj'.2.2.1
  rw [hkc] at hh hh'
  have heq : G j = q := by
    rcases hj.2.1.dvd_mul.mp hh with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hj.2.1 hs.2.1).mp h
    exact (lt_irrefl _ (hsmall j _ hj.1 hj.2.1 hj.2.2.1 h)).elim
  refine ⟨j,hj.1,heq,?_,hkc⟩
  rcases hj'.2.1.dvd_mul.mp hh' with h|h
  · have hqe := (Nat.prime_dvd_prime_iff_eq hj'.2.1 hs.2.1).mp h
    have hdm : c.minFac ∣ a (j+1) := by
      rw [hkc]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
    have hlt := hsmall _ _ hj'.1 (Nat.minFac_prime (by omega)) hdm (Nat.minFac_dvd _)
    have hdq : G j ∣ a (j+1+1) := by rw [heq,← hqe]; exact hj'.2.2.2
    exact (hlt.not_ge (later_ge hj.1 (by omega : j+1 ≤ j+1+1) hj.2.1 hj.2.2.1 hdq)).elim
  exact (Nat.le_of_dvd (by omega : 0 < c) h).trans hc


def RiseAt (G : ℕ → ℕ) (U j i : ℕ) : Prop :=
  2 ≤ i ∧ i < j ∧ G i ≤ U ∧ (∀ t, i < t → t ≤ j → U < G t) ∧
    a (i+1) = G i * G (i+1) ∧ ∃ z, i < z ∧ z < j ∧
      G z = G (i+1) ∧ G (i+1)*U < a (z+1)

lemma Ramp.rise (w : Ramp G H C) (hu : C ≤ U) {j : ℕ}
    (hj : 2 ≤ j) (hg : H U < G j) :
    ∃ i, RiseAt G U j i ∧ U < G (i+1) ∧ G (i+1) ≤ H U ∧ Climbs G U (G (i+1)) := by
  have hnu := w.grows U
  have h2 := w.initial
  have hj' : 2 < j := by
    by_contra! hle
    rw [show j = 2 by omega] at hg
    omega
  obtain ⟨i,hi,hij,hle,hfinal⟩ :=
    final_before (P := fun t => G t ≤ U) (h2.trans hu) hj'
  have htail (t : ℕ) (hit : i < t) (htj : t ≤ j) : U < G t := by
    rcases htj.eq_or_lt with rfl|hl
    · omega
    exact lt_of_not_ge (hfinal t hit hl)
  have hbig := htail (i+1) (by omega) hij
  have he := w.cross U hu i hi hle hbig
  have hs := w.common i hi
  have hnear := w.bound U hu i hi _ hs.2.1 hs.2.2.1 hle
  rw [he] at hnear
  have hgi : G (i+1) ≤ H U := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hnear)
  have hij' : i+1 < j := by
    by_contra! hle'
    rw [show j = i+1 by omega] at hg
    omega
  obtain ⟨z,hiz,hzj,hz,hneq⟩ := final_before (P := fun k => G k = G (i+1)) rfl hij'
  have hdiff : G (z+1) ≠ G (i+1) := by
    rcases (show z+1 ≤ j from hzj).eq_or_lt with he' | hl
    · rw [he']; omega
    exact hneq _ (by omega) hl
  have htarget := htail (z+1) (by omega) hzj
  have hz0 : 2 ≤ z := by omega
  have hsh := w.common z hz0
  rw [hz] at hsh
  have hnext := w.common (z+1) (by omega)
  have hg' := (a_odd_and_ge_35 hnext.1).2
  have hdiv := ((Nat.coprime_primes hsh.2.1 hnext.2.1).mpr hdiff.symm).mul_dvd_of_dvd_of_dvd
      hsh.2.2.2 hnext.2.2.1
  have hlo := (Nat.mul_lt_mul_of_pos_left htarget hsh.2.1.pos).trans_le
    (Nat.le_of_dvd (by omega) hdiv)
  exact ⟨i,⟨hi,hij,hle,htail,he,z,hiz,hzj,hz,hlo⟩,hbig,hgi,z,hz0,hz,htarget,hdiff⟩

lemma Ramp.layer_nonempty (w : Ramp G H C) (hu : C ≤ U) : Nonempty (Layer G H U) := by
  obtain ⟨M,hM⟩ := w.escapes (H U)
  obtain ⟨i,_,hh⟩ := w.rise hu (by omega : 2 ≤ M+2) (hM _ (by omega))
  exact ⟨⟨G (i+1),hh⟩⟩

lemma Ramp.distinct (w : Ramp G H C) {j j' i i' : ℕ}
    (h : RiseAt G U j i) (h' : RiseAt G U j' i')
    (hlo : G (j+1) ≤ U) (hjj' : j < j') : G (i+1) ≠ G (i'+1) := by
  intro he
  have hji : j < i' := by
    by_contra! hle
    exact hlo.not_gt (h'.2.2.2.1 (j+1) (by omega) hjj')
  obtain ⟨hi,_,_,_,_,z,hiz,hzj,hz,hlarge⟩ := h
  have hm := h'.2.2.2.2.1
  rw [← he] at hm
  have hd : G (i+1) ∣ a (i'+1) := by rw [hm]; exact dvd_mul_left _ _
  have hs := w.common z (by omega)
  rw [hz] at hs
  exact hlarge.not_ge ((later_ge hs.1 (by omega : z+1 ≤ i'+1) hs.2.1 hs.2.2.1 hd).trans
    (by rw [hm,mul_comm]; exact Nat.mul_le_mul_left _ h'.2.2.1))


def Descent (G H : ℕ → ℕ) (U : ℕ) := {p : ℕ × ℕ //
  H U < p.1 ∧ Climbs G U p.1 ∧ p.2 ≤ U ∧ Makes p.1 p.2}

lemma Ramp.descent_injection (w : Ramp G H C) (hu : C ≤ U) :
    Nonempty (Descent G H U ↪ Layer G H U) := by
  have hd (p : Descent G H U) := w.drop hu p.property.2.1 p.property.1
    p.property.2.2.1 p.property.2.2.2
  choose j hj using hd
  have hr (p : Descent G H U) := w.rise hu (hj p).1
    (show H U < G (j p) by rw [(hj p).2.1]; exact p.property.1)
  choose i hi using hr
  let f (p : Descent G H U) : Layer G H U := ⟨G (i p+1),(hi p).2⟩
  refine ⟨⟨f,?_⟩⟩
  intro p p' he
  have hix : G (i p+1) = G (i p'+1) := congrArg Subtype.val he
  have hjx : j p = j p' := by
    rcases lt_trichotomy (j p) (j p') with hl | he' | hg
    · exact (w.distinct (hi p).1 (hi p').1 (hj p).2.2.1 hl hix).elim
    · exact he'
    exact (w.distinct (hi p').1 (hi p).1 (hj p').2.2.1 hg hix.symm).elim
  have heq := (hj p).2.1.symm.trans ((congrArg G hjx).trans (hj p').2.1)
  have hp : 0 < p.val.1 := by rw [← (hj p).2.1]; exact (w.common _ (hj p).1).2.1.pos
  apply Subtype.ext
  apply Prod.ext heq
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← (hj p).2.2.2,hjx,(hj p').2.2.2,heq]

noncomputable def mass (G H : ℕ → ℕ) (U : ℕ) := Nat.card (Layer G H U)

open scoped Classical in
lemma Ramp.hit_bound (w : Ramp G H C) (hu : C ≤ U) (S : Finset ℕ)
    (hs : ∀ q ∈ S, H U < q ∧ Climbs G U q) :
    (S.filter (Hit U)).card ≤ mass G H U := by
  classical
  let T := S.filter (Hit U)
  have he (x : ↥T) := (Finset.mem_filter.mp x.property).2
  choose c hc using he
  have hx (x : ↥T) := hs x.val (Finset.mem_filter.mp x.property).1
  let f (x : ↥T) : Descent G H U := ⟨(x.val,c x),(hx x).1,(hx x).2,hc x⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun p : Descent G H U => p.val.1) h)
  obtain ⟨e⟩ := w.descent_injection hu
  have hle := Nat.card_le_card_of_injective _ (e.injective.comp hf)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hle
  exact hle

#print axioms Ramp.descent_injection

