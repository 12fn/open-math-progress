import Tight
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m n e d r s t K C N p u v : ℕ}

lemma back_power (hd : 1 ≤ d) (hm : 3*d ≤ m) (hp : p.Prime)
    (hu : U^(3*d) ≤ q^(3*d+2)) (hq : q^m ≤ p^(m+2)) : U^d ≤ p^(d+2) := by
  have ht := lower_ratio_power (by omega) hm hp hq
  have hb : U^(3*d*(3*d)) ≤ p^((3*d+2)*(3*d+2)) := by
    rw [pow_mul U,pow_mul p]
    apply (Nat.pow_le_pow_left hu (3*d)).trans
    rw [← pow_mul,Nat.mul_comm (3*d+2),pow_mul]
    exact Nat.pow_le_pow_left ht _
  by_contra! hbad
  apply (Nat.pow_lt_pow_left hbad (by positivity : 3*d*(3*d) ≠ 0)).not_ge
  calc
    (U^d)^(3*d*(3*d)) = (U^(3*d*(3*d)))^d := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm d]
    _ ≤ (p^((3*d+2)*(3*d+2)))^d := Nat.pow_le_pow_left hb _
    _ ≤ (p^(d+2))^(3*d*(3*d)) := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right hp.pos
      nlinarith [Nat.mul_le_mul_right d hd]

def Quiet (m X U t i : ℕ) : Prop :=
  ∀ v, t ≤ v → v < i → joint v ≤ U ∧ (X < joint v → a (v+1)^m ≤ joint v^(2*m+2))

lemma Quiet.shorten (h : Quiet m X U t i) (hv : v ≤ i) : Quiet m X U t v :=
  fun j ht hj => h j ht (hj.trans_le hv)


lemma first_joint (ht : 2 ≤ t) (hti : t ≤ i) (he : joint i = q)
    (hlo : a t < q) :
    ∃ v, t ≤ v ∧ v < i ∧ joint (v+1) = q ∧ ∀ j, t ≤ j → j ≤ v → joint j ≠ q := by
  classical
  have hex : ∃ j, t ≤ j ∧ joint j = q := ⟨i,hti,he⟩
  obtain ⟨htj,hj⟩ := Nat.find_spec hex
  have hji := Nat.find_min' hex ⟨hti,he⟩
  have hlt : t < Nat.find hex := by
    rcases htj.eq_or_lt with heq|h
    · rw [← heq] at hj
      have hg := (a_odd_and_ge_35 ht).2
      rw [← hj] at hlo
      exact (hlo.not_ge (Nat.le_of_dvd (by omega) (joint_spec ht).2.2.1)).elim
    exact h
  refine ⟨Nat.find hex - 1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega)],?_⟩
  intro j htj' hj' heq
  exact Nat.find_min hex (by omega : j < Nat.find hex) ⟨htj',heq⟩


lemma GateScale.predecessor (h : GateScale l m A X U)
    (ht : 2 ≤ t) (htz : a t ≤ Z) (hz : Z^2 ≤ U) (hc : Control X Z) (hxz : X ≤ Z)
    (hd : 8*l ≤ 3*d) (hm : 3*d ≤ m) (hti : t ≤ i) (he : joint i = q)
    (hu : U^(3*d) ≤ q^(3*d+2)) (hp : Quiet m X U t i) :
    ∃ v, t ≤ v ∧ v < i ∧ joint (v+1) = q ∧ (∀ j, t ≤ j → j ≤ v → joint j ≠ q) ∧
      X < joint v ∧ joint v ≤ U ∧ a (v+1) = joint v*q ∧ q^m ≤ joint v^(m+2) ∧
      U^d ≤ joint v^(d+2) := by
  have hq : q.Prime := he ▸ (joint_spec (ht.trans hti)).2.1
  have hl := h.power
  have hzq : Z < q := by
    by_contra! hbad
    have hle := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hbad 2).trans hz) (3*d)).trans hu
    rw [← pow_mul] at hle
    exact (Nat.pow_lt_pow_right hq.one_lt (by omega : 3*d+2 < 2*(3*d))).not_ge hle
  obtain ⟨v,htv,hvi,hv,hfirst⟩ := first_joint ht hti he (htz.trans_lt hzq)
  have hs : Shared q (v+1) := hv ▸ joint_spec (by omega : 2 ≤ v+1)
  have hs' := joint_spec (ht.trans htv)
  have hg := (a_odd_and_ge_35 hs.1).2
  have hx : X < joint v := by
    by_contra! hle
    exact hzq.not_ge ((Nat.le_of_dvd (by omega) hs.2.2.1).trans
      (hc _ hs'.1 _ hs'.2.1 hs'.2.2.1 hle))
  obtain ⟨hpu,hpm⟩ := hp v htv hvi
  have hne := hfirst v htv le_rfl
  have h' : GateScale l (3*d) A X U := ⟨hl,hd,h.base,h.large,h.eq,h.ctrl⟩
  obtain ⟨s,_,hs'',heq⟩ := h'.source hs (hxz.trans_lt hzq) hu
    (Or.inr ⟨joint v,hs'.2.1,hpu,hne,hs'.2.2.2,
      high_transfer (by omega) hm hs'.2.1 (hpm hx)⟩)
  have hdv := hs'.2.2.2
  rw [heq] at hdv
  have hd' := (hs'.2.1.dvd_mul.mp hdv).resolve_left (fun he =>
    hne ((Nat.prime_dvd_prime_iff_eq hs'.2.1 hq).mp he))
  rcases hs'' with rfl|⟨hspr,_⟩
  · exact (hs'.2.1.not_dvd_one hd').elim
  have he' := (Nat.prime_dvd_prime_iff_eq hs'.2.1 hspr).mp hd'
  subst s
  rw [mul_comm] at heq
  have hb := stripped_power hs'.2.1.pos (show (joint v*q)^m ≤ _ by rw [← heq]; exact hpm hx)
  exact ⟨v,htv,hvi,hv,hfirst,hx,hpu,heq,hb,back_power (by omega) hm hs'.2.1 hu hb⟩


structure BackTrace (m d U t i n : ℕ) (f : ℕ → ℕ) : Prop where
  start : f 0 = i
  range : ∀ j ≤ n, t ≤ f j ∧ f j ≤ i ∧ joint (f j) ≤ U ∧ U^d ≤ joint (f j)^(d+2)
  steps : ∀ j < n, f (j+1) < f j ∧ joint (f (j+1)+1) = joint (f j) ∧
    a (f (j+1)+1) = joint (f (j+1)) * joint (f j) ∧
    joint (f j)^m ≤ joint (f (j+1))^(m+2) ∧
    ∀ u, t ≤ u → u ≤ f (j+1) → joint u ≠ joint (f j)

lemma GateScale.trace (h : GateScale l m A X U)
    (ht : 2 ≤ t) (htz : a t ≤ Z) (hz : Z^2 ≤ U) (hc : Control X Z) (hxz : X ≤ Z)
    (hd : 8*l ≤ d) (hm : 3^n*d ≤ m) (hti : t ≤ i) (hqu : joint i ≤ U)
    (hu : U^(3^n*d) ≤ joint i^(3^n*d+2)) (hp : Quiet m X U t i) :
    ∃ f, BackTrace m d U t i n f := by
  induction n generalizing i with
  | zero =>
    refine ⟨fun _ => i,rfl,fun _ _ => ⟨hti,le_rfl,hqu,?_⟩,fun j hj => by omega⟩
    simpa using hu
  | succ n ih =>
    have hl := h.power
    have hdn : d ≤ 3^n*d := Nat.le_mul_of_pos_left _ (by positivity)
    have hmul : 3^(n+1)*d = 3*(3^n*d) := by rw [pow_succ]; ring
    rw [hmul] at hm hu
    obtain ⟨v,htv,hvi,hv,hfirst,hx,hpu,heq,hb,hnear⟩ :=
      h.predecessor ht htz hz hc hxz (by omega) hm hti rfl hu hp
    obtain ⟨g,hg⟩ := ih (by omega) htv hpu hnear (hp.shorten hvi.le)
    let f : ℕ → ℕ := fun j => Nat.casesOn j i g
    refine ⟨f,rfl,?_,?_⟩
    · rintro (_ | j) hj
      · exact ⟨hti,le_rfl,hqu,lower_ratio_power (by omega) (by omega : d ≤ 3*(3^n*d))
          (joint_spec (ht.trans hti)).2.1 hu⟩
      obtain ⟨htg,hgv,hh⟩ := hg.range j (by omega)
      exact ⟨htg,hgv.trans hvi.le,hh⟩
    rintro (_ | j) hj
    · change g 0 < i ∧ joint (g 0+1) = joint i ∧ a (g 0+1) = joint (g 0) * joint i ∧
        joint i^m ≤ joint (g 0)^(m+2) ∧ ∀ u, t ≤ u → u ≤ g 0 → joint u ≠ joint i
      rw [hg.start]
      exact ⟨hvi,hv,heq,hb,hfirst⟩
    exact hg.steps j (by omega)


variable {f : ℕ → ℕ}

lemma BackTrace.down (h : BackTrace m d U t i n f) (hj : j ≤ k) (hk : k ≤ n) :
    f k ≤ f j := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hj ih => exact (h.steps k hk).1.le.trans (ih (by omega))

lemma BackTrace.ne (h : BackTrace m d U t i n f) (hj : j < k) (hk : k ≤ n) :
    joint (f k) ≠ joint (f j) :=
  (h.steps j (by omega)).2.2.2.2 _ (h.range k hk).1 (h.down hj hk)

lemma BackTrace.simple (h : BackTrace m d U t i n f) :
    Set.InjOn (joint ∘ f) (Set.Iic n) := by
  intro j hj k hk he
  rcases lt_trichotomy j k with hlt | heq | hlt
  · exact (h.ne hlt hk he.symm).elim
  · exact heq
  exact (h.ne hlt hj he).elim

def PrimeTrail (m d U q n : ℕ) (g : ℕ → ℕ) : Prop :=
  g 0 = q ∧ Set.InjOn g (Set.Iic n) ∧
  (∀ j ≤ n, (g j).Prime ∧ g j ≤ U ∧ U^d ≤ g j^(d+2)) ∧
  ∀ j < n, (g (j+1)*g j-32).Prime ∧ g j^m ≤ g (j+1)^(m+2)

lemma BackTrace.purely_arithmetic (h : BackTrace m d U t i n f) (ht : 2 ≤ t) :
    PrimeTrail m d U (joint i) n (joint ∘ f) := by
  refine ⟨congrArg joint h.start,h.simple,?_,?_⟩
  · intro j hj
    obtain ⟨htf,_,hh⟩ := h.range j hj
    exact ⟨(joint_spec (ht.trans htf)).2.1,hh⟩
  intro j hj
  have hs := h.steps j hj
  refine ⟨?_,hs.2.2.2.1⟩
  simp only [Function.comp_apply,← hs.2.2.1]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))

#print axioms GateScale.trace
#print axioms BackTrace.purely_arithmetic

