import Trail
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m n e d r s t K C N p u v : ℕ}
variable {w H : ℕ}

structure Seat (m X U Z t i : ℕ) : Prop where
  mark : TightMark m X U t i
  low : a t ≤ Z
  quiet : Quiet m X U t i

def Seating (m X U Z : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ i ∈ S, Seat m X U Z (g i) i) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → i < g j

lemma Seat.start_le (h : Seat m X U Z t i) : t ≤ i := h.mark.2.1

lemma Seat.shared (h : Seat m X U Z t i) : Shared (joint i) i :=
  joint_spec (h.mark.1.trans h.start_le)

lemma GateScale.seat_before (h : GateScale l m A X U) (sc : Scale X Z V W) (hz : Z^2 ≤ U) (hc : Control U V)
    (hj : 2 ≤ j) (hh : V < a j) :
    ∃ i t, Seat m X U Z t i ∧ i < j ∧ ∀ k, t < k → k ≤ j → Z < a k := by
  classical
  have hu := sc.start.trans sc.nu
  have hzu := (Nat.le_self_pow (by decide : 2 ≠ 0) Z).trans hz
  have hj' : 2 < j := by
    rcases hj.eq_or_lt with he|hl
    · subst j; exact (hh.not_ge (hu.trans sc.uv)).elim
    exact hl
  obtain ⟨t,ht,htj,hat,hrest⟩ := final_before (P := fun x => a x ≤ Z) (i := 2) hu hj'
  have claim (u : ℕ) (htu : t ≤ u) (hu' : u ≤ j-1) (hqu : joint u ≤ U)
      (hprev : ∀ v, t ≤ v → v < u → joint v ≤ U ∧
        (X < joint v → a (v+1)^m ≤ joint v^(2*m+2))) :
      ∃ i, Seat m X U Z t i ∧ i < j := by
    induction hu' using Nat.decreasingInduction with
    | self =>
      have hs := joint_spec (by omega : 2 ≤ j-1)
      have hb := hc _ hs.1 _ hs.2.1 hs.2.2.1 hqu
      rw [Nat.sub_add_cancel (by omega)] at hb
      exact (hh.not_ge hb).elim
    | of_succ u hul ih =>
      have hs := joint_spec (by omega : 2 ≤ u)
      have hr := joint_spec (by omega : 2 ≤ u+1)
      by_cases hhi : X < joint u ∧ joint u^(2*m+2) < a (u+1)^m
      · exact ⟨u,⟨⟨ht,htu,hhi.1,hqu,fun hle => (hhi.2.not_ge hle).elim⟩,hat,hprev⟩,by omega⟩
      have hlo (hx : X < joint u) := le_of_not_gt fun hgt => hhi ⟨hx,hgt⟩
      by_cases hur : U < joint (u+1)
      · have hx : X < joint u := by
          by_contra! hbad
          have hle := sc.c1 _ hs.1 _ hs.2.1 hs.2.2.1 hbad
          have hg := (a_odd_and_ge_35 hr.1).2
          exact hur.not_ge ((Nat.le_of_dvd (by omega) hr.2.2.1).trans (hle.trans hzu))
        obtain ⟨_,hpow,he⟩ := h.up hs hr hqu hur (hlo hx)
        exact ⟨u,⟨⟨ht,htu,hx,hqu,fun _ =>
          ⟨hur,he,h.tight_entry ht hat hz sc.c1 hx hpow htu rfl hprev⟩⟩,hat,hprev⟩,by omega⟩
      apply ih (by omega) (by omega)
      intro v htv hv
      rcases (Nat.le_of_lt_succ hv).eq_or_lt with rfl|hlt
      · exact ⟨hqu,hlo⟩
      exact hprev v htv hlt
  have hs := joint_spec ht
  have hg := (a_odd_and_ge_35 ht).2
  obtain ⟨i,hi,hij⟩ := claim t le_rfl (by omega) ((Nat.le_of_dvd (by omega) hs.2.2.1).trans (hat.trans hzu))
    (fun _ _ _ => by omega)
  refine ⟨i,t,hi,hij,?_⟩
  intro k htk hkj
  rcases hkj.eq_or_lt with rfl|hl
  · exact sc.uv.trans_lt hh
  exact lt_of_not_ge (hrest k htk hl)



lemma GateScale.seats (h : GateScale l m A X U) (sc : Scale X Z V W)
    (hz : Z^2 ≤ U) (hc : Control U V) :
    ∃ S : Finset ℕ, ∃ g, Nat.card (Returns Z V)+1 ≤ S.card ∧ Seating m X U Z S g := by
  classical
  have ex (x : Returns Z V) := h.seat_before sc hz hc x.property.1 x.property.2.1
  choose f g hf using ex
  obtain ⟨k,hk,hlast⟩ := last_below (sc.start.trans (sc.nu.trans sc.uv))
  obtain ⟨j,t,hj,hjk,hfinal⟩ := h.seat_before sc hz hc (Nat.le_succ_of_le hk.1) hk.2.2.1
  have hs (x y : Returns Z V) (hlt : x.val < y.val) : f x < g y := by
    have hx := (hf x).2.1
    have hlow := x.property.2.2.2
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact (hh.not_ge (hlow.trans sc.uv)).elim
    by_contra! hbad
    exact ((hf y).2.2 (x.val+2) (by omega) ht).not_ge hlow
  have hfin (x : Returns Z V) : f x < t := by
    have hx := (hf x).2.1
    have hlow := x.property.2.2.2
    have hxk : x.val+2 ≤ k := le_of_not_gt fun hgt =>
      (hlast _ hgt).not_ge (hlow.trans sc.uv)
    by_contra! hbad
    exact (hfinal _ (by omega : t < x.val+2) (by omega)).not_ge hlow
  let F : Option (Returns Z V) → ℕ := fun x => x.elim j f
  let G : Option (Returns Z V) → ℕ := fun x => x.elim t g
  have good (x : Option (Returns Z V)) : Seat m X U Z (G x) (F x) := by
    cases x with
    | none => exact hj
    | some x => exact (hf x).1
  have sep (x y : Option (Returns Z V)) : F x < G y ∨ x = y ∨ F y < G x := by
    cases x <;> cases y
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hfin _))
    · exact Or.inl (hfin _)
    rename_i x y
    rcases lt_trichotomy x.val y.val with hlt|he|hlt
    · exact Or.inl (hs x y hlt)
    · exact Or.inr (Or.inl (congrArg some (Subtype.ext he)))
    exact Or.inr (Or.inr (hs y x hlt))
  have hinj : Function.Injective F := by
    intro x y he
    rcases sep x y with hlt|h|hlt
    · exact (hlt.not_ge ((good y).start_le.trans he.ge)).elim
    · exact h
    exact (hlt.not_ge ((good x).start_le.trans he.le)).elim
  let _ := Fintype.ofFinite (Returns Z V)
  refine ⟨Finset.univ.image F,G ∘ Function.invFun F,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_option,
      Nat.card_eq_fintype_card]
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    simpa only [Function.comp_apply,Function.leftInverse_invFun hinj x] using good x
  intro u hu v hv huv
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
  rw [Function.comp_apply,Function.leftInverse_invFun hinj y]
  rcases sep x y with hlt|rfl|hlt
  · exact hlt
  · exact (lt_irrefl _ huv).elim
  exact (hlt.not_ge ((good x).start_le.trans huv.le)).elim


def Slab (d U p : ℕ) : Prop := p.Prime ∧ p ≤ U ∧ U^d ≤ p^(d+2)

def OpenStep (A w U p q : ℕ) : Prop :=
  p ≠ q ∧ q.Prime ∧ U^w ≤ q^(w+2) ∧ q^w ≤ U^(w+2) ∧
    (p*q-32).Prime ∧ ClearTo A p (p*q)

def OpenPath (A w U n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iic n) ∧
    (∀ j ≤ n, Slab w U (f j)) ∧
    (∀ j < n, OpenStep A w U (f (j+1)) (f j)) ∧
    ∃ r > U, OpenStep A w U (f 0) r

def Spoke (A w U p q : ℕ) : Prop :=
  Slab w U q ∧ p ≠ q ∧ (p*q-32).Prime ∧ ¬ClearTo A p (p*q) ∧
    ∃ r ≠ p, OpenStep A w U q r

def OpenFan (A w U n : ℕ) : Prop :=
  ∃ p, Slab w U p ∧ ∃ Q : Finset ℕ, n ≤ Q.card ∧ ∀ q ∈ Q, Spoke A w U p q

def Arrangement (A w U n : ℕ) : Prop := OpenPath A w U n ∨ OpenFan A w U n

lemma Slab.shrink (h : Slab d U p) (hw : 1 ≤ w) (hwd : w ≤ d) : Slab w U p :=
  ⟨h.1,h.2.1,lower_ratio_power hw hwd h.1 h.2.2⟩

lemma Slab.above (h : Slab d U p) (hd : 3 ≤ d) (hz : Z^2 ≤ U) : Z < p := by
  by_contra! hle
  have hh := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hle 2).trans hz) d).trans h.2.2
  rw [← pow_mul] at hh
  exact (Nat.pow_lt_pow_right h.1.one_lt (by omega : d+2 < 2*d)).not_ge hh

lemma Seat.build (h : Seat m X U Z t i) (gate : GateScale l m A X U)
    (hc : Control X Z) (hxz : X ≤ Z) (hz : Z^2 ≤ U)
    (hd : 8*l ≤ d) (hm : 3^n*d ≤ m)
    (hlo : a (i+1)^m ≤ joint i^(2*m+2)) :
    ∃ f, BackTrace m d U t i n f := by
  have hl := gate.power
  have hp := h.shared.2.1
  obtain ⟨hr,he,_⟩ := h.mark.2.2.2.2 hlo
  have hu := (Nat.pow_le_pow_left hr.le m).trans (stripped_power hp.pos
    (show (joint i * joint (i+1))^m ≤ _ by rwa [← he]))
  have hn : 1 ≤ 3^n*d := Nat.mul_pos (by positivity) (by omega)
  exact gate.trace h.mark.1 h.low hz hc hxz hd hm h.start_le h.mark.2.2.2.1
    (lower_ratio_power hn hm hp hu) h.quiet


variable {f : ℕ → ℕ}

structure CrossingTrace (m d U t i n : ℕ) (f : ℕ → ℕ) : Prop extends BackTrace m d U t i n f where
  late : 2 ≤ t
  width : d ≤ m
  endbig : U < joint (i+1)
  finalProduct : a (i+1) = joint i * joint (i+1)
  finalPower : joint (i+1)^m ≤ joint i^(m+2)

lemma Seat.trace (h : Seat m X U Z t i) (gate : GateScale l m A X U)
    (hc : Control X Z) (hxz : X ≤ Z) (hz : Z^2 ≤ U)
    (hd : 8*l ≤ d) (hm : 3^n*d ≤ m)
    (hlo : a (i+1)^m ≤ joint i^(2*m+2)) :
    ∃ f, CrossingTrace m d U t i n f := by
  obtain ⟨f,hf⟩ := h.build gate hc hxz hz hd hm hlo
  obtain ⟨hr,he,_⟩ := h.mark.2.2.2.2 hlo
  exact ⟨f,hf,h.mark.1,(Nat.le_mul_of_pos_left _ (by positivity)).trans hm,hr,he,
    stripped_power h.shared.2.1.pos (by rwa [← he])⟩

lemma CrossingTrace.slab (h : CrossingTrace m d U t i n f) (hj : j ≤ n) :
    Slab d U (joint (f j)) := by
  obtain ⟨htf,_,hh⟩ := h.range j hj
  exact ⟨(joint_spec (h.late.trans htf)).2.1,hh⟩

lemma CrossingTrace.edge (h : CrossingTrace m d U t i n f) (hj : j ≤ n) :
    a (f j+1) = joint (f j)*joint (f j+1) ∧ joint (f j) ≠ joint (f j+1) ∧
      joint (f j+1)^m ≤ joint (f j)^(m+2) := by
  cases j with
  | zero =>
    rw [h.start]
    have hs := (h.slab (Nat.zero_le _)).2.1
    rw [h.start] at hs
    exact ⟨h.finalProduct,(hs.trans_lt h.endbig).ne,h.finalPower⟩
  | succ j =>
    obtain ⟨_,he,hp,hb,_⟩ := h.steps j hj
    rw [he]
    exact ⟨hp,h.toBackTrace.ne (Nat.lt_succ_self j) hj,hb⟩

lemma CrossingTrace.out (h : CrossingTrace m d U t i n f) (hj : j ≤ n)
    (hw : 1 ≤ w) (hwd : w ≤ d) :
    U^w ≤ joint (f j+1)^(w+2) := by
  cases j with
  | zero =>
    rw [h.start]
    have hp := (joint_spec (show 2 ≤ i+1 by have := h.late; have := h.range 0 (by omega); omega)).2.1
    exact (Nat.pow_le_pow_left h.endbig.le _).trans (Nat.pow_le_pow_right hp.pos (by omega))
  | succ j =>
    rw [(h.steps j hj).2.1]
    exact ((h.slab (by omega : j ≤ n)).shrink hw hwd).2.2


lemma CrossingTrace.open_step (h : CrossingTrace m d U t i n f) (hj : j ≤ n)
    (hw : 1 ≤ w) (hwd : w ≤ d)
    (hc : ClearTo A (joint (f j)) (a (f j+1))) :
    OpenStep A w U (joint (f j)) (joint (f j+1)) := by
  obtain ⟨he,hne,hhi⟩ := h.edge hj
  have hg := h.late.trans (h.range j hj).1
  have hp := (joint_spec (show 2 ≤ f j+1 by omega)).2.1
  have hs := h.slab hj
  refine ⟨hne,hp,h.out hj hw hwd,?_,?_,he ▸ hc⟩
  · exact (lower_ratio_power hw (hwd.trans h.width) hs.1 hhi).trans
      (Nat.pow_le_pow_left hs.2.1 _)
  rw [← he]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))

lemma CrossingTrace.path (h : CrossingTrace m d U t i n f)
    (hw : 1 ≤ w) (hwd : w ≤ d)
    (hc : ∀ j ≤ n, ClearTo A (joint (f j)) (a (f j+1))) :
    OpenPath A w U n := by
  refine ⟨joint ∘ f,h.toBackTrace.simple,fun j hj => (h.slab hj).shrink hw hwd,?_,
    joint (f 0+1),by rw [h.start]; exact h.endbig,
    h.open_step (Nat.zero_le _) hw hwd (hc 0 (Nat.zero_le _))⟩
  intro j hj
  have hs := h.open_step (Nat.succ_le_of_lt hj) hw hwd (hc (j+1) hj)
  rw [(h.steps j hj).2.1] at hs
  exact hs

lemma CrossingTrace.distinct_two (h : CrossingTrace m d U t i n f)
    (hj : j < n) : joint (f j+1) ≠ joint (f (j+1)) := by
  cases j with
  | zero =>
    rw [h.start]
    exact (h.slab hj).2.1.trans_lt h.endbig |>.ne'
  | succ j =>
    rw [(h.steps j (by omega)).2.1]
    exact (h.toBackTrace.ne (by omega : j < j+1+1) hj).symm

lemma CrossingTrace.spoke (h : CrossingTrace m d U t i n f)
    (hw : 1 ≤ w) (hwd : w ≤ d) (hj : j < n)
    (hc : ClearTo A (joint (f j)) (a (f j+1)))
    (hb : ¬ClearTo A (joint (f (j+1))) (a (f (j+1)+1))) :
    Spoke A w U (joint (f (j+1))) (joint (f (j+1)+1)) := by
  have he := (h.steps j hj).2.2.1
  rw [(h.steps j hj).2.1]
  refine ⟨(h.slab (Nat.le_of_lt hj)).shrink hw hwd,
    h.toBackTrace.ne (Nat.lt_succ_self j) hj,?_,?_,joint (f j+1),h.distinct_two hj,
    h.open_step (Nat.le_of_lt hj) hw hwd hc⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  rwa [← he]


structure ChargeAt (A w d U t i v : ℕ) : Prop where
  time : t ≤ v ∧ v ≤ i
  slab : Slab d U (joint v)
  product : a (v+1) = joint v * joint (v+1)
  dirty : ¬ClearTo A (joint v) (a (v+1))
  type : v = i ∨ Spoke A w U (joint v) (joint (v+1))

lemma CrossingTrace.charge (h : CrossingTrace m d U t i n f)
    (hw : 1 ≤ w) (hwd : w ≤ d)
    (hno : ¬OpenPath A w U n) : ∃ v, ChargeAt A w d U t i v := by
  classical
  have hbad : ¬∀ j ≤ n, ClearTo A (joint (f j)) (a (f j+1)) :=
    fun hc => hno (h.path hw hwd hc)
  push Not at hbad
  let j := Nat.find hbad
  obtain ⟨hj,hd⟩ : j ≤ n ∧ ¬ClearTo A (joint (f j)) (a (f j+1)) := Nat.find_spec hbad
  have hfirst (k : ℕ) (hk : k < j) : ClearTo A (joint (f k)) (a (f k+1)) := by
    by_contra hn
    exact Nat.find_min hbad hk ⟨by omega,hn⟩
  have hr := h.range j hj
  refine ⟨f j,⟨hr.1,hr.2.1⟩,h.slab hj,(h.edge hj).1,hd,?_⟩
  generalize j = z at hj hd hfirst ⊢
  cases z with
  | zero => exact Or.inl h.start
  | succ j => exact Or.inr (h.spoke hw hwd hj (hfirst j (by omega)) hd)

lemma ChargeAt.spoiled (h : ChargeAt A w d U t i v)
    (sc : Scale A (A^l) ((A^l)^l) (A^(l^3))) (ht : 2 ≤ t)
    (hctrl : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hbig : A^(l^3) < joint v) :
    Spoiled (A^l) ((A^l)^l) l (joint v) := by
  have hpos := Nat.pos_of_ne_zero (mt smallSet_empty_iff.mp h.dirty)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hbig
  have hs := joint_spec (ht.trans h.time.1)
  obtain ⟨⟨j,hj⟩,_,hdiv,hu⟩ := blemish_small sc hbig hs
    ((hctrl _ haq.le).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl) hy
  exact ⟨j,by rw [hj]; exact hdiv,by rw [hj]; exact hu⟩

#print axioms CrossingTrace.charge
#print axioms GateScale.seats

