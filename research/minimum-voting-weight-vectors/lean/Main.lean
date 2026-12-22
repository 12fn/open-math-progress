import Mathlib.Data.List.Nodup

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace Voting

structure V where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def size : V := ⟨1,1,1,1,1,4,17,19⟩
def ref : V := ⟨93,161,313,320,405,323,76,68⟩
def Valid (s : V) : Prop :=
  s.a ≤ 1 ∧ s.b ≤ 1 ∧ s.c ≤ 1 ∧ s.d ≤ 1 ∧ s.e ≤ 1 ∧ s.x ≤ 4 ∧ s.y ≤ 17 ∧ s.z ≤ 19
instance (s : V) : Decidable (Valid s) := by unfold Valid; infer_instance

def single (w : V) (a b c d e : Nat) :=
  a*w.a + b*w.b + c*w.c + d*w.d + e*w.e
def wt (w s : V) :=
  single w s.a s.b s.c s.d s.e + s.x*w.x + s.y*w.y + s.z*w.z
def total (w : V) := wt w size
def Wins (s : V) := 1292 ≤ wt ref s
def Rep (q : Nat) (w : V) := ∀ s, Valid s → (Wins s ↔ q ≤ wt w s)
def Optimal (q : Nat) (w : V) :=
  Rep q w ∧ ∀ r v, Rep r v → total w ≤ total v

def rows : List V := [
  ⟨92,160,312,321,407,323,76,68⟩,
  ⟨92,160,312,322,406,323,76,68⟩,
  ⟨92,160,313,320,407,323,76,68⟩,
  ⟨92,160,313,321,406,323,76,68⟩,
  ⟨92,160,313,322,405,323,76,68⟩,
  ⟨92,160,314,320,406,323,76,68⟩,
  ⟨92,160,314,321,405,323,76,68⟩,
  ⟨92,160,314,322,404,323,76,68⟩,
  ⟨92,160,315,320,405,323,76,68⟩,
  ⟨92,160,315,321,404,323,76,68⟩,
  ⟨92,161,312,320,407,323,76,68⟩,
  ⟨92,161,312,321,406,323,76,68⟩,
  ⟨92,161,312,322,405,323,76,68⟩,
  ⟨92,161,313,320,406,323,76,68⟩,
  ⟨92,161,313,321,405,323,76,68⟩,
  ⟨92,161,313,322,404,323,76,68⟩,
  ⟨92,161,314,320,405,323,76,68⟩,
  ⟨92,161,314,321,404,323,76,68⟩,
  ⟨93,160,312,320,407,323,76,68⟩,
  ⟨93,160,312,321,406,323,76,68⟩,
  ⟨93,160,312,322,405,323,76,68⟩,
  ⟨93,160,313,320,406,323,76,68⟩,
  ⟨93,160,313,321,405,323,76,68⟩,
  ⟨93,160,313,322,404,323,76,68⟩,
  ⟨93,160,314,320,405,323,76,68⟩,
  ⟨93,160,314,321,404,323,76,68⟩,
  ⟨93,161,312,320,406,323,76,68⟩,
  ⟨93,161,312,321,405,323,76,68⟩,
  ⟨93,161,312,322,404,323,76,68⟩,
  ⟨93,161,313,320,405,323,76,68⟩,
  ⟨93,161,313,321,404,323,76,68⟩,
  ⟨93,161,314,320,404,323,76,68⟩]

theorem distinct : rows.length = 32 ∧ rows.Nodup := by decide +kernel

-- A bounded quantifier whose soundness can be applied one variable at a time.
def onRange (n : Nat) (f : Nat → Bool) := (List.range (n+1)).all f
theorem atIndex {n : Nat} {f : Nat → Bool} (h : onRange n f = true)
    {i : Nat} (hi : i ≤ n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def cut (v : Nat) := (1359-v)/68

theorem cut_spec (v z : Nat) : cut v ≤ z ↔ 1292 ≤ v+z*68 := by
  unfold cut
  omega

def band : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, 0, 0, 0, 0 => (0, 0)
  | 0, 0, 0, 0, 1 => (404, 407)
  | 0, 0, 0, 1, 0 => (320, 322)
  | 0, 0, 0, 1, 1 => (724, 728)
  | 0, 0, 1, 0, 0 => (312, 315)
  | 0, 0, 1, 0, 1 => (716, 720)
  | 0, 0, 1, 1, 0 => (632, 636)
  | 0, 0, 1, 1, 1 => (1038, 1040)
  | 0, 1, 0, 0, 0 => (160, 161)
  | 0, 1, 0, 0, 1 => (564, 568)
  | 0, 1, 0, 1, 0 => (480, 483)
  | 0, 1, 0, 1, 1 => (885, 888)
  | 0, 1, 1, 0, 0 => (472, 475)
  | 0, 1, 1, 0, 1 => (877, 880)
  | 0, 1, 1, 1, 0 => (792, 796)
  | 0, 1, 1, 1, 1 => (1199, 1200)
  | 1, 0, 0, 0, 0 => (92, 93)
  | 1, 0, 0, 0, 1 => (496, 500)
  | 1, 0, 0, 1, 0 => (412, 415)
  | 1, 0, 0, 1, 1 => (817, 820)
  | 1, 0, 1, 0, 0 => (404, 407)
  | 1, 0, 1, 0, 1 => (809, 812)
  | 1, 0, 1, 1, 0 => (724, 728)
  | 1, 0, 1, 1, 1 => (1131, 1132)
  | 1, 1, 0, 0, 0 => (252, 254)
  | 1, 1, 0, 0, 1 => (656, 660)
  | 1, 1, 0, 1, 0 => (572, 576)
  | 1, 1, 0, 1, 1 => (977, 980)
  | 1, 1, 1, 0, 0 => (564, 568)
  | 1, 1, 1, 0, 1 => (970, 972)
  | 1, 1, 1, 1, 0 => (885, 888)
  | 1, 1, 1, 1, 1 => (1292, 1292)
  | _, _, _, _, _ => (0,0)

def inBand (l u t : Nat) : Bool := decide (l ≤ t ∧ t ≤ u)
def safe (a b c d e : Nat) : Bool :=
  let (l,u) := band a b c d e
  inBand l u (single ref a b c d e) &&
  rows.all (fun w => inBand l u (single w a b c d e)) &&
  onRange 4 (fun x => onRange 17 (fun y =>
    decide (cut (l+x*323+y*76) = cut (u+x*323+y*76))))

theorem bands : onRange 1 (fun a => onRange 1 (fun b => onRange 1 (fun c =>
    onRange 1 (fun d => onRange 1 (fun e => safe a b c d e))))) = true := by
  decide +kernel

theorem rowData : rows.all (fun w => decide
    (w.x = 323 ∧ w.y = 76 ∧ w.z = 68 ∧ total w = 5168)) = true := by
  decide +kernel

theorem represents (w : V) (hw : w ∈ rows) : Rep 1292 w := by
  rintro ⟨a,b,c,d,e,x,y,z⟩ ⟨ha,hb,hc,hd,he,hx,hy,_⟩
  dsimp only at ha hb hc hd he hx hy
  have h := atIndex (atIndex (atIndex (atIndex (atIndex bands ha) hb) hc) hd) he
  unfold safe at h
  generalize band a b c d e = p at h
  obtain ⟨l,u⟩ := p
  simp only [Bool.and_eq_true, inBand, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hr,hs⟩,ht⟩ := h
  have h1 := hs w hw
  have h2 := of_decide_eq_true (atIndex (atIndex ht hx) hy)
  obtain ⟨wx,wy,wz,_⟩ := of_decide_eq_true (List.all_eq_true.mp rowData w hw)
  simp only [Wins, wt, ref, wx, wy, wz]
  change (1292 ≤ single ref a b c d e + x*323 + y*76 + z*68) ↔ _
  have hl := cut_spec (l+x*323+y*76) z
  have hu := cut_spec (u+x*323+y*76) z
  omega

theorem forced {q : Nat} {w : V} (h : Rep q w) :
    1292 ≤ q ∧ 5168 ≤ total w ∧ (total w ≤ 5168 →
    q = 1292 ∧ w.x = 323 ∧ w.y = 76 ∧ w.z = 68 ∧
    w.a+w.b+w.c+w.d+w.e = 1292) := by
  have hx := (h ⟨0,0,0,0,0,4,0,0⟩ (by decide)).mp (by unfold Wins; decide)
  have hy := (h ⟨0,0,0,0,0,0,17,0⟩ (by decide)).mp (by unfold Wins; decide)
  have hz := (h ⟨0,0,0,0,0,0,0,19⟩ (by decide)).mp (by unfold Wins; decide)
  have hs := (h ⟨1,1,1,1,1,0,0,0⟩ (by decide)).mp (by unfold Wins; decide)
  have hl := mt (h ⟨0,0,0,0,0,1,2,12⟩ (by decide)).mpr (by unfold Wins; decide)
  simp [total, size, wt, single] at hx hy hz hs hl ⊢
  have hq : 1292 ≤ q := by omega
  omega

def boxOK (a b c d e : Nat) : Bool :=
  decide (a+b+c+d+e = 1292 ∧ a+c ≤ 407 ∧ b+c ≤ 475 →
    (⟨a,b,c,d,e,323,76,68⟩ : V) ∈ rows)

theorem box : onRange 1 (fun i => onRange 1 (fun j => onRange 3 (fun k =>
    onRange 2 (fun m => onRange 3 (fun n =>
    boxOK (92+i) (160+j) (312+k) (320+m) (404+n)))))) = true := by
  decide +kernel

theorem exhaust {w : V} (h : Rep 1292 w)
    (hx : w.x = 323) (hy : w.y = 76) (hz : w.z = 68)
    (hs : w.a+w.b+w.c+w.d+w.e = 1292) : w ∈ rows := by
  have h00 := (h ⟨1,0,0,0,0,0,14,2⟩ (by decide)).mp (by unfold Wins; decide)
  have h01 := mt (h ⟨1,0,0,0,0,2,1,7⟩ (by decide)).mpr (by unfold Wins; decide)
  have h10 := (h ⟨0,1,0,0,0,0,14,1⟩ (by decide)).mp (by unfold Wins; decide)
  have h11 := mt (h ⟨0,1,0,0,0,2,1,6⟩ (by decide)).mpr (by unfold Wins; decide)
  have h20 := (h ⟨0,0,1,0,0,0,12,1⟩ (by decide)).mp (by unfold Wins; decide)
  have h21 := mt (h ⟨0,0,1,0,0,0,3,11⟩ (by decide)).mpr (by unfold Wins; decide)
  have h30 := (h ⟨0,0,0,1,0,0,11,2⟩ (by decide)).mp (by unfold Wins; decide)
  have h31 := mt (h ⟨0,0,0,1,0,3,0,0⟩ (by decide)).mpr (by unfold Wins; decide)
  have h40 := (h ⟨0,0,0,0,1,0,9,3⟩ (by decide)).mp (by unfold Wins; decide)
  have h41 := mt (h ⟨0,0,0,0,1,0,0,13⟩ (by decide)).mpr (by unfold Wins; decide)
  have h51 := mt (h ⟨1,0,1,0,0,0,0,13⟩ (by decide)).mpr (by unfold Wins; decide)
  have h61 := mt (h ⟨0,1,1,0,0,0,0,12⟩ (by decide)).mpr (by unfold Wins; decide)
  simp [wt, single, hx, hy, hz] at h00 h01 h10 h11 h20 h21 h30 h31 h40 h41 h51 h61
  have h0 := atIndex box (i := w.a-92) (by omega)
  have h1 := atIndex h0 (i := w.b-160) (by omega)
  have h2 := atIndex h1 (i := w.c-312) (by omega)
  have h3 := atIndex h2 (i := w.d-320) (by omega)
  have h4 := atIndex h3 (i := w.e-404) (by omega)
  unfold boxOK at h4
  have h5 := of_decide_eq_true h4 (by omega)
  rw [show 92+(w.a-92) = w.a by omega, show 160+(w.b-160) = w.b by omega,
      show 312+(w.c-312) = w.c by omega, show 320+(w.d-320) = w.d by omega,
      show 404+(w.e-404) = w.e by omega, ← hx, ← hy, ← hz] at h5
  exact h5

theorem classify (q : Nat) (w : V) : Optimal q w ↔ q = 1292 ∧ w ∈ rows := by
  constructor
  · rintro ⟨h,hm⟩
    have hle : total w ≤ 5168 := hm 1292 ref (fun _ _ => Iff.rfl)
    obtain ⟨rfl,hx,hy,hz,hs⟩ := (forced h).2.2 hle
    exact ⟨rfl,exhaust h hx hy hz hs⟩
  · rintro ⟨rfl,hw⟩
    refine ⟨represents w hw, fun r v hv => ?_⟩
    rw [(of_decide_eq_true (List.all_eq_true.mp rowData w hw)).2.2.2]
    exact (forced hv).2.1

-- Profiles for background coalitions, before adding either voter.
def backgrounds : List V := [
  ⟨0,0,0,0,0,0,0,17⟩, ⟨0,0,0,0,0,0,0,15⟩,
  ⟨0,0,0,0,0,0,0,14⟩, ⟨0,0,0,0,0,0,6,11⟩,
  ⟨0,0,0,0,0,0,3,11⟩, ⟨0,0,0,0,0,3,0,0⟩,
  ⟨0,0,0,0,0,0,8,9⟩]

def addVoter (s : V) (i : Nat) : V :=
  let t := fun k => if i = k then 1 else 0
  ⟨s.a+t 0,s.b+t 1,s.c+t 2,s.d+t 3,s.e+t 4,s.x+t 5,s.y+t 6,s.z+t 7⟩

instance (s : V) : Decidable (Wins s) := by unfold Wins; infer_instance

def SameType (i j : Nat) : Prop := ∀ s, Valid (addVoter s i) →
    Valid (addVoter s j) → (Wins (addVoter s i) ↔ Wins (addVoter s j))

def differs (i j : Nat) (s : V) : Bool :=
  decide (Valid (addVoter s i) ∧ Valid (addVoter s j) ∧
    ¬ (Wins (addVoter s i) ↔ Wins (addVoter s j)))

theorem swaps : onRange 7 (fun i => onRange 7 (fun j =>
    decide (i = j) || backgrounds.any (differs i j))) = true := by
  decide +kernel

theorem types (i j : Fin 8) : SameType i.val j.val ↔ i = j := by
  constructor
  · intro h
    have h1 := atIndex (atIndex swaps (i := i.val) (by omega)) (i := j.val) (by omega)
    rcases Bool.or_eq_true_iff.mp h1 with he|hne
    · exact Fin.ext (of_decide_eq_true he)
    obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hne
    unfold differs at hs
    obtain ⟨hi,hj,hd⟩ := of_decide_eq_true hs
    exact False.elim (hd (h s hi hj))
  · rintro rfl s _ _
    exact Iff.rfl

def Included (s t : V) := s.a ≤ t.a ∧ s.b ≤ t.b ∧ s.c ≤ t.c ∧ s.d ≤ t.d ∧
  s.e ≤ t.e ∧ s.x ≤ t.x ∧ s.y ≤ t.y ∧ s.z ≤ t.z

theorem simple : ¬ Wins ⟨0,0,0,0,0,0,0,0⟩ ∧ Wins size ∧
    ∀ s t, Included s t → Wins s → Wins t := by
  refine ⟨by decide, by decide, ?_⟩
  intro s t h hs
  simp only [Included, Wins, wt, single, ref] at *
  omega

def paired (i j : Nat) : V :=
  addVoter (addVoter ⟨92,160,313,320,405,323,76,68⟩ i) j

theorem pairs : onRange 4 (fun i => onRange 4 (fun j =>
    decide (i < j → paired i j ∈ rows))) = true := by decide +kernel

theorem result :
    (¬ Wins ⟨0,0,0,0,0,0,0,0⟩ ∧ Wins size ∧ ∀ s t, Included s t → Wins s → Wins t) ∧
    (∀ i j : Fin 8, SameType i.val j.val ↔ i = j) ∧
    (rows.length = 32 ∧ rows.Nodup) ∧
    (∀ q w, Optimal q w ↔ q = 1292 ∧ w ∈ rows) ∧
    (∀ i j : Fin 5, i < j → Optimal 1292 (paired i.val j.val)) ∧
    (∀ q w, Optimal q w → total w = 5168) := by
  refine ⟨simple, types, distinct, classify, ?_, ?_⟩
  · intro i j hij
    have h := atIndex (atIndex pairs (i := i.val) (by omega)) (i := j.val) (by omega)
    exact (classify _ _).mpr ⟨rfl, of_decide_eq_true h hij⟩
  · intro q w h
    have hw := ((classify q w).mp h).2
    exact (of_decide_eq_true (List.all_eq_true.mp rowData w hw)).2.2.2

#print axioms result
end Voting
