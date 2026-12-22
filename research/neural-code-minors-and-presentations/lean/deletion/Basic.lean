import Mathlib.Data.Nat.Bitwise

/- A word is its bit mask. Bit i-1 denotes neuron i. -/
namespace Jeffs
abbrev Code := List Nat
abbrev Trace := List (Nat × Nat)

def sub (a b : Nat) : Bool := a &&& b == a
def has (c : Code) (a : Nat) := c.any (sub a)
def delta (n : Nat) (c : Code) := (List.range (2^n)).filter (has c)
def onGround (n : Nat) (c : Code) := c.all (· < 2^n)
def link (d : Code) (a : Nat) := (d.filter (sub a)).map (· ^^^ a)
def gaps (n : Nat) (c : Code) := (delta n c).filter (!c.contains ·)

theorem mem_delta {n : Nat} {c : Code} (h : onGround n c = true) (a : Nat) :
    a ∈ delta n c ↔ ∃ w ∈ c, a &&& w = a := by
  simp only [delta, List.mem_filter, List.mem_range, has, List.any_eq_true, sub, beq_iff_eq]
  refine and_iff_right_of_imp ?_
  rintro ⟨w, hw, e⟩
  have hl : a ≤ w := e ▸ (Nat.and_le_right (n := a) (m := w))
  exact lt_of_le_of_lt hl (of_decide_eq_true (List.all_eq_true.mp h w hw))

def above (d : Code) (a : Nat) := (d.filter fun t => sub a t && t != a).eraseDups
def rest (d : Code) (a b : Nat) := d.filter fun t => t != a && t != b
def vertex (d : Code) : Bool :=
  d.contains 0 && match (d.filter (· != 0)).eraseDups with
    | [x] => x &&& (x-1) == 0
    | _ => false

inductive Collapses : Code → Prop where
  | point {d} (h : vertex d = true) : Collapses d
  | step {d a b} (hne : a ≠ 0) (hm : a ∈ d) (hu : above d a = [b])
      (next : Collapses (rest d a b)) : Collapses d

def Great (n : Nat) (c : Code) : Prop :=
  ∀ a ∈ gaps n c, Collapses (link (delta n c) a)

def replay (d : Code) : Trace → Bool
  | [] => vertex d
  | (a,b)::t => a != 0 && d.contains a && above d a == [b] && replay (rest d a b) t

theorem sound {d : Code} {t : Trace} (h : replay d t = true) : Collapses d := by
  induction t generalizing d with
  | nil => exact .point h
  | cons p _ ih =>
    obtain ⟨a,b⟩ := p
    simp only [replay, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, beq_iff_eq] at h
    exact .step h.1.1.1 h.1.1.2 h.1.2 (ih h.2)

def stuck (d : Code) := !vertex d && d.all fun a => (above d a).length != 1

theorem blocked {d : Code} (h : stuck d = true) : ¬Collapses d := by
  simp only [stuck, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at h
  intro hc
  cases hc with
  | point e => simp [e] at h
  | step _ hm hu _ =>
    have bad := h.2 _ hm
    simp [hu] at bad

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def tri : Code := [21, 22, 26, 11, 13, 140, 131, 193, 67, 70, 100, 37, 49, 56, 168, 224, 134]
def tet : Code := [323, 387, 449]
def kTrace : Trace := [(67, 323), (321, 449), (385, 387), (65, 193), (129, 131), (257, 259), (3, 11), (9, 13), (12, 140), (132, 134), (130, 386), (10, 26), (384, 448), (136, 168), (160, 224), (24, 56), (8, 40), (48, 49), (258, 322), (17, 21), (256, 320), (128, 192), (66, 70), (96, 100), (20, 22), (64, 68), (33, 37), (1, 5), (16, 18), (2, 6), (4, 36)]
def lTrace : Trace := [(130, 131), (66, 67), (192, 193), (64, 65), (2, 3), (1, 129)]
def bTrace : Trace := [(67, 323), (131, 387), (304, 305), (276, 277), (292, 293), (193, 449), (288, 289), (259, 267), (65, 321), (268, 269), (272, 273), (260, 261), (129, 385), (257, 265), (264, 266), (3, 11), (9, 13), (10, 26), (24, 56), (18, 22), (20, 21), (5, 37), (48, 49), (16, 17), (36, 100), (12, 140), (1, 33), (136, 168), (160, 224), (132, 134), (68, 70), (66, 322), (4, 6), (192, 448), (130, 386), (128, 384), (2, 258), (256, 320), (64, 96), (32, 40)]
def mark (c : Code) : Code := 0 :: c.map (· ||| 512)
def drop9 (w : Nat) := w &&& 767
def twin (w : Nat) := if sub 1 w then w ||| 256 else w

def Onto (c d : Code) (f : Nat → Nat) : Prop :=
  ∀ y, y ∈ d ↔ ∃ w ∈ c, f w = y

def Morphism (c d : Code) (f : Nat → Nat) : Prop :=
  (∀ w ∈ c, f w ∈ d) ∧
  ∀ a : Nat, (∀ w ∈ c, sub a (f w) = false) ∨
    ∃ b : Nat, ∀ w ∈ c, sub a (f w) = sub b w

theorem drop_morphism {c d : Code} (h : Onto c d drop9) : Morphism c d drop9 := by
  refine ⟨fun w hw => (h _).mpr ⟨w,hw,rfl⟩, fun a => ?_⟩
  by_cases ha : a &&& 767 = a
  · right
    refine ⟨a, fun w _ => ?_⟩
    unfold sub drop9
    rw [Nat.and_comm w, ← Nat.and_assoc, ha]
  · left
    intro w _
    simp only [sub, drop9, beq_eq_false_iff_ne]
    intro he
    apply ha
    calc
      a &&& 767 = (a &&& (w &&& 767)) &&& 767 := congrArg (· &&& 767) he.symm
      _ = a := by rw [Nat.and_assoc, Nat.and_assoc, Nat.and_self, he]

theorem onto_of_image {c d : Code} {f : Nat → Nat} (h : (c.map f).eraseDups = d) :
    Onto c d f := by
  intro y
  rw [← h, List.mem_eraseDups, List.mem_map]

def coneTrace (p : Nat) (l : Code) : Trace :=
  (l.reverse.filter fun t => t != 0 && !sub p t).map fun t => (t,t ||| p)

def certK (a : Nat) (_ : Code) := if a = 0 then kTrace else lTrace
def certB (a : Nat) (l : Code) :=
  if a = 0 then bTrace else coneTrace (if sub 1 a then 256 else 1) l
def marked (cert : Nat → Code → Trace) (a : Nat) (l : Code) :=
  if sub 512 a then cert (a ^^^ 512) l else coneTrace 512 l

def Loss (n k : Nat) (c d : Code) : Prop :=
  onGround n c = true ∧ onGround k d = true ∧
  (∀ w ∈ d, sub 256 w = false) ∧
  Morphism c d drop9 ∧ Onto c d drop9 ∧ c.length > d.length ∧
  c.Nodup ∧ d.Nodup ∧ Great n c ∧ ¬ Great k d


def invTrunk (a : Nat) : Nat := if sub 256 a then (drop9 a) ||| 1 else a
def isoCheck (c d : Code) : Bool :=
  onGround 10 d &&
  (c.map twin == d) && (d.map drop9 == c) &&
  c.all (fun w => drop9 (twin w) == w) &&
  d.all (fun w => twin (drop9 w) == w) &&
  (List.range 1024).all (fun a => c.all fun w => sub a (twin w) == sub (invTrunk a) w)

def Iso (c d : Code) : Prop :=
  Morphism c d twin ∧ Morphism d c drop9 ∧
  (∀ w ∈ c, drop9 (twin w) = w) ∧ (∀ w ∈ d, twin (drop9 w) = w)

theorem iso_of_check {c d : Code} (h : isoCheck c d = true) : Iso c d := by
  simp only [isoCheck, onGround, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hg, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have f : ∀ w ∈ c, twin w ∈ d := by
    rw [← h1]
    exact fun w hw => List.mem_map_of_mem hw
  have g : Onto d c drop9 := by
    intro y
    rw [← h2, List.mem_map]
  refine ⟨⟨f, ?_⟩, drop_morphism g, h3, h4⟩
  intro a
  by_cases ha : a < 1024
  · exact Or.inr ⟨invTrunk a, h5 a ha⟩
  left
  intro w hw
  simp only [sub, beq_eq_false_iff_ne]
  intro he
  have hlt := Nat.and_lt_two_pow a (hg _ (f w hw))
  rw [he] at hlt
  exact ha hlt


theorem check {n : Nat} {c d : Code} {cert : Nat → Code → Trace}
    (hd : delta n c = d)
    (h : ((d.filter (!c.contains ·)).all fun a => replay (link d a) (cert a (link d a))) = true) :
    Great n c := by
  unfold Great gaps
  rw [hd]
  exact fun a ha => sound (List.all_eq_true.mp h a ha)

theorem fails {n : Nat} {c d : Code} {a : Nat}
    (hd : delta n c = d) (h : (d.filter (!c.contains ·)).contains a && stuck (link d a)) :
    ¬Great n c := by
  unfold Great gaps
  rw [hd]
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact fun g => blocked h.2 (g a h.1)

theorem omits {d : Code} (h : d.all (fun w => !sub 256 w) = true) :
    ∀ w ∈ d, sub 256 w = false := by
  simpa only [List.all_eq_true, Bool.not_eq_true'] using h

def part (j : Nat) := (List.range 128).map (· + (128*j))
theorem parts : List.range 1024 = part 0 ++ part 1 ++ part 2 ++ part 3 ++ part 4 ++ part 5 ++ part 6 ++ part 7 := by
  decide +kernel

def source : Code := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100, 128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224, 257, 258, 259, 320, 321, 322, 323, 384, 385, 386, 387, 448, 449]
def target : Code := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 26, 32, 33, 36, 37, 40, 48, 49, 56, 64, 65, 66, 67, 68, 70, 96, 100, 128, 129, 130, 131, 132, 134, 136, 140, 160, 168, 192, 193, 224]
def copies := target.map twin

end Jeffs
