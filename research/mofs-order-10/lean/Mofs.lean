import Mathlib.Data.Fintype.Card

namespace MOFS

abbrev Ix := Fin 10
abbrev Square := Ix → Ix → Bool

def sum10 (f : Ix → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

def Balanced (x : Square) : Prop :=
  ∀ i : Ix, (sum10 fun j => (x i j).toNat) = 5 ∧
            (sum10 fun j => (x j i).toNat) = 5

def occurrences (x y : Square) (u v : Bool) : Nat :=
  sum10 fun i => sum10 fun j => ((x i j == u) && (y i j == v)).toNat

def Orthogonal (x y : Square) : Prop :=
  occurrences x y false false = 25 ∧ occurrences x y false true = 25 ∧
  occurrences x y true false = 25 ∧ occurrences x y true true = 25

def Family {k : Nat} (s : Fin k → Square) : Prop :=
  (∀ i, Balanced (s i)) ∧ (∀ i j, i ≠ j → Orthogonal (s i) (s j))

def decode (n : Nat) : Square :=
  fun i j => n.testBit (10*i.val + j.val)

def codes : Nat → Nat
  | 0 => 427317288497454249448965842772
  | 1 => 405023500468654731424980349350
  | 2 => 272480441896734681448233506034
  | 3 => 151702989597366841584194544300
  | 4 => 740650393082889613223173853073
  | 5 => 727045147796927213683148560995
  | 6 => 212409846891122168908066101138
  | 7 => 823651038405445461283217156517
  | 8 => 187039030822955816676702798696
  | 9 => 424402265939726614443775659249
  | 10 => 392284476045887243065209096519
  | 11 => 836417427117747458983535775096
  | 12 => 1015352430880876422117817203258
  | 13 => 388130254404709224413922018531
  | 14 => 493594777547504982430629091203
  | 15 => 73873326772731220675907754381
  | 16 => 604152602205037861273897573029
  | 17 => 442151839992984515742171687633
  | 18 => 39167314168990352668996512609
  | 19 => 281358863510884888645398720843
  | 20 => 196005098988986169484446148293
  | 21 => 670004534409394638055066459104
  | 22 => 801238976066719721034443303628
  | 23 => 570137732483963221216048677465
  | 24 => 559170148058548106225701544109
  | 25 => 135910831401551530491069517197
  | 26 => 530347360214120064513335454291
  | 27 => 768278572760979191782050654606
  | 28 => 1042441237564626019496743837140
  | 29 => 691934310458786590286415488241
  | 30 => 1131927394796736484665042292815
  | 31 => 1154124714768666674945462832996
  | 32 => 883593707415801316669171857750
  | 33 => 745459081915943237251630866711
  | 34 => 700883610877648039504531568073
  | 35 => 410463433401920828217710099832
  | 36 => 429116971182423657827554708386
  | 37 => 216339052592790130204158412092
  | 38 => 389266456850739790083398668746
  | _ => 0

def witness (i : Fin 39) : Square := decode (codes i.val)

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem verified : Family witness := by
  unfold Family Balanced Orthogonal
  decide +kernel

theorem result : ∃ s : Fin 39 → Square, Family s := ⟨witness, verified⟩

#print axioms result

-- The ordered labels really index 39 distinct squares.
theorem distinct : Function.Injective witness := by
  intro i j e
  by_contra ne
  have h := (verified.2 i j ne).2.1
  rw [e] at h
  simp [occurrences, sum10] at h

theorem asSet : ∃ S : Finset Square, S.card = 39 ∧
    (∀ x ∈ S, Balanced x) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Orthogonal x y) := by
  classical
  refine ⟨Finset.univ.image witness, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ distinct]
    decide
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact verified.1 i
  · intro x hx y hy ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact verified.2 i j (fun h => ne (congrArg witness h))

#print axioms asSet
end MOFS
