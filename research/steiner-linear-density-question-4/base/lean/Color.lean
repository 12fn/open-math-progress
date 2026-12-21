
/-! ## Developing in one residue class modulo three -/
namespace Cyclic
variable {v k : ℕ}

/-- Start of the shorter arc, reduced modulo three. -/
def tag (p q : Fin v) : ℕ := if steps p q < steps q p then p.val%3 else q.val%3

lemma tag_lt (p q : Fin v) : tag p q < 3 := by unfold tag; split <;> omega

lemma tag_symm (odd : v%2=1) (p q : Fin v) (h : p ≠ q) :
    tag p q = tag q p := by
  have := diff p q h
  unfold tag
  split_ifs <;> omega

abbrev KW := ℕ → ℕ → ℤ

def khit (p q : Fin v) : KW :=
  fun d i => if tag p q = i then hit (dist p q) d else 0

def CP (v k : ℕ) (F : KW → ℤ) : Prop :=
  ∃ S : Set (Set (Fin v)),
    (∀ b ∈ S, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x,y,z} ∧
      k ≤ dist x z) ∧
    ∀ p q : Fin v, p ≠ q →
      Counts (F (khit p q)) (fun b => b ∈ S ∧ p ∈ b ∧ q ∈ b)

theorem CP.plus {F G : KW → ℤ} (f : CP v k F) (g : CP v k G) :
    CP v k (fun w => F w + G w) := by
  obtain ⟨S,hs,cs⟩ := f
  obtain ⟨T,ht,ct⟩ := g
  refine ⟨S ∪ T,?_,?_⟩
  · rintro b (h | h)
    · exact hs b h
    · exact ht b h
  intro p q hp
  have e : (fun b => b ∈ S ∪ T ∧ p ∈ b ∧ q ∈ b) =
      fun b => (b ∈ S ∧ p ∈ b ∧ q ∈ b) ∨ (b ∈ T ∧ p ∈ b ∧ q ∈ b) := by
    funext b
    simp only [Set.mem_union, or_and_right]
  rw [e]
  exact (cs p q hp).plus (ct p q hp)

theorem CP.forget {F : KW → ℤ} {G : Inventory} (f : CP v k F)
    (h : ∀ w, F w = G (fun i => w i 0 + w i 1 + w i 2)) : Pack v k G := by
  obtain ⟨S,hs,cs⟩ := f
  refine ⟨S,hs,?_⟩
  intro p q hp
  have a := cs p q hp
  have e : (fun i => khit p q i 0 + khit p q i 1 + khit p q i 2) = hit (dist p q) := by
    funext i
    have := tag_lt p q
    have e : tag p q = 0 ∨ tag p q = 1 ∨ tag p q = 2 := by omega
    rcases e with e|e|e <;> simp [khit,e]
  rw [h,e] at a
  exact a

section
variable [NeZero v]

lemma tag_shift (dvd : v%3=0) (a b t : Fin v) :
    tag (t+a) (t+b) = (t.val%3 + tag a b)%3 := by
  have mod3 (x : Fin v) : (t+x).val%3 = (t.val%3 + x.val%3)%3 := by
    rw [Fin.val_add, ← Nat.add_mod]
    by_cases h : t.val+x.val<v
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (show v ≤ t.val+x.val by omega), Nat.mod_eq_of_lt (by omega : t.val+x.val-v<v)]
    omega
  simp only [tag,shift]
  split <;> exact mod3 _

lemma cedge (odd : v%2=1) (dvd : v%3=0) (p q a b : Fin v) (hp : p ≠ q)
    (i : ℕ) (hi : i<3) (F : Fin v → Set (Fin v)) :
    Counts (khit p q (dist a b) ((i+tag a b)%3))
      (fun B => ∃ t, t.val%3=i ∧ B=F t ∧ Matches p q a b t) := by
  have match_iff (t) (ht : Matches p q a b t) :
      tag p q = (i+tag a b)%3 ↔ t.val%3=i := by
    have e : tag p q = (t.val%3+tag a b)%3 := by
      rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact tag_shift dvd _ _ _
      · rw [tag_symm odd _ _ hp, tag_shift dvd]
    rw [e]
    omega
  unfold khit
  split
  · rename_i h
    have e : (fun B => ∃ t, t.val%3=i ∧ B=F t ∧ Matches p q a b t) =
        (fun B => ∃ t, B=F t ∧ Matches p q a b t) := by
      funext B
      apply propext
      constructor
      · rintro ⟨t,_,g⟩; exact ⟨t,g⟩
      · rintro ⟨t,g,w⟩; exact ⟨t,(match_iff t w).mp h,g,w⟩
    rw [e]
    exact edge odd p q a b hp F
  · rename_i h
    constructor
    · exact le_rfl
    · omega
    · rintro B ⟨t,ht,_,w⟩
      exact False.elim (h ((match_iff t w).mpr ht))
    · omega
end

set_option maxHeartbeats 1200000 in
theorem CP.row {x y z i j l : ℕ} (odd : v%2=1) (dvd : v%3=0)
    (hx : 0<x ∧ 2*x<v) (hy : 0<y ∧ 2*y<v)
    (az : min (x+y) (v-(x+y)) = z) (hz : k ≤ z)
    (hi : i<3) (hj : (i+x)%3=j) (hl : (if x+y=z then i else (i+x+y)%3)=l) :
    CP v k (fun w => w x i + w y j + w z l) := by
  let : NeZero v := ⟨by omega⟩
  let a : Fin v := 0
  let b : Fin v := ⟨x,by omega⟩
  let c : Fin v := ⟨x+y,by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = x := rfl
  have vc : c.val = x+y := rfl
  have ab : dist a b = x := by unfold dist; rw [steps_cases, va,vb,if_pos (by omega)]; omega
  have bc : dist b c = y := by unfold dist; rw [steps_cases, vb,vc,if_pos (by omega)]; omega
  have ac : dist a c = z := by unfold dist; rw [steps_cases, va,vc,if_pos (by omega)]; omega
  have tab : (i+tag a b)%3=i := by
    simp only [tag,steps_cases,va,vb]
    split_ifs <;> omega
  have tbc : (i+tag b c)%3=j := by
    simp only [tag,steps_cases,vb,vc]
    split_ifs <;> omega
  have tac : (i+tag a c)%3=l := by
    simp only [tag,steps_cases,va,vc]
    split_ifs at hl ⊢ <;> omega
  let F (t : Fin v) : Set (Fin v) := {t+a,t+b,t+c}
  let S := {B | ∃ t : Fin v, t.val%3=i ∧ B=F t}
  refine ⟨S,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    refine ⟨t+a,t+b,t+c,?_,?_,?_,rfl,?_⟩
    · exact fun h => (show a ≠ b by omega) (add_left_cancel h)
    · exact fun h => (show b ≠ c by omega) (add_left_cancel h)
    · exact fun h => (show c ≠ a by omega) (add_left_cancel h)
    · unfold dist; rw [shift]; change k ≤ dist a c; rwa [ac]
  intro p q hp
  have proof := ((cedge odd dvd p q a b hp i hi F).plus
    (cedge odd dvd p q b c hp i hi F)).plus (cedge odd dvd p q a c hp i hi F)
  rw [ab,bc,ac,tab,tbc,tac] at proof
  let W (a b : Fin v) (B : Set (Fin v)) :=
    ∃ t : Fin v, t.val%3=i ∧ B=F t ∧ Matches p q a b t
  have e : (fun B => B ∈ S ∧ p ∈ B ∧ q ∈ B) =
      (fun B => (W a b B ∨ W b c B) ∨ W a c B) := by
    funext B
    apply propext
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp',hq'⟩
      suffices (Matches p q a b t ∨ Matches p q b c t) ∨ Matches p q a c t by
        rcases this with (h|h)|h
        · exact Or.inl (Or.inl ⟨t,ht,rfl,h⟩)
        · exact Or.inl (Or.inr ⟨t,ht,rfl,h⟩)
        · exact Or.inr ⟨t,ht,rfl,h⟩
      simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] at hp' hq'
      unfold Matches
      grind
    · rintro ((⟨t,ht,rfl,h⟩|⟨t,ht,rfl,h⟩)|⟨t,ht,rfl,h⟩) <;>
        refine ⟨⟨t,ht,rfl⟩,?_⟩ <;> simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] <;>
        unfold Matches at h <;> grind
  rw [e]
  exact proof
end Cyclic
