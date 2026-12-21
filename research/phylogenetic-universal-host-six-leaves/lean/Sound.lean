import Verify
namespace Six

def expand (s a : Nat) :=
  (if a.testBit 0 then plane 18 6 s else 0) |||
  (if a.testBit 1 then plane 18 6 (s+1) else 0) |||
  (if a.testBit 2 then plane 18 6 (s+2) else 0)

def matchesAt (t s : Nat) := (List.range 8).all fun a => get t a == expand s a

theorem mask0 : matchesAt table0 0 = true := by decide +kernel
theorem mask3 : matchesAt table3 3 = true := by decide +kernel
theorem mask6 : matchesAt table6 6 = true := by decide +kernel
theorem mask9 : matchesAt table9 9 = true := by decide +kernel
theorem mask12 : matchesAt table12 12 = true := by decide +kernel
theorem mask15 : matchesAt table15 15 = true := by decide +kernel

def Meets (x p : Nat) := ∃ j < 18, x.testBit j = true ∧ p.testBit j = true

theorem part_sound {t s x i p : Nat}
    (eq : ∀ j < 18, (plane 18 6 j).testBit i = x.testBit j)
    (ok : matchesAt t s = true) (le : s ≤ 15)
    (h : (get t (p >>> s)).testBit i = true) : Meets x p := by
  let a := (p >>> s) % 2^3
  have hlt : a < 8 := Nat.mod_lt _ (by decide : 0 < 2^3)
  have he : get t a = expand s a :=
    beq_iff_eq.mp (List.all_eq_true.mp ok a (List.mem_range.mpr hlt))
  have ha : get t (p >>> s) = get t a := by
    have e (z : Nat) : z &&& 7 = z % 2^3 := Nat.and_two_pow_sub_one_eq_mod z 3
    simp only [get, e, a, Nat.mod_mod]
  rw [ha, he] at h
  have aux (j : Nat) (hj : j < 3)
      (m : (if a.testBit j then plane 18 6 (s+j) else 0).testBit i = true) : Meets x p := by
    by_cases hz : a.testBit j = true
    · refine ⟨s+j, by omega, ?_, ?_⟩
      · simpa [hz, eq _ (show s+j < 18 by omega)] using m
      · simpa only [a, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight] using hz
    · simp [hz] at m
  simp only [expand, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact aux 0 (by decide) h
  · exact aux 1 (by decide) h
  · exact aux 2 (by decide) h

theorem hit_sound {x i p : Nat}
    (eq : ∀ j < 18, (plane 18 6 j).testBit i = x.testBit j)
    (h : (hit p).testBit i = true) : Meets x p := by
  by_cases hz : p = 0
  · simp [hit,hz] at h
  simp only [hit, beq_iff_eq, if_neg hz, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact part_sound eq mask0 (by decide) h
  · exact part_sound eq mask3 (by decide) h
  · exact part_sound eq mask6 (by decide) h
  · exact part_sound eq mask9 (by decide) h
  · exact part_sound eq mask12 (by decide) h
  · exact part_sound eq mask15 (by decide) h

theorem union_extract {α} {f : α → Nat} {l : List α} {i : Nat}
    (h : (union f l).testBit i = true) : ∃ a ∈ l, (f a).testBit i = true := by
  induction l with
  | nil => simp [union] at h
  | cons a l ih =>
    simp only [union, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a, by simp, h⟩
    obtain ⟨b,hb,hb'⟩ := ih h
    exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

def Broken (x : Nat) (t u : Tree) : Prop :=
  ∃ a ∈ sides t, ∃ b ∈ sides u,
    Meets x (a &&& b) ∧ Meets x (a &&& outside b) ∧
    Meets x (outside a &&& b) ∧ Meets x (outside a &&& outside b)

set_option exponentiation.threshold 20000 in
theorem sound {t u : Tree} (g : good t u = true) :
    valid t = true ∧ valid u = true ∧ ∀ x, pc 18 x = 6 → Broken x t u := by
  simp only [good, Bool.and_eq_true, beq_iff_eq] at g
  refine ⟨g.1.1,g.1.2,?_⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := address _ _ _ hx
  have w : width 18 6 = 18564 := by decide +kernel
  have h : (cover t u).testBit i = true := by
    rw [g.2]; exact (Nat.testBit_two_pow_sub_one 18564 i).trans (decide_eq_true (w ▸ hi))
  obtain ⟨a,ha,h'⟩ := union_extract h
  obtain ⟨b,hb,h''⟩ := union_extract h'
  simp only [across,mixed,Nat.testBit_and,Bool.and_eq_true] at h''
  exact ⟨a,ha,b,hb,hit_sound he h''.1.1,hit_sound he h''.1.2,
    hit_sound he h''.2.1,hit_sound he h''.2.2⟩

end Six
