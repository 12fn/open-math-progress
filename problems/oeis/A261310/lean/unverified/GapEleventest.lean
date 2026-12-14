import OmitPrime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

def shortPair (d : ℕ) := d=0 ∨ d=2 ∨ d=6 ∨ d=8
def smallThree (x : ℕ) := x=3 ∨ x=7 ∨ x=11
def blocked (B : ℕ) := B%11=1 ∨ B%11=4 ∨ B%11=5 ∨ B%11=6 ∨ B%11=7 ∨ B%11=10

theorem pair_distance (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) :
    shortPair (distance l) := by
  have hv := h.two_small hl
  unfold shortPair
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      have ht := hl t (by simp)
      have he := h.different
      rw [distance_cons,distance_cons] at hv ⊢
      omega

theorem single_eleven (h : Word c (11::l)) (hl : ∀ r ∈ l, smallThree r) :
    11 ∉ l := by
  intro hm
  obtain ⟨u,v,rfl,hn⟩ := stride_first hm
  have hd := h.between
  have hp := h.next.split.1.pair_distance (by
    intro r hr
    have hh := hl r (by simp [hr])
    have : r ≠ 11 := by rintro rfl; contradiction
    unfold smallThree at hh;omega)
  rw [distance_cons] at hd
  unfold shortPair at hp;omega

theorem three_distance (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 8 ∨ ∃ x y, shortPair x ∧ shortPair y ∧
      distance l=x+10+y ∧ c%11=(x+10)%11 := by
  by_cases hm : 11∈l
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
    obtain ⟨h₁,h₂⟩ := h.split
    have hv := h₂.single_eleven (fun r hr => hl r (by simp [hr]))
    have hu : 11 ∉ u := by
      intro hi
      obtain ⟨w,x,rfl⟩ := List.append_of_mem hi
      rw [List.append_assoc,List.cons_append] at h hl
      exact h.split.2.single_eleven (fun r hr => hl r (by simp [hr])) (by simp)
    right
    refine ⟨distance u,distance v,h₁.pair_distance ?_,h₂.next.pair_distance ?_,?_,?_⟩
    · intro r hr
      have hh := hl r (by simp [hr])
      have : r ≠ 11 := by rintro rfl;contradiction
      unfold smallThree at hh;omega
    · intro r hr
      have hh := hl r (by simp [hr])
      have : r ≠ 11 := by rintro rfl;contradiction
      unfold smallThree at hh;omega
    · simp [distance,add_assoc]
    cases h₂ with
    | link _ hc hd _ _ => omega
  left
  have := h.two_small (by
    intro r hr
    have hh := hl r hr
    have : r ≠ 11 := by rintro rfl;contradiction
    unfold smallThree at hh;omega)
  omega


theorem three_bound (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 26 := by
  rcases h.three_distance hl with ha|⟨x,y,hx,hy,hd,_⟩
  · omega
  unfold shortPair at hx hy;omega

theorem three_blocked (h : Word c l) (hl : ∀ r ∈ l, smallThree r)
    (hd : 14 ≤ distance l) (hz : z=0 ∨ z+1=distance l) :
    blocked (c+10*z) := by
  rcases h.three_distance hl with ha|⟨x,y,hx,hy,hd',he⟩
  · omega
  unfold shortPair at hx hy
  unfold blocked
  rcases hz with hz|hz
  · omega
  have hh : (c+10*z+y)%11=1 := by omega
  omega

variable {M : ℕ}
def keptLarge (M x : ℕ) := 13 ≤ x ∧ x ∣ M

theorem three_front (hl : ∀ r ∈ l, smallThree r ∨ keptLarge M r) :
    (∀ r ∈ l, smallThree r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, smallThree t) ∧ keptLarge M r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases hl x (by simp) with hx|hx
    · rcases ih (fun t ht => hl t (by simp [ht])) with ha|⟨u,r,v,he,hu,hr⟩
      · left
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hx
        exact ha t ht
      right
      refine ⟨x::u,r,v,by rw [he];rfl,?_,hr⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx
      exact hu t ht
    exact .inr ⟨[],x,l,rfl,by simp,hx⟩

end ZeroSpacing.Word

