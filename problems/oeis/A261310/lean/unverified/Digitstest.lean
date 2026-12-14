import Lift
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def mark : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::l, c => 2*mark l c + if p ∣ c then 0 else 1

def silent (l : List ℕ) (r : ℕ) := ∀ q ∈ l, q ∣ r-1

def covered : List ℕ → ℕ → Prop
  | [], _ => False
  | p::l, r => covered l r ∨ (silent l r ∧ 1 < p ∧ p ∣ r)

theorem mark_lt (l : List ℕ) (c : ℕ) : mark l c < 2^l.length := by
  induction l with
  | nil => simp [mark]
  | cons p l ih =>
    rw [mark,List.length_cons,pow_succ]; split <;> omega

theorem silent.eq {l : List ℕ} {r c : ℕ} (h : silent l r) :
    mark l c = mark l (c+10*(r-1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hd := dvd_mul_of_dvd_right (h p (by simp)) 10
    have hv := ih (fun q hq => h q (by simp [hq]))
    rw [mark,mark,hv]; simp only [← Nat.dvd_add_iff_left hd]

theorem covered.lt {l : List ℕ} {r c : ℕ} (h : covered l r)
    (hr : 0 < r) (hd : r ∣ c+10*(r-1)) (hp : r.Coprime 10) :
    mark l (c+10*(r-1)) < mark l c := by
  induction l with
  | nil => exact False.elim h
  | cons p l ih =>
    rw [covered] at h
    rw [mark,mark]
    rcases h with h|⟨hs,hp',hv⟩
    · specialize ih h
      split_ifs <;> omega
    · have hl := hv.trans hd
      have hn : ¬p ∣ c := by
        intro hpc
        have hh := dvd_add hpc (dvd_mul_of_dvd_right hv 10)
        rw [show c+10*r=c+10*(r-1)+10 by omega, ← Nat.dvd_add_iff_right hl] at hh
        have := Nat.eq_one_of_dvd_coprimes hp hv hh
        omega
      rw [hs.eq (c:=c), if_pos hl, if_neg hn]
      omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem digit_step {i : ℕ} (hi : b < i) (hi' : i < n) (l : List ℕ) :
    (covered l (g i) → mark l (C i) < mark l (C (i+1))) ∧
    (silent l (g i) → mark l (C i) = mark l (C (i+1))) := by
  have hs := h.advance hi hi'
  have hg := h.pos_g hi hi'
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd : g i ∣ X i := Nat.gcd_dvd_right _ _
  have hv : g i ∣ C i := dvd_add hd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have he : C i = C (i+1)+10*(g i-1) := by unfold C X; omega
  rw [he] at hv ⊢
  exact ⟨fun hf => hf.lt hg hv (hx.of_dvd_left hd),fun hf => hf.eq.symm⟩

theorem through_marks {l : List ℕ} {j : ℕ}
    (hf : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)))
    {t : ℕ} (ht : b < t) (ht' : t ≤ n) :
    K b t ≤ mark l (C t) + if j < t then 1 else 0 := by
  induction t, ht using Nat.le_induction with
  | base => simp [K]
  | succ i hi ih =>
    specialize ih (by omega)
    have hc := h.digit_step hi ht' l
    have hj := jmono hi
    have hg := h.pos_g hi ht'
    by_cases hgi : 1 < g i
    · rw [K,J.eq_2 i,if_pos hgi]
      unfold K at ih
      rcases hf i (mem_events.mpr ⟨⟨hi,ht'⟩,hgi⟩) with hv|⟨rfl,hv⟩
      · have := hc.1 hv; split_ifs at * <;> omega
      · rw [hc.2 hv] at ih
        split_ifs at * <;> omega
    · have hs : silent l (g i) := fun q _ => by rw [show g i=1 by omega]; simp
      rw [hc.2 hs] at ih
      rw [K,J.eq_2 i,if_neg hgi]
      unfold K at ih
      split_ifs at * <;> omega


theorem marks {l : List ℕ} (hf : ∀ i ∈ events b n, covered l (g i)) :
    K b n < 2^l.length := by
  have hs := h.through_marks (l:=l) (j:=n) (fun i hi => .inl (hf i hi)) h.lt le_rfl
  simpa using lt_of_le_of_lt (show K b n ≤ mark l (C n) by simpa using hs) (mark_lt l _)

theorem marks_last {l : List ℕ} {p : ℕ} (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hp : T b n < p) : K b n ≤ 2^l.length := by
  by_cases hu : ∀ i ∈ events b n, covered l (g i)
  · exact (h.marks hu).le
  push Not at hu
  obtain ⟨j,hj,hj'⟩ := hu
  have hv := hf j hj
  rw [covered] at hv
  have hh := (hv.resolve_left hj').2.2
  have ha : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)) := by
    intro i hi
    have hs := hf i hi
    rw [covered] at hs
    rcases hs with hv|⟨ht,_,hd⟩
    · exact .inl hv
    right
    refine ⟨?_,ht⟩
    rw [mem_events] at hi hj
    unfold T at hp
    rcases lt_trichotomy i j with h1|h1|h1
    · have := spacing_dvd hd hh h1; omega
    · exact h1
    · have := spacing_dvd hh hd h1; omega
  have := h.through_marks ha h.lt le_rfl
  have := mark_lt l (C n)
  split_ifs at * <;> omega
end Cycle
end ZeroSpacing

#check Nat.dvd_add_iff_left
#check Nat.dvd_add_iff_right
#check ZeroSpacing.Cycle.decrease
