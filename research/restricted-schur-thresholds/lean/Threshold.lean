import Mixed
import Case33
import Case34
import Case35
import Case36
import Case44
import Case45
import Case46
import Case47
import Case56
import Case57
import Case58
import Case67
import Case68
import Case69

namespace Schur
variable {l k m s n : ℕ}

def Pass (k l : ℕ) := l ≤ k ∧ (l ≤ 4 ∨ l < k) ∧ ∀ s, 1 ≤ s → s < l → Y k l s ≤ N k l

theorem upper (hl : 3 ≤ l) (p : Pass k l) : Forces false k l (N k l) := by
  obtain ⟨hkl,hd,hy⟩ := p
  by_cases large : 7 ≤ l ∨ 4 ≤ k-l
  · intro c
    by_contra h
    have hm : 1 ≤ k-l := by omega
    have hk : k=l+(k-l) := by omega
    obtain ⟨b,r,s,hc,hred,hb,hr,hs⟩ := start hl c
    by_cases zero : s=0
    · apply pure (b:=b) h hl hk hm
      intro i hi hi'
      by_contra hn
      have hmem : i ∈ pool c (!b) r :=
        inPool.mpr ⟨hi,by omega,by cases b <;> simpa using hn⟩
      have := Finset.card_pos.mpr ⟨_,hmem⟩
      omega
    · exact mixed h hl hk hm large (by omega) hs hr hb hc hred (hy s (by omega) hs)
  · have cases : (l=3 ∧ (k=3 ∨ k=4 ∨ k=5 ∨ k=6)) ∨
        (l=4 ∧ (k=4 ∨ k=5 ∨ k=6 ∨ k=7)) ∨
        (l=5 ∧ (k=6 ∨ k=7 ∨ k=8)) ∨
        (l=6 ∧ (k=7 ∨ k=8 ∨ k=9)) := by omega
    rcases cases with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
    · rcases g with rfl|rfl|rfl|rfl
      · exact case33
      · exact case34
      · exact case35
      · exact case36
    · rcases g with rfl|rfl|rfl|rfl
      · exact case44
      · exact case45
      · exact case46
      · exact case47
    · rcases g with rfl|rfl|rfl
      · exact case56
      · exact case57
      · exact case58
    · rcases g with rfl|rfl|rfl
      · exact case67
      · exact case68
      · exact case69

theorem criterion (hl : 3 ≤ l) (hk : l ≤ k) (b : Bool) :
    Forces b k l (N k l) ↔ Pass k l := by
  constructor
  · intro h
    refine ⟨hk,?_,fun s _ hs => le_of_not_gt (fun g => obstruction hl hk hs g b h)⟩
    by_contra hn
    have he : k=l := by omega
    subst k
    exact diagonal (by omega) b h
  · exact fun p => weaken (upper hl p) b

theorem improves (hk : l ≤ k) (hs : s < l) :
    Y (k+1) l s+N k l+1 ≤ Y k l s+N (k+1) l := by
  have hc : (l-s)*(s+1) ≤ A k l := by
    have eq : s+(l-s)=l := by omega
    have le : s*(l-s) ≤ C l := by
      have hh : C (s+(l-s))=C s+C (l-s)+s*(l-s) := by
        linarith only [twice s,twice (l-s),twice (s+(l-s))]
      rw [eq] at hh
      omega
    unfold A
    rw [mul_add,mul_one,mul_comm (l-s) s]
    omega
  have e : A (k+1) l=A k l+1 := by unfold A; omega
  have n1 : N (k+1) l=N k l+A k l+k+2 := by
    have g := nEq (show l ≤ k+1 by omega)
    rw [e] at g
    linarith only [g,nEq hk]
  unfold Y
  rw [e,n1]
  have f : k+1-l=k-l+1 := by omega
  linarith only [hc,f,Nat.zero_le k]

theorem passLater (p : Pass k l) (h : k ≤ n) : Pass n l := by
  induction n,h using Nat.le_induction with
  | base => exact p
  | succ n h ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    refine ⟨by omega,by omega,fun s hs hs' => ?_⟩
    have := improves h1 hs'
    have := h3 s hs hs'
    omega

theorem eventual (l : ℕ) : ∃ k, Pass k l := by
  have g : ∀ a, ∃ k, l < k ∧ ∀ s, s < a → s < l → Y k l s ≤ N k l := by
    intro a
    induction a with
    | zero => exact ⟨l+1,by omega,fun _ h => by omega⟩
    | succ a ih =>
      obtain ⟨k,hk,h⟩ := ih
      have e : ∀ n, k ≤ n → ∀ s < l, Y n l s + (n-k) + N k l ≤ Y k l s + N n l := by
        intro n hn s hs
        induction n,hn using Nat.le_induction with
        | base => omega
        | succ n hn ih =>
          have := improves (show l ≤ n by omega) hs
          omega
      refine ⟨k+Y k l a,by omega,fun s hs hs' => ?_⟩
      have := e (k+Y k l a) (by omega) s hs'
      rcases Nat.lt_or_eq_of_le (show s ≤ a by omega) with he|he
      · have := h s he hs'; omega
      · subst s; omega
  obtain ⟨k,hk,h⟩ := g l
  exact ⟨k,hk.le,Or.inr hk,fun s _ hs => h s hs hs⟩

open Classical in
noncomputable def K (l : ℕ) := Nat.find (eventual l)

theorem firstPass (k l : ℕ) : Pass k l ↔ K l ≤ k := by
  classical
  exact ⟨fun p => Nat.find_min' (eventual l) p,passLater (Nat.find_spec (eventual l))⟩

def At (b : Bool) (k l n : ℕ) := Forces b k l n ∧ ∀ t < n, ¬ Forces b k l t

theorem mono {b : Bool} (h : Forces b k l n) {t : ℕ} (ht : n ≤ t) :
    Forces b k l t := by
  intro c
  obtain ⟨xs,h1,h2,h3,h4⟩ := h c
  exact ⟨xs,h1,h2,h3.trans ht,h4⟩

theorem answer (hl : 3 ≤ l) (hk : l ≤ k) (b : Bool) :
    At b k l (N k l) ↔ K l ≤ k := by
  rw [← firstPass,← criterion hl hk]
  exact ⟨And.left,fun h => ⟨h,fun _ ht f => baseline hl hk b (mono f (by omega))⟩⟩

theorem firstThreshold (hl : 3 ≤ l) (b : Bool) :
    IsLeast {t : ℕ | l ≤ t ∧ ∀ k ≥ t, At b k l (N k l)} (K l) := by
  have h := ((firstPass (K l) l).mpr le_rfl).1
  exact ⟨⟨h,fun k hk => (answer hl (h.trans hk) b).mpr hk⟩,
    fun t ht => (answer hl ht.1 b).mp (ht.2 t le_rfl)⟩

#print axioms criterion
#print axioms answer
#print axioms firstThreshold
end Schur
