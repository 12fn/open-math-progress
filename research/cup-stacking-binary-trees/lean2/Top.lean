import Credit
namespace Cup.Large
open Multiset Finsupp

def cut (m : ℕ) (b : Config) : Config := fun p => if p.length + 3 < m then 0 else b p

def Bounded (m : ℕ) (a : Config) : Prop := ∀ p, m < p.length → a p = 0

lemma smaller {h a l} (r : Reach (h+l) (stem l (init h)) (below l a)) :
    Bounded h a := by
  intro p h
  simpa only [below_get] using r.zero_stays (line l++p) (by rw [stem_get];simp [init,not_le.mpr h])

lemma total_more {h a} (hb : Bounded h a) (m : ℕ) (hm : h ≤ m) : total m a = total h a := by
  induction h generalizing a m with
  | zero => exact total_rootOnly m a (fun p hp => hb p (List.length_pos_iff.mpr hp))
  | succ h ih =>
    cases m with
    | zero => omega
    | succ m =>
      have aux (s : Bool) := ih (a := fun p => a (s::p))
        (fun p hp => hb _ (by simpa using hp)) m (by omega)
      simp only [total,aux false,aux true]

lemma total_stem (m l : ℕ) (a : Config) :
    total (m+l) (stem l a) = total m a + l ∧ total (m+l) (below l a) = total m a := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    have hs (r : ℕ) (c : Config) : total (m+l+1) (glue r c 0) = r+total (m+l) c := by
      change r + total (m+l) c + total (m+l) 0 = _
      rw [total_zero _ 0 (fun _ => rfl),add_zero]
    simp only [show m+(l+1)=m+l+1 by omega,stem,below,hs,ih.1,ih.2]
    omega

lemma upper_mass {h a l} (r : Reach (h+l) (stem l (init h)) (below l a)) {m : ℕ} (hm : h ≤ m) :
    total m a = 2^(h+1)-1 + l := by
  have e := r.total
  rw [(total_stem _ _ _).1,(total_stem _ _ _).2,total_init] at e
  rw [total_more (smaller r) _ hm,e]

lemma cut_split {m b} (hm : 4 ≤ m) (h : ∀ p : V, p.length + 3 < m → b p = 1) :
    b = init (m-4) + cut m b := by
  funext p
  by_cases hp : p.length + 3 < m
  · simp [init,cut,hp,h p hp,show p.length ≤ m-4 by omega]
  · simp [init,cut,hp,show ¬ p.length ≤ m-4 by omega]

lemma cut_sub (m : ℕ) (b : Config) (d : Bool) :
    (fun p => cut (m+1) b (d::p)) = cut m (fun p => b (d::p)) := by
  funext p; simp only [cut,List.length_cons];split_ifs <;> omega

/-- Turn the upper export into a multiset of packets. Heights are those
in the full half, including the four layers underneath. -/
lemma pop_supply (m K W : ℕ) (hm : m ≤ K) (hw : m < W) (a : Config)
    (h : ∀ p, a p ≠ 0 → a p + (m-p.length) = W ∧ p.length + 3 < m) :
    ∃ p : Multiset ℕ, (∀ b, pop K m (a+cut m b) = pop 3 m b + supply W p) ∧
      p.sum = total m a ∧ ∀ x ∈ p, 0 < x ∧ x ≤ W := by
  induction m generalizing a with
  | zero =>
    have ha : a [] = 0 := by by_contra hn; have := h [] hn; simp at this
    exact ⟨0,by simp [pop,cut,ha],by simp [total,ha],by simp⟩
  | succ m ih =>
    have sub (d : Bool) := ih (by omega) (by omega) (fun p => a (d::p))
      (by
        intro p hp
        have e := h (d::p) hp
        simp at e
        constructor <;> omega)
    obtain ⟨u,eu,su,hu⟩ := sub false
    obtain ⟨v,ev,sv,hv⟩ := sub true
    let z : Multiset ℕ := if a [] = 0 then 0 else {a []}
    have sz : z.sum = a [] := by unfold z; split <;> simp_all only [sum_zero,sum_singleton]
    have hz : ∀ x ∈ z, 0 < x ∧ x ≤ W := by
      unfold z;split
      · simp
      · rename_i hn; have := h [] hn; simp; omega
    have ez (b : Config) : obj ((a+cut (m+1) b) []) (m+1) =
        (if m+1 ≤ 3 then obj (b []) (m+1) else 0) + supply W z := by
      by_cases hn : a [] = 0
      · rw [show z=0 by simp [z,hn], supply_nil,add_zero]; by_cases j : m+1 ≤ 3
        · simp [hn,cut,j,not_lt.mpr j]
        · simp [hn,cut,j,lt_of_not_ge j,obj]
      · obtain ⟨e,f⟩ := h [] hn
        simp only [List.length_nil,tsub_zero,zero_add] at e f
        have ee : z = a [] ::ₘ 0 := by simp [z,hn]
        rw [ee,supply_cons];simp [cut,not_le.mpr f,f,obj,hn,show W-a []=m+1 by omega]
    refine ⟨z+u+v,?_,?_,?_⟩
    · intro b
      have cutd (d : Bool) : (fun p => (a+cut (m+1) b) (d::p)) =
          (fun p => a (d::p)) + cut m (fun p => b (d::p)) := by
        funext p; simp only [Pi.add_apply]; rw [← cut_sub]
      rw [pop,pop,if_pos hm,ez,cutd,cutd,eu,ev,supply_add,supply_add]
      abel
    · rw [Multiset.sum_add,Multiset.sum_add,sz,su,sv,total]
    · intro x hx; simp only [mem_add] at hx; exact hx.elim (fun f => f.elim (hz x) (hu x)) (hv x)

end Cup.Large
