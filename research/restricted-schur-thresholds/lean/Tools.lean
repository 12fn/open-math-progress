import Lower
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Schur
open Finset
variable {k l n x y z u d e q m i : ℕ} {b : Bool} {c : ℕ → Bool}

def Rep (c : ℕ → Bool) (b : Bool) (k l y : ℕ) :=
  ∃ xs : List ℕ, xs.length = k ∧ xs.toFinset.card = l ∧ xs.sum = y ∧
    ∀ x ∈ xs, 0 < x ∧ c x = b

def Step (c : ℕ → Bool) (b : Bool) (n u d : ℕ) :=
  ∀ x, u ≤ x → x+d ≤ n → c x = b → c (x+d) = !b

theorem opposite (h : ¬ Hit false k l n c) (rep : Rep c b k l y)
    (hy : y ≤ n) : c y = !b := by
  obtain ⟨xs,hl,hc,hs,hx⟩ := rep
  by_contra hh
  have : c y = b := by cases b <;> simp_all
  exact h ⟨xs,hl,by simpa,hs ▸ hy,fun x he => by rw [hs,this]; exact hx _ he⟩

theorem mix (r : Step c b n u d) (g : Step c (!b) n u e)
    (hx : u ≤ x) (hy : x+(d+e) ≤ n) : c (x+(d+e)) = c x := by
  by_cases h : c x = b
  · rw [← Nat.add_assoc, g _ (by omega) (by omega) (r x hx (by omega) h), Bool.not_not,h]
  · have hh : c x = !b := by cases b <;> simp_all
    have hv := g x hx (by omega) hh
    rw [Bool.not_not] at hv
    rw [Nat.add_comm d, ← Nat.add_assoc, r _ (by omega) (by omega) hv, hh]

theorem period (r : Step c b n u d) (s : Step c b n u (d+q))
    (g : Step c (!b) n u e) (hx : u ≤ x) (hy : x+q+(d+e) ≤ n) :
    c x = c (x+q) := by
  rw [← mix r g (by omega : u ≤ x+q) hy,
      show x+q+(d+e)=x+(d+q+e) by omega, mix s g hx (by omega)]

theorem pOne (r : Step c b n u d) (s : Step c b n u (d+1))
    (g : Step c (!b) n u e) : n < u+2*d+e := by
  by_contra! hn
  have h : ∀ i ≤ d, c (u+i) = c u := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc,← period r s g (by omega) (by omega),ih (by omega)]
  by_cases hb : c u = b
  · have := r u le_rfl (by omega) hb
    rw [h d le_rfl,hb] at this
    cases b <;> contradiction
  · have hb' : c u = !b := by cases b <;> simp_all
    have ha := g u le_rfl (by omega) hb'
    rw [Bool.not_not] at ha
    have ht := r (u+e) (by omega) (by omega) ha
    rw [show u+e+d=u+d+e by omega,g _ (by omega) (by omega) ((h d le_rfl).trans hb'),
      Bool.not_not] at ht
    cases b <;> contradiction

theorem pTwo (r : Step c b n u d) (s : Step c b n u (d+2))
    (g : Step c (!b) n u e) (he : 2 ∣ e) : n < u+d+e+max d e+1 := by
  by_contra! hn
  have hp : ∀ x, u ≤ x → x+2+(d+e) ≤ n → c x = c (x+2) :=
    fun _ h t => period r s g h t
  have red : ∀ x, u ≤ x → x ≤ u+1 → c x = b := by
    intro x hx hx'
    by_contra hb
    have hb' : c x = !b := by cases b <;> simp_all
    have same : ∀ i, 2*i ≤ e → c (x+2*i) = c x := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.mul_succ,← Nat.add_assoc,← hp _ (by omega) (by omega),ih (by omega)]
    have := g x hx (by omega) hb'
    obtain ⟨i,hi⟩ := he
    rw [hi,same i hi.ge,hb',Bool.not_not] at this
    cases b <;> contradiction
  have all : ∀ x, u ≤ x → x ≤ u+d → c x = b := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx ht
      by_cases a : x ≤ u+1
      · exact red x hx a
      · have := hp (x-2) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 2 ≤ x)] at this
        exact this.symm.trans (ih (x-2) (by omega) (by omega) (by omega))
  have := r u le_rfl (by omega) (red u le_rfl (by omega))
  rw [all _ (by omega) le_rfl] at this
  cases b <;> contradiction

def Mono (c : ℕ → Bool) (b : Bool) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, 0 < x ∧ c x = b

def total (S : Finset ℕ) := ∑ x ∈ S, x
variable {S T : Finset ℕ}

theorem twoRep (hm : Mono c b S) (hx : x ∈ S) (hy : y ∈ S)
    (hs : S.card = l) (hk : k = l+i+m) (ht : z = total S+i*x+m*y) :
    Rep c b k l z := by
  let xs := S.toList ++ List.replicate i x ++ List.replicate m y
  have h : xs.toFinset = S := by
    ext a
    simp only [xs,List.mem_toFinset,List.mem_append,mem_toList,List.mem_replicate]
    constructor
    · rintro ((h | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> assumption
    · exact fun h => .inl (.inl h)
  refine ⟨xs,by simp [xs,hk,hs,add_assoc],h ▸ hs,?_,fun x hx => hm _ (by rw [← h]; simpa using hx)⟩
  simp [xs,ht,total,add_assoc]

theorem oneRep (hm : Mono c b S) (hx : x ∈ S) (hs : S.card = l)
    (hk : k = l+m) (ht : z = total S+m*x) : Rep c b k l z :=
  twoRep (m:=0) hm hx hx hs (by simpa) (by simpa)

theorem mkStep (h : ¬ Hit false k l n c) (hm : Mono c b S) (hx : x ∈ S)
    (hs : S.card + 1 = l) (hk : k = l+m)
    (hu : ∀ a ∈ S, a < u) (hd : d = total S+m*x) :
    Step c b n u d := by
  intro t ht ht' hv
  have he : t ∉ S := fun g => (hu t g).not_ge ht
  have htx := hu _ hx
  apply opposite h _ ht'
  apply oneRep (S:=insert t S) _ (mem_insert_of_mem hx) _ hk
  · simp [total,he,hd,Nat.add_assoc]
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨by omega,hv⟩
    · exact hm a ha
  · rwa [card_insert_of_notMem he]

def pool (c : ℕ → Bool) (b : Bool) (n : ℕ) :=
  (Icc 1 n).filter (fun x => c x = b)
@[simp] theorem inPool : x ∈ pool c b n ↔ 0 < x ∧ x ≤ n ∧ c x = b := by
  simp [pool,and_assoc]; omega
theorem poolMono : Mono c b (pool c b n) :=
  fun _ h => ⟨(inPool.mp h).1,(inPool.mp h).2.2⟩
theorem pools : pool c b n ∪ pool c (!b) n = Icc 1 n := by
  ext i
  cases b <;> cases h : c i <;> simp [h] <;> omega
theorem separate : Disjoint (pool c b n) (pool c (!b) n) := by
  rw [disjoint_left]
  intro x hx hy
  have := (inPool.mp hx).2.2.symm.trans (inPool.mp hy).2.2
  cases b <;> contradiction
theorem sizes (c : ℕ → Bool) (b : Bool) (n : ℕ) :
    (pool c b n).card + (pool c (!b) n).card = n := by
  rw [← card_union_of_disjoint separate,pools,Nat.card_Icc]; omega
theorem poolSub (h : x ≤ y) : pool c b x ⊆ pool c b y := by
  intro t ht
  simp at *
  exact ⟨ht.1,ht.2.1.trans h,ht.2.2⟩

theorem first (hk : 0 < k) (h : k ≤ (pool c b n).card) :
    ∃ t, 0 < t ∧ t ≤ n ∧ c t = b ∧ (pool c b t).card = k ∧
      (pool c b (t-1)).card = k-1 := by
  induction n with
  | zero => have := sizes c b 0; omega
  | succ n ih =>
    by_cases a : k ≤ (pool c b n).card
    · obtain ⟨t,g,r,h'⟩ := ih a
      exact ⟨t,g,by omega,h'⟩
    have hc : c (n+1) = b := by
      by_contra hn
      have he : pool c b (n+1) ⊆ pool c b n := by
        intro x hx
        simp only [inPool] at *
        refine ⟨hx.1,?_,hx.2.2⟩
        have : x ≠ n+1 := by rintro rfl; exact hn hx.2.2
        omega
      have := card_le_card he
      omega
    have eq : pool c b (n+1) = insert (n+1) (pool c b n) := by
      ext x
      simp only [inPool,mem_insert]
      by_cases hx : x = n+1
      · simp [hx,hc]
      · simp [hx]; omega
    have hx : n+1 ∉ pool c b n := by simp
    rw [eq,card_insert_of_notMem hx] at h
    exact ⟨_,by omega,le_rfl,hc,by rw [eq,card_insert_of_notMem hx]; omega,by simp; omega⟩
end Schur
