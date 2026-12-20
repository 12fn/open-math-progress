import Segment
import Exchange
namespace Cup.Large
open Multiset Finsupp

def side (l : ℕ) (a b : Config) := below l (glue 0 a b)

lemma side_empty (l : ℕ) (a b : Config) (p : V) (hp : p.length ≤ l) : side l a b p = 0 := by
  by_cases h : ∃ q, p = line l ++ q
  · obtain ⟨q,rfl⟩ := h
    simp at hp
    subst q
    unfold side
    rw [below_get]; rfl
  · exact below_out l _ p h

lemma side_upd (l : ℕ) (a b : Config) (p : V) (x : ℕ) :
    upd (side l a b) (line l ++ true::p) x = side l a (upd b p x) := by
  unfold side
  funext q
  by_cases h : ∃ r, q = line l ++ r
  · obtain ⟨r,rfl⟩ := h
    simp only [upd,below_get,List.append_cancel_left_eq]
    match r with
    | [] | false::_ | true::_ => simp [glue,upd]
  · have hn : q ≠ line l ++ true::p := fun e => h ⟨_,e⟩
    simp [upd,hn,below_out l _ _ h]

/-- A plan for adding the mass of a segment to the right leaf receivers. -/
def Credit (l m i n : ℕ) (r t : Multiset ℕ) : Prop :=
  ∀ (a b : Config) (D : Pop), pop m m b = loads 0 r + D →
    ∃ b', Reach (m+1+l) (segment i n + side l a b) (side l a b') ∧
      pop m m b' = loads 0 t + D

lemma Credit.nil (l m i : ℕ) (r : Multiset ℕ) : Credit l m i 0 r r := by
  have e : segment i 0 = 0 := by funext p; simp [segment]
  intro a b D h
  rw [e,zero_add]
  exact ⟨_,Reach.refl' _,h⟩

lemma Credit.one {l m i n k x} (r : Multiset ℕ) (hi : i+n ≤ l+1)
    (hk : i ≤ k) (hk' : k < i+n) (hn : n+k = l+(m+1)) :
    Credit l m i n (x ::ₘ r) ((x+n) ::ₘ r) := by
  intro a b D h
  rw [loads_cons,add_assoc] at h
  have ht : pop m m b (x,0) ≠ 0 := by rw [h]; simp
  obtain ⟨p,hp,_,hx,hx0⟩ := pop_exists m m b _ _ ht
  rw [add_zero] at hp
  let y := line l ++ true::p
  have ey : side l a b y = x := by unfold side y; rw [below_get];exact hx
  have e : dist (line k) y = n := by
    unfold y
    rw [Tail.distStem (by omega)]
    simp; omega
  have ap : Apart (segment i n) (side l a b) := by
    intro q hq; have := segment_nonzero hq; exact side_empty _ _ _ _ (by omega)
  have rch := send_segment (h := m+1+l) (by omega) hk hk' (by simp [y,hp];omega)
    e ap (by rwa [ey])
  rw [ey,show y=line l++true::p from rfl,side_upd] at rch
  refine ⟨_,rch,?_⟩
  have eq := pop_upd m m b p (x+n) (by omega) (by omega)
  rw [hp,tsub_self,hx,h, obj,if_neg hx0,obj,if_neg (by omega)] at eq
  rw [loads_cons]
  apply add_right_cancel (b := single (x,0) 1)
  rw [eq]
  abel

lemma Credit.pair {l m i n z x y x' y'} {r : Multiset ℕ}
    (h1 : Credit l m i n (x ::ₘ y ::ₘ r) (x' ::ₘ y ::ₘ r))
    (h2 : Credit l m (i+n) z (y ::ₘ x' ::ₘ r) (y' ::ₘ x' ::ₘ r))
    (hb : i+n+z ≤ l+1) :
    Credit l m i (n+z) (x ::ₘ y ::ₘ r) (y' ::ₘ x' ::ₘ r) := by
  intro a b D h
  obtain ⟨b',r1,p1⟩ := h1 a b D h
  rw [Multiset.cons_swap] at p1
  obtain ⟨c,r2,p2⟩ := h2 a b' D p1
  have ap : Apart (segment i n + side l a b) (segment (i+n) z) := by
    intro q hq
    by_contra hn
    have := segment_nonzero hn
    rw [Pi.add_apply,side_empty l a b q (by omega),add_zero] at hq
    have := segment_nonzero hq
    omega
  refine ⟨c,?_,p2⟩
  rw [segment_sum,add_right_comm (segment i n)]
  apply (r1.frame ap).trans'
  rw [add_comm (side l a b')]; exact r2

lemma two {r : Multiset ℕ} (h : 2 ≤ r.card) : ∃ x y p, r = x ::ₘ y ::ₘ p := by
  induction r using Multiset.induction_on with
  | empty => simp at h
  | cons x r _ =>
    induction r using Multiset.induction_on with
    | empty => simp at h
    | cons y r _ => exact ⟨_,_,_,rfl⟩

/-- Section 3.2, including the long-tail case. -/
theorem charge {l m w : ℕ} (hl : m+1 ≤ l) (hw : l+1+(m+1) ≤ w)
    (hd : 3*(m+1) ≤ w/2) {r : Multiset ℕ} (hr : 2 ≤ r.card) (hb : ∀ x ∈ r, x ≤ 15) :
    ∃ t, Credit l m 0 (l+1) r t ∧ t.card = r.card ∧ t.sum = r.sum + (l+1) ∧
      ∀ x ∈ t, x ≤ w/2+16 := by
  obtain ⟨x,y,p,rfl⟩ := two hr
  simp only [forall_mem_cons] at hb
  by_cases h : l+1 ≤ 3*(m+1)
  · refine ⟨_,Credit.one (k := m) _ (by omega) (by omega) (by omega) (by omega),?_,?_,?_⟩
    · simp
    · simp only [Multiset.sum_cons];omega
    · simp only [forall_mem_cons]
      exact ⟨by omega,by omega,fun z hz => (hb.2.2 _ hz).trans (by omega)⟩
  · let a := (l+1-(m+1))/2
    let b := l+1-a
    have e : b+a=l+1 := by unfold a b; omega
    have ab : m+1 ≤ a ∧ a+(m+1) ≤ b ∧ b ≤ w/2+1 := by unfold b a;omega
    have h1 : Credit l m 0 b (x ::ₘ y ::ₘ p) ((x+b) ::ₘ y ::ₘ p) :=
      Credit.one (k := l+(m+1)-b) _ (by omega) (by omega) (by omega) (by omega)
    have h2 : Credit l m (0+b) a (y ::ₘ (x+b) ::ₘ p) ((y+a) ::ₘ (x+b) ::ₘ p) :=
      Credit.one (k := l+(m+1)-a) _ (by omega) (by omega) (by omega) (by omega)
    have hc := Credit.pair h1 h2 (by omega)
    rw [e] at hc
    refine ⟨_,hc,by simp,?_,?_⟩
    · simp only [Multiset.sum_cons];omega
    · simp only [forall_mem_cons]
      exact ⟨by omega,by omega,fun z hz => (hb.2.2 _ hz).trans (by omega)⟩

end Cup.Large
