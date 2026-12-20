import Records

namespace Cup.Rows

open Multiset Finsupp Large

def rise (z : ℕ × ℕ) := (z.1,z.2+4)

lemma raise_supply {W : ℕ} {p : Multiset ℕ} (h : ∀ x ∈ p, x ≤ W) :
    mapDomain rise (supply W p) = supply (W+4) p := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x p ih =>
    rw [forall_mem_cons] at h
    rw [supply_cons,supply_cons,mapDomain_add,mapDomain_single,ih h.2]
    unfold rise
    simp only [show W+4-x=W-x+4 by omega]

lemma overlay {m a} (ha : Bounded m a) (K : ℕ) (b : Config) :
    pop (K+4) (m+4) (a + cut (m+4) b) =
    pop 3 (m+4) b + mapDomain rise (pop K m a) := by
  induction m generalizing a b with
  | zero =>
    have e (x : Bool) : (fun p => (a+cut 4 b) (x::p)) = fun p => b (x::p) := by
      funext p; simp [ha _ (by simp : 0 < (x::p).length),cut]
    have f : mapDomain rise (obj (a []) 0) = obj (a []) 4 := by
      unfold obj;split
      · simp
      · rw [mapDomain_single];rfl
    rw [pop.eq_2,pop.eq_2 3 b,pop.eq_1 K,f]
    rw [e false,e true]
    simp only [show (0:ℕ)+4=4 by decide,if_pos (show 4 ≤ K+4 by omega),
      if_neg (show ¬ 4 ≤ 3 by decide),Pi.add_apply,show cut 4 b [] = 0 by rfl,add_zero,zero_add]
    rw [pop_full (by omega : 3 ≤ K+4),pop_full (by omega : 3 ≤ K+4)]
    abel
  | succ m ih =>
    let a' (x : Bool) : Config := fun p => a (x::p)
    let b' (x : Bool) : Config := fun p => b (x::p)
    have e (x : Bool) : (fun p => (a+cut (m+1+4) b) (x::p)) = a' x + cut (m+4) (b' x) := by
      funext p; simp only [a',b',Pi.add_apply,cut,List.length_cons];split_ifs <;> omega
    have f (x : Bool) := ih (a := a' x) (by
      intro p hp; exact ha _ (by simpa using hp)) (b' x)
    have g : mapDomain rise (obj (a []) (m+1)) = obj (a []) (m+1+4) := by
      unfold obj;split
      · simp
      · rw [mapDomain_single];rfl
    rw [pop.eq_2,pop.eq_2 3 b,pop.eq_2 K a]
    rw [e false,e true,f false,f true]
    simp only [mapDomain_add,Pi.add_apply,show cut (m+1+4) b []=0 by rfl,add_zero,
      if_neg (show ¬m+1+4 ≤ 3 by omega),zero_add]
    by_cases h : m+1 ≤ K
    · rw [if_pos h,if_pos (by omega),g];unfold a' b';abel
    · rw [if_neg h,if_neg (by omega),mapDomain_zero];unfold a' b';abel

def Cargo (m l c : ℕ) (d : Vec) : Prop :=
  ∃ a p, Reach (m+l) (stem l (init m)) (below l a) ∧
    Source (m+c) d p ∧ pop m m a = supply (m+c) p

lemma Source.up {w u p} (h : Source w u p) : Source (w+4) u p :=
  ⟨h.1,fun x hx => ⟨(h.2 _ hx).1,(h.2 _ hx).2.trans (by omega)⟩⟩

lemma Cargo.step {m c l v u s} (a : Cargo m l c v) (st : Stock (m+4+c) s u)
    (hs : 3 ≤ s) (hm : s ≤ m+4) : Cargo (m+4) l c (plus (mul (2^(m+4-s)) u) v) := by
  obtain ⟨a,p,ra,ha,pa⟩ := a
  obtain ⟨q,hq,sq⟩ := st
  let n := 2^(m+4-s)
  have sl : St 3 (m+4) (supply (m+4+c) (n • q)) := by
    rw [supply_mul]
    simpa [Nat.add_sub_of_le hm] using sq.lift hs (m+4-s)
  obtain ⟨b,rb,top,pb⟩ := sl
  have eq : b = init m + cut (m+4) b := by simpa using cut_split (by omega) top
  have ap : Apart (init m) (cut (m+4) b) := by
    intro p hp; simp [init] at hp; simp [cut,show p.length+3 < m+4 by omega]
  have f := rb.stem l
  rw [eq,stem_add] at f
  have h : m+c+4=m+4+c := by omega
  have hp := ha.up
  rw [h] at hp
  refine ⟨a+cut (m+4) b,_,?_,(hq.smul n).add hp,?_⟩
  · rw [below_add];exact f.trans' ((ra.frame (ap.stem l)).mono (by omega))
  rw [overlay (smaller ra),pb,pa,raise_supply (fun x hx => (ha.2 x hx).2),h,supply_add]

lemma upper_aux {m l d} (a : Cargo m l (m+6) d) :
    ∃ p a, Reach (m+l) (stem l (init m)) (below l a) ∧ Source (2*(m+5)) d p ∧
      ∀ b, pop (m+4) (m+4) (a+cut (m+4) b) = pop 3 (m+4) b+supply (2*(m+5)) p := by
  obtain ⟨a,p,r,h,e⟩ := a
  have eq : m+(m+6)+4=2*(m+5) := by omega
  refine ⟨p,a,r,eq ▸ h.up,fun b => ?_⟩
  rw [overlay (smaller r),e,raise_supply (fun x hx => (h.2 x hx).2),eq]

theorem upper {m u v} (a : Cargo m 2 (m+6) u) (b : Cargo m 0 (m+6) v) :
    Upper (m+4) u v := by
  obtain ⟨p,a,ra,hp,pa⟩ := upper_aux a
  obtain ⟨q,b,rb,hq,pb⟩ := upper_aux b
  refine ⟨p,q,hp,hq,prepare_aux (m := m+4) (a := a) (b := b) (by omega) ?_ pa pb⟩
  rw [show segment 0 0 = 0 by funext p; simp [segment],zero_add]
  simpa only [Nat.add_sub_cancel,side] using (joinHalves (l := 1) (m := m) (a := a) (b := b) ra rb)

end Cup.Rows
