import Layer
import Inventory

namespace Cup.Rows
open Multiset Large Fast

lemma pop_limit {m K a} (hk : K ≤ m)
    (h : ∀ p : V, p.length+K < m → a p = 0) : pop m m a = pop K m a := by
  induction m generalizing a with
  | zero => rw [show K = 0 by omega]
  | succ m ih =>
    by_cases e : K = m+1
    · rw [e]
    have b (d : Bool) := ih (a := fun p => a (d::p)) (by omega)
      (fun p hp => h _ (by simp;omega))
    rw [pop.eq_2,pop.eq_2 K a,if_pos le_rfl,if_neg (by omega),
      pop_full (Nat.le_succ m) (fun p => a (false::p)),
      pop_full (Nat.le_succ m) (fun p => a (true::p)),b false,b true,h [] (by simp;omega)]
    simp [obj]

lemma asStock {W : ℕ} (v : V4) (hw : 4 ≤ W) :
    Source W (described W v) (packets W v) := by
  refine ⟨by simp only [described,packets,vec_add,vec_rep],?_⟩
  intro x h
  simp only [packets,mem_add,mem_replicate] at h;omega

def verifyTop (m l c src dst : ℕ) (ms : List ℕ) (v : V4) :=
  (decide (3 ≤ m) && decide (1 ≤ c) && dst != 0 && Tail.via (Tail.cap m) l ms src == dst &&
    scan (fun i d _ => digit src i == 1 && (digit dst i == 0 ||
      (digit dst i == c+d && decide (m ≤ d+3)))) m 1 0 (CT.full m) &&
    (List.range l).all (fun j => digit src (Tail.cap m+j) == 1 && digit dst (Tail.cap m+j) == 0)) &&
    (List.range 4).all (fun j => tally dst j m 1 == v.get j)

theorem cargo (m l c src dst : ℕ) (ms : List ℕ) (v : V4)
    (h : verifyTop m l c src dst ms v = true) : Cargo m l c (described (m+c) v) := by
  simp only [verifyTop,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm,hc⟩,hd⟩,hv⟩,hs⟩,ht⟩,cnts⟩ := h
  have tail (j) (hj : j < l) := List.all_eq_true.mp ht j (List.mem_range.mpr hj)
  have tree (p : V) (hp : p.length ≤ m) := scan_ok hs p [] rfl rfl hp
  simp only [List.nil_append,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at tree tail
  have f : Tail.Fits m l src (stem l (init m)) := by
    intro i p hi
    rcases hi with ⟨q,hq,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩
    · simp [stem_get,init,hq,(tree q hq).1]
    · rw [stem_line _ _ hj,(tail j hj).1]
  obtain ⟨b,rb,fb⟩ := Tail.via_ok (es := ms) f (by rwa [hv])
  rw [hv] at fb
  let a : Config := fun p => b (line l++p)
  have e : b = below l a := by
    funext p
    by_cases hp : ∃ q, p = line l ++ q
    · obtain ⟨q,rfl⟩ := hp; rw [below_get]
    rw [below_out l a p hp]
    by_cases h0 : stem l (init m) p = 0
    · exact rb.zero_stays p h0
    rcases stem_desc m l p h0 with ⟨i,hi,rfl⟩|⟨q,_,eq⟩
    · rw [fb _ _ (.inr ⟨i,hi,rfl,rfl⟩),(tail i hi).2]
    · exact (hp ⟨q,eq⟩).elim
  have fa (q : V) (hq : q.length ≤ m) : a q = digit dst (idx q) :=
    fb _ _ (.inl ⟨q,hq,rfl,rfl⟩)
  have facts (p : V) (hp : p.length ≤ m) (hn : a p ≠ 0) :
      a p + (m-p.length) = m+c ∧ m ≤ p.length+3 := by
    have := (tree p hp).2
    rw [fa p hp] at hn ⊢
    omega
  have hw : 4 ≤ m+c := by omega
  refine ⟨a,_,by rwa [← e],asStock v hw,?_⟩
  rw [pop_limit hm (by intro p hp; by_contra hn; have := facts p (by omega) hn;omega),packetPop hw]
  ext ⟨z,j⟩
  by_cases hj : j ≤ 3 ∧ z = m+c-j
  · obtain ⟨hj,rfl⟩ := hj
    rw [tally_ok dst j _ hj hw m 1 a fa (fun p h _ hn => (facts p h hn).1),
      beq_iff_eq.mp (List.all_eq_true.mp cnts j (List.mem_range.mpr (by omega))),statePop,toPop_apply]
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> simp [cnt,stateAL,V4.get]
  · have hz : pop 3 m a (z,j) = 0 := by
      by_contra hn
      obtain ⟨p,hp,hj',e,hb⟩ := pop_exists _ _ _ _ _ hn
      have := facts p (by omega) (by rwa [e])
      omega
    rw [hz,statePop,toPop_apply,cnt_eq_zero]
    intro e h
    simp only [stateAL,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp <;> omega

end Cup.Rows
