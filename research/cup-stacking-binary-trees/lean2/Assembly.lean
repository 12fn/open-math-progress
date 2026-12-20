import Half
namespace Cup

/-- A vertex with final load one was never used. -/
theorem Reach.erase {h a b} (r : Reach h a b) (x : V) (h1 : b x = 1) :
    Reach h (upd a x 0) (upd b x 0) := by
  induction r with
  | refl => exact Reach.refl' _
  | @tail c e _ st ih =>
    cases st with
    | mk u v hu hv k l d =>
      have xu : x ≠ u := by rintro rfl; simp [move] at h1
      have xv : x ≠ v := by
        rintro rfl; simp [move,xu] at h1;omega
      simp only [move,if_neg xu,if_neg xv] at h1
      apply (ih h1).trans'
      have he : upd (move c u v) x 0 = move (upd c x 0) u v := by
        funext p
        by_cases e : p = x
        · simp [e,upd,move,xu,xv]
        · simp [move,upd,e,xu.symm,xv.symm]
      rw [he]
      exact Reach.single _ u v hu hv (by simpa [upd,xu.symm] using k)
        (by simpa [upd,xv.symm] using l) (by simpa [upd,xu.symm] using d)

lemma erase_glue (a b : Config) : upd (glue 1 a b) [] 0 = glue 0 a b := by
  funext p; match p with
  | [] | false::_ | true::_ => rfl

namespace Large

lemma pop_full {K m : ℕ} (h : m ≤ K) (a : Config) : pop K m a = pop m m a := by
  suffices ∀ K' : ℕ, m ≤ K' → pop K m a = pop K' m a from this m le_rfl
  intro K' hk
  induction m generalizing a with
  | zero => simp [pop]
  | succ m ih =>
    simp only [pop, if_pos h, if_pos hk]
    rw [ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

lemma pop_pair (m : ℕ) (a b : Config) :
    pop (m+1) (m+1) (glue 0 a b) = pop m m a + pop m m b := by
  rw [pop_glue,pop_full (Nat.le_succ _) a,pop_full (Nat.le_succ _) b]
  simp [obj]

lemma Finished.add {w S T} (hs : Finished w S) (ht : Finished w T) :
    Finished w (S+T) := by
  intro p hp
  by_cases e : S p = 0
  · exact ht _ (by simpa [e] using hp)
  · exact hs _ e

/-- As for ZP, but allow an identified population X which is still to
receive packets. All ordinary loads are at heights zero and one. -/
def Harvest (m l c : ℕ) (X : Pop) : Prop :=
  l < c ∧ ∃ a S, Reach (m+l) (stem l (init m)) (below l a) ∧
    pop m m a = X + S ∧ Finished (m+c) S

lemma Harvest.split {m l c X Y} (hc : l<c) (a : Harvest m (l+1) (c+1) X)
    (b : Harvest m 0 (c+1) Y) : Harvest (m+1) l c (X+Y) := by
  obtain ⟨_,a,A,ra,pa,ha⟩ := a
  obtain ⟨_,b,B,rb,pb,hb⟩ := b
  refine ⟨hc,glue 0 a b,A+B,joinHalves ra rb,?_,?_⟩
  · rw [pop_pair,pa,pb];abel
  · rw [show m+1+c=m+(c+1) by omega];exact ha.add hb

lemma Harvest.sharp {m l c} (z : Harvest m l c 0) :
    ∃ a, Reach (m+l) (stem l (init m)) (below l a) ∧
      ∀ p, a p ≠ 0 → a p = c+p.length ∧ m ≤ p.length+1 ∧ p.length ≤ m := by
  obtain ⟨_,a,S,r,pa,ha⟩ := z
  refine ⟨a,r,?_⟩
  intro p hp
  have le : p.length ≤ m := by
    by_contra hn
    have := r.zero_stays (line l++p) (by rw [stem_get]; simp [init,hn])
    exact hp (by simpa [below_get] using this)
  have e := pop_of_vertex m m a p le (by omega) hp
  rw [pa,zero_add] at e
  obtain ⟨e1,e2⟩ := ha _ e
  simp only at e1 e2
  omega

lemma Harvest.plus {m l c} (z : Harvest m l c 0) : ZP m l c := by
  obtain ⟨a,r,h⟩ := z.sharp
  exact ⟨z.1,a,r,fun p hp => (h p hp).1⟩

lemma assemble {m s l n c u v R₁ R₂ T₁ T₂ D₁ D₂ S₁ S₂ d}
    (hs : 3 ≤ s) (hm : s ≤ m) (hc : l < c)
    (pro : Prepared l m n u v)
    (left : Plan (m+1+c) m s l 0 d v R₁ T₁ D₁ S₁)
    (right : Plan (m+1+c) m s l n 0 u R₂ T₂ D₂ S₂) : Harvest (m+1) l c (obj d 0) := by
  obtain ⟨a₁,b₁,z₁,e₁,_,p₁,s₁⟩ := left
  obtain ⟨a₂,b₂,_,_,pay,p₂,s₂⟩ := right
  simp only [obj,if_true,add_zero] at a₂
  have g₁ := a₁.add b₂
  have g₂ := a₂.add b₁
  rw [Nat.add_sub_of_le z₁] at g₁ g₂
  obtain ⟨a,b,r,pa,pb⟩ := pro _ _ (g₁.real hm hs) (g₂.real hm hs)
  rw [add_assoc R₂] at pb
  obtain ⟨b',rc,pb'⟩ := pay a b _ pb
  let X := D₁ + supply (2*(m+1)) v
  have pc : Cross (m+1) (R₁+obj d 0+D₂+supply (2*(m+1)) u) (T₂+X) (S₁+obj d 0) S₂ := by
    rw [add_assoc (R₁+_),add_comm (R₁+_)]
    apply (p₂ (R₁+obj d 0) X).trans
    rw [e₁ rfl,add_comm S₂ X]
    simpa only [add_zero] using (p₁ S₂ (obj d 0)).swap
  obtain ⟨a',b'',rd,h₁,h₂,_⟩ := pc.real (K := m) a b' pa pb'
  have er := rd.erase [] rfl
  rw [erase_glue,erase_glue] at er
  refine ⟨hc,_,_,(r.trans' rc).trans' (er.below l),?_,s₁.add s₂⟩
  rw [pop_pair,h₁,h₂];abel

lemma harvest_step {m l c s d} (hd : Allowed d) (hc : l < c) (hm : 4 ≤ m)
    (res : Core (m+1+c) (m+1) s)
    (aux : ∀ t ≤ m+1, ZP (m-4) t (m+2)) : Harvest (m+1) l c (obj d 0) := by
  obtain ⟨n,u,v,hn,hu,hv,bu,bv,pro⟩ := prepare (l := l) hm aux
  obtain ⟨_,_,_,_,p₁⟩ := designHalf (l := l) (n := 0) (u := v) hd res hm (by omega) (.inl rfl)
    (by omega) (by omega) bv
  obtain ⟨_,_,_,_,p₂⟩ := designHalf (l := l) (n := n) (u := u) (bonus := 0) (.inl rfl)
    res hm (by omega) hn (by omega) (by omega) bu
  exact assemble res.start (by have := res.fits;omega) hc pro p₁ p₂

theorem export_step {m l c s F} (hc : l < c) (hm : 4 ≤ m)
    (res : Resources (m+1+c) (m+1) s F)
    (aux : ∀ t ≤ m+1, ZP (m-4) t (m+2)) : ZP (m+1) l c := by
  have h := harvest_step (d := 0) (.inl rfl) hc hm res.core aux
  simp only [obj,if_true] at h
  exact h.plus

end Large
end Cup
