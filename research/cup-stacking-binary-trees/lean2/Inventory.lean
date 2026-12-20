import Bank

/-! Check the actual multiplicities left by a four-layer play, for use as donors. -/
namespace Cup.Fast

def tally (n j : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if j == 0 && digit n i != 0 then 1 else 0
  | l+1, i => (if j == l+1 && digit n i != 0 then 1 else 0) +
    (tally n j l (2*i) + tally n j l (2*i+1))

lemma tally_ok (n j w : ℕ) (hj : j ≤ 3) (hw : 4 ≤ w)
    (l i : ℕ) (a : Config)
    (f : ∀ p : V, p.length ≤ l →
      a p = digit n (p.foldl (fun m b => 2*m + b.toNat) i))
    (r : ∀ p : V, p.length ≤ l → l ≤ p.length+3 → a p ≠ 0 → a p + (l-p.length) = w) :
    pop 3 l a (w-j,j) = tally n j l i := by
  induction l generalizing i a with
  | zero =>
    have e := f [] (by simp)
    simp only [List.foldl_nil] at e
    have h := r [] (by simp) (by simp)
    simp only [List.length_nil,tsub_zero,add_zero] at h
    rw [pop,obj_apply,tally,← e]
    simp only [Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    split_ifs <;> omega
  | succ l ih =>
    have e := f [] (by simp)
    simp only [List.foldl_nil] at e
    have h := r [] (by simp)
    simp only [List.length_nil,tsub_zero,zero_add] at h
    have recs (b : Bool) :
        pop 3 l (fun p => a (b::p)) (w-j,j) = tally n j l (2*i+b.toNat) := by
      refine ih _ _ (fun p hp => f (b::p) (by simpa using hp)) ?_
      intro p hp hq hn
      simpa using r (b::p) (by simpa using hp) (by simp;omega) hn
    rw [pop,Finsupp.add_apply,Finsupp.add_apply,recs false,recs true,tally,← e]
    simp only [Bool.toNat_false,Bool.toNat_true,add_zero,add_assoc]
    congr 1
    by_cases h3 : l+1 ≤ 3
    · rw [if_pos h3,obj_apply]
      simp only [Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      specialize h h3
      split_ifs <;> omega
    · simp [h3,show j ≠ l+1 by omega]

def countOK (w l src dst : ℕ) (ms : List ℕ) (v : V4) : Bool :=
  decide (4 ≤ w) && fastBand w 3 l src dst ms &&
    (List.range 4).all (fun j => tally dst j l 1 == v.get j)

theorem countOK_sound (w l src dst : ℕ) (ms : List ℕ) (v : V4)
    (h : countOK w l src dst ms v = true) : IsState w l v := by
  simp only [countOK,fastBand,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hw,hl,hv⟩,hc⟩ := h
  have hv' := hv
  simp only [verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hv'
  obtain ⟨⟨hd,he⟩,hs⟩ := hv'
  have hh (p : V) (hp : p.length ≤ l) := scan_ok hs p [] rfl rfl hp
  simp only [List.nil_append,Bool.and_eq_true,beq_iff_eq,CT.full_get] at hh
  obtain ⟨a,ra,fa⟩ := via_ok (c := init l) (n := src) (H := l) (l := ms)
    (fun p hp => (hh p hp).1.symm) (by rwa [he])
  rw [he] at fa
  have r (p : V) (hp : p.length ≤ l) (hq : l ≤ p.length+3) (hn : a p ≠ 0) :
      a p + (l-p.length) = w := by
    simpa [not_lt.mpr hq,← fa p hp,hn] using (hh p hp).2
  refine ⟨hw,hl,_,ra,?_,?_⟩
  · intro p hp
    have hle : p.length ≤ l := by omega
    simpa [hp,← fa p hle] using (hh p hle).2
  · ext ⟨b,j⟩
    by_cases hj : j ≤ 3 ∧ b = w-j
    · obtain ⟨hj,rfl⟩ := hj
      rw [tally_ok dst j w hj hw l 1 a fa r, beq_iff_eq.mp (List.all_eq_true.mp hc j
        (List.mem_range.mpr (by omega))),statePop,toPop_apply]
      rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> simp [cnt,stateAL,V4.get]
    · have hz : pop 3 l a (b,j) = 0 := by
        by_contra hn
        obtain ⟨p,hp,hj',e,hb⟩ := pop_exists _ _ _ _ _ hn
        have := r p (by omega) (by omega) (by rwa [e])
        omega
      rw [hz,statePop,toPop_apply,cnt_eq_zero]
      intro e h
      simp only [stateAL,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp <;> omega

end Cup.Fast

namespace Cup.Fast

/-- An optional checkpoint separates two kernel reductions of long replays. -/
theorem checkpoint {B x y z : ℕ} {l r : List ℕ}
    (hl : via B l x = y) (hr : via B r y = z) : via B (l++r) x = z := by
  suffices e : ∀ n, via B (l++r) n = via B r (via B l n) by rw [e,hl,hr]
  clear hl
  induction l with
  | nil => intro; rfl
  | cons e l ih => intro; rw [List.cons_append,via,via,ih]

def countEnd (w l src dst : ℕ) (v : V4) : Bool :=
  decide (4 ≤ w) && (decide (3 ≤ l) && (dst != 0 && true &&
    scan (fun i d n => digit src i == n &&
      (if d+3 < l then digit dst i == 1 else digit dst i == 0 || digit dst i+(l-d) == w))
      l 1 0 (CT.full l))) &&
    (List.range 4).all (fun j => tally dst j l 1 == v.get j)

theorem countEnd_sound (w l src dst : ℕ) (v : V4) {ms : List ℕ}
    (he : via (2^(l+1)) ms src = dst) (h : countEnd w l src dst v = true) :
    IsState w l v := by
  apply countOK_sound w l src dst ms
  unfold countOK fastBand verify
  rw [he,beq_self_eq_true]; exact h

end Cup.Fast
