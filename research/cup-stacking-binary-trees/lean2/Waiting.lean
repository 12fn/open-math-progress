import Near
namespace Cup.Large

/-- All remaining stacks other than the target are either ready for
the target or ready for an arbitrary leaf in the opposite half. -/
def Staged (W m t : ℕ) : Prop :=
  ∃ a, Reach m (init m) a ∧ a (line t) ≠ 0 ∧
    ∀ p, p ≠ line t → a p ≠ 0 → dist p (line t) = a p ∨ Detour W t p.length (a p)

lemma at_target {m t} (s : A m t) :
    ∃ a, Reach m (init m) a ∧ a (line t) ≠ 0 ∧ ∀ p, p ≠ line t → a p = 0 := by
  refine ⟨_,s.2,?_,?_⟩
  · have h : 2 ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m+1 by omega)
    simp [solved];omega
  · intro p hp; simp [solved,hp]

theorem stage (W m t : ℕ) (hw : 5408 ≤ W) (hu : W < 2^20)
    (ht : t ≤ m) (htw : t+2 < W) (hm : 4 ≤ m) : Staged W m t := by
  induction t generalizing m with
  | zero =>
    obtain ⟨a,r,h,e⟩ := at_target (depth0 m hm (by omega))
    exact ⟨a,r,h,fun p ne hp => (hp (e p ne)).elim⟩
  | succ t ih =>
    by_cases hs : t+1 ≤ 100
    · obtain ⟨a,r,h,e⟩ := at_target (deps101 (t+1) (by omega) (by omega) m hm ht)
      exact ⟨a,r,h,fun p ne hp => (hp (e p ne)).elim⟩
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨a,ra,ha,wa⟩ := ih m (by omega) (by omega) (by omega)
      obtain ⟨b,rb,wb⟩ := route W m t hw hu (by omega) (by omega) (by omega)
      refine ⟨_,pairPlay ra rb,ha,?_⟩
      intro q ne hq
      match q with
      | [] => exact (hq rfl).elim
      | false::p =>
        rw [line_succ,dist_cons_same]
        rcases wa p (by rintro rfl; exact ne rfl) hq with eq|d
        · exact .inl eq
        · right
          change Detour W (t+1) (p.length+1) (a p)
          unfold Detour at *;omega
      | true::p =>
        rw [line_succ,dist_true_false,line_len]
        rcases wb p hq with eq|d
        · left;change _ = b p;omega
        · right
          change Detour W (t+1) (p.length+1) (b p)
          unfold Detour at *;omega

def Waiting (W t : ℕ) (a : Config) (xs : List V) : Prop :=
  xs.Nodup ∧ a (line t) ≠ 0 ∧
  (∀ p ∈ xs, a p ≠ 0 ∧ Detour W t p.length (a p)) ∧
  (∀ p ∉ xs, p ≠ line t → a p ≠ 0 → dist p (line t) = a p)

lemma countV (m) : (allV m).length+1 = 2^(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allV,List.length_cons,List.length_append,List.length_map,pow_succ _ (m+1)]
    omega

lemma Staged.list {W m t} (st : Staged W m t) :
    ∃ a xs, Reach m (init m) a ∧ Waiting W t a xs ∧ xs.length ≤ 2^(t+1) := by
  classical
  obtain ⟨a,r,h,wa⟩ := st
  let f (p : V) := decide (p ≠ line t ∧ a p ≠ 0 ∧ dist p (line t) ≠ a p)
  let xs := (allV t).dedup.filter f
  have mem (p) : p ∈ xs ↔ p ∈ allV t ∧ p ≠ line t ∧ a p ≠ 0 ∧ dist p (line t) ≠ a p := by
    simp [xs,f]
  refine ⟨a,xs,r,⟨(List.nodup_dedup _).filter _,h,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨_,ne,hp',d⟩ := (mem p).mp hp
    exact ⟨hp',(wa p ne hp').resolve_left d⟩
  · intro p hn ne hp
    by_contra d
    apply hn
    refine (mem p).mpr ⟨mem_allV t p ?_,ne,hp,d⟩
    have := (wa p ne hp).resolve_left d
    unfold Detour at this;omega
  · exact (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans
      (by have := countV t;omega))

lemma Waiting.extend {W t a xs b} (wa : Waiting W t a xs) (wb : Ready (t+2) b) :
    Waiting W (t+1) (glue 0 a b) (xs.map (false :: ·)) := by
  obtain ⟨nd,ha,fa,ga⟩ := wa
  refine ⟨nd.map (by intro p q e;simpa using e),ha,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,d⟩ := fa p hp
    refine ⟨hp,?_⟩
    change Detour W (t+1) (p.length+1) (a p)
    unfold Detour at *;omega
  · intro q hn ne hq
    match q with
    | [] => exact (hq rfl).elim
    | false::p =>
      rw [line_succ,dist_cons_same]
      exact ga p (by simpa using hn) (by rintro rfl; exact ne rfl) hq
    | true::p =>
      rw [line_succ,dist_true_false,line_len]
      have := wb p hq
      change _ = b p;omega

/-- Once the sibling can export directly, raising the height need not
increase the number of detours. -/
theorem waitBound (W m t B : ℕ) (hw : 5408 ≤ W) (hu : W < 2^20)
    (ht : t ≤ m) (htw : t+2 < W) (hm : 4 ≤ m) (hb : 2700 ≤ B) :
    ∃ a xs, Reach m (init m) a ∧ Waiting W t a xs ∧ xs.length ≤ 2^B := by
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    by_cases e : t+1 ≤ B
    · obtain ⟨a,xs,r,w,h⟩ := (stage W m t hw hu ht htw hm).list
      exact ⟨a,xs,r,w,h.trans (Nat.pow_le_pow_right (by decide) e)⟩
    by_cases small : t ≤ 100
    · obtain ⟨a,r,h,g⟩ := at_target (deps101 t (by omega) (by omega) m hm ht)
      exact ⟨a,[],r,⟨by simp,h,by simp,fun p _ ne hp => (hp (g p ne)).elim⟩,by simp⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨a,xs,ra,wa,ha⟩ := ih m (by omega) t (by omega) (by omega) (by omega)
    obtain ⟨_,b,rb,wb⟩ := improvedExport m 1 (t+2) (by omega) (by omega) (by omega)
    exact ⟨_,_, pairPlay ra rb, wa.extend wb, by simpa using ha⟩

end Cup.Large
