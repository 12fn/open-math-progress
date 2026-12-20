import Code
namespace OOC
open Finset

abbrev Raw := List ℕ
def word (v : ℕ) (A : Raw) : Word v := (A.map (Nat.cast : ℕ → ZMod v)).toFinset
def family (v : ℕ) (C : List Raw) : Code v := (C.map (word v)).toFinset

def ps (A B : Raw) := A.flatMap fun a => B.map fun b => (a,b)
def subV (v : ℕ) (p : ℕ × ℕ) := (p.1 + v - p.2) % v
def ds (v : ℕ) (A B : Raw) := (ps A B).map (subV v)
def clean : Raw → Bool
  | [] => true
  | a::t => !t.contains a && clean t

def checkWord (v k : ℕ) (A : Raw) :=
  let D := ds v A A
  A.length == k && clean A && A.all (· < v) &&
    D.all (fun t => t == 0 || D.count t ≤ 2)

def verify (v k : ℕ) : List Raw → Bool
  | [] => true
  | A::C => checkWord v k A && C.all (fun B => clean (ds v A B)) && verify v k C

variable {A B : Raw} {v k : ℕ} {C : List Raw}

theorem clean_nd {l} (h : clean l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [clean,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1,ih h.2⟩

theorem hit_count [NeZero v] (hb : ∀ b ∈ B, b < v) (t : ZMod v) :
    (hits (word v A) (word v B) t).card ≤ (ds v A B).count t.val := by
  unfold ds
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => ((p.1 : ZMod v),(p.2 : ZMod v)))
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb',he⟩ := mem_hits.mp h
  obtain ⟨i,hi,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨j,hj,eb⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
  change (i : ZMod v) = a at ea
  change (j : ZMod v) = b at eb
  subst a; subst b
  refine ⟨(i,j),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩),rfl⟩
  · exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  · apply beq_iff_eq.mpr
    change (i+v-j)%v = t.val
    rw [← ZMod.val_natCast v]
    apply congrArg ZMod.val
    have lt := hb _ hj
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
    exact he

theorem word_check [NeZero v] (h : checkWord v k A) :
    (word v A).card = k ∧ Auto (word v A) ∧ ∀ i ∈ A, i < v := by
  simp only [checkWord,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨len,nd⟩,lt⟩,counts⟩ := h
  refine ⟨?_,?_,lt⟩
  · unfold word
    rw [List.toFinset_card_of_nodup,List.length_map,len]
    exact List.Nodup.map_on (fun i hi j hj e => by
      simpa only [ZMod.val_natCast_of_lt (lt i hi),ZMod.val_natCast_of_lt (lt j hj)]
        using congrArg ZMod.val e) (clean_nd nd)
  · intro t ht
    apply le_trans (hit_count lt t)
    by_cases hm : t.val ∈ ds v A A
    · exact (counts t.val hm).resolve_left (fun h => ht ((ZMod.val_eq_zero _).mp h))
    · rw [List.count_eq_zero.mpr hm]; decide

theorem verify_tail (h : verify v k C) : ∀ B ∈ C, checkWord v k B := by
  induction C with
  | nil => simp
  | cons A C ih =>
    simp only [verify,Bool.and_eq_true] at h
    intro B hb
    rcases List.mem_cons.mp hb with e|e
    · subst B; exact h.1.1
    · exact ih h.2 _ e

theorem cross_symm {X Y : Word v} (h : Cross X Y) : Cross Y X := by
  intro t
  apply le_trans _ (h (-t))
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  intro p hp
  obtain ⟨a,b,e⟩ := mem_hits.mp hp
  exact mem_hits.mpr ⟨b,a,by rw [← e]; exact (neg_sub _ _).symm⟩

theorem verify_sound [NeZero v] (hk : 1 < k) (h : verify v k C) :
    Ooc k (family v C) ∧ (family v C).card = C.length := by
  induction C with
  | nil => simp [Ooc,family]
  | cons A C ih =>
    simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨⟨wordA,compat⟩,tail⟩ := h
    obtain ⟨⟨ok,cr⟩,sz⟩ := ih tail
    obtain ⟨wt,au,_⟩ := word_check wordA
    have cf : ∀ Y ∈ family v C, Cross (word v A) Y := by
      intro Y hy
      obtain ⟨B,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      intro t
      exact (hit_count (word_check (verify_tail tail B hb)).2.2 t).trans
        (List.nodup_iff_count_le_one.mp (clean_nd (compat B hb)) _)
    have fresh : word v A ∉ family v C := by
      intro ha
      have he := cf _ ha 0
      rw [hits_overlap] at he
      simp [wt] at he
      omega
    rw [show family v (A::C) = insert (word v A) (family v C) by simp [family]]
    refine ⟨⟨?_,?_⟩,by rw [card_insert_of_notMem fresh,sz,List.length_cons]⟩
    · intro X hx
      rcases mem_insert.mp hx with e|e
      · subst X; exact ⟨wt,au⟩
      · exact ok _ e
    · intro X hx Y hy ne
      rcases mem_insert.mp hx with e|e <;> rcases mem_insert.mp hy with f|f
      · exact (ne (e.trans f.symm)).elim
      · subst X; exact cf Y f
      · subst Y; exact cross_symm (cf X e)
      · exact cr X e Y f ne

end OOC
