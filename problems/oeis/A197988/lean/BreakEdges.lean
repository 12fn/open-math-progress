import RootRigidity
import BoundaryAudit

namespace OMA.S_oeis_a197988

def breaks (M : MapData) : Finset (Fin M.size) :=
  (outside M).filter (fun d => degree M d=2 ∧ degree M (face M d)=2)

def pairTwos (w : List ℕ) : ℕ := (w.zip (w.rotate 1)).count (2,2)

lemma boundaryWord_next {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord M (face M d) = (boundaryWord M d).rotate 1 := by
  apply List.ext_getElem
  · simp [boundaryWord]
  · intro i hi hj
    rw [List.getElem_rotate]
    simp only [boundaryWord,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    apply congrArg (degree M)
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
    apply (BoundaryAudit.isCycleOn_orbit (face M) M.root).pow_apply_eq_pow_apply hd |>.2
    change (i+1) % (outside M).card = ((i+1) % (outside M).card) % (outside M).card
    simp

lemma pairTwos_boundaryWord {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    pairTwos (boundaryWord M d) = (breaks M).card := by
  classical
  rw [pairTwos, ← boundaryWord_next hd]
  simp only [boundaryWord,List.zip_map']
  let f : ℕ → Fin M.size := fun j => (face M^j) d
  have hp (j : ℕ) : (face M^j) (face M d)=face M (f j) := by
    simp only [f, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  simp_rw [hp]
  have hcount : ((List.range (outside M).card).map
      (fun j => (degree M (f j),degree M (face M (f j))))).count (2,2) =
      ((Finset.range (outside M).card).filter
        (fun j => degree M (f j)=2 ∧ degree M (face M (f j))=2)).card := by
    rw [List.count,List.countP_map]
    have hnodup : (List.range (outside M).card).Nodup := List.nodup_range
    have hn := hnodup.card_eq_countP
      (P:=fun j => degree M (f j)=2 ∧ degree M (face M (f j))=2)
    simpa [List.toFinset_range,Function.comp_def,beq_eq_decide] using hn.symm
  rw [hcount]
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  apply Finset.card_nbij f
  · intro j hj
    refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp hj).2⟩
    exact (mem_orbit _ _ _).2 (((mem_orbit _ _ _).1 hd).pow_right)
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hh := (hc.pow_apply_eq_pow_apply hd).mp hij
    change i ≡ j [MOD (outside M).card] at hh
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hh
  · intro e he
    obtain ⟨he,he2⟩ := Finset.mem_filter.mp he
    obtain ⟨j,hj,hje⟩ := hc.exists_pow_eq hd he
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,by simpa [f,hje]⟩,hje⟩

def pathTwos (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => (if a=2 ∧ b=2 then 1 else 0) + pathTwos b bs

lemma zip_count_path (a b : ℕ) (w : List ℕ) :
    ((a::w).zip (w++[b])).count (2,2)=pathTwos a (w++[b]) := by
  induction w generalizing a with
  | nil =>
    by_cases ha : a=2 <;> by_cases hb : b=2 <;> simp [pathTwos,ha,hb,eq_comm,List.count_cons,List.count_singleton]
  | cons c cs ih =>
    simp only [List.cons_append,List.zip_cons_cons,List.count_cons,Prod.mk.injEq,pathTwos,ih]
    by_cases ha : a=2 <;> by_cases hc : c=2 <;> simp_all [List.count_cons,beq_iff_eq,Nat.add_comm]

lemma pairTwos_cons (a : ℕ) (w : List ℕ) :
    pairTwos (a::w)=pathTwos a (w++[a]) := by
  simpa [pairTwos] using zip_count_path a a w

lemma pathTwos_23 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [2,3]).flatten++w) =
    if n=0 then pathTwos a w else (if a=2 then 1 else 0)+pathTwos 3 w := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append,
      pathTwos,Nat.succ_ne_zero,if_false]
    rw [ih]
    by_cases hn : n=0 <;> simp [hn]

lemma pathTwos_32 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [3,2]).flatten++w) =
    if n=0 then pathTwos a w else pathTwos 2 w := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append,
      pathTwos,Nat.succ_ne_zero,if_false]
    rw [ih]
    by_cases hn : n=0 <;> simp [hn]

lemma pairTwos_boundary (n : ℕ) (hn : 0<n) : pairTwos (boundary n)=3 := by
  have hne : n≠0 := by omega
  simp only [boundary,side,List.cons_append,pairTwos_cons,List.append_assoc]
  rw [pathTwos_23]
  simp only [hne,if_false,ite_true,pathTwos,not_false_eq_true,and_false,if_false,zero_add]
  rw [pathTwos_23]
  simp only [hne,if_false,ite_true,pathTwos,not_false_eq_true,and_false,if_false,zero_add]
  rw [pathTwos_23]
  simp [hne,pathTwos]

lemma pairTwos_boundary_reverse (n : ℕ) (hn : 0<n) : pairTwos ((boundary n).reverse)=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [boundary,side,List.reverse_append,List.reverse_cons,List.reverse_flatten,
    List.reverse_replicate,List.map_replicate,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,pairTwos_cons,List.append_assoc]
  simp [pathTwos,pathTwos_32]

lemma card_breaks {n : ℕ} {M : MapData} (hn : 0<n) (hM : IsPatch (boundary n) M) :
    (breaks M).card=3 := by
  obtain ⟨d,hd,hw⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hh := pairTwos_boundaryWord hd
  rcases hw with hw | hw
  · rw [hw,pairTwos_boundary n hn] at hh
    exact hh.symm
  · rw [hw,pairTwos_boundary_reverse n hn] at hh
    exact hh.symm

end OMA.S_oeis_a197988
