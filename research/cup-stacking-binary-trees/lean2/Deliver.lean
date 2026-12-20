import Waiting
namespace Cup.Large
open Multiset Finsupp

def requests (t : ℕ) (xs : List V) : List ℕ := xs.map (fun p => t-p.length)

lemma Waiting.tail {W t a x xs} (w : Waiting W t a (x::xs)) :
    Waiting W t (upd a x 0) xs := by
  obtain ⟨nd,ha,fa,ga⟩ := w
  obtain ⟨xf,nd⟩ := List.nodup_cons.mp nd
  have h := (fa x (by simp)).2
  unfold Detour at h
  have ne : line t ≠ x := by rintro rfl; simp at h
  refine ⟨nd,by simpa [upd,ne] using ha,?_,?_⟩
  · intro p hp
    have e : p ≠ x := by rintro rfl;contradiction
    simpa only [upd,if_neg e] using fa p (List.mem_cons_of_mem x hp)
  · intro p hp hn hq
    have e : p ≠ x := by rintro rfl;simp [upd] at hq
    rw [upd,if_neg e] at hq ⊢
    exact ga p (by simp [hp,e]) hn hq

lemma deliver {m t W} (eq : W=m+(t+2)) (ht : t ≤ m)
    (xs : List V) {a b S}
    (r : Reach (m+1) (init (m+1)) (glue 0 a b))
    (wa : Waiting W t a xs)
    (pb : pop m m b = loads 0 (requests t xs) + S)
    (fs : Finished W S) : A (m+1) (t+1) := by
  induction xs generalizing a b S with
  | nil =>
    simp [requests] at pb
    apply solve_ready (s := line (t+1)) (by simp [ht]) r wa.2.1
    intro p ne hp
    match p with
    | [] => exact (hp rfl).elim
    | false::p =>
      rw [line_succ,dist_cons_same]
      exact wa.2.2.2 p (by simp) (by rintro rfl;exact ne rfl) hp
    | true::p =>
      have plen : p.length ≤ m := by
        by_contra hn
        exact hp (r.zero_stays (true::p) (by simp [init,hn]))
      have h := pop_of_vertex m m b p plen (by omega) hp
      rw [pb] at h
      have e := (fs _ h).1
      simp only at e
      rw [line_succ,dist_true_false,line_len]
      change _ = b p;omega
  | cons x xs ih =>
    obtain ⟨hx,d⟩ := wa.2.2.1 x (by simp)
    unfold Detour at d
    let k := t-x.length
    change pop m m b = loads 0 (k ::ₘ (↑(requests t xs) : Multiset ℕ)) + S at pb
    rw [loads_cons,add_assoc] at pb
    obtain ⟨y,hy,_,ey,ky⟩ := pop_exists m m b k 0 (by rw [pb];simp)
    rw [add_zero] at hy
    have q := Reach.single (h := m+1) (glue 0 a b) (false::x) (true::y)
      (by simp;omega) (by simp [hy]) hx (by change b y ≠ 0; rwa [ey])
      (by rw [dist_false_true];change _ = a x;omega)
    rw [move_glue_lr,ey,show a x + k=W by unfold k;omega] at q
    apply ih (S := single (W,0) 1 + S) (r.trans' q) wa.tail
    · have e := pop_upd m m b y W (by omega) (by omega)
      rw [hy,tsub_self,ey,pb,obj,if_neg ky,obj,if_neg (by omega)] at e
      apply add_right_cancel (b := single (k,0) 1)
      rw [e];abel
    · apply Finished.add _ fs
      rintro ⟨i,j⟩
      simp only [single_apply,Prod.mk.injEq]
      split_ifs <;> omega

/-- At large weight W distribute the requests in the right subtree.
The target is in the left subtree at local depth t. -/
theorem relay {m t : ℕ} (ht : t ≤ m) (hm : 2745 ≤ m)
    (hw : 5408 ≤ m+(t+2)) (hu : m+(t+2) < 2^20) : A (m+1) (t+1) := by
  obtain ⟨a,xs,ra,wa,size⟩ := waitBound (m+(t+2)) m t (m-45) hw hu ht (by omega)
    (by omega) (by omega)
  obtain ⟨_,b,S,rb,pb,fs⟩ := harvest m 1 (t+2) (by omega) (by omega) (by omega) hu
    (requests t xs) (by simpa [requests] using size) (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
      have h := (wa.2.2.1 x hx).2
      unfold Detour at h
      omega)
  exact deliver rfl ht xs (pairPlay ra rb) wa pb fs

end Cup.Large
