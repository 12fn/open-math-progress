import Cert

namespace A282161.Check
open OMA.S_oeis_a282161

def wBits (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => if (w+1)^2%32=d then (1 <<< ((w+1)^2/32)) ||| wBits d w else wBits d w

lemma wBits_sound {d w k : ℕ} (h : (wBits d w).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=32*k+d := by
  induction w with
  | zero => simp [wBits] at h
  | succ w ih =>
    rw [wBits] at h
    split at h
    · simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      rcases h with h|h
      · exact ⟨w+1,by omega,by omega⟩
      exact ih h
    exact ih h

def cached (d : ℕ) : ℕ :=
  if d = 0 then wBits 0 2896 else
  if d = 1 then wBits 1 2896 else
  if d = 4 then wBits 4 2896 else
  if d = 9 then wBits 9 2896 else
  if d = 16 then wBits 16 2896 else
  if d = 17 then wBits 17 2896 else
  if d = 25 then wBits 25 2896 else
  0

lemma cached_eq (d k : ℕ) (h : (cached d).testBit k = true) : (wBits d 2896).testBit k = true := by
  unfold cached at h
  split_ifs at h <;> first | subst d; assumption | simp at h

def unitBits (r b : ℕ) :=
  let d := (r+32-b%32)%32
  cached d <<< ((b+d)/32)

lemma unit_sound {r b k : ℕ} (hr : r < 32) (h : (unitBits r b).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ b+j^2=32*k+r := by
  simp only [unitBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,hj,he⟩ := wBits_sound (cached_eq _ _ h.2)
  exact ⟨j,hj,by omega⟩

def addOne (m : ℕ) (a : Mask) := if m=0 then a else combine (m,0) a

lemma addOne_eq (m : ℕ) (a : Mask) : addOne m a = combine (m,0) a := by
  by_cases h : m=0
  · simp [addOne,h,combine]
  · simp [addOne,h]

def pat (r b u : ℕ) : ℕ → Mask
  | 0 => (0,0)
  | i+1 => addOne (unitBits r (b+2*u*i+5*i^2)) (pat r b u i)

lemma pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
    let F := fun j : ℕ => ∃ w : ℕ, 0 < w ∧ b+2*u*j+5*j^2+w^2=32*k+r
    ((pat r b u i).1.testBit k = true → ∃ j < i, F j) ∧
    ((pat r b u i).2.testBit k = true → ∃ j < i, ∃ j' < i, j ≠ j' ∧ F j ∧ F j') := by
  induction i with
  | zero => simp [pat]
  | succ i ih =>
    dsimp only at *
    simp only [pat,addOne_eq,combine,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨i,by omega,unit_sound hr h⟩
      obtain ⟨j,hj,e⟩ := ih.1 h
      exact ⟨j,by omega,e⟩
    · rintro ((h|h)|⟨h,h'⟩)
      · simp at h
      · obtain ⟨j,hj,j',hj',hjj,e,e'⟩ := ih.2 h
        exact ⟨j,by omega,j',by omega,hjj,e,e'⟩
      · obtain ⟨j,hj,e⟩ := ih.1 h'
        exact ⟨i,by omega,j,by omega,by omega,unit_sound hr h,e⟩

def start (l : Line) := l.1^4+l.2.1^2+l.2.2.1^2

def slope (l : Line) := 2*l.2.1+l.2.2.1

def findPat (r b u : ℕ) : List (ℕ × ℕ) → Mask
  | [] => pat r b u 1176
  | (v,c)::rest => if u=v ∧ b=c then pat r c v 1176 else findPat r b u rest

lemma findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : findPat r b u ls = pat r b u 1176 := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,c⟩ := p
    rw [findPat]
    split
    · next h => rw [h.1,h.2]
    · exact ih

def cacheKeys : List (ℕ × ℕ) := [
  (600, 1), (600, 4), (600, 6), (600, 14), (600, 17), (600, 30),
  (601, 1), (601, 11), (601, 14), (601, 19), (601, 27), (601, 30),
  (602, 2), (602, 5), (602, 10), (602, 24), (602, 26), (603, 9),
  (603, 11), (603, 19), (603, 22), (603, 27), (604, 1), (604, 6),
  (604, 14), (604, 17), (604, 20), (604, 30)]

def laneMask (r : ℕ) (l : Line) : Mask :=
  let a := findPat r (start l%32) (slope l) cacheKeys
  (a.1 <<< (start l/32), a.2 <<< (start l/32))

def laneCover (r : ℕ) : List Line → Mask
  | [] => (0,0)
  | l::ls => combine (laneMask r l) (laneCover r ls)

def At (r : ℕ) (a : Mask) (Q : Quad → Prop) : Prop :=
  ∀ k : ℕ, (a.1.testBit k = true → ∃ v ∈ reps (32*k+r), Q v) ∧
    (a.2.testBit k = true → 1 < OMA.S_oeis_a282161.a (32*k+r))

lemma lane_point {r k : ℕ} {l : Line} (hl : ok l = true)
    (hk : start l/32 ≤ k) {i : ℕ}
    (h : ∃ w : ℕ, 0 < w ∧ start l%32+2*slope l*i+5*i^2+w^2=32*(k-start l/32)+r) :
    ∃ v ∈ reps (32*k+r), key v = tag l ∧ v.2.2.1 = l.2.2.1+i := by
  obtain ⟨j,hj,he⟩ := h
  have e : start l+2*slope l*i+5*i^2+j^2=32*k+r := by omega
  obtain ⟨t,y,z,q,b⟩ := l
  have hq : (12*((t*t:ℕ):ℤ))^2 + (5*(y:ℤ)-10*z)^2=(q:ℤ)^2 := of_decide_eq_true hl
  refine ⟨(t*t,y+2*i,z+i,j),?_,?_,rfl⟩
  · change P (32*k+r) (t*t) (y+2*i) (z+i) j
    refine ⟨hj,⟨t,rfl⟩,⟨q,?_⟩,?_⟩
    · push_cast at hq ⊢
      linear_combination hq
    · simp only [start,slope] at e
      linear_combination e
  · simp only [key,tag,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

lemma lane_sound {r : ℕ} (hr : r < 32) {l : Line} (hl : ok l = true) :
    At r (laneMask r l) (fun v => key v = tag l) := by
  intro k
  simp only [laneMask,findPat_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  have h := pat_sound hr (start l%32) (slope l) (k-start l/32) 1176
  constructor
  · rintro ⟨hk,hp⟩
    obtain ⟨i,_,hi⟩ := h.1 hp
    obtain ⟨v,hv,e,_⟩ := lane_point hl hk hi
    exact ⟨v,hv,e⟩
  · rintro ⟨hk,hp⟩
    obtain ⟨i,_,j,_,hne,hi,hj⟩ := h.2 hp
    obtain ⟨v,hv,_,ev⟩ := lane_point hl hk hi
    obtain ⟨w,hw,_,ew⟩ := lane_point hl hk hj
    exact (Set.one_lt_ncard (finite_reps _)).mpr
      ⟨v,hv,w,hw,by rintro rfl; omega⟩

lemma lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : At r (laneCover r ls) (fun v => key v ∈ ls.map tag) := by
  induction ls with
  | nil => intro k; simp [laneCover]
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ho
    simp only [List.map_cons,List.nodup_cons] at hd
    intro k
    have ha := lane_sound hr ho.1 k
    have hb := ih ho.2 hd.2 k
    simp only [laneCover,combine,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨v,hv,hvv⟩ := ha.1 h
        exact ⟨v,hv,List.mem_cons.mpr (.inl hvv)⟩
      · obtain ⟨v,hv,hvv⟩ := hb.1 h
        exact ⟨v,hv,List.mem_cons.mpr (.inr hvv)⟩
    · rintro ((h|h)|⟨h,h'⟩)
      · exact ha.2 h
      · exact hb.2 h
      obtain ⟨v,hv,hvv⟩ := ha.1 h
      obtain ⟨w,hw,hww⟩ := hb.1 h'
      exact (Set.one_lt_ncard (finite_reps _)).mpr
        ⟨v,hv,w,hw,by rintro rfl; exact hd.1 (hvv ▸ hww)⟩

lemma extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
    (e : (x ||| ((1 <<< lo)-1)) % (1 <<< hi) = (1 <<< hi)-1) :
    x.testBit k = true := by
  simp only [Nat.shiftLeft_eq, one_mul] at e
  have he := congrArg (fun z => Nat.testBit z k) e
  simpa [hk',Nat.not_lt.mpr hk] using he

lemma lane_interval {r : ℕ} {ls : List Line} (hr : r < 32)
    (cert : ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((laneCover r ls).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1)
    {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < a (32*k+r) := by
  obtain ⟨ho,hd,e⟩ := cert
  apply (lane_cover_sound hr ho hd k).2
  exact extract_bit hk hk' e
end A282161.Check
