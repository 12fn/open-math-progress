import Lower

namespace MM

def black : Word → Word → Nat
  | a::q,b::s => (if a=b then 1 else 0) + black q s
  | _,_ => 0

def freq (a : Colour) : Word → Nat
  | [] => 0
  | b::s => (if a=b then 1 else 0) + freq a s

def overlap (q s : Word) :=
  min (freq 0 q) (freq 0 s) + min (freq 1 q) (freq 1 s) + min (freq 2 q) (freq 2 s)

def response (q s : Word) := (black q s, overlap q s)
def answers (qs : List Word) (s : Word) := qs.map (fun q => response q s)

def Solves (qs : List Word) : Prop :=
  (∀ q ∈ qs, q.length = 7) ∧ ∀ s t : Word, s.length = 7 → t.length = 7 →
    answers qs s = answers qs t → s = t

def column (a b c d : Colour) := a.val + 3*b.val + 9*c.val + 27*d.val

def matrix : Word → Word → Word → Word → List Nat
  | a::x,b::y,c::z,d::w => column a b c d :: matrix x y z w
  | _,_,_,_ => []

theorem matrix_valid (x y z w : Word) : Valid (matrix x y z w) := by
  induction x generalizing y z w with
  | nil => simp [matrix,Valid]
  | cons a x ih =>
    match y,z,w with
    | b::y,c::z,d::w =>
      intro i hi
      simp only [matrix,List.mem_cons] at hi
      rcases hi with rfl|hi
      · unfold column
        omega
      · exact ih y z w _ hi
    | [],_,_ | _,[],_ | _,_,[] => simp [matrix,Valid]

theorem matrix_len (x y z w : Word) (u : x.length = y.length) (v : x.length = z.length)
    (r : x.length = w.length) : (matrix x y z w).length = x.length := by
  induction x generalizing y z w with
  | nil => rfl
  | cons a x ih =>
    match y,z,w with
    | b::y,c::z,d::w =>
      exact congrArg Nat.succ (ih y z w (Nat.succ.inj u) (Nat.succ.inj v) (Nat.succ.inj r))
    | [],_,_ => simp at u
    | _,[],_ => simp at v
    | _,_,[] => simp at r

theorem digits (a b c d : Colour) :
    digit (column a b c d) 0 = a.val ∧ digit (column a b c d) 1 = b.val ∧
    digit (column a b c d) 2 = c.val ∧ digit (column a b c d) 3 = d.val := by
  simp only [digit,column,Nat.pow_zero,Nat.pow_one,show (3:Nat)^2=9 by decide,
             show (3:Nat)^3=27 by decide]
  omega

theorem matrix_black (x y z w t : Word) (u : x.length = y.length) (v : x.length = z.length)
    (r : x.length = w.length) :
    let p := matrix x y z w
    total 0 p t = black x t ∧ total 1 p t = black y t ∧
    total 2 p t = black z t ∧ total 3 p t = black w t := by
  induction x generalizing y z w t with
  | nil =>
    simp [eq_comm (a:=(0:Nat))] at u v r
    subst y z w
    cases t <;> simp [matrix,total,black]
  | cons a x ih =>
    match y,z,w with
    | b::y,c::z,d::w =>
      cases t with
      | nil => simp [matrix,total,black]
      | cons h t =>
        obtain ⟨e,f,g,k⟩ := ih y z w t (Nat.succ.inj u) (Nat.succ.inj v) (Nat.succ.inj r)
        obtain ⟨a0,b1,c2,d3⟩ := digits a b c d
        simp [matrix,total,black,valAt,e,f,g,k,a0,b1,c2,d3,Fin.val_inj]
    | [],_,_ => simp at u
    | _,[],_ => simp at v
    | _,_,[] => simp at r

theorem hist_eq (a : Colour) (p : List Nat) (x : Word) (h : x.length = p.length) :
    total (a.val+4) p x = freq a x := by
  induction p generalizing x with
  | nil => simp at h; subst x; rfl
  | cons c p ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      simp [total,valAt,freq,ih x (Nat.succ.inj h),Fin.val_inj, show ¬a.val+4 < 4 by omega]

theorem four_good {x y z w : Word} (h : Solves [x,y,z,w]) :
    (matrix x y z w).length = 7 ∧ Good (matrix x y z w) := by
  obtain ⟨l,solve⟩ := h
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at l
  obtain ⟨hx,hy,hz,hw⟩ := l
  have u := hx.trans hy.symm
  have v := hx.trans hz.symm
  have r := hx.trans hw.symm
  have len := (matrix_len x y z w u v r).trans hx
  refine ⟨len,?_⟩
  intro s t hs ht e
  have counts (a : Colour) : freq a s = freq a t := by
    rw [← hist_eq a _ s hs,← hist_eq a _ t ht]
    exact e _ (by omega)
  obtain ⟨a,b,c,d⟩ := matrix_black x y z w s u v r
  obtain ⟨j,k,m,n⟩ := matrix_black x y z w t u v r
  apply solve s t (hs.trans len) (ht.trans len)
  simp only [answers, List.map_cons,List.map_nil,response,overlap,counts,
    ← a,← b,← c,← d,← j,← k,← m,← n,e 0 (by decide),e 1 (by decide),
    e 2 (by decide),e 3 (by decide)]

theorem no_short (empty : Closed []) (qs : List Word) (h : Solves qs) : 5 ≤ qs.length := by
  by_cases le : qs.length ≤ 4
  · let extra := List.replicate (4-qs.length) (List.replicate 7 (0:Colour))
    have padded : Solves (qs ++ extra) := by
      constructor
      · intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact h.1 q hq
        · simp [extra] at hq
          simp [hq]
      · intro s t hs ht e
        simp only [answers,List.map_append] at e
        exact h.2 s t hs ht (List.append_inj_left e (by simp [answers]))
    have eq : (qs ++ extra).length = 4 := by simp only [extra,List.length_append,List.length_replicate]; omega
    suffices imp : ∀ r : List Word, r.length = 4 → Solves r → False from
      False.elim (imp _ eq padded)
    intro r len sol
    match r with
    | [x,y,z,w] =>
      obtain ⟨l,g⟩ := four_good sol
      obtain ⟨q,b⟩ := has_best _ l (matrix_valid x y z w) g
      exact empty q (by simpa)
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  · omega

end MM
