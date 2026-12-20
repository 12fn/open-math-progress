import Verify
namespace MM

abbrev Colour := Fin 3
abbrev Word := List Colour

def total (j : Nat) : List Nat → Word → Nat
  | c::cs, a::s => valAt c j a.val + total j cs s
  | _, _ => 0

def Good (p : List Nat) :=
  ∀ x y : Word, x.length = p.length → y.length = p.length →
    (∀ j, j < 7 → total j p x = total j p y) → x = y

def Valid (p : List Nat) := ∀ c ∈ p, c < 81

def Best (p : List Nat) :=
  p.length = 7 ∧ Valid p ∧ Good p ∧
  ∀ q, q.length = 7 → Valid q → Good q → rank q ≤ rank p

def Closed (p : List Nat) := ∀ s, ¬Best (s ++ p)

theorem good_tail {a : Nat} {p} (g : Good (a::p)) : Good p := by
  intro x y u v e
  have h := g (0::x) (0::y) (by simp [u]) (by simp [v]) (fun j hj => by
    simp only [total, e j hj])
  exact (List.cons.inj h).2

theorem good_suffix (s p : List Nat) (g : Good (s ++ p)) : Good p := by
  induction s with
  | nil => exact g
  | cons _ _ ih => exact ih (good_tail g)


theorem transport {p q : List Nat} (h : p.Perm q) {x y : Word}
    (hx : x.length = q.length) (hy : y.length = q.length) :
    ∃ u v : Word, u.length = p.length ∧ v.length = p.length ∧ (u = v → x = y) ∧
      ∀ j, total j p u = total j q x ∧ total j p v = total j q y := by
  induction h generalizing x y with
  | nil => exact ⟨x,y,hx,hy,id,fun _ => ⟨rfl,rfl⟩⟩
  | cons a _ ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      cases y with
      | nil => simp at hy
      | cons d y =>
        obtain ⟨u,v,hu,hv,uv,e⟩ := ih (Nat.succ.inj hx) (Nat.succ.inj hy)
        refine ⟨c::u,d::v,by simp [hu],by simp [hv],?_,fun j => ?_⟩
        · simp only [List.cons.injEq]
          exact fun k => ⟨k.1,uv k.2⟩
        · simp only [total, (e j).1, (e j).2, and_self]
  | trans _ _ ih ik =>
    obtain ⟨s,t,hs,ht,st,e⟩ := ik hx hy
    obtain ⟨u,v,hu,hv,uv,f⟩ := ih hs ht
    exact ⟨u,v,hu,hv,st ∘ uv,fun j =>
      ⟨(f j).1.trans (e j).1,(f j).2.trans (e j).2⟩⟩
  | swap a b l =>
    match x, y with
    | c::d::s, f::k::t =>
      refine ⟨d::c::s,k::f::t,hx,hy,?_,fun j => ?_⟩
      · simp only [List.cons.injEq]
        exact fun h => ⟨h.2.1,h.1,h.2.2⟩
      · simp only [total]
        constructor <;> omega
    | [], _ | [_], _ => simp at hx
    | _, [] | _, [_] => simp at hy

theorem good_perm {p q : List Nat} (h : p.Perm q) (g : Good p) : Good q := by
  intro x y hx hy e
  obtain ⟨u,v,hu,hv,uv,f⟩ := transport h hx hy
  exact uv (g u v hu hv fun j hj => (f j).1.trans ((e j hj).trans (f j).2.symm))

theorem rank_mono {p q} (h : rank p < rank q) (s : List Nat) :
    rank (s ++ p) < rank (s ++ q) := by
  induction s with
  | nil => exact h
  | cons _ _ ih =>
    simp only [List.cons_append,rank]
    omega

theorem no_double (a : Nat) (p : List Nat) : ¬Good (a::a::p) := by
  intro g
  let z : Word := List.replicate p.length 0
  have h := g (0::1::z) (1::0::z) (by simp [z]) (by simp [z]) (fun j _ => by
    simp only [total]
    omega)
  have : (0:Colour) = 1 := (List.cons.inj h).1
  contradiction

theorem best_next {s p : List Nat} {a : Nat} (g : Best (s ++ a::p)) : a < p.headD 81 := by
  have valid := g.2.1 a (by simp)
  cases p with
  | nil => exact valid
  | cons b p =>
    change a < b
    have pm : (s ++ a::b::p).Perm (s ++ b::a::p) :=
      List.Perm.append_left s (List.Perm.swap _ _ _)
    have mx := g.2.2.2 _ (pm.length_eq.symm.trans g.1)
      (fun _ hx => g.2.1 _ (pm.mem_iff.mpr hx)) (good_perm pm g.2.2.1)
    have ne : a ≠ b := by
      intro ab
      subst b
      exact no_double a p (good_suffix s _ g.2.2.1)
    by_cases h : a < b
    · exact h
    · have inc : rank (a::b::p) < rank (b::a::p) := by simp only [rank]; omega
      exact False.elim (Nat.not_le_of_lt (rank_mono inc s) mx)

theorem branch (p : List Nat) (hp : p.length < 7) (h : Region Closed p 0 (p.headD 81)) :
    Closed p := by
  intro s e
  have l := e.1
  rw [List.length_append] at l
  cases er : s.reverse with
  | nil =>
    have := congrArg List.length er
    simp only [List.length_reverse,List.length_nil] at this
    omega
  | cons a t =>
    have eq := congrArg List.reverse er
    simp at eq
    rw [eq,List.append_assoc] at e
    exact h a (Nat.zero_le _) (by simpa using best_next (p:=p) (a:=a) (s:=t.reverse) e) t.reverse e

theorem rank_bound {p} (v : Valid p) : rank p < 81^p.length := by
  induction p with
  | nil => decide
  | cons a p ih =>
    have ha := v a (by simp)
    have hx := ih fun x h => v x (by simp [h])
    rw [List.length_cons,Nat.pow_succ,rank]
    omega

theorem has_best (p) (l : List.length p = 7) (v : Valid p) (g : Good p) :
    ∃ q, Best q := by
  suffices h : ∀ n : Nat, ∀ s, s.length = 7 → Valid s → Good s →
      81^7 ≤ rank s + n → ∃ q, Best q from h (81^7) p l v g (by omega)
  intro n
  induction n with
  | zero =>
    intro s hs vs _ he
    have b := rank_bound vs
    rw [hs] at b
    omega
  | succ n ih =>
    intro s hs vs gs he
    by_cases e : ∃ t, t.length = 7 ∧ Valid t ∧ Good t ∧ rank s < rank t
    · obtain ⟨t,ht,vt,gt,lt⟩ := e
      exact ih t ht vt gt (by omega)
    · refine ⟨s,hs,vs,gs,?_⟩
      intro t ht vt gt
      exact Nat.le_of_not_lt fun lt => e ⟨t,ht,vt,gt,lt⟩

theorem ins_perm (c : Nat) (p : List Nat) : (ins c p).Perm (c::p) := by
  induction p with
  | nil => exact List.Perm.refl _
  | cons a p ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons a ih).trans (List.Perm.swap _ _ _)

theorem ordered_perm (p : List Nat) : (ordered p).Perm p := by
  induction p with
  | nil => exact List.Perm.refl _
  | cons a p ih => exact (ins_perm _ _).trans (List.Perm.cons a ih)

theorem small3 (x : Nat) : x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
theorem small4 (x : Nat) : x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega

theorem rots {m} (ok : permOK m) (i) (hi : i < 4) :
    ∃ j, j < 4 ∧ rot m j = i := by
  have all : ∀ a b c d i : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a = i ∨ b = i ∨ c = i ∨ d = i := by decide +kernel
  let r := fun j => (⟨rot m j, Nat.mod_lt _ (by decide)⟩ : Fin 4)
  simp only [permOK, Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  rcases all (r 0) (r 1) (r 2) (r 3) ⟨i,hi⟩
      (ab ∘ congrArg Fin.val) (ac ∘ congrArg Fin.val) (ad ∘ congrArg Fin.val)
      (bc ∘ congrArg Fin.val) (bd ∘ congrArg Fin.val) (cd ∘ congrArg Fin.val) with h|h|h|h
  · exact ⟨0,by decide,congrArg Fin.val h⟩
  · exact ⟨1,by decide,congrArg Fin.val h⟩
  · exact ⟨2,by decide,congrArg Fin.val h⟩
  · exact ⟨3,by decide,congrArg Fin.val h⟩

def undo (m : Nat) (x : Colour) : Colour :=
  if x.val = recol m 0 then 0 else if x.val = recol m 1 then 1 else 2

theorem colour_rules {m} (ok : permOK m) :
    (∀ a, a < 3 → recol m a < 3) ∧
    (∀ x : Colour, recol m (undo m x).val = x.val) ∧
    (∀ a b, a < 3 → b < 3 → recol m a = recol m b → a = b) := by
  simp only [permOK, Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,ab⟩,ac⟩,bc⟩ := ok
  refine ⟨?_,?_,?_⟩
  · intro a h
    rcases small3 a h with rfl|rfl|rfl <;> assumption
  · intro x
    unfold undo
    split
    · exact Eq.symm (by assumption)
    split
    · exact Eq.symm (by assumption)
    change recol m 2 = x.val
    omega
  · intro a b ha hb
    rcases small3 a ha with rfl|rfl|rfl <;> rcases small3 b hb with rfl|rfl|rfl <;> omega

theorem move_rule {m} (ok : permOK m) (x) :
    move m x < 81 ∧ ∀ j, j < 4 → digit (move m x) j = recol m (digit x (rot m j)) := by
  have h (i) := (colour_rules ok).1 (digit x (rot m i)) (Nat.mod_lt _ (by decide))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  constructor
  · unfold move
    dsimp
    omega
  · intro j hj
    rcases small4 j hj with rfl|rfl|rfl|rfl <;> unfold move digit <;>
      simp only [Nat.pow_zero,Nat.pow_one,show (3:Nat)^2=9 by decide,
                 show (3:Nat)^3=27 by decide] <;>
      unfold digit at h0 h1 h2 h3 <;> omega

theorem feature_move {m} (ok : permOK m) (i) (hi : i < 7) :
    ∃ j, j < 7 ∧ ∀ c (x : Colour), valAt c i (undo m x).val = valAt (move m c) j x.val := by
  obtain ⟨range,inv,inj⟩ := colour_rules ok
  by_cases h : i < 4
  · obtain ⟨j,hj,rj⟩ := rots ok i h
    refine ⟨j,by omega,?_⟩
    intro c x
    have iff : digit c i = (undo m x).val ↔ recol m (digit c i) = x.val :=
      ⟨fun e => by rw [e,inv], fun e => inj _ _ (Nat.mod_lt _ (by decide))
        (undo m x).isLt (e.trans (inv x).symm)⟩
    simp only [valAt,h,hj,if_true,(move_rule ok c).2 j hj,rj,iff]
  · have a : i-4 < 3 := by omega
    have r := range _ a
    refine ⟨recol m (i-4)+4,by omega,?_⟩
    intro c x
    have iff : i = (undo m x).val+4 ↔ recol m (i-4)+4 = x.val+4 := by
      constructor
      · intro he
        rw [show i-4 = (undo m x).val by omega,inv]
      · intro he
        have := inj _ _ a (undo m x).isLt ((Nat.add_right_cancel he).trans (inv x).symm)
        omega
    simp only [valAt,h,if_false,show ¬recol m (i-4)+4 < 4 by omega,iff]

theorem good_move {m} (ok : permOK m) {p} (g : Good p) : Good (p.map (move m)) := by
  intro x y hx hy e
  have prop (i) (hi : i < 7) :
      total i p (x.map (undo m)) = total i p (y.map (undo m)) := by
    obtain ⟨j,hj,atj⟩ := feature_move ok i hi
    have transform (l : List Nat) (z : Word) :
        total i l (z.map (undo m)) = total j (l.map (move m)) z := by
      induction l generalizing z with
      | nil => simp [total]
      | cons c l ih => cases z <;> simp [total,atj,ih]
    rw [transform,transform,e j hj]
  simp only [List.length_map] at hx hy
  have u := g _ _ (by simpa using hx) (by simpa using hy) prop
  let f := fun a : Colour => (⟨recol m a.val,(colour_rules ok).1 _ a.isLt⟩ : Colour)
  have inv : f ∘ undo m = id := funext fun x => Fin.ext ((colour_rules ok).2.1 x)
  simpa only [List.map_map,inv,List.map_id] using congrArg (List.map f) u

theorem better_sound {p m} (h : better p m) : Closed p := by
  simp only [better,Bool.and_eq_true,decide_eq_true_eq] at h
  intro s e
  let v := (s ++ p).map (move m)
  let q := (s.map (move m)) ++ ordered (p.map (move m))
  have perm : q.Perm v := by
    unfold v q
    rw [List.map_append]
    exact List.Perm.append_left _ (ordered_perm _)
  have mv : Valid v := by
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact (move_rule h.1 d).1
  have ub := e.2.2.2 q (perm.length_eq.trans (by simpa only [v,List.length_map] using e.1))
    (fun c hc => mv c (perm.mem_iff.mp hc)) (good_perm perm.symm (good_move h.1 e.2.2.1))
  have mono (u w : List Nat) (ht : rank u < rank w) (t : List Nat) (vt : Valid t) :
      rank (t ++ u) < rank (t.map (move m) ++ w) := by
    induction t with
    | nil => exact ht
    | cons c t ih =>
      simp only [List.cons_append,List.map_cons,rank]
      have : c < 81 := by
        exact vt c (by simp)
      have ih2 := ih (fun d hd => vt d (by simp [hd]))
      omega
  exact Nat.not_le_of_lt (mono _ _ h.2 s (fun d hd => e.2.1 d (by simp [hd]))) ub
