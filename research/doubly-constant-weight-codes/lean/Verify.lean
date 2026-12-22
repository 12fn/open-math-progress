import Lift
namespace DCW

def merge (x y : ℕ) : ℕ :=
  if (x &&& y) == 1 then x ||| y else 0

structure Tracks (m : ℕ) (ks : List ℕ) : Prop where
  nd : ks.Nodup
  bit : ∀ i ∈ ks, m.testBit (i+1) = true

theorem merge_spec {x y : ℕ} {a b : List ℕ}
    (hx : x ≠ 0 → Tracks x a) (hy : y ≠ 0 → Tracks y b)
    (h : merge x y ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ Tracks (merge x y) (a ++ b) := by
  unfold merge at *
  split at h
  next e =>
    rw [if_pos e]
    have eq := eq_of_beq e
    have nx : x ≠ 0 := by intro u; simp [u] at eq
    have ny : y ≠ 0 := by intro u; simp [u] at eq
    obtain ⟨da,ba⟩ := hx nx
    obtain ⟨db,bb⟩ := hy ny
    refine ⟨nx,ny,⟨List.nodup_append.mpr ⟨da,db,?_⟩,?_⟩⟩
    · rintro i hi j hj rfl
      have bad := congrArg (fun z : ℕ => z.testBit (i+1)) eq
      change (x &&& y).testBit (i+1) = (2^0 : ℕ).testBit (i+1) at bad
      rw [Nat.testBit_and,ba i hi,bb i hj,Nat.testBit_two_pow] at bad
      simp at bad
    · intro i hi
      rw [Nat.testBit_or]
      rcases List.mem_append.mp hi with h'|h'
      · simp [ba i h']
      · simp [bb i h']
  next => contradiction

namespace P
variable (c : P)

def mark (e : E) : ℕ :=
  if e.x < c.g*c.nx e.tag ∨ e.y < c.g*c.ny e.tag then (1 <<< (c.key e + 1)) ||| 1 else 0

def small : List E → ℕ
  | [] => 1
  | e::l => merge (c.mark e) (small l)

theorem small_spec {l : List E} (h : c.small l ≠ 0) :
    (∀ e ∈ l, c.moving e) ∧ Tracks (c.small l) (l.map c.key) := by
  induction l with
  | nil => exact ⟨by simp,⟨by simp,by simp⟩⟩
  | cons e l ih =>
    have one : c.mark e ≠ 0 → Tracks (c.mark e) [c.key e] := by
      intro hn
      refine ⟨by simp,?_⟩
      intro i hi
      obtain rfl := List.mem_singleton.mp hi
      unfold mark at *
      split <;> simp_all [Nat.testBit_or,Nat.shiftLeft_eq]
    obtain ⟨nz,ns,tr⟩ := merge_spec one (fun h' => (ih h').2) h
    refine ⟨?_,tr⟩
    simp only [List.forall_mem_cons]
    refine ⟨?_,(ih ns).1⟩
    unfold mark at nz
    split at nz
    · assumption
    · contradiction

def mask : List W → ℕ
  | [] => 1
  | a::l =>
    if a.a < c.v ∧ a.b < c.v ∧ a.i < c.s ∧ a.j < c.s ∧ a.a ≠ a.b ∧ a.i ≠ a.j
    then merge (c.small (edges a)) (mask l) else 0

theorem mask_spec {l : List W} (h : c.mask l ≠ 0) :
    (∀ a ∈ l, W.valid c.v c.s a) ∧ (∀ e ∈ l.flatMap edges, c.moving e) ∧
    Tracks (c.mask l) ((l.flatMap edges).map c.key) := by
  induction l with
  | nil => exact ⟨by simp,by simp,⟨by simp,by simp⟩⟩
  | cons a l ih =>
    rw [mask] at h ⊢
    split at h
    next ha =>
      obtain ⟨nz,ns,tr⟩ := merge_spec (fun h' => (c.small_spec (l:=edges a) h').2)
        (fun h' => (ih h').2.2) h
      rw [if_pos ha,List.flatMap_cons,List.map_append]
      exact ⟨List.forall_mem_cons.mpr ⟨ha,(ih ns).1⟩,
        List.forall_mem_append.mpr ⟨(c.small_spec nz).1,(ih ns).2.1⟩,tr⟩
    next => contradiction

end P

def decode : ℕ → ℕ → List W
  | 0, _ => []
  | k+1, d => ⟨d%256,d/256%256,d/65536%512,d/33554432%512⟩ :: decode k (d/17179869184)

def data (ds : List (ℕ × ℕ)) := ds.flatMap (fun d => decode d.1 d.2)

def Has (v s m : ℕ) := ∃ l, Code v s l ∧ l.length = m

theorem empty (v s : ℕ) : Has v s 0 := ⟨[],⟨by simp,by simp⟩,rfl⟩

theorem extend (c : P) (ds : List (ℕ × ℕ)) {m n : ℕ} (hole : Has c.w c.t m)
    (hg : 0 < c.g) (count : c.g*(data ds).length+m = n) (check : c.mask (data ds) ≠ 0) :
    Has c.v c.s n := by
  obtain ⟨h,hc,hl⟩ := hole
  obtain ⟨val,mv,tr⟩ := c.mask_spec check
  exact ⟨_,c.lift_code hg val mv tr.nd hc,by rw [List.length_append,List.length_map,c.dev_len,hl,count]⟩

theorem optimal {v s : ℕ} (odd : v%2=1) (h : Has v s (s*(v-1)/4)) : Optimal v s :=
  ⟨h,upper odd⟩
end DCW
#print axioms DCW.extend
#print axioms DCW.optimal
