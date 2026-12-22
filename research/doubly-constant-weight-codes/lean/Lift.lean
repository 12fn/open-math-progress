import Orbit
namespace DCW.P
variable (c : P)

def embed (a : W) : W :=
  ⟨c.g*c.p+a.a,c.g*c.p+a.b,c.g*c.q+a.i,c.g*c.q+a.j⟩

def embE (e : E) : E :=
  ⟨e.tag,c.g*c.nx e.tag+e.x,c.g*c.ny e.tag+e.y⟩

theorem embed_eq (a : W) : edges (c.embed a) = (edges a).map c.embE := by rfl

def dev (l : List W) := (List.range c.g).flatMap (fun r => l.map (c.rwrd r))

theorem dev_edges (l : List W) :
    (c.dev l).flatMap edges =
      (List.range c.g).flatMap (fun r => (l.flatMap edges).map (c.shift r)) := by
  simp only [dev,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,shifted]

theorem lift_code {l h : List W} (hg : 0 < c.g)
    (valid : ∀ a ∈ l, W.valid c.v c.s a)
    (mv : ∀ e ∈ l.flatMap edges, c.moving e)
    (nd : ((l.flatMap edges).map c.key).Nodup)
    (hole : Code c.w c.t h) :
    Code c.v c.s (c.dev l ++ h.map c.embed) := by
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hm|hm
    · obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hm
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp ha
      obtain ⟨ha,hb,hi,hj,hab,hij⟩ := valid a hmem
      have hr' := List.mem_range.mp hr
      exact ⟨bounded hg hr' ha,bounded hg hr' hb,bounded hg hr' hi,bounded hg hr' hj,
        fun e => hab (rot_inj hg hr' e), fun e => hij (rot_inj hg hr' e)⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      simpa [W.valid,embed,v,s] using hole.1 a ha
  · rw [List.flatMap_append,dev_edges, List.flatMap_map]
    simp only [embed_eq,← List.map_flatMap]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · apply List.nodup_flatMap.mpr
      constructor
      · intro r hr
        apply List.Nodup.map_on _ (List.Nodup.of_map _ nd)
        intro a ha b hb eq
        have hr' := List.mem_range.mp hr
        apply inj a ha b hb
        rw [← c.invariant hg hr' a,eq,c.invariant hg hr']
      · apply List.nodup_range.pairwise_of_forall_ne
        intro r hr u hu ne
        apply List.disjoint_left.mpr
        intro f hf hf'
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
        obtain ⟨b,hb,he⟩ := List.mem_map.mp hf'
        have hr' := List.mem_range.mp hr
        have hu' := List.mem_range.mp hu
        have eq : b = a := by
          apply inj b hb a ha
          rw [← c.invariant hg hu' b,he,c.invariant hg hr']
        subst b
        apply ne
        rcases mv a ha with hx|hy
        · exact free hg hr' hu' hx (congrArg E.x he.symm)
        · exact free hg hr' hu' hy (congrArg E.y he.symm)
    · apply List.Nodup.map_on _ hole.2
      rintro ⟨k,x,y⟩ _ ⟨k',x',y'⟩ _ eq
      simp only [embE,E.mk.injEq] at eq
      obtain ⟨rfl,a,b⟩ := eq
      simp_all only [Nat.add_right_inj]
    · intro a ha b hb eq
      obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
      have hm : c.moving (c.shift r e) := by
        simpa only [moving,shift,moves hg (List.mem_range.mp hr)] using mv e he
      rw [eq] at hm
      simp [moving,embE] at hm

theorem dev_len (l : List W) : (c.dev l).length = c.g*l.length := by
  simp [dev,List.length_flatMap]

end DCW.P
