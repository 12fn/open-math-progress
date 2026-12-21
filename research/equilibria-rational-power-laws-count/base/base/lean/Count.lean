import Complete
noncomputable section
namespace Cel
variable {I : Type} [LinearOrder I] [OrderTop I] {H : Heights I} {i j : I}
def NX (H : Heights I) (i : I) := if i = ⊤ then (H.T+3*H.h i)/2 else H.c i
def NY (H : Heights I) (i : I) := if i = ⊤ then (H.T-H.h i)/2 else H.c i

lemma ny_pos (H : Heights I) (i : I) : 0 < NY H i := by
  unfold NY
  split
  · linarith [H.big,H.pos i,H.low i,H.high i,H.cp i]
  exact H.cp i

lemma ny_mono (H : Heights I) : StrictMono (NY H) := by
  intro i j ij
  rw [NY,if_neg (ne_top_of_lt ij),NY]
  split
  · linarith [H.big,H.low j,H.pos j,H.high i]
  exact H.lt ij
omit [OrderTop I] in
lemma diff_mono (H : Heights I) : StrictMono (fun i => H.c i-H.h i) := by
  intro i j ij
  dsimp; linarith [H.sep ij,H.low j,H.pos i]
omit [OrderTop I] in
lemma diff_pos (H : Heights I) (i : I) : 0 < H.c i-H.h i := by
  linarith [H.low i,H.mid i]

lemma sep_node (H : Heights I) (k : I) (_ij : i < j)
    (x : NX H k = H.c i-H.h i+H.h j) (y : NY H k = H.c i-H.h i) : False := by
  unfold NX at x
  unfold NY at y
  by_cases e : k = ⊤
  · rw [if_pos e] at y
    linarith [H.big,H.low k,H.pos k,H.pos i,H.high i]
  rw [if_neg e] at x y
  linarith [H.pos j]

lemma node_X (H : Heights I) (i : I) (t : Mu 2) : (node H i t).x.1 = NX H i := by
  unfold NX; split <;> simp_all [node,leftA]
lemma node_Y (H : Heights I) (i : I) (t : Mu 2) : (node H i t).y.1 = NY H i := by
  unfold NY; split <;> simp_all [node,leftB]

lemma build_inj (H : Heights I) : Function.Injective (build H) := by
  intro p q e
  have x := congrArg (fun s => s.x.1) e
  have y := congrArg (fun s => s.y.1) e
  have w (i : I) := congrArg (fun s => (s.w i).2) e
  clear e
  rcases p with _|⟨i,t⟩|⟨i,t⟩|⟨⟨⟨i,k⟩,ik⟩,t,v⟩ <;>
    rcases q with _|⟨j,u⟩|⟨j,u⟩|⟨⟨⟨j,l⟩,jl⟩,u,z⟩ <;>
    simp only [build,node_X,node_Y,base,solo,duo,Prod.fst_zero,r_fst] at x y
  · rfl
  · exact False.elim ((H.pos j).ne x)
  · exact False.elim ((ny_pos H j).ne y)
  · exact False.elim ((diff_pos H j).ne y)
  · exact False.elim ((H.pos i).ne' x)
  · have ij := H.mono.injective x
    subst j
    have tu : t = u := Subtype.ext (by simpa [build,solo] using w i)
    rw [tu]
  · exact False.elim ((ny_pos H j).ne y)
  · exact False.elim ((diff_pos H j).ne y)
  · exact False.elim ((ny_pos H i).ne' y)
  · exact False.elim ((ny_pos H i).ne' y)
  · have ij := (ny_mono H).injective y
    subst j
    have tu : t = u := Subtype.ext (by simpa [build,node] using w i)
    rw [tu]
  · exact False.elim (sep_node H i jl x y)
  · exact False.elim ((diff_pos H i).ne' y)
  · exact False.elim ((diff_pos H i).ne' y)
  · exact False.elim (sep_node H j ik x.symm y.symm)
  · have ij : i = j := (diff_mono H).injective y
    subst j
    have kl := H.mono.injective (add_left_cancel x)
    subst l
    have ne : k ≠ i := (show i < k from ik).ne'
    have tu : t = u := Subtype.ext (by simpa [build,duo] using w i)
    have vz : v = z := Subtype.ext (by simpa [build,duo,ne] using w k)
    rw [tu,vz]

def cellsEquiv (H : Heights I) : Label I ≃ {s // Good H s} :=
  Equiv.ofBijective (fun p => ⟨build H p,build_good H p⟩)
    ⟨fun _ _ h => build_inj H (congrArg Subtype.val h),by
      rintro ⟨s,g⟩
      obtain ⟨p,h⟩ := g.complete
      exact ⟨p,Subtype.ext h⟩⟩

def rootsEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Mu n := by
  let f : Fin n → Mu n := fun i =>
    ⟨((i.val:ℝ)/n*(1:ℝ) : ℝ), (AddCircle.nsmul_eq_zero_iff hn).mpr ⟨i.val,i.isLt,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    have e := congrArg Subtype.val h
    have mem (k : Fin n) : (k.val:ℝ)/n*1 ∈ Set.Ico 0 (0+1 : ℝ) := by
      rw [mul_one,zero_add]
      exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)⟩
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem i) (mem j)).mp e
    rw [mul_one,mul_one] at eq
    apply Fin.ext
    exact_mod_cast (div_left_inj' (show (n:ℝ) ≠ 0 by positivity)).mp eq
  · rintro ⟨z,h⟩
    obtain ⟨i,hi,e⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp h
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩

def splitPair (I : Type) [LinearOrder I] :
    I ⊕ Pairs I ⊕ Pairs I ≃ I × I := by
  let f : I ⊕ Pairs I ⊕ Pairs I → I × I
    | .inl i => (i,i)
    | .inr (.inl p) => p.val
    | .inr (.inr p) => p.val.swap
  let g : I × I → I ⊕ Pairs I ⊕ Pairs I := fun (i,j) =>
    if h : i < j then .inr (.inl ⟨(i,j),h⟩)
    else if h : j < i then .inr (.inr ⟨(j,i),h⟩) else .inl i
  refine ⟨f,g,?_,?_⟩
  · rintro (i|⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)
    · simp [f,g]
    · change i < j at h; simp [f,g,h]
    · change i < j at h; simp [f,g,h,h.not_gt]
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · simp [f,g,h]
    · simp [f,g]
    · simp [f,g,h,h.not_gt]

lemma count (H : Heights I) [Finite I] :
    2 * Nat.card {s // Good H s} =
      9 * Nat.card I ^ 2 + Nat.card I + 2 := by
  let e2 := rootsEquiv (show 0 < 2 by decide)
  let e3 := rootsEquiv (show 0 < 3 by decide)
  let := Finite.of_equiv _ e2
  let := Finite.of_equiv _ e3
  have pair := Nat.card_congr (splitPair I)
  rw [Nat.card_sum,Nat.card_sum,Nat.card_prod] at pair
  rw [← Nat.card_congr (cellsEquiv H)]
  unfold Label
  simp only [Nat.card_sum,Nat.card_prod,← Nat.card_congr e2,← Nat.card_congr e3,
    Nat.card_fin,Nat.card_unique]
  linarith

end Cel
