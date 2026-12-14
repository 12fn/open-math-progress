import SlowTracks
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}

lemma trace_loop {G : ℕ → ℕ} (hi : i ≤ j) :
    ∃ m : ℕ, ∃ f : ℕ → ℕ, G (f 0) = G i ∧ f m = j ∧
    Set.InjOn (G ∘ f) (Set.Iic m) ∧
    (∀ k ≤ m, i ≤ f k ∧ f k ≤ j) ∧
    (∀ k < m, f k < f (k+1) ∧ G (f k+1) = G (f (k+1))) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨0,fun _ => j,rfl,rfl,?_,fun _ _ => ⟨le_rfl,le_rfl⟩,fun k hk => by omega⟩
    intro x hx y hy he
    change x ≤ 0 at hx
    change y ≤ 0 at hy
    omega
  | of_succ i hij ih =>
    obtain ⟨m,f,h0,hend,hinj,hb,hstep⟩ := ih
    by_cases hx : ∃ t ≤ m, G (f t) = G i
    · obtain ⟨t,ht,ht'⟩ := hx
      refine ⟨m-t,fun k => f (t+k),ht',by dsimp only; rwa [Nat.add_sub_of_le ht],?_,?_,?_⟩
      · intro x hx y hy he
        change x ≤ m-t at hx
        change y ≤ m-t at hy
        exact Nat.add_left_cancel (hinj (show t+x ≤ m by omega) (show t+y ≤ m by omega) he)
      · intro k hk
        have := hb (t+k) (by omega)
        exact ⟨(Nat.le_succ _).trans this.1,this.2⟩
      exact fun k hk => hstep (t+k) (by omega)
    push Not at hx
    let g (k : ℕ) : ℕ := Nat.casesOn k i f
    refine ⟨m+1,g,rfl,hend,?_,?_,?_⟩
    · intro x h1 y h2 he
      change x ≤ m+1 at h1
      change y ≤ m+1 at h2
      cases x <;> cases y
      · rfl
      · exact (hx _ (by omega) he.symm).elim
      · exact (hx _ (by omega) he).elim
      exact congrArg Nat.succ (hinj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) he)
    · rintro (_|k) hk
      · exact ⟨le_rfl,hij.le⟩
      exact ⟨(Nat.le_succ _).trans (hb k (by omega)).1,(hb k (by omega)).2⟩
    rintro (_|k) hk
    · exact ⟨(hb 0 (Nat.zero_le _)).1,h0.symm⟩
    exact hstep k (by omega)

lemma sweep_to (hint : joint 2 ≤ X) (hxy : X ≤ Y) (hi : 2 ≤ i)
    (hgt : Y < joint i) : ∃ t u, SweepAt X Y i t u := by
  have hi' : 2 < i := hi.lt_of_ne (fun he => hgt.not_ge (by rw [← he]; omega))
  obtain ⟨t,ht,hti,hl,htail⟩ := final_before (P := fun j => joint j ≤ X) hint hi'
  have hs (j : ℕ) (hj : t < j) (hle : j ≤ i) : X < joint j := by
    rcases hle.eq_or_lt with rfl|h'
    · exact hxy.trans_lt hgt
    exact lt_of_not_ge (htail j hj h')
  have hex : ∃ u, t < u ∧ Y < joint u := ⟨i,hti,hgt⟩
  obtain ⟨hu,hh⟩ := Nat.find_spec hex
  have hu' := Nat.find_min' hex (show t < i ∧ Y < joint i from ⟨hti,hgt⟩)
  refine ⟨t,Nat.find hex,⟨ht,hu,hl,hh,fun j hj hj' => ?_⟩,hu',hs⟩
  exact ⟨hs j hj (hj'.le.trans hu'),le_of_not_gt (fun hlt => hj'.not_ge
    (Nat.find_min' hex ⟨hj,hlt⟩))⟩

#print axioms trace_loop


lemma finite_jumps (hnp : ¬Perm) (F : ℕ → ℕ) (X : ℕ) : Finite (Falls joint F X) := by
  obtain ⟨N,hN,ht⟩ := tail_joint hnp X
  let f (i : Falls joint F X) : Fin N :=
    ⟨i.val,lt_of_not_ge (fun hle => (ht (i.val+1) (Nat.le_succ_of_le hle)).not_ge i.property.2.2)⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (congrArg Fin.val he)

noncomputable def jumps (W U : ℕ) := Nat.card (Falls joint (fun v => v^W) U)

lemma jumps_min (W l M : ℕ) :
    ∃ A ≥ M, ∀ V ≥ A, jumps W (A^l) ≤ jumps W (V^l) := by
  let Z := {v | ∃ A ≥ M, jumps W (A^l) = v}
  obtain ⟨A,hA,he⟩ := Nat.sInf_mem (show Z.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨A,hA,fun X hx => he.le.trans
    (Nat.sInf_le (show jumps W (X^l) ∈ Z from ⟨X,hA.trans hx,rfl⟩))⟩

lemma jump_sweeps (hnp : ¬Perm) (hint : joint 2 ≤ X) (hw : W ≠ 0) :
    ∃ (S : Finset ℕ) (t₁ t₂ : ℕ → ℕ), S.Nonempty ∧ jumps W X ≤ S.card ∧
      (∀ i ∈ S, Sweep X (X^W) (t₁ i) (t₂ i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j := by
  classical
  have hxy := Nat.le_self_pow hw X
  by_cases hzero : jumps W X = 0
  · obtain ⟨N,hN,hg⟩ := tail_joint hnp (X^W)
    obtain ⟨t,u,hs⟩ := sweep_to hint hxy (by omega : 2 ≤ N) (hg N le_rfl)
    exact ⟨{N},fun _ => t,fun _ => u,Finset.singleton_nonempty _,by omega,
      fun _ _ => hs.toSweep,by simp⟩
  let F := fun v : ℕ => v^W
  let _ := finite_jumps hnp F X
  let _ := Fintype.ofFinite (Falls joint F X)
  let val : Falls joint F X → ℕ := fun j => j.val
  let S := (Finset.univ : Finset (Falls joint F X)).image val
  have hs : jumps W X = S.card := by
    unfold S
    rw [Finset.card_image_of_injective _ (show Function.Injective val from Subtype.val_injective),
      Finset.card_univ,← Nat.card_eq_fintype_card]
    rfl
  have hh (i : ℕ) (hi : i ∈ S) :
      ∃ t u, joint (i+1) ≤ X ∧ SweepAt X (X^W) i t u := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t,u,hsw⟩ := sweep_to hint hxy x.property.1 x.property.2.1
    exact ⟨t,u,x.property.2.2,hsw⟩
  choose! t₁ t₂ hm using hh
  exact ⟨S,t₁,t₂,Finset.card_pos.mp (by omega),hs.le,fun _ hi => (hm _ hi).2.toSweep,
    fun _ hi _ hj hij => (hm _ hi).2.separate (hm _ hj).2 (hm _ hi).1 hij⟩

#print axioms jump_sweeps

