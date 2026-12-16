import LocalWalks
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def TailTest (l k : ℕ) (P : ℕ → Prop) (Q E F : ℕ → ℕ) : Prop :=
  ∀ b M : ℕ, ∃ X ≥ M, ∃ N, ∀ j ≥ N, X < Q j ∧
    RoughLink l b k X (Q j) (Q (j+1)) (E j) (F j) False ∧
    (P (Q j) → (allThrough (Q j) (E j)).card^k < Q j) ∧
    ∀ s : ℕ, s.Prime → s ∣ E j → P s → (allThrough s (F j)).card^k < s

lemma tail_test (hnp : ¬Perm) (hr : Regime l B)
    {Q T : ℕ → ℕ} (ht : StrictMono T) (hf : ∀ j, Final (Q j) (T j))
    (hg : ∀ j, Shared (Q (j+1)) (T j+1)) {P : ℕ → Prop}
    (hk : 1 ≤ k) (hD : ∀ p ≥ D, P p → (termSet l p).card^k < p) :
    TailTest l k P Q (fun j => a (T j+1)) (fun j => a (T j+1+1)) := by
  intro b M
  obtain ⟨U,hs⟩ := seal_exists hnp b
  let X := max (max B U) (max D (max (joint 2) M))
  have hl := hr.1
  have hx : B ≤ X := by unfold X; omega
  have hx' := hr.2.1.trans hx
  have hd : D ≤ X := by unfold X; omega
  have hle : joint 2 ≤ X := by unfold X; omega
  obtain ⟨i,hi⟩ := last_shared hnp (lg_le (joint_spec (by decide : 2 ≤ 2)).2.1.pos
    (hle.trans (Nat.le_self_pow (by omega : l ≠ 0) X)))
  have hem : termSet 1 X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨ha,hb⟩ := mem_termSet.mp hu
    exact ha.not_ge (by simpa using hb)
  have he : (termSet 1 X).card^k < X := by
    rw [hem,Finset.card_empty,zero_pow (by omega : k ≠ 0)]; omega
  have estimate (j s : ℕ) (hj : i ≤ j) (hp : s.Prime) (hdv : s ∣ a j) (hP : P s) :
      (allThrough s (a (j+1))).card^k < s := by
    have hi' := hi.1.trans hj
    have hx'' := hi.rough hr hx le_rfl hj hp hdv
    have hy := (hr.2.2.1 _ (hx.trans hx''.le)).2 j hi' s hp hdv le_rfl
    exact (Nat.pow_le_pow_left (count_through hi' hp hdv le_rfl hy) _).trans_lt
      (hD s (hd.trans hx''.le) hP)
  refine ⟨X,by unfold X; omega,i+1,fun j hj => ?_⟩
  have hj' : i < T j := lt_of_lt_of_le hj (ht.id_le j)
  have hp := (hf j).1
  exact ⟨hi.rough hr hx le_rfl hj'.le hp.2.1 hp.2.2.1,
    hi.link hr hx le_rfl hs (by unfold X; omega) hj' (hf j) (hg j) he (fun h => h.elim),
    estimate _ _ hj'.le hp.2.1 hp.2.2.1,
    fun s => estimate _ s (by omega : i ≤ T j+1)⟩

def OneWalk (l : ℕ) : Prop :=
  ∃ Q E F : ℕ → ℕ, Function.Injective Q ∧ Function.Injective E ∧
    ∀ k ≥ 1, (∃ U ≥ 1, TailTest l k (FewDesertsNear l U) Q E F) ∧
      (Few (desertCount l) → TailTest l k (fun _ => True) Q E F)

lemma Regime.one_walk (hr : Regime l B) (hnp : ¬Perm) : OneWalk l := by
  obtain ⟨Q,T,ht,hf,hg⟩ := final_path hnp
  refine ⟨Q,fun j => a (T j+1),fun j => a (T j+1+1),?_,?_,fun k hk => ?_⟩
  · intro j v he
    apply ht.injective
    exact le_antisymm ((hf v).2 _ (he ▸ (hf j).1)) ((hf j).2 _ (he.symm ▸ (hf v).1))
  · intro j v he
    exact ht.injective (Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos _))
      (Set.mem_Ici.mpr (Nat.succ_pos _)) he))
  obtain ⟨U,hu,D,hD⟩ := local_terms hr l k hk
  refine ⟨⟨U,hu,tail_test hnp hr ht hf hg hk hD⟩,fun hd => ?_⟩
  obtain ⟨M,hM⟩ := term_count_few (sparse_powers hr hd l) k hk
  exact tail_test hnp hr ht hf hg (D := M) hk (fun p hp _ => hM p hp)

#print axioms Regime.one_walk

def WalkBands (l : ℕ) : Prop :=
  ∀ k ≥ 1, ∀ m : ℕ, ∀ d ≥ 1, ∃ U ≥ 1, ∀ b : ℕ, ∃ T, ∀ X ≥ T,
    FewDesertsNear l U X → ∀ Y ≥ X, Y ≤ X^d → ChainAt l b k m Y

lemma LocalWalks.bands (h : LocalWalks l) : WalkBands l := by
  intro k hk m d hd
  obtain ⟨U,hu,hU⟩ := h k hk m
  refine ⟨d*U,Nat.mul_pos hd hu,fun b => ?_⟩
  obtain ⟨T,hT⟩ := hU b
  refine ⟨max 1 T,fun X hx hq Y hy hhi => ?_⟩
  have hh := hq.move hu hd (by omega) (hy.trans (Nat.le_self_pow (by omega) _)) hhi
  rcases hT Y (by omega) with hc | ⟨A,ha,h1,h2,he⟩
  · exact hc
  exact ((hh A ha h1 h2).not_ge he).elim

theorem joint_obstructions (hnp : ¬Perm) :
    ∃ l ≥ 2, PowerProfile l ∧ OneWalk l ∧ LocalWalks l ∧ WalkBands l := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  have hw := hr.local_walks hnp
  exact ⟨l,hr.1,hr.profile hnp,hr.one_walk hnp,hw,hw.bands⟩

theorem perm_of_sparse_windows
    (h : ∀ l ≥ 2, ∃ k ≥ 1, ∃ m, ∃ d ≥ 1, ∀ U ≥ 1, ∃ b, ∀ T, ∃ X ≥ T,
      FewDesertsNear l U X ∧ ∃ Y ≥ X, Y ≤ X^d ∧ ¬ ChainAt l b k m Y) : Perm := by
  by_contra hn
  obtain ⟨l,hl,_,_,_,hb⟩ := joint_obstructions hn
  obtain ⟨k,hk,m,d,hd,h⟩ := h l hl
  obtain ⟨U,hu,hU⟩ := hb k hk m d hd
  obtain ⟨b,hb⟩ := h U hu
  obtain ⟨T,hT⟩ := hU b
  obtain ⟨X,hx,hq,Y,hy,hhi,hno⟩ := hb T
  exact hno (hT X hx hq Y hy hhi)

#print axioms joint_obstructions
#print axioms perm_of_sparse_windows
