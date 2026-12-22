import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Hosts
open Finset
variable {ι α : Type}

/-- Candidate clades for each row are disjoint within rows. Between rows,
intersections imply inclusion in one direction. -/
def Candidates (I : Finset ι) (C : ι → Finset (Finset α)) : Prop :=
  (∀ i ∈ I, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b → Disjoint a b) ∧
  (∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ C i, ∀ b ∈ C j, ¬ Disjoint a b → a ⊆ b ∨ b ⊆ a)

/-- Choose one clade for every row with no intersections. -/
theorem selectRows (I : Finset ι) (C : ι → Finset (Finset α))
    (cand : Candidates I C) (many : ∀ i ∈ I, I.card ≤ (C i).card) :
    ∃ f : ι → Finset α, (∀ i ∈ I, f i ∈ C i) ∧
       ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j) := by
  classical
  induction I using Finset.strongInductionOn generalizing C with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|⟨u,hu⟩
    · subst I; exact ⟨fun _ => ∅, by simp⟩
    have ex : (I.biUnion C).Nonempty := by
      obtain ⟨a,ha⟩ := card_pos.mp ((card_pos.mpr ⟨u,hu⟩).trans_le (many u hu))
      exact ⟨a,mem_biUnion.mpr ⟨u,hu,ha⟩⟩
    obtain ⟨a,ha,minimal⟩ := exists_min_image _ Finset.card ex
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp ha
    let B (j : ι) := (C j).filter (Disjoint a)
    have cut (j : ι) (hj : j ∈ I) (b : Finset α) (hb : b ∈ C j)
        (meet : ¬Disjoint a b) : a ⊆ b := by
      rcases cand.2 i hi j hj a ai b hb meet with h|h
      · exact h
      · exact (eq_of_subset_of_card_le h (minimal b (mem_biUnion.mpr ⟨j,hj,hb⟩))).symm.subset
    have enough (j : ι) (hj : j ∈ I.erase i) : (I.erase i).card ≤ (B j).card := by
      have h := (mem_erase.mp hj).2
      have lose : ((C j).filter (fun b => ¬Disjoint a b)).card ≤ 1 := by
        apply card_le_one.mpr
        intro b hb d hd
        obtain ⟨bb,bm⟩ := mem_filter.mp hb
        obtain ⟨dd,dm⟩ := mem_filter.mp hd
        by_contra bd
        exact dm (Disjoint.mono_left (cut j h b bb bm) (cand.1 j h b bb d dd bd))
      have size := card_filter_add_card_filter_not (s := C j) (Disjoint a)
      have big := many j h
      rw [card_erase_of_mem hi]
      unfold B
      omega
    have cand' : Candidates (I.erase i) B := by
      constructor
      · intro j hj b hb d hd
        exact cand.1 j (mem_erase.mp hj).2 b (mem_filter.mp hb).1 d (mem_filter.mp hd).1
      · intro j hj k hk b hb d hd
        exact cand.2 j (mem_erase.mp hj).2 k (mem_erase.mp hk).2
          b (mem_filter.mp hb).1 d (mem_filter.mp hd).1
    obtain ⟨f,sel,sep⟩ := ih _ (erase_ssubset hi) B cand' enough
    have keep (j : ι) (hj : j ∈ I) (ji : j ≠ i) := mem_filter.mp (sel j (mem_erase.mpr ⟨ji,hj⟩))
    refine ⟨fun j => if j = i then a else f j, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j; simpa using ai
      · simpa [h] using (keep j hj h).1
    intro j hj k hk jk
    by_cases h : j = i
    · subst j; simpa [jk.symm] using (keep k hk jk.symm).2
    by_cases g : k = i
    · subst k; simpa [jk] using (keep j hj jk).2.symm
    simpa [h,g] using sep j (mem_erase.mpr ⟨h,hj⟩) k (mem_erase.mpr ⟨g,hk⟩) jk

#print axioms Hosts.selectRows

/-- Sets of labels meeting distinct hanging subtrees and distinct positions. -/
def DistinctOn {γ : Type} (f : α → γ) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y

lemma insertDistinct {γ : Type} [DecidableEq α] {f : α → γ} {s : Finset α} {z : α}
    (h : DistinctOn f s) (newz : ∀ x ∈ s, f z ≠ f x) :
    DistinctOn f (insert z s) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with xx|hx1 <;> rcases mem_insert.mp hy with yy|hy1
  · exact xx.trans yy.symm
  · subst x; exact (newz _ hy1 e).elim
  · subst y; exact (newz _ hx1 e.symm).elim
  · exact h _ hx1 _ hy1 e

/-- A maximal matching gives a cover, counting actual leaves. -/
theorem pathMass {γ : Type} [DecidableEq ι] [DecidableEq γ] (S : Finset α)
    (rowpos : α → ι) (side : α → γ) (H D E : ℕ)
    (cap : ∀ M ⊆ S, DistinctOn rowpos M → DistinctOn side M → M.card ≤ H)
    (small : ∀ x ∈ S, (S.filter (fun a => side a = side x)).card ≤ D)
    (sparse : ∀ x ∈ S, (S.filter (fun a => rowpos a = rowpos x)).card ≤ E) :
    S.card ≤ H * (D + E) := by
  classical
  let pool := S.powerset.filter (fun M => DistinctOn rowpos M ∧ DistinctOn side M)
  have non : pool.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [DistinctOn]⟩⟩
  obtain ⟨M,hm,best⟩ := exists_max_image _ Finset.card non
  obtain ⟨sub,hp,hs⟩ := mem_filter.mp hm
  have sub' := mem_powerset.mp sub
  let F (x : α) := (S.filter (fun a => side a = side x)) ∪
                   (S.filter (fun a => rowpos a = rowpos x))
  have cover : S ⊆ M.biUnion F := by
    intro a ha
    by_contra miss
    have ns (x : α) (hx : x ∈ M) : side a ≠ side x := by
      intro h
      exact miss (mem_biUnion.mpr ⟨x,hx,mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)⟩)
    have np (x : α) (hx : x ∈ M) : rowpos a ≠ rowpos x := by
      intro h
      exact miss (mem_biUnion.mpr ⟨x,hx,mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)⟩)
    have add : insert a M ∈ pool := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ha sub'), insertDistinct hp np, insertDistinct hs ns⟩
    have bound := best _ add
    rw [card_insert_of_notMem (fun h => ns a h rfl)] at bound
    omega
  have each (x : α) (hx : x ∈ M) : (F x).card ≤ D + E :=
    (card_union_le _ _).trans (Nat.add_le_add (small x (sub' hx)) (sparse x (sub' hx)))
  have sum := sum_le_card_nsmul M (fun x => (F x).card) (D+E) each
  exact (card_le_card cover).trans (card_biUnion_le.trans
    (le_trans (show ∑ x ∈ M, (F x).card ≤ M.card * (D+E) from sum)
      (Nat.mul_le_mul_right _ (cap M sub' hp hs))))

#print axioms Hosts.pathMass
end Hosts
