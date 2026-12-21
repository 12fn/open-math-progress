import Flow

open Finset Function
namespace Stump

noncomputable section
open scoped Classical

/-- Index the orbits of any fixed-point-free involution, keeping both orientations. -/
lemma orient {S : Type} [Fintype S] (f : S → S) (inv : Involutive f)
    (ne : ∀ s, f s ≠ s) {l : ℕ} (hl : Fintype.card S = 2*l) :
    ∃ e : Fin l × Bool ≃ S, ∀ i, e (i,true) = f (e (i,false)) := by
  let n := Fintype.equivFin S
  let D := {s : S // n s < n (f s)}
  let g : D × Bool → S := fun x => if x.2 then f x.1.val else x.1.val
  have gsur : Surjective g := by
    intro s
    rcases lt_or_gt_of_ne (n.injective.ne (ne s)) with h|h
    · exact ⟨(⟨f s,by simpa [inv s] using h⟩,true),inv s⟩
    · exact ⟨(⟨s,h⟩,false),rfl⟩
  have no : ∀ a b : D, a.val ≠ f b.val := by
    intro a b e
    have ha := a.property
    rw [e, inv] at ha
    exact (not_lt_of_ge ha.le) b.property
  have gin : Injective g := by
    rintro ⟨a,_|_⟩ ⟨b,_|_⟩ h
    · exact Prod.ext (Subtype.ext h) rfl
    · exact (no a b h).elim
    · exact (no b a h.symm).elim
    · exact Prod.ext (Subtype.ext (inv.injective h)) rfl
  let u := Equiv.ofBijective g ⟨gin,gsur⟩
  have c := Fintype.card_congr u
  rw [Fintype.card_prod, Fintype.card_bool] at c
  let v : D ≃ Fin l := Fintype.equivFinOfCardEq (by omega)
  exact ⟨(v.symm.prodCongr (Equiv.refl Bool)).trans u,fun i => rfl⟩

namespace Band
variable {p : Band}
structure Routing (p : Band) where
  mate : p.V → p.V
  inv : Involutive mate
  edge : ∀ v, p.link v (mate v)

theorem routed (p : Band) : Nonempty (Routing p) := by
  obtain ⟨M,h⟩ := p.matching
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at h
  choose f hf hu using h
  exact ⟨⟨f,fun v => (hu _ _ (M.symm.symm _ _ (hf v))).symm,fun v => M.adj_sub (hf v)⟩⟩

namespace Routing
variable (d : Routing p)

def live (o : p.Out) : Prop := ∀ a : p.High, o = .inr a → d.mate (.inl o) ≠ .inr a

def advance (o : p.Out) : p.Out :=
  match d.mate (.inl o) with
  | .inr a => .inr a
  | .inl q => q

lemma forward {o : p.Out} (hl : d.live o) (ho : p.rank o < p.r) :
    ∃ a : p.High, d.mate (.inl o) = .inr a ∧ p.step o a ∧ d.live (.inr a) := by
  have e := d.edge (.inl o)
  cases h : d.mate (.inl o) with
  | inl q =>
    rw [h] at e
    exact (ho.ne (show p.pair o q from e).1).elim
  | inr a =>
    rw [h] at e
    have ne : o ≠ .inr a := fun u => hl a u h
    refine ⟨a,rfl, (show p.step o a ∨ o = .inr a from e).resolve_right ne, ?_⟩
    rintro b eq hb
    obtain rfl := Sum.inr.inj eq
    exact ne (Sum.inl.inj (d.inv.injective (h.trans hb.symm)))

lemma back {a : p.High} (hl : d.live (.inr a)) :
    ∃ o, d.live o ∧ p.step o a ∧ d.advance o = .inr a := by
  have e := d.edge (.inr a)
  cases h : d.mate (.inr a) with
  | inr b => rw [h] at e; exact False.elim e
  | inl o =>
    rw [h] at e
    have hm := d.inv (.inr a)
    rw [h] at hm
    have ne : o ≠ .inr a := by rintro rfl; exact hl a rfl hm
    refine ⟨o, ?_, (show p.step o a ∨ o = .inr a from e).resolve_right ne, by simp [advance,hm]⟩
    intro b eq hb
    exact ne (eq.trans (congrArg Sum.inr (Sum.inr.inj (hb.symm.trans hm))))

lemma partner {o : p.Out} (hl : d.live o) (ho : p.rank o = p.r) :
    d.mate (.inl o) = .inl (d.advance o) ∧ p.pair o (d.advance o) ∧ d.live (d.advance o) := by
  have e := d.edge (.inl o)
  unfold advance
  cases h : d.mate (.inl o) with
  | inr a =>
    rw [h] at e
    have he := ((show p.step o a ∨ o = .inr a from e).resolve_right (fun u => hl a u h)).1
    have := a.property.2
    omega
  | inl q =>
    rw [h] at e
    have hm := d.inv (.inl o)
    rw [h] at hm
    refine ⟨rfl,e,?_⟩
    intro a _
    change d.mate (.inl q) ≠ _
    rw [hm]
    simp

def path (s : p.Start) : ℕ → p.Out
  | 0 => .inl s
  | j+1 => if j < p.k then .inl s else d.advance (path s j)

lemma initial (s : p.Start) : d.path s p.k = .inl s := by
  generalize e : p.k = k
  cases k <;> simp [path, e]

def Covers (j : ℕ) :=
  (∀ s, d.live (d.path s j) ∧ p.rank (d.path s j) = j) ∧
  Injective (fun s => d.path s j) ∧
  ∀ o, d.live o → p.rank o = j → ∃ s, d.path s j = o

lemma covers (j : ℕ) (lo : p.k ≤ j) (hi : j ≤ p.r) : d.Covers j := by
  induction j, lo using Nat.le_induction with
  | base =>
    refine ⟨fun s => by rw [d.initial]; exact ⟨by simp [live],rfl⟩, ?_, ?_⟩
    · intro s t
      simp [d.initial]
    · rintro (s|a) _ h
      · exact ⟨s,d.initial s⟩
      · exact (a.property.1.ne' h).elim
  | succ j h ih =>
    obtain ⟨all,inj,sur⟩ := ih (by omega)
    have next : ∀ s, ∃ a, d.mate (.inl (d.path s j)) = .inr a ∧
        p.step (d.path s j) a ∧ d.live (.inr a) :=
      fun s => d.forward (all s).1 (by rw [(all s).2]; omega)
    have e : ∀ s, d.path s (j+1) = d.advance (d.path s j) := by simp [path,not_lt.mpr h]
    refine ⟨?_,?_,?_⟩
    · intro s
      obtain ⟨a,ha,st,li⟩ := next s
      rw [e, advance,ha]
      exact ⟨li,st.1.trans (congrArg Nat.succ (all s).2)⟩
    · intro s t eq
      obtain ⟨a,ha,_⟩ := next s
      obtain ⟨b,hb,_⟩ := next t
      simp only [e, advance,ha,hb,Sum.inr.injEq] at eq
      obtain rfl := eq
      exact inj (Sum.inl.inj (d.inv.injective (ha.trans hb.symm)))
    · rintro (s|a) hl hr
      · change p.k = j+1 at hr; omega
      · obtain ⟨o,li,st,eo⟩ := d.back hl
        have r : p.rank o = j := Nat.succ.inj (st.1.symm.trans hr)
        obtain ⟨s,hs⟩ := sur o li r
        exact ⟨s,by rw [e,hs,eo]⟩

lemma paired {l : ℕ} (hl : p.t = 2*l) :
    ∃ e : Fin l × Bool ≃ p.Start, ∀ i,
      Disjoint (p.label (d.path (e (i,false)) p.r)) (p.label (d.path (e (i,true)) p.r)) := by
  obtain ⟨all,inj,sur⟩ := d.covers p.r p.kr.le le_rfl
  have h : ∀ s, ∃ t, d.mate (.inl (d.path s p.r)) = .inl (d.path t p.r) := by
    intro s
    obtain ⟨hm,hp,li⟩ := d.partner (all s).1 (all s).2
    obtain ⟨t,ht⟩ := sur _ li hp.2.1
    exact ⟨t,by rw [ht];exact hm⟩
  choose f hf using h
  have inv : Involutive f := by
    intro s
    have hc := d.inv (.inl (d.path s p.r))
    rw [hf,hf] at hc
    exact inj (Sum.inl.inj hc)
  have ne : ∀ s, f s ≠ s := by
    intro s eq
    have h := d.edge (.inl (d.path s p.r))
    rw [hf,eq] at h
    exact p.graph.loopless.irrefl (.inl (d.path s p.r)) h
  obtain ⟨e,he⟩ := orient f inv ne (p.nstart.trans hl)
  refine ⟨e,fun i => ?_⟩
  rw [he]
  have he' := d.edge (.inl (d.path (e (i,false)) p.r))
  rw [hf] at he'
  exact (show p.pair _ _ from he').2.2

end Routing
end Band
end
end Stump
