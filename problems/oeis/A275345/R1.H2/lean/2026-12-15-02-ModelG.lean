import FastG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} {r v a b c d : ℝ} {F G : ℕ → ℝ → ℝ}

lemma Model.const (p m : ℕ) [Fact p.Prime] (l : Filter ℕ) (r v a : ℝ) :
    Model p m l r v (fun _ _ => a) a 0 :=
  ⟨fun _ _ => ExpSum.const p m _,fun _ _ _ _ _ => Fast.const _ _ _,
    fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩

lemma Model.add (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x + G n x) (a+c) (b+d) := by
  refine ⟨fun x hx => (h.exp x hx).add (k.exp x hx),fun t ht hu x hx =>
    (h.val t ht hu x hx).add (k.val t ht hu x hx),?_⟩
  intro t ht hu x y hx hy
  obtain ⟨D,hD,he⟩ := h.sec t ht hu x y hx hy
  obtain ⟨E,hE,hf⟩ := k.sec t ht hu x y hx hy
  exact ⟨_,hD.add hE,fun n => by linear_combination he n + hf n⟩

lemma Model.mul (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x * G n x) (a*c) (b*c+a*d) := by
  refine ⟨fun x hx => (h.exp x hx).mul (k.exp x hx),fun t ht hu x hx =>
    (h.val t ht hu x hx).mul (k.val t ht hu x hx),?_⟩
  intro t ht hu x y hx hy
  obtain ⟨D,hD,he⟩ := h.sec t ht hu x y hx hy
  obtain ⟨E,hE,hf⟩ := k.sec t ht hu x y hx hy
  exact ⟨_,(hD.mul (k.val t ht hu x hx)).add ((h.val t ht hu y hy).mul hE),
    fun n => by linear_combination G n (x n)*he n + F n (y n)*hf n⟩

lemma Model.sub (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x - G n x) (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add ((Model.const p m l r v (-1)).mul k)

lemma Model.sum {ι : Type} (S : Finset ι) {F : ι → ℕ → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i ∈ S, Model p m l r v (F i) (a i) (b i)) :
    Model p m l r v (fun n x => ∑ i ∈ S, F i n x) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Model.const p m l r v 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Model.power (p m : ℕ) [Fact p.Prime] (l : Filter ℕ) (r v : ℝ) (k : ℕ) :
    Model p m l r v (fun _ x => x^(k+1)) (v^(k+1)) (((k:ℝ)+1)*v^k) := by
  have h : Model p m l r v (fun _ x => x) v 1 :=
    ⟨fun _ hx => hx,fun _ _ _ _ hx => hx,
      fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩
  induction k with
  | zero => simpa
  | succ k ih =>
    have he := ih.mul h
    rw [show ((k:ℝ)+1)*v^k*v+v^(k+1)*1 = (((k+1:ℕ):ℝ)+1)*v^(k+1) by
      rw [Nat.cast_add_one,pow_succ];ring] at he
    simp only [pow_succ] at he ⊢
    exact he

def unitPart (x : ℝ) : ℝ := if x=1 then 1 else 0

lemma Model.rate (hl : l ≤ atTop) (hx : Clean p m a) (ha : a=1 ∨ a<r) (v : ℝ) :
    Model p m l r v (fun n _ => a^n) (unitPart a) 0 := by
  by_cases he : a=1
  · subst a; simpa [unitPart] using Model.const p m l r v 1
  rw [unitPart,if_neg he]
  refine ⟨fun _ _ => by simpa using ExpSum.single hx 1,?_,
    fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩
  intro t ht hu x hx'
  exact Fast.zero_rate hl hx.1.le ((ha.resolve_left he).trans_le ht) hu

end
end Granvik
