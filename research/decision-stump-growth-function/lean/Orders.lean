import Saturation
import Mathlib.Data.Real.Basic

open Finset Function
namespace Stump
open scoped Classical
noncomputable section

abbrev Sample (m l : ℕ) := Fin m → Fin l → ℝ
variable {m l : ℕ}

def below (x : Sample m l) (i : Fin l) (t : ℝ) :=
  univ.filter fun a => x a i ≤ t

def side (x : Sample m l) (i : Ix l) (t : ℝ) :=
  if i.2 then (below x i.1 t)ᶜ else below x i.1 t

def realizable (x : Sample m l) (s : Finset (Fin m)) := ∃ i t, side x i t = s

lemma rev {x : Sample m l} {s : Finset (Fin m)} (h : realizable x s) :
    realizable x sᶜ := by
  obtain ⟨⟨i,_|_⟩,t,rfl⟩ := h
  · exact ⟨(i,true),t,rfl⟩
  · exact ⟨(i,false),t,by simp [side]⟩

lemma side_chain (x : Sample m l) (i : Ix l) (u v : ℝ) :
    side x i u ⊆ side x i v ∨ side x i v ⊆ side x i u := by
  have low : ∀ a b, a ≤ b → below x i.1 a ⊆ below x i.1 b :=
    fun a b h _ hs => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hs).2).trans h⟩
  unfold side
  split
  · simpa only [compl_subset_compl] using (le_total v u).imp (low v u) (low u v)
  · exact (le_total u v).imp (low u v) (low v u)

namespace Good
variable {F : Table m l} (d : Good F 0 (m/2))
include d

lemma mono {a b : ℕ} (h : a ≤ b) (hi : b ≤ m/2) (i : Ix l) : F a i ⊆ F b i := by
  induction b,h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact Subset.trans (ih (by omega)) (d.nested k (Nat.zero_le _) hi i)

omit d in
def pref (F : Table m l) (j : ℕ) (i : Fin l) :=
  if j ≤ m/2 then F j (i,false) else (F (m-j) (i,true))ᶜ

lemma cross {a b : ℕ} (ha : a ≤ m/2) (hb : b ≤ m/2) (i : Fin l) :
    F a (i,false) ⊆ (F b (i,true))ᶜ := by
  intro z hz
  exact mem_compl.mpr fun h => disjoint_left.mp (d.pair i)
    (d.mono ha le_rfl _ hz) (d.mono hb le_rfl _ h)

lemma suffix {j : ℕ} (hj : j ≤ m/2) (i : Fin l) :
    pref F (m-j) i = (F j (i,true))ᶜ := by
  unfold pref
  split
  next h =>
    refine eq_of_subset_of_card_le (d.cross h hj i) ?_
    rw [card_compl, Fintype.card_fin,d.size _ (Nat.zero_le _) hj,d.size _ (Nat.zero_le _) h]
  next h => rw [show m-(m-j) = j by omega]

lemma pref_card {j : ℕ} (h : j ≤ m) (i : Fin l) : (pref F j i).card = j := by
  unfold pref
  split
  next le => exact d.size j (Nat.zero_le _) le _
  next gt =>
    rw [card_compl, Fintype.card_fin,d.size _ (Nat.zero_le _) (by omega : m-j ≤ m/2)]
    omega

lemma pref_mono {a b : ℕ} (h : a ≤ b) (i : Fin l) : pref F a i ⊆ pref F b i := by
  unfold pref
  split <;> split
  · exact d.mono h (by omega) _
  · exact d.cross (by omega) (by omega) _
  · omega
  · exact compl_subset_compl.mpr (d.mono (by omega) (by omega) _)

lemma occurs (a : Fin m) (i : Fin l) : ∃ j, a ∈ pref F j i := by
  have e : pref F m i = univ := (card_eq_iff_eq_univ _).mp
    ((d.pref_card le_rfl i).trans (Fintype.card_fin m).symm)
  exact ⟨m,by simp [e]⟩

omit d in
def sample (h : Good F 0 (m/2)) : Sample m l :=
  fun a i => (Nat.find (h.occurs a i) : ℝ)

lemma cuts (j : ℕ) (i : Fin l) : below d.sample i j = pref F j i := by
  ext a
  simp only [below,sample,mem_filter,mem_univ,true_and,Nat.cast_le]
  exact ⟨fun h => d.pref_mono h i (Nat.find_spec (d.occurs a i)), Nat.find_min' (d.occurs a i)⟩

lemma distinct (hl : 0 < l) : Injective d.sample := by
  let i : Fin l := ⟨0,hl⟩
  intro a b e
  have ee : ∀ j, a ∈ pref F j i ↔ b ∈ pref F j i := by
    intro j; rw [← d.cuts];simp [below,e]
  let j := Nat.find (d.occurs a i)
  have ha : a ∈ pref F j i := Nat.find_spec (d.occurs a i)
  have hj : j ≤ m := Nat.find_min' (d.occurs a i) (by
    rw [(card_eq_iff_eq_univ _).mp ((d.pref_card le_rfl i).trans (Fintype.card_fin m).symm)]
    exact mem_univ _)
  have h₀ : 0 < j := by
    have p := card_pos.mpr (show (pref F j i).Nonempty from ⟨a,ha⟩)
    rwa [d.pref_card hj] at p
  have ne : a ∉ pref F (j-1) i := Nat.find_min (d.occurs a i) (show j-1 < j by omega)
  have ss : (pref F j i \ pref F (j-1) i).card ≤ 1 := by
    rw [card_sdiff_of_subset (d.pref_mono (by omega) i),d.pref_card hj,
      d.pref_card (by omega : j-1 ≤ m)]
    omega
  exact card_le_one.mp ss a (mem_sdiff.mpr ⟨ha,ne⟩) b
    (mem_sdiff.mpr ⟨(ee _).mp ha,fun hb => ne ((ee _).mpr hb)⟩)

lemma realized {j : ℕ} (hj : j ≤ m/2) (i : Ix l) : realizable d.sample (F j i) := by
  rcases i with ⟨i,_|_⟩
  · exact ⟨(i,false),j,by simp [side,d.cuts,pref,hj]⟩
  · exact ⟨(i,true),((m-j : ℕ) : ℝ),by simp [side,d.cuts,d.suffix hj]⟩

end Good
end
end Stump
