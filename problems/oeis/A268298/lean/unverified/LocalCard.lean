import LocalRise
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_card {g r L B : ℝ} {T : Finset ℕ} (hg : 0<g) (hr : 0<r)
    (hl : 1 ≤ L) (hb : g*r ≤ B)
    (ht : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → g*(r*j-r*i) ≤ 3888*L*B) :
    (T.card:ℝ) ≤ 3889*L*B/(g*r) := by
  have hb0 := (mul_pos hg hr).trans_le hb
  have hh : (T.card:ℝ) ≤ 3888*L*B/(g*r)+1 := by
    have hL : 0<L := by linarith
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith [ht i hi j hj hij]
  apply hh.trans
  field_simp
  nlinarith

lemma local_count {g h L B r y : ℝ} {T : Finset ℕ} (hg : 0<g) (hr : 0<r)
    (hl : 1 ≤ L) (hb : g*r ≤ B)
    (ht : ∀ i ∈ T, localBox g h L B (r*i) y) :
    (T.card:ℝ) ≤ 15556*L*B/(g*r) := by
  have hb0 := (mul_pos hg hr).trans_le hb
  have hb' : B ≤ 3888*L*B := by nlinarith
  let c := 3889*L*B/(g*r)
  rw [show 15556*L*B/(g*r) = (c+c)+(c+c) by unfold c;ring]
  apply count_split (fun i => LocalWing g h L B (r*i) y)
    (fun i => LocalWing g h L B y (r*i)) ht
  · intro S hs
    apply count_split (fun i => LocalWing g h L B (r*i) y ∧ g*(y-r*i) ≤ B)
      (fun i => LocalWing g h L B (r*i) y ∧ y^2 ≤ B*(y-r*i)^2)
      (fun i hi => (hs i hi).gap.imp (fun h => ⟨hs i hi,h⟩) (fun h => ⟨hs i hi,h⟩))
    · intro V hv
      apply local_card hg hr hl hb
      intro i hi j hj _
      exact (mul_le_mul_of_nonneg_left (by linarith [(hv j hj).1.lt]) hg.le).trans
        ((hv i hi).2.trans hb')
    intro V hv
    apply local_card hg hr hl hb
    intro i hi j hj hij
    have a := (hv i hi).1
    have b := (hv j hj).1
    exact local_ent_x hg a.pos b.lt (by gcongr) a.room a.near a.err b.err (hv j hj).2
  intro S hs
  apply count_split (fun i => LocalWing g h L B y (r*i) ∧ g*(r*i-y) ≤ B)
    (fun i => LocalWing g h L B y (r*i) ∧ (r*i)^2 ≤ B*(r*i-y)^2)
    (fun i hi => (hs i hi).gap.imp (fun h => ⟨hs i hi,h⟩) (fun h => ⟨hs i hi,h⟩))
  · intro V hv
    apply local_card hg hr hl hb
    intro i hi j hj _
    exact (mul_le_mul_of_nonneg_left (by linarith [(hv i hi).1.lt]) hg.le).trans
      ((hv j hj).2.trans hb')
  intro V hv
  apply local_card hg hr hl hb
  intro i hi j hj hij
  have a := (hv i hi).1
  have b := (hv j hj).1
  exact local_ent_y hg a.pos a.lt (by gcongr) b.room
    (by linarith [a.pos,a.lt,b.near]) a.err b.err (hv i hi).2
