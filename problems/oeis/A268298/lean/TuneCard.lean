import TuneCount
open Finset OMA.S_oeis_a268298
namespace A268298


lemma small_ratio_card {R : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (I : Finset (ℕ × ℕ)) (hi : ∀ z ∈ I, SmallRatio R L z.1 z.2) :
    (I.card:ℝ) ≤ 72*(L+16)+2 := by
  have hinj : Set.InjOn (slopeCode R) I :=
    fun _ hz _ hw he => slope_inj (hi _ hz) (hi _ hw) he
  rw [← card_image_of_injOn hinj,show 72*(L+16)+2=72*(L+16)+1+1 by ring]
  apply ent_card_size (by positivity)
  intro i hi' j hj _
  obtain ⟨⟨g,h⟩,h1,rfl⟩ := mem_image.mp hi'
  obtain ⟨⟨a,b⟩,h2,rfl⟩ := mem_image.mp hj
  have hx : Tight R L ((h:ℝ)/g) := (hi _ h1).tight
  have hy : Tight R L ((b:ℝ)/a) := (hi _ h2).tight
  have h3 : ((b:ℝ)/a-h/g)*(R:ℝ)^4 ≤ 72*(L+16) := by
    rcases le_total ((h:ℝ)/g) ((b:ℝ)/a) with h|h
    · exact hx.span hy h
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans (by positivity)
  unfold slopeCode
  simp only
  linarith [Nat.floor_le (by positivity : 0 ≤ (b:ℝ)/a*R^4),Nat.lt_floor_add_one ((h:ℝ)/g*R^4)]

lemma tight_card {R g : ℕ} {L : ℝ} (hr : 0<R) (hg : 0<g) (hl : 0 ≤ L)
    (I : Finset ℕ) (hi : ∀ h ∈ I, Tight R L ((h:ℝ)/g)) :
    (I.card:ℝ) ≤ 72*(L+16)*g/(R:ℝ)^4+1 := by
  apply ent_card_size (by positivity)
  intro i hi' j hj hij
  have h := (hi _ hi').span (hi _ hj) (by gcongr)
  rw [← sub_div] at h
  rw [add_comm,← sub_le_iff_le_add]
  field_simp at h ⊢
  linarith

