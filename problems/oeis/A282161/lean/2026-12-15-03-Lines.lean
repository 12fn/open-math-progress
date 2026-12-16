import ShortSum
namespace A282161.Sum
open Finset OMA.S_oeis_a282161

def remN (n : ℕ) (v : Mark) := 5*n-(5*v.1^4+v.2^2)
def kept (n M : ℕ) (v : Mark) : Prop :=
  0<v.1 ∧ Pair v.1 v.2 ∧
  (remN n v%5=1 ∨ remN n v%5=4) ∧ (remN n v%8=5 ∨ remN n v%8=6) ∧
  ∀ w : ℕ, 0<w → 5*w^2 < remN n v → remN n v < 5*w^2+4*v.2^2 →
    ¬IsSquare (↑(remN n v-5*w^2:ℕ) : ZMod M)

noncomputable def lines (n M : ℕ) : Finset Mark := by
  classical
  exact (Icc 1 n.sqrt.sqrt ×ˢ Icc 1 (5*n).sqrt).filter (kept n M)

lemma kept_usable {n M : ℕ} {v x : Mark} (hv : kept n M v)
    (hx : x ∈ norms (remN n v)) :
    ∃ c ∈ codes n, c.1=v.1 ∧ c.2.1.natAbs=v.2 ∧ c.2.2=x := by
  obtain ⟨ht,hp,h5,h8,hn⟩ := hv
  have he := mem_norms.mp hx
  have hw := pos_norm h8 he
  have hu : 0<x.1 := by by_contra! h; simp [show x.1=0 by omega] at he;omega
  have hlo : 2*v.2 ≤ x.1 := by
    by_contra! hh
    apply hn x.2 hw (by nlinarith) (by nlinarith)
    rw [← he,Nat.add_sub_cancel]
    exact ⟨x.1,by push_cast;ring⟩
  have hs : 5*v.1^4+v.2^2+(x.1^2+5*x.2^2)=5*n := by
    unfold remN at *
    omega
  obtain ⟨d,hd⟩ := choose_sign ht hp hw hlo hs
  have hshift := hd.2.2.2.2.2.2
  unfold shift at hshift
  have hD : d.natAbs=v.2 := Nat.pow_left_injective (by decide : 2≠0) (by change d.natAbs^2=v.2^2;omega)
  exact ⟨(v.1,d,x),hd,rfl,hD,rfl⟩

lemma line_bound {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, (norms (remN n v)).card) ≤ a n := by
  let T : Finset (Σ _ : Mark, Mark) := S.sigma (fun v => norms (remN n v))
  let f : Code → (Σ _ : Mark, Mark) := fun v => ⟨(v.1,v.2.1.natAbs),v.2.2⟩
  have hT : (↑T:Set (Σ _ : Mark, Mark)) ⊆ f '' codes n := by
    rintro ⟨v,x⟩ h
    obtain ⟨hv,hx⟩ := mem_sigma.mp h
    obtain ⟨c,hc,ht,hD,he⟩ := kept_usable (hS v hv) hx
    exact ⟨c,hc,by simp [f,ht,hD,he]⟩
  have hcard : T.card=∑ v ∈ S, (norms (remN n v)).card := card_sigma _ _
  rw [← hcard,count_codes hh,← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hT ((finite_codes hh).image _)).trans
    (Set.ncard_image_le (finite_codes hh))

lemma estimate {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, shortSum (oddPart (remN n v))) ≤ (a n:ℤ) := by
  have he : (∑ v ∈ S, ((norms (remN n v)).card:ℤ)) ≤ (a n:ℤ) := by
    exact_mod_cast line_bound hh S hS
  refine le_trans (sum_le_sum ?_) he
  intro v hv
  obtain ⟨-,-,h5,h8,-⟩ := hS v hv
  obtain ⟨h₁,h₂,h₃,-⟩ := part h5 h8
  have h := norm_lower h5
  rw [h₁,halve h₂ h₃] at h
  omega
end A282161.Sum
