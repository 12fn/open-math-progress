import CircUnique4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

abbrev Sphere (n : ℕ) := {w : ℍ[ℤ] // normSq w=n}

def join (hp : p.Prime) (m : ℕ) (x : Label p × Sphere m) : Sphere (p*m) :=
  ⟨representative hp x.1 * x.2.val,by rw [map_mul,rep_norm,x.2.property,Nat.cast_mul]⟩

lemma join_inj (hp : p.Prime) (hf : Squarefree (p*m)) :
    Function.Injective (join hp m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he : representative hp a*b.val=representative hp c*d.val := congrArg Subtype.val h
  have hh : a=c := distinct hp hf (join hp m (a,b)).property (mark_factor hp a b.val)
    (by rw [h]; exact mark_factor hp c d.val)
  subst c
  have ht := left_cancel (a:=representative hp a) (by rw [rep_norm]; exact_mod_cast hp.ne_zero) he
  rw [Subtype.ext ht]

lemma join_surj (hp : p.Prime) (hf : Squarefree (p*m)) :
    Function.Surjective (join hp m) := by
  rintro ⟨w,hw⟩
  obtain ⟨a,ha⟩ := exists_marked hp hf (dvd_mul_right _ _) hw
  obtain ⟨b,hb⟩ := factor_mark hp ha
  have hb' := hw
  rw [hb,map_mul,rep_norm,Nat.cast_mul] at hb'
  have he := mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) hb'
  exact ⟨(a,⟨b,he⟩),Subtype.ext hb.symm⟩

noncomputable def split (hp : p.Prime) (hf : Squarefree (p*m)) :
    Label p × Sphere m ≃ Sphere (p*m) :=
  Equiv.ofBijective (join hp m) ⟨join_inj hp hf,join_surj hp hf⟩

lemma single (hp : p.Prime) : Good p ↔ ∃ a : Label p, hit (representative hp a) := by
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := from_good h
    obtain ⟨a,ha⟩ := exists_marked hp hp.squarefree (dvd_refl _) hw
    obtain ⟨b,hb⟩ := factor_mark hp ha
    have he := hw
    rw [hb,map_mul,rep_norm] at he
    have hu : normSq b=1 := mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)
      (by rw [he,mul_one])
    exact ⟨a,(hit_unit hu _).mp (hb ▸ accepts_hit ht)⟩
  rintro ⟨a,h⟩
  exact hit_good (rep_norm hp a) h


end FourSquareRefinement.Circle
