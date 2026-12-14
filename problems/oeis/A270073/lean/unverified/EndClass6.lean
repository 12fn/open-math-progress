import FullR6
namespace FourSquareRefinement.Oriented
open Cornacchia
variable {n : ℕ} {A B C d e h : ℤ}

lemma split_class (hn : 0<n) (hs : IsSquare ((-(A*C-B^2):ℤ) : ZMod n)) :
    ∃ d e h, Class n A B C d e h := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective t
  have hw : (n:ℤ) ∣ x^2+(A*C-B^2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_neg] at ht
    rw [Int.cast_add,Int.cast_pow,hx,sq,← ht,neg_add_cancel]
  obtain ⟨d,e,E,hd,he,hde,hA,hc⟩ := gcdSplit A n (by omega)
  obtain ⟨h,hl,hu,j,hj⟩ := residue he hc (x-B)
  refine ⟨d,e,h,hd,he,hde,⟨E,hA⟩,hl,hu,?_⟩
  rw [hde,hA] at hw ⊢
  obtain ⟨k,hk⟩ := hw
  have hv : e ∣ E*h^2+2*B*h+C*d := by
    apply hc.symm.dvd_of_dvd_mul_left
    refine ⟨d*k-j*(x+B+h*E),?_⟩
    linear_combination hk - (x+B+h*E)*hj
  obtain ⟨s,hs⟩ := hv
  exact ⟨s,by unfold F;linear_combination d*hs⟩

lemma class_loc (hc : Class n A B C d e h) : Loc n (A*C-B^2) := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  by_cases hz : (d:ZMod p)=0
  · obtain ⟨a,ha⟩ := hc.divisor
    exact ⟨B,by rw [ha];push_cast;rw [hz];ring⟩
  have hh : (p:ℤ) ∣ F A B C h d := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hc.root
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  unfold F at hh
  push_cast at hh ⊢
  exact determinantRoot hh hz

theorem classes_iff (hs : Squarefree n) :
    (∃ d e h, Class n A B C d e h) ↔ Loc n (A*C-B^2) := by
  constructor
  · rintro ⟨d,e,h,hc⟩
    exact class_loc hc
  intro hl
  apply split_class (Nat.pos_of_ne_zero hs.ne_zero)
  apply localRoots hs
  intro p hp hd
  rw [Int.cast_neg]
  exact hl p hp hd

lemma four_loc (D : ℤ) : Loc n (4*D) ↔ Loc n D := by
  constructor
  · intro ht p hp hd
    have : Fact p.Prime := ⟨hp⟩
    by_cases h : p=2
    · subst p
      generalize -(D:ZMod 2)=x
      exact ⟨x,by fin_cases x <;> rfl⟩
    have hz : (2:ZMod p)≠0 := by
      have hu : ¬p ∣ 2 := by
        intro hm
        exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hm)
      exact_mod_cast (show ((2:ℕ):ZMod p)≠0 by rwa [Ne,ZMod.natCast_eq_zero_iff])
    obtain ⟨x,hx⟩ := ht p hp hd
    refine ⟨x/2,?_⟩
    rw [div_mul_div_comm,← hx,eq_div_iff (mul_ne_zero hz hz)]
    push_cast
    ring
  intro ht p hp hd
  obtain ⟨x,hx⟩ := ht p hp hd
  refine ⟨2*x,?_⟩
  push_cast
  linear_combination 4*hx

theorem fixed_classes (hs : Squarefree n) {f : Spin} {u v : Point} (hf : f.Fixed u v) :
    (∃ d e h, Class n u.N (u.dot v) v.N d e h) ↔ Loc n f.K := by
  rw [classes_iff hs]
  rcases hf.det with he | he
  · rw [← he, four_loc]
  rw [he]

theorem escape (B M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p%40=39 ∧
      ∀ (f : Spin) (u v : Point), 0<f.K → f.Fixed u v →
      (∃ d e h, Class p u.N (u.dot v) v.N d e h) → (B:ℤ)<f.K := by
  obtain ⟨p,hl,hp,hr,hi⟩ := arbitrarilyLargeInert B M
  refine ⟨p,hl,hp,hr,?_⟩
  intro f u v hk hv hc
  have hz := (fixed_classes hp.squarefree hv).mp hc p hp (dvd_refl _)
  by_contra! hh
  apply hi f.K.toNat (by omega) (by omega)
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg hk.le]

end FourSquareRefinement.Oriented
