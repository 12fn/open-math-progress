import ObBoth6
namespace FourSquareRefinement.ExtraFilter
def productFive := 27568542768838332288257231254104881517990969798902989325772067760303669248032007291734842418421142327
def productTen := 33257021837606286037150957796630019569352164615673681413247368101302918265010216495746050301310224287

instance (p : ℕ) : Decidable (badFive p) := by unfold badFive; infer_instance
instance (p : ℕ) : Decidable (badTen p) := by unfold badTen; infer_instance

def keep (n : ℕ) : Bool :=
  passes n &&
  ((n%5 !=1 && n%5 !=4) || n.gcd productFive != 1 || decide (badFive (bigFactor n))) &&
  (!oddFive n || n.gcd productTen != 1 || decide (badTen (bigFactor n)))

lemma keep_of {n : ℕ} (hn : n≤200000) (h : Residual n) : keep n = true := by
  have hs := passesOf hn h.sf h.negOne h.negTwo
  have hp := Nat.pos_of_ne_zero h.sf.ne_zero
  simp only [keep,hs,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,
    Bool.not_eq_true,true_and]
  constructor
  · by_cases hv : n%5=1 ∨ n%5=4
    · obtain ⟨q,hq,hd,hv⟩ := h.negFive (by
        rw [← ZMod.natCast_mod n 5]
        rcases hv with hv|hv <;> simp [hv])
      rcases lt_or_ge 447 q with hl|hl
      · exact .inr (by rw [largeFactor hn hp hq hd hl];exact at_five hq hv)
      have hh : ∀ i : Fin 448, possiblePrime i.val → badFive i.val → i.val ∣ productFive :=
        by decide +kernel
      exact .inl (.inr (fun he => hq.not_dvd_one
        (he ▸ Nat.dvd_gcd hd (hh ⟨q,by omega⟩ (possibleOfPrime hq) (at_five hq hv)))))
    exact .inl (.inl (by omega))
  cases he : oddFive n with
  | false => exact .inl (.inl rfl)
  | true =>
    obtain ⟨q,hq,hd,hv⟩ := h.negTen ((five_iff n).mpr he)
    rcases lt_or_ge 447 q with hl|hl
    · exact .inr (by rw [largeFactor hn hp hq hd hl];exact at_ten hq hv)
    have hh : ∀ i : Fin 448, possiblePrime i.val → badTen i.val → i.val ∣ productTen :=
      by decide +kernel
    exact .inl (.inr (fun he => hq.not_dvd_one
      (he ▸ Nat.dvd_gcd hd (hh ⟨q,by omega⟩ (possibleOfPrime hq) (at_ten hq hv)))))
end FourSquareRefinement.ExtraFilter
