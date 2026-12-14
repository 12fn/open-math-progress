import QFactor4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def useful (p q : ℕ) := q.Prime ∧ q%8=7 ∧ IsSquare (-3:ZMod q) ∧ ¬IsSquare (q:ZMod p)

lemma cofactor (hq : 0<q) (s : Sample q x y) :
    ∃ n : ℕ, 0<n ∧ n<7*q ∧ form x y=(q:ℤ)*n := by
  obtain ⟨d,hd⟩ := s.divides
  have h₁ : 0<(q:ℤ) := by positivity
  have h₂ := s.pos
  have h₃ := s.lim
  rw [hd] at h₂ h₃
  have h₄ := pos_of_mul_pos_right h₂ h₁.le
  have h₅ : d<7*(q:ℤ) := by apply lt_of_mul_lt_mul_left _ h₁.le; linarith
  exact ⟨d.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg h₄.le];exact hd⟩

variable [Fact p.Prime]
lemma lower (hp : p%8=7) (hu : useful p q) (h : 7*q<p) (s : Sample q x y)
    (hs : IsSquare (form x y:ZMod p)) :
    (∃ l, Sieve.Eligible p l ∧ l<7*q) ∨ ∃ l, useful p l ∧ l<q := by
  obtain ⟨hq,h₇,h₃,hn⟩ := hu
  obtain ⟨n,h₀,hl,he⟩ := cofactor hq.pos s
  have ha : ¬IsSquare (n:ZMod p) := by
    intro h'
    rw [he] at hs
    push_cast at hs
    have h₁ : (n:ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt h₀ (hl.trans h)
    exact hn (by simpa [mul_div_cancel_right₀ _ h₁] using hs.div h')
  obtain ⟨l,ht,hd,hn'⟩ := Sieve.factor ha
  have h₂ : l≠2 := by
    rintro rfl
    exact hn' (by simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp))
  have hd' : (l:ℤ) ∣ form x y := by
    rw [he]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  obtain ⟨ht',h₃'⟩ := divisor hq h₇ s ht h₂ hd'
  rcases ht' with h₁|h₁
  · have : Fact l.Prime := ⟨ht⟩
    exact .inl ⟨l,⟨ht, ZMod.exists_sq_eq_neg_one_iff.mpr (by omega),hn'⟩,
      (Nat.le_of_dvd h₀ hd).trans_lt hl⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  exact .inr ⟨l,⟨ht,h₁,h₃',hn'⟩,tiny h₇ s h₁ he⟩


end FourSquareRefinement.QuarticEdge
