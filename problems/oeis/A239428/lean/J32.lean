import J31
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

def rho : ℝ := 8191/8192
def price (r : ℕ) (c : Option Cell) : ℝ := if c = none then 1 else rho^r

theorem price_pos (r : ℕ) (c : Option Cell) : 0 < price r c := by
  unfold price rho
  split <;> positivity

theorem Move.price_bound (M : Move P) (z : ZMod P) (r : ℕ) :
    ‖M.factor z‖^r ≤ price r (tile (M.tone z)) := by
  unfold price tile
  split
  · simpa using pow_le_pow_left₀ (norm_nonneg _) (M.factor_le z) r
  · rename_i h
    rw [if_neg (by simp),M.factor_norm]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hh := mean_sq (M.tone z) 1
    rw [show ‖M.tone z‖=1 from norm_apply ..,norm_one] at hh
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/32) (le_of_not_gt h) 2
    unfold rho
    exact le_of_sq_le_sq (by linarith only [ht,hh]) (by norm_num)

variable {ι : Type*} {M : ι → Move P}

def code (M : ι → Move P) (z : ZMod P) (i : ι) := tile ((M i).tone z)

theorem Separate.inj (hs : Separate A M) {z w : ZMod P} (hz : High A z) (hw : High A w)
    (he : code M z = code M w) : z=w := by
  by_contra h
  obtain ⟨i,hi⟩ := hs _ _ hz hw h
  exact hi.not_gt (tile_close (norm_apply ..) (norm_apply ..) (congrFun he i))

theorem price_sum (r : ℕ) :
    ∑ c : Option Cell, price r c = 1+16641*rho^r := by
  rw [Fintype.sum_option]
  simp [price,Fintype.card_prod,Cell]

end
end A239428.Cyclic
