import sieve

open Finset
namespace A234429

lemma affine_residue (a d m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
    ∃ v : ℕ, ∀ i : ℕ, m∣a+d*i ↔ i ≡ v [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d hc
  let v : ZMod m := ↑u⁻¹*(-(a:ZMod m))
  refine ⟨v.val,fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  push_cast
  have hu : (↑u:ZMod m)=(d:ZMod m) := rfl
  rw [← hu]
  constructor
  · intro h
    have he : (u:ZMod m)*i = -a := by linear_combination h
    change _= ↑u⁻¹*(-(a:ZMod m))
    rw [← he,← mul_assoc,Units.inv_mul,one_mul]
  · intro h
    rw [h]
    dsimp only [v]
    rw [← mul_assoc,Units.mul_inv,one_mul,add_neg_cancel]

def divisorCount (a d L m : ℕ) :=
  ((range L).filter fun i => m∣a+d*i).card

lemma divisorCount_approx (a d L m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
    |(divisorCount a d L m:ℝ) - (L:ℝ)/m| ≤ 1 := by
  obtain ⟨v,hv⟩ := affine_residue a d m hm hc
  have he : (range L).filter (fun i => m∣a+d*i)=
      (range L).filter (fun i => i ≡ v [MOD m]) :=
    filter_congr (fun i _ => hv i)
  have hh : divisorCount a d L m = L/m + if v%m<L%m then 1 else 0 := by
    rw [divisorCount,he,← Nat.count_eq_card_filter_range]
    exact Nat.count_modEq_card _ hm _
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hlow : (L/m*m:ℕ)≤L := Nat.div_mul_le_self .. 
  have hhigh : L<(L/m+1)*m := by simpa only [mul_comm m] using Nat.lt_mul_div_succ L hm
  have hlo : ((L/m:ℕ):ℝ)≤(L:ℝ)/m := (le_div_iff₀ hpos).2 (by exact_mod_cast hlow)
  have hhi : (L:ℝ)/m<((L/m:ℕ):ℝ)+1 := (div_lt_iff₀ hpos).2 (by exact_mod_cast hhigh)
  rw [hh,abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

end A234429
