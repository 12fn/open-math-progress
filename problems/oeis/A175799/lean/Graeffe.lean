import House

namespace PiPrefix.Coeffs
open Polynomial

def paritySplit : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | a :: l =>
    let (even,odd) := paritySplit l
    (a :: odd, even)

theorem value_split (l : List ℤ) (z : ℂ) :
    value z l = value (z^2) (paritySplit l).1 + z * value (z^2) (paritySplit l).2 := by
  induction l with
  | nil => simp [paritySplit, value]
  | cons a l ih => simp only [paritySplit, value, ih]; ring

def graeffe (l : List ℤ) : List ℤ :=
  let (even,odd) := paritySplit l
  add (mul even even) (0 :: (mul odd odd).map ((-1 : ℤ)*·))

theorem graeffe_value (l : List ℤ) (z : ℂ) :
    value (z^2) (graeffe l) = value z l * value (-z) l := by
  rw [value_split l z, value_split l (-z), neg_sq]
  simp only [graeffe, value_add, value_mul, value, value_scale]
  push_cast; ring

def squareIter : ℕ → List ℤ → List ℤ
  | 0, l => l
  | j+1, l => graeffe (squareIter j l)

theorem squareIter_norm (l : List ℤ) (roots : Multiset ℂ)
    (h : ∀ z, ‖value z l‖ = (roots.map (fun a => ‖z-a‖)).prod) (j : ℕ) (z : ℂ) :
    ‖value z (squareIter j l)‖ = (roots.map (fun a => ‖z-a^(2^j)‖)).prod := by
  induction j generalizing z with
  | zero => simpa [squareIter] using h z
  | succ j ih =>
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    rw [squareIter, graeffe_value, norm_mul, ih, ih, ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    rw [← norm_mul, show (w-a^(2^j)) * (-w-a^(2^j)) = -(w^2-a^(2^(j+1))) by
      rw [pow_succ 2 j, pow_mul]; ring, norm_neg]

noncomputable def coeffList (G : ℤ[X]) : List ℤ := (List.range (G.natDegree+1)).map G.coeff

theorem value_coeffList (G : ℤ[X]) (z : ℂ) :
    value z (coeffList G) = (G.map (Int.castRingHom ℂ)).eval z := by
  simp only [coeffList, value_range, eval_eq_sum_range, natDegree_map_eq_of_injective (f := Int.castRingHom ℂ)
    (Int.cast_injective (α := ℂ)), coeff_map, Int.coe_castRingHom]

theorem graeffe_bound {G : ℤ[X]} (hm : G.Monic) (j : ℕ) (hj : j ≤ 6)
    (hroots : ∀ w : ℂ, (G.map (Int.castRingHom ℂ)).IsRoot w → ‖w‖ < 100/99)
    {s : ℤ} (hs : s.natAbs ≤ 1) :
    (atInt s (squareIter j (coeffList G))).natAbs ≤ 3 ^ G.natDegree := by
  let ι := Int.castRingHom ℂ
  let Q := G.map ι
  have hm' : Q.Monic := hm.map _
  have splits := IsAlgClosed.splits Q
  have h (z : ℂ) : ‖value z (coeffList G)‖ = (Q.roots.map (fun a => ‖z-a‖)).prod := by
    rw [value_coeffList]
    change ‖Q.eval z‖ = _
    rw [splits.eval_eq_prod_roots_of_monic hm']
    simpa only [Multiset.map_map, Function.comp_def, normHom_apply] using
      map_multiset_prod (normHom (α := ℂ)) (Q.roots.map (z-·))
  have hn := squareIter_norm _ _ h j (s : ℂ)
  rw [← int_value, int_norm] at hn
  have hs' : ‖(s : ℂ)‖ ≤ 1 := by rw [int_norm]; exact_mod_cast hs
  have hj' : 2^j ≤ 64 := (Nat.pow_le_pow_right (by decide : 0<2) hj : 2^j ≤ 2^6)
  have hp : ∀ a ∈ Q.roots, ‖(s : ℂ)-a^(2^j)‖ ≤ 3 := by
    intro a ha
    apply (norm_sub_le ..).trans
    rw [norm_pow]
    have h1 := hroots a ((mem_roots hm'.ne_zero).mp ha)
    have hpow : ‖a‖^(2^j) ≤ (100/99:ℝ)^64 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1.le _).trans (pow_le_pow_right₀ (by norm_num) hj')
    have : (100/99:ℝ)^64 ≤ 2 := by norm_num
    linarith
  have hb := Multiset.prod_map_le_prod_map₀ (fun a : ℂ => ‖(s:ℂ)-a^(2^j)‖)
    (Function.const ℂ (3:ℝ)) (fun _ _ => norm_nonneg _) hp
  rw [Multiset.map_const, Multiset.prod_replicate, ← splits.natDegree_eq_card_roots,
    show Q.natDegree = G.natDegree from hm.natDegree_map ι] at hb
  exact_mod_cast hn.trans_le hb

end PiPrefix.Coeffs
