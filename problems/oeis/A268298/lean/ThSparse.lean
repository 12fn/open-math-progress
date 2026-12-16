import ThCompare
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_pair {x y X Y : ℕ} (hx : 1000≤x) (hX : x<X) (hy : 100*y≤401*x)
    (hY : 79*x≤20*Y) (h : x*y=X*Y)
    {V W : ℤ} (hv : |V|=(y.choose (x-1):ℤ)) (hw : |W|=(Y.choose (X-1):ℤ)) :
    ((100:ℤ)+↑(X-x))*|W| ≤ 100*|V| := by
  rw [hv,hw]
  exact_mod_cast (show ((100:ℝ)+↑(X-x))*↑(Y.choose (X-1)) ≤ 100*↑(y.choose (x-1)) by
    linarith only [th_compare hx hX hy hY h])

lemma th_sparse {ι : Type} [DecidableEq ι] (S : Finset ι) (x y : ι → ℕ) (W : ι → ℤ)
    (hne : S.Nonempty) (hinj : Function.Injective x)
    (hp : ∀ j k, x j*y j=x k*y k)
    (hw : ∀ j∈S, |W j|=((y j).choose (x j-1):ℤ))
    (h : ∀ j ∈ S, ∀ k ∈ S, 1000≤x j ∧ 100*y j≤401*x j ∧ 79*x j≤20*y k ∧
      4*(10100*S.card)*x j < (10100*S.card)*y k+x j ∧
      (10100*S.card)*y k < 4*(10100*S.card)*x j + x j) :
    ∑ j ∈ S, W j≠0 := by
  obtain ⟨j,hj,hm⟩ := S.exists_min_image x hne
  obtain ⟨hx,hy,hY,_⟩ := h j hj j hj
  have h0 : 0< |W j| := by rw [hw j hj];exact_mod_cast Nat.choose_pos (by omega : x j-1≤y j)
  intro he
  have h1 := sum_erase_add S W hj
  rw [he] at h1
  have h2 : ∀ k ∈ S.erase j, x j<x k := fun k hk =>
    lt_of_le_of_ne (hm k (mem_of_mem_erase hk)) (fun hf => (mem_erase.mp hk).1 (hinj hf.symm))
  have hc : ∀ k ∈ S.erase j, ((100:ℤ)+↑(x k-x j))*|W k|≤100*|W j| := by
    intro k hk
    have hk' := mem_of_mem_erase hk
    exact th_pair hx (h2 k hk) hy (h j hj k hk').2.2.1 (hp _ _) (hw j hj) (hw k hk')
  have hu : ∀ k ∈ S.erase j, x k-x j<10100*S.card → y j=4*x k := by
    intro k hk hd
    have hh := (h j hj k (mem_of_mem_erase hk)).2.2.2
    exact th_short (by omega) (hp j k) (h2 k hk) hd hh.1 hh.2
  rcases (S.erase j).eq_empty_or_nonempty with ht|ht
  · rw [ht,sum_empty,zero_add] at h1
    simp [h1] at h0
  obtain ⟨l,hl,hlm⟩ := (S.erase j).exists_min_image x ht
  have hl' := h2 l hl
  have h3 : 101*|W l|≤100*|W j| :=
    (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg (W l))).trans (hc l hl)
  let R := (S.erase j).erase l
  have h4 : ∀ k ∈ R, (101:ℤ)*S.card*|W k| ≤ |W j| := by
    intro k hk
    obtain ⟨hne',hk'⟩ := mem_erase.mp hk
    have hd : 10100*S.card ≤ x k-x j := by
      by_contra! hf
      have := hlm k hk'
      have h5 := hu k hk' hf
      have h6 := hu l hl (by omega)
      exact hne' (hinj (by omega))
    have h5 : (10100:ℤ)*S.card*|W k|≤100*|W j| :=
      (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg (W k))).trans (hc k hk')
    linarith
  have h5 : R.card<S.card := (Finset.card_lt_card (erase_ssubset hl)).trans (Finset.card_lt_card (erase_ssubset hj))
  have h6 := sum_le_sum h4
  rw [←mul_sum,sum_const,nsmul_eq_mul] at h6
  have h7 : 101*(∑ k ∈ R, |W k|)< |W j| := by
    have hi := mul_lt_mul_of_pos_right (show (R.card:ℤ)<S.card by exact_mod_cast h5) h0
    apply (mul_lt_mul_iff_right₀ (by exact_mod_cast card_pos.mpr hne : (0:ℤ)<S.card)).mp
    linarith
  have h8 : (∑ k ∈ R, W k)+W l = -W j := (sum_erase_add _ W hl).trans (eq_neg_of_add_eq_zero_left h1)
  have h9 := abs_add_le (∑ k ∈ R, W k) (W l)
  rw [h8,abs_neg] at h9
  linarith only [h9,h7,h3,abs_sum_le_sum_abs W R]
