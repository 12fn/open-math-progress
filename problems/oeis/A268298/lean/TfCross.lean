import TfSelect
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tfCross (d e z : ℝ) : Prop :=
  d+z<e ∧ ∃ i j : ℤ, i<e ∧ e< i+1 ∧ j<d ∧ d< j+1 ∧ e-i+z<d-j

def tfGood (d e z : ℝ) : Prop := tfCross d e z ∨ tfCross e d z

lemma tf_mod {n ℓ : ℕ} (hl : 0<ℓ) {i : ℤ}
    (h1 : (i:ℝ)<n/(ℓ:ℝ)) (h2 : (n:ℝ)/ℓ< i+1) :
    ((n%ℓ:ℕ):ℝ)/ℓ=(n:ℝ)/ℓ-i := by
  have h0 : (0:ℝ)<ℓ := by positivity
  rw [lt_div_iff₀ h0] at h1
  rw [div_lt_iff₀ h0,add_mul,one_mul] at h2
  have h3 : i*ℓ<(n:ℤ) := by exact_mod_cast h1
  have h4 : (n:ℤ)< i*ℓ+ℓ := by exact_mod_cast h2
  have h5 : ((n%ℓ:ℕ):ℤ)=(n:ℤ)-i*ℓ := by
    rw [Int.natCast_emod]
    conv_lhs => rw [show (n:ℤ)=n-i*ℓ+i*ℓ by ring,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [div_eq_iff h0.ne',sub_mul,div_mul_cancel₀ _ h0.ne']
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul] using congrArg (fun z : ℤ => (z:ℝ)) h5

lemma tf_cross_dvd {ℓ d e : ℕ} (hl : ℓ.Prime) (hd : 1<d) (_he : 1<e)
    (h : tfCross ((d:ℝ)/ℓ) ((e:ℝ)/ℓ) (1/ℓ)) :
    (ℓ:ℤ) ∣ G d e := by
  obtain ⟨h1,i,j,h2,h3,h4,h5,h6⟩ := h
  have h0 : (0:ℝ)<ℓ := Nat.cast_pos.mpr hl.pos
  rw [←add_div,div_lt_div_iff_of_pos_right h0] at h1
  rw [←tf_mod hl.pos h2 h3,←tf_mod hl.pos h4 h5,←add_div,div_lt_div_iff_of_pos_right h0] at h6
  have h7 : d+1<e := by exact_mod_cast h1
  have h8 : e%ℓ+1<d%ℓ := by exact_mod_cast h6
  have h9 : (d-1)%ℓ=d%ℓ-1 := by
    conv_lhs => rw [show d-1=d%ℓ-1+ℓ*(d/ℓ) by have := Nat.mod_add_div d ℓ;omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := Nat.mod_lt d hl.pos;omega)]
  have h10 : (ℓ:ℤ) ∣ (e.choose (d-1):ℤ) := by
    exact_mod_cast ta_lucas hl (show e%ℓ<(d-1)%ℓ by omega)
  rw [G_swap,G_F hd h7,F]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right h10 _)

lemma tf_good_dvd {ℓ d e : ℕ} (hl : ℓ.Prime) (hd : 1<d) (he : 1<e)
    (h : tfGood ((d:ℝ)/ℓ) ((e:ℝ)/ℓ) (1/ℓ)) :
    (ℓ:ℤ) ∣ G d e := by
  rcases h with h|h
  · exact tf_cross_dvd hl hd he h
  · rw [G_swap];exact dvd_neg.mpr (tf_cross_dvd hl he hd h)

lemma tf_cross_open {α : Type} {l : Filter α} {d e z : α → ℝ} {a b u : ℝ}
    (hd : Tendsto d l (𝓝 a)) (he : Tendsto e l (𝓝 b)) (hz : Tendsto z l (𝓝 u))
    (h : tfCross a b u) : ∀ᶠ x in l, tfCross (d x) (e x) (z x) := by
  obtain ⟨h0,i,j,h1,h2,h3,h4,h5⟩ := h
  filter_upwards [(hd.add hz).eventually_lt he h0,he.eventually (lt_mem_nhds h1),
    he.eventually (gt_mem_nhds h2),hd.eventually (lt_mem_nhds h3),hd.eventually (gt_mem_nhds h4),
    ((he.sub_const (i:ℝ)).add hz).eventually_lt (hd.sub_const (j:ℝ)) h5] with x h0 h1 h2 h3 h4 h5
  exact ⟨h0,i,j,h1,h2,h3,h4,h5⟩

lemma tf_good_open {α : Type} {l : Filter α} {d e z : α → ℝ} {a b u : ℝ}
    (hd : Tendsto d l (𝓝 a)) (he : Tendsto e l (𝓝 b)) (hz : Tendsto z l (𝓝 u))
    (h : tfGood a b u) : ∀ᶠ x in l, tfGood (d x) (e x) (z x) := by
  rcases h with h|h
  · exact (tf_cross_open hd he hz h).mono fun _ h => .inl h
  · exact (tf_cross_open he hd hz h).mono fun _ h => .inr h
