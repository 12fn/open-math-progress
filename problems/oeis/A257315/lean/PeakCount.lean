import Cubic
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

lemma cap_multiplicity (hr : Regime l B) (ht : HighEnough l B H)
    (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H)
    (T : Finset ℕ) (hT : ∀ i ∈ T, CapUp H i ∧ capSource H i = p) :
    ∃ S : Finset ℕ, (∀ q ∈ S, CubicFriend l b p q) ∧ T.card ≤ S.card + 1 := by
  classical
  let F := T.filter (fun i => ¬DirectUp H i)
  have hsmall : (T.filter (DirectUp H)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hdi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hdj⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi',he⟩ := hT i hi
    obtain ⟨hj',he'⟩ := hT j hj
    have hp := (hi'.source hr ht).prime
    rw [he] at hp
    unfold capSource at he he'
    rw [if_pos hdi] at he
    rw [if_pos hdj] at he'
    have hd : p ∣ a i := he ▸ Nat.minFac_dvd _
    have hd' : p ∣ a j := he' ▸ Nat.minFac_dvd _
    rcases lt_trichotomy i j with h|h|h
    · exact (hi'.no_repeat hj' h hp hd hd').elim
    · exact h
    exact (hj'.no_repeat hi' h hp hd' hd).elim
  have hinj : Set.InjOn a ↑F := by
    apply a_injOn.mono
    intro i hi
    have := (hT i (Finset.mem_filter.mp hi).1).1.1
    exact Set.mem_Ici.mpr (by omega)
  refine ⟨F.image a,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi',he⟩ := hT i hi
    rw [← he]
    exact hi'.cubic_friend hr ht hd hs hb hD
  rw [Finset.card_image_of_injOn hinj]
  have := Finset.card_filter_add_card_filter_not (s := T) (DirectUp H)
  unfold F
  omega

lemma peak_choice (hnp : ¬Perm) (hr : Regime l B) (ht : HighEnough l B H)
    (hn : 2 ≤ n) (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H) (h3 : a 3 ≤ D)
    (hc : ∀ J ≤ H, capCount J ≤ capCount H) :
    ∃ p, CapSource l H p ∧ ∃ S : Finset ℕ, (∀ q ∈ S, CubicFriend l b p q) ∧
      (regularHits b n p).card ≤ divisions l n * (S.card + 1) := by
  classical
  obtain ⟨T,hcard,hT⟩ := cap_up_set hnp ht.start
  let P := T.image (capSource H)
  let V (p : ℕ) := T.filter (fun i => capSource H i = p)
  have hP (p : ℕ) (hp : p ∈ P) : CapSource l H p := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (hT i hi).source hr ht
  have hsum := mesh_total hnp hr.1 ht.positive hn hs hD h3 hc P hP
  have he := Finset.sum_fiberwise_of_maps_to (s := T) (t := P) (g := capSource H)
    (fun i hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  have hex : ∃ p ∈ P, (regularHits b n p).card ≤ divisions l n * (V p).card := by
    by_contra! hno
    have hle : ∑ p ∈ P, divisions l n * (V p).card ≤
        ∑ p ∈ P, ((regularHits b n p).card - 1) :=
      Finset.sum_le_sum (fun p hp => Nat.le_sub_one_of_lt (hno p hp))
    rw [← Finset.mul_sum] at hle
    change ∑ p ∈ P, (V p).card = T.card at he
    rw [he,hcard] at hle
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (divisions_pos hr.1 n)).not_ge
      (hle.trans hsum)
  obtain ⟨p,hp,hle⟩ := hex
  obtain ⟨S,hS,hcnt⟩ := cap_multiplicity hr ht hs hb hD (V p) (p := p)
    (fun i hi => ⟨hT i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
  exact ⟨p,hP p hp,S,hS,hle.trans (Nat.mul_le_mul_left _ hcnt)⟩

#print axioms peak_choice

