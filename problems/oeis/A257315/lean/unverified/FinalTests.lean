import ShortTest
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}

structure CombinedCross (l M b x y : ℕ) : Prop where
  left : (x-32).Prime
  right : (y-32).Prime
  lt : x < y
  shared : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y
  factors : ∀ p : ℕ, p.Prime → p ∣ x → M^(2*l^3) < p ∧ y ≤ p^l ∧ ClearTo b p y
  low : dues (2*l^3) x y = ∅
  mid : (dues (2*l+1) x y).card < 4*divisions (l^2) (2*l)
  scarce : Scarce l x.minFac
  square : x.minFac^2 ≤ y ∨ BelowSquare l M b x y

lemma combined_cross (hnp : ¬Perm) (hr : Regime l B) (b N : ℕ) :
    ∃ M ≥ N, ∃ x y, CombinedCross l M b x y := by
  obtain ⟨D,hs⟩ := seal_exists hnp b
  let M := max (max N B) (max D (a 3))
  have hm : B ≤ M := le_trans (le_max_right _ B) (le_max_left _ _)
  have hd : D ≤ M := le_trans (le_max_left D _) (le_max_right _ _)
  have h3 : a 3 ≤ M := le_trans (le_max_right _ (a 3)) (le_max_right _ _)
  obtain ⟨H,R,S,hf⟩ := sites hnp hr hm
  obtain ⟨i,hi,h0,h1⟩ := hf.all_three hnp hr hm h3
  have h := hf.site i hi
  obtain ⟨J,hj,_⟩ := h.crossing
  have hi' := h.index
  have hu := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hv := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨p,_,hpp,hpx,hpy⟩ := has_shared i (by omega)
  refine ⟨M,(le_max_left N B).trans (le_max_left _ _),a i,a (i+1),
    sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i)),
    sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1)),
    lt_of_lg (by omega) (hj.sizes.1.trans_lt hj.sizes.2.1),⟨p,hpp,hpx,hpy⟩,?_,
    Finset.card_eq_zero.mp h0,(Nat.le_add_right _ _).trans_lt h1,
    h.scarce hr hm h0 ((Nat.le_add_left _ _).trans_lt h1),or_iff_not_imp_left.mpr
      (fun hlt => h.below hr hm hs hd (lt_of_not_ge hlt))⟩
  intro p hp hpx
  obtain ⟨hgt,_,_,_,hb⟩ := h.peaks p hp hpx
  have hl := hr.1
  have hD := ((hd.trans (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M)).trans_lt
    hgt).trans_le (Nat.le_of_dvd (by omega) hpx)
  exact ⟨hgt,hb,hs.2 i (by omega) hD p hp hpx⟩

#print axioms combined_cross

def DualTest (l : ℕ) := ∀ b N : ℕ, ∃ M ≥ N, ∃ x y, CombinedCross l M b x y

lemma DualTest.scarcity (h : DualTest l) (hl : 2 ≤ l) (N : ℕ) :
    ∃ p > N, Odd p ∧ Scarce l p := by
  obtain ⟨M,hM,x,y,hc⟩ := h 0 (max N 35)
  have hp := hc.scarce.1
  have hgt := (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M).trans_lt
    (hc.factors _ hp (Nat.minFac_dvd _)).1
  exact ⟨_,by omega,hp.odd_of_ne_two (by omega),hc.scarce⟩

def ShortSupply (l : ℕ) := ∃ N : ℕ, ∀ p > N, p.Prime → Odd p →
  (∃ c ≥ 2, (p*c-32).Prime ∧ c^(2*l^3) ≤ p) ∨
  16*l^2*(2*l+1) ≤ (modHits l p).card

lemma DualTest.supply (h : DualTest l) (hl : 2 ≤ l) : ¬ShortSupply l := by
  rintro ⟨N,hN⟩
  obtain ⟨p,hp,ho,hpr,hs,hm⟩ := h.scarcity hl N
  rcases hN p hp hpr ho with ⟨c,hc,hcp,hc'⟩|hn
  · exact (hs c hc hcp).not_ge hc'
  have he : 4*divisions (l^2) (2*l) = 16*l^2*(2*l+1) := by unfold divisions; ring
  exact hm.not_ge (he.le.trans hn)

theorem simultaneous_tests (hnp : ¬Perm) :
    ∃ l ≥ 2, DualTest l ∧ ¬ShortSupply l ∧ LinkFamilies l ∧ LinkTest l ∧ CubeWindows l := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  have ht : DualTest l := combined_cross hnp hr
  exact ⟨l,hr.1,ht,ht.supply hr.1,link_families hnp hr,hr.link_test hnp,hr.cube_windows hnp⟩

theorem perm_of_short_supply (hs : ∀ l ≥ 2, ShortSupply l) : Perm := by
  by_contra hnp
  obtain ⟨l,hl,_,hn,_⟩ := simultaneous_tests hnp
  exact hn (hs l hl)

#print axioms simultaneous_tests
#print axioms perm_of_short_supply
