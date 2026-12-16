import Span
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {w : ℕ}

def CleanOvershoot (l e m : ℕ) : Prop :=
  ∀ D, ∃ p > D, p.Prime ∧ ∃ Y, p^(2*m+1) < Y^m ∧ Y ≤ p^l ∧ p ∣ Y ∧
    (Y-32).Prime ∧ (dirty e p Y).card = 0

def DensePartners (e m w : ℕ) : Prop :=
  ∀ D n, ∃ X ≥ D, ∀ U ≥ X, U ≤ X^w → n < (partnerSet e m U).card

def CrossingPaths (l e m w : ℕ) : Prop :=
  ∀ D, ∃ X ≥ D, ∀ U, (X^l)^2 ≤ U → U ≤ X^w → PrimeBridge e m (8*l) X U

lemma no_dip_bound (h : ∀ C, ¬BoundedDips l C)
    (hb : PartnerBands l e m w) : DensePartners e m w := by
  intro D n
  have hh := h (2*n)
  unfold BoundedDips at hh
  push Not at hh
  obtain ⟨M,hM⟩ := hh
  obtain ⟨A,ha,_,X,hx,hx'⟩ := hb (max D M)
  have hgt := hM A (by omega)
  refine ⟨X,by omega,?_⟩
  intro U hu hv
  have hlt := hx' U hu hv
  omega

lemma low_or_overshoot (hr : Regime l B) (hx : B ≤ X)
    (hc : ClearBand e X V) (hb : ¬LowBand m X V) :
    ∃ p > X, p.Prime ∧ ∃ Y, p^(2*m+1) < Y^m ∧ Y ≤ p^l ∧ p ∣ Y ∧
      (Y-32).Prime ∧ (dirty e p Y).card = 0 := by
  unfold LowBand at hb
  push Not at hb
  obtain ⟨i,hi,hx',hv,hy⟩ := hb
  have hs := joint_spec hi
  exact ⟨joint i,hx',hs.2.1,a (i+1),hy,
    (hr.2.2.1 _ (hx.trans hx'.le)).2 _ hi _ hs.2.1 hs.2.2.1 le_rfl,
    hs.2.2.2,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),hc _ hi hx' hv⟩

lemma paths_of_bounded (hn : ¬Perm) (hr : Regime l B)
    (hc : BoundedDips l C) (hw : 2*l < w)
    (he : spanExp l w (l*C+1)*(l*l) ≤ e) (hm : 8*l ≤ m) :
    CleanOvershoot l e m ∨ CrossingPaths l e m w := by
  apply or_iff_not_imp_left.mpr
  intro hh
  unfold CleanOvershoot at hh
  push Not at hh
  obtain ⟨M,hM⟩ := hh
  intro D
  obtain ⟨X,hx,hc'⟩ := clear_band_exists hn hr (by omega : 1 ≤ w) hc he
    (max D (max M (max B (joint 2))))
  have hb : LowBand m X (X^w) := by
    by_contra hno
    obtain ⟨p,hp,hpr,Y,hy,hyl,hd,ht,h0⟩ := low_or_overshoot hr (by omega) hc' hno
    exact hM p (by omega) hpr Y hy hyl hd ht h0
  exact ⟨X,by omega,fun U hu hv => span_bridge hn hr le_rfl hm
    (by omega) (by omega) hu hv hc' hb⟩


def HasBridges (l : ℕ) : Prop :=
  ∃ C, ∀ w > 2*l, ∀ e ≥ spanExp l w (l*C+1)*(l*l), ∀ m ≥ 8*l,
    CleanOvershoot l e m ∨ CrossingPaths l e m w

def HasDenseBands (l : ℕ) : Prop :=
  ∀ w ≥ 1, ∀ K, ∀ e ≥ coverExponent l w K, ∀ m ≥ 4*l,
    HighSupply l e m K ∨ DensePartners e m w

theorem bridge_alternatives (hn : ¬Perm) :
    ∃ l ≥ 2, HasBridges l ∨ HasDenseBands l := by
  obtain ⟨l,B,hr,h⟩ := coverage_alternative hn
  refine ⟨l,hr.1,?_⟩
  by_cases hd : ∃ C, BoundedDips l C
  · obtain ⟨C,hC⟩ := hd
    exact Or.inl ⟨C,fun _ hw _ he _ hm => paths_of_bounded hn hr hC hw he hm⟩
  push Not at hd
  exact Or.inr (fun w hw K e he m hm =>
    (h m hm w hw K e he).imp_right (no_dip_bound hd))

theorem perm_of_no_bridges_or_density
    (h : ∀ l ≥ 2, ¬HasBridges l ∧ ¬HasDenseBands l) : Perm := by
  by_contra hn
  obtain ⟨l,hl,h'⟩ := bridge_alternatives hn
  exact h'.elim (h l hl).1 (h l hl).2

#print axioms bridge_alternatives
#print axioms perm_of_no_bridges_or_density

