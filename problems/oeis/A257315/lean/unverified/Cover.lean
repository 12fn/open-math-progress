import DownBudget
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {M E w : ℕ} {P S : Finset ℕ} {Yf : ℕ → ℕ}

lemma Marked.upper (h : Marked l m e M V S)
    (hb : DownBudget l m K e M V N P Yf) (hn : ∀ i ∈ S, i < N) :
    S.card ≤ (2*K+1) * ∑ p ∈ P, (dirty e p (Yf p)).card := by
  classical
  let T := S.filter (fun i => ¬TallChange m i)
  let X := fun i => TallChange m (backIndex i)
  have h1 := hb.high_count (S.filter (TallChange m)) (by
    intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr,hm,hv,_⟩ := h.data i hi
    exact ⟨⟨hr.index,ht⟩,hn i hi,hm,hv⟩)
  have hinj : Set.InjOn backIndex (↑(T.filter X) : Set ℕ) := by
    intro i hi j hj he
    have hi' := (h.data i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
    have hj' := (h.data j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
    exact back_injective hi'.index hi'.late hj'.index hj'.late hi'.up.ne hj'.up.ne he
  have h2 := hb.high_count ((T.filter X).image backIndex) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    have hs := (Finset.mem_filter.mp hi).1
    obtain ⟨hr,_,_,hm,hv,_⟩ := h.data i hs
    obtain ⟨hq,_,_,hlt⟩ := back_pair hr.index hr.late
    exact ⟨⟨hq.1,hx⟩,hlt.trans (hn i hs),hm,hv⟩)
  rw [Finset.card_image_of_injOn hinj] at h2
  let R := T.filter fun i => ¬X i
  have hlow (i : ℕ) (hi : i ∈ R) : i ∈ S ∧ DoubleLow m i := by
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hy⟩ := Finset.mem_filter.mp hi
    exact ⟨hi,hy,hx⟩
  have h3 := hb.low_count R (by
    intro i hi j hj
    exact h.distinct i (hlow i hi).1 j (hlow j hj).1 (hlow i hi).2 (hlow j hj).2) (by
    intro i hi
    obtain ⟨hi',hd⟩ := hlow i hi
    obtain ⟨hr,hm,hv,_,_,hc⟩ := h.data i hi'
    exact ⟨hr.index,hn i hi',hm,hv,fun he => hc ⟨hd,he⟩⟩)
  have ht : (S.filter (TallChange m)).card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have ht' : (T.filter X).card + R.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  rw [add_mul,one_mul,mul_assoc]
  omega

lemma Marked.bound (hn : ¬Perm) (hr : Regime l B) (ha : B^(l*l) ≤ A)
    (he : E*(l*l) ≤ e) (hc : HighCap e m K (A^l)) (h : Marked l m e (A^l) (A^E) S) :
    S.card ≤ (2*K+1)*l*downCount l A := by
  have hl := hr.1
  have hm := (Nat.le_self_pow (by positivity : l*l ≠ 0) _).trans
    (ha.trans (Nat.le_self_pow (by omega : l ≠ 0) _))
  obtain ⟨P,Y,hb⟩ := make_down_budget hr hm hc (S.sup id+1) (A^E)
  have hs := h.upper hb (fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left _ (down_total hn hr ha he P Y hb.large))


def coverExponent (l w K : ℕ) : ℕ := extent l w (2*((2*K+1)*l))*(l*l)

lemma covered_band (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w) (hm : 4*l ≤ m)
    (ha : B^(l*l) ≤ A) (h0 : level l 2 ≤ A) (he : coverExponent l w K ≤ e)
    (hc : HighCap e m K (A^l)) (hmin : ∀ U ≥ A, downCount l A ≤ downCount l U) :
    ∃ X ≥ A, ∀ U ≥ X, U ≤ X^w → downCount l A < 2*(partnerSet e m U).card := by
  classical
  have hl := hr.1
  have hba := (Nat.le_self_pow (by positivity : l*l ≠ 0) _).trans ha
  by_contra! h
  have hh : HolesIn e m w A (downCount l A) := h
  let n := 2*((2*K+1)*l)
  obtain ⟨S,hs,hS⟩ := sample_bands hn hr hm hw hba h0 hmin hh n
  have hle := hS.bound hn hr ha he hc
  have hk : 0 < n := by unfold n; positivity
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (downCount l A)) hk
  exact hlt.not_ge (hs.trans (by unfold n; rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle))

def PartnerBands (l e m w : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, (∀ U ≥ A, downCount l A ≤ downCount l U) ∧
    ∃ X ≥ A, ∀ U ≥ X, U ≤ X^w → downCount l A < 2*(partnerSet e m U).card

lemma make_partner_bands (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w) (hm : 4*l ≤ m)
    (he : coverExponent l w K ≤ e) (hc : HighCap e m K M) :
    PartnerBands l e m w := by
  classical
  intro D
  let Z := max D (max M (max (B^(l*l)) (level l 2)))
  let F (n : ℕ) := ∃ A ≥ Z, downCount l A = n
  have hex : ∃ n, F n := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,heq⟩ := Nat.find_spec hex
  have hmin (U : ℕ) (hu : A ≤ U) : downCount l A ≤ downCount l U :=
    heq.le.trans (Nat.find_min' hex ⟨_,ha.trans hu,rfl⟩)
  unfold Z at ha
  have hl := hr.1
  have hma : M ≤ A^l := (by omega : M ≤ A).trans (Nat.le_self_pow (by omega) _)
  have hc' : HighCap e m K (A^l) := fun i hi hp => hc i hi (hma.trans_lt hp)
  exact ⟨A,by omega,hmin,covered_band hn hr hw hm (by omega) (by omega) he hc' hmin⟩


def HighSupply (l e m K : ℕ) : Prop :=
  ∀ D b, ∃ p > D, p.Prime ∧ ∃ Y, p^(2*m+1) < Y^m ∧ Y ≤ p^l ∧ p ∣ Y ∧
    (Y-32).Prime ∧ ClearTo b p Y ∧
      K * (dirty (e) p Y).card < (hotSet m p Y).card

lemma high_supply (hn : ¬Perm) (hr : Regime l B)
    (hh : ∀ M, ¬HighCap e m K M) : HighSupply l e m K := by
  intro D b
  obtain ⟨L,hL⟩ := small_factor_bound hn b
  have h := hh (max D (max L B))
  unfold HighCap at h
  push Not at h
  obtain ⟨i,hi,hp,ht⟩ := h
  have hs := joint_spec hi
  have hq := hr.2.2.1 _ (by omega : B ≤ joint i)
  have hx := hq.2 _ hi _ hs.2.1 hs.2.2.1 le_rfl
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht)
  obtain ⟨hy,_,_,hyt⟩ := Finset.mem_filter.mp hy
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  exact ⟨joint i,by omega,hs.2.1,a (i+1),hyt.trans_le (Nat.pow_le_pow_left hle _),
    hx,hs.2.2.2,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _)),
    clear_departure hL hi hs.2.1 hs.2.2.1 (by omega),ht⟩


theorem coverage_alternative (hn : ¬Perm) :
    ∃ l B, Regime l B ∧ ∀ m ≥ 4*l, ∀ w ≥ 1, ∀ K, ∀ e ≥ coverExponent l w K,
      HighSupply l e m K ∨ PartnerBands l e m w := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  refine ⟨l,B,hr,fun m hm w hw K e he => ?_⟩
  by_cases hh : ∀ M, ¬HighCap e m K M
  · exact Or.inl (high_supply hn hr hh)
  push Not at hh
  obtain ⟨M,hM⟩ := hh
  exact Or.inr (make_partner_bands hn hr hw hm he hM)

#print axioms coverage_alternative

