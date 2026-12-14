import Seats
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m n e d r s t K C N p u v : ℕ}
variable {w : ℕ} {S T : Finset ℕ} {g f : ℕ → ℕ}

lemma Seating.cut (h : Seating m X U Z S g) (hsub : T ⊆ S) :
    Seating m X U Z T g :=
  ⟨fun i hi => h.1 i (hsub hi),fun i hi j hj => h.2 i (hsub hi) j (hsub hj)⟩

lemma Seating.inj (h : Seating m X U Z S g)
    (hlo : ∀ i ∈ S, a (i+1)^m ≤ joint i^(2*m+2)) :
    Set.InjOn joint (↑S : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|heq|hl
  · exact ((h.1 i hi).mark.distinct (h.1 j hj).mark (h.2 i hi j hj hl)
      (hlo i hi) (hlo j hj) he).elim
  · exact heq
  exact ((h.1 j hj).mark.distinct (h.1 i hi).mark (h.2 j hj i hi hl)
    (hlo j hj) (hlo i hi) he.symm).elim

lemma Seating.select_inj (h : Seating m X U Z S g)
    (hf : ∀ i ∈ S, g i ≤ f i ∧ f i ≤ i) : Set.InjOn f (↑S : Set ℕ) := by
  intro i hi j hj he
  have hx := hf i hi
  have hy := hf j hj
  rcases lt_trichotomy i j with hlt|heq|hlt
  · have := h.2 i hi j hj hlt
    omega
  · exact heq
  have := h.2 j hj i hi hlt
  omega

lemma Seating.spoke_inj (h : Seating m X U Z S g)
    (hf : ∀ i ∈ S, ChargeAt A w d U (g i) i (f i))
    (hp : ∀ i ∈ T, joint (f i) = p) (hsub : T ⊆ S) :
    Set.InjOn (fun i => joint (f i+1)) (↑T : Set ℕ) := by
  intro i hi j hj he
  change joint (f i+1) = joint (f j+1) at he
  have ha : a (f i+1) = a (f j+1) := by
    rw [(hf i (hsub hi)).product,(hf j (hsub hj)).product,hp i hi,hp j hj,he]
  exact h.select_inj (fun i hi => (hf i hi).time) (hsub hi) (hsub hj)
    (Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos _))
      (Set.mem_Ici.mpr (Nat.succ_pos _)) ha))


lemma Seating.fiber (h : Seating m X U Z S g)
    (hlo : ∀ i ∈ S, a (i+1)^m ≤ joint i^(2*m+2))
    (hw : 1 ≤ w) (hwd : w ≤ d)
    (hf : ∀ i ∈ S, ChargeAt A w d U (g i) i (f i))
    (hno : ¬OpenFan A w U n) (hp : p ∈ S.image (joint ∘ f)) :
    (S.filter fun i => (joint ∘ f) i = p).card ≤ n := by
  classical
  let T := S.filter fun i => (joint ∘ f) i = p
  let R := T.filter fun i => f i ≠ i
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hs : R ⊆ T := Finset.filter_subset _ _
  have ht (i : ℕ) (hi : i ∈ T) : joint (f i) = p := (Finset.mem_filter.mp hi).2
  have hfinal : (T.filter fun i => f i = i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,he'⟩ := Finset.mem_filter.mp hj
    apply h.inj hlo (hsub hi) (hsub hj)
    exact (congrArg joint he.symm).trans
      ((ht i hi).trans ((ht j hj).symm.trans (congrArg joint he')))
  let F := fun i => joint (f i+1)
  have hinj : Set.InjOn F (↑R : Set ℕ) :=
    h.spoke_inj hf (fun i hi => ht i (hs hi)) (hs.trans hsub)
  have hr : R.card < n := by
    by_contra! hle
    apply hno
    refine ⟨p,?_,R.image F,by rwa [Finset.card_image_of_injOn hinj],?_⟩
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hp
      rw [← he]
      exact (hf x hx).slab.shrink hw hwd
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    rw [← ht i (hs hi)]
    exact (hf i (hsub (hs hi))).type.resolve_left (Finset.mem_filter.mp hi).2
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun i => f i = i)
  change (T.filter fun i => f i = i).card + R.card = T.card at hsum
  change T.card ≤ n
  omega


def Invoice (l d A U p : ℕ) : Prop :=
  Slab d U p ∧ Spoiled (A^l) ((A^l)^l) l p

lemma invoice_bound (Q : Finset ℕ)
    (h : ∀ p ∈ Q, p.Prime ∧ Spoiled (A^l) ((A^l)^l) l p) :
    Q.card ≤ l*retCount l A := by
  classical
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) Q
    (fun p hp => (h p hp).1)
  rw [Finset.filter_true_of_mem (fun p hp => (h p hp).2)] at ht
  exact ht

lemma Seating.charge (h : Seating m X U Z S g)
    (hlo : ∀ i ∈ S, a (i+1)^m ≤ joint i^(2*m+2))
    (gate : GateScale (2*l) m A X U) (hc : Control X Z) (hxz : X ≤ Z) (hz : Z^2 ≤ U)
    (hw : 1 ≤ w) (hwd : w ≤ d) (hd : 16*l ≤ d) (hm : 3^n*d ≤ m)
    (hno : ¬Arrangement A w U n) :
    ∃ f : ℕ → ℕ, (∀ i ∈ S, ChargeAt A w d U (g i) i (f i)) ∧
      S.card ≤ n * (S.image (joint ∘ f)).card := by
  classical
  have he (i : ℕ) (hi : i ∈ S) : ∃ v, ChargeAt A w d U (g i) i v := by
    obtain ⟨f,hf⟩ := (h.1 i hi).trace gate hc hxz hz (by omega) hm (hlo i hi)
    exact hf.charge hw hwd (fun hpath => hno (Or.inl hpath))
  choose! f hf using he
  exact ⟨f,hf,Finset.card_le_mul_card_image S n
    (fun p hp => h.fiber hlo hw hwd hf (fun hfan => hno (Or.inr hfan)) hp)⟩

lemma Seating.bill (h : Seating m X U Z S g)
    (hlo : ∀ i ∈ S, a (i+1)^m ≤ joint i^(2*m+2))
    (gate : GateScale (2*l) m A X U) (hc : Control X Z) (hxz : X ≤ Z) (hz : Z^2 ≤ U)
    (hw : 1 ≤ w) (hwd : w ≤ d) (hd : 16*l ≤ d) (hm : 3^n*d ≤ m)
    (hno : ¬Arrangement A w U n) (ha : 35 ≤ A)
    (hctrl : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l)) (hh : A^(l^3) ≤ X) :
    ∃ Q : Finset ℕ, S.card ≤ n * Q.card ∧ ∀ p ∈ Q, Invoice l d A U p := by
  obtain ⟨f,hf,hcard⟩ := h.charge hlo gate hc hxz hz hw hwd hd hm hno
  refine ⟨_,hcard,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  have hl := gate.power
  have hch := hf i hi
  exact ⟨hch.slab,hch.spoiled (power_scale ha hctrl) (h.1 i hi).mark.1 hctrl
    ((hh.trans hxz).trans_lt (hch.slab.above (by omega) hz))⟩

#print axioms Seating.bill

