import Deficient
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
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

structure ValueDatum (l A b x y : ℕ) : Prop where
  first : (x-32).Prime
  second : (y-32).Prime
  low : x ≤ (A^l)^l
  high : (A^l)^l < y
  shared : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y
  all : ∀ p : ℕ, p.Prime → p ∣ x → A^l < p ∧ y ≤ p^l ∧ ClearTo b p y

structure ValueFamily (l A b : ℕ) (S : Finset ℕ) (X Y : ℕ → ℕ) : Prop where
  many : Deficient (fun i => atSource A (X i) (Y i)) S
  data : ∀ i ∈ S, ValueDatum l A b (X i) (Y i)
  sep : ∀ i ∈ S, ∀ j ∈ S, ∀ p : ℕ, p.Prime → p ∣ X i → p ∣ X j → i = j
  order : ∀ i ∈ S, ∀ j ∈ S, i < j → Y i ≠ Y j ∧
    ∀ p : ℕ, p.Prime → p ∣ X i → p ∣ Y j → Y i < Y j

lemma ValueUp.datum (hi : ValueUp ((A^l)^l) i) (hr : Regime l B) (ha : B ≤ A)
    (hb : Sealed b D) (hd : D ≤ A) : ValueDatum l A b (a i) (a (i+1)) := by
  have h := hi.1
  have hk := joint_spec (by omega : 2 ≤ i)
  have hav := (hr.2.2.1 _ ha).1
  refine ⟨sub_32_mapsTo (show 1 ≤ i by omega),sub_32_mapsTo (show 1 ≤ i+1 by omega),
    hi.2.1,hi.2.2,⟨_,hk.2⟩,fun p hp hpx => ?_⟩
  have hh := hi.bounds hr (ha.trans hav) hp hpx
  have hx := (a_odd_and_ge_35 hk.1).2
  have ht := hh.1.trans_le (Nat.le_of_dvd (by omega) hpx)
  exact ⟨hh.1,hh.2,hb.2 i hk.1 ((hd.trans hav).trans_lt ht) p hp hpx⟩

lemma ValueUp.fees (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A)
    (hu : ∀ i ∈ S, ValueUp ((A^l)^l) i) :
    (S.biUnion fun i => atSource A (a i) (a (i+1))).card ≤ valueCount (A^l) := by
  have hs : (S.biUnion fun i => atSource A (a i) (a (i+1))) ⊆
      (value_finite hnp (A^l)).toFinset.image a := by
    intro m hm
    obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨k,hk,he⟩ := (hu i hi).drop hr ha (mem_atSource.mp hmi)
    exact Finset.mem_image.mpr ⟨k,(value_finite hnp _).mem_toFinset.mpr hk,he⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq
    (Set.ncard_eq_toFinset_card _ (value_finite hnp _)).symm)

lemma value_family (hnp : ¬Perm) (hr : Regime l B) (b M : ℕ) :
    ∃ A ≥ M, ∃ S X Y, ValueFamily l A b S X Y := by
  obtain ⟨D,hb⟩ := seal_exists hnp b
  obtain ⟨A,ha,hm⟩ := value_min l (max (max M B) (max D (a 3)))
  have hba : B ≤ A := by omega
  have hav := (hr.2.2.1 _ hba).1
  have hv := (hr.2.2.1 _ (hba.trans hav)).1
  obtain ⟨S,hs,hu⟩ := value_up_set hnp ((show a 3 ≤ A by omega).trans (hav.trans hv))
  have h1 := (ValueUp.fees hnp hr hba hu).trans (hm _ hav)
  obtain ⟨E,he,hE⟩ := find_deficient (h1.trans_lt (by rw [hs]; omega : valueCount ((A^l)^l) < S.card))
  refine ⟨A,by omega,E,a,fun i => a (i+1),hE,
    fun i hi => (hu _ (he hi)).datum hr hba hb (by omega),
    fun i hi j hj p => (hu _ (he hi)).separated (hu _ (he hj)),?_⟩
  intro i hi j hj hij
  have hg := (hu _ (he hi)).1
  have hn := a_ne_of_lt (by omega : 1 ≤ i+1) (by omega : i+1 < j+1)
  exact ⟨hn,fun p hp hd hd' =>
    (later_ge (by omega : 2 ≤ i) (by omega) hp hd hd').lt_of_ne hn⟩
#print axioms value_family

lemma ValueFamily.other (h : ValueFamily l A b S X₂ Y₂) (hi : i ∈ S)
    (him : AtSource A (X₂ i) (Y₂ i) m) :
    ∃ j ∈ S, j ≠ i ∧ ∃ q : ℕ, q.Prime ∧ q ∣ X₂ j ∧ q ∣ m ∧ A^l < q ∧ m ≤ Y₂ j ∧ m ≤ q^l := by
  obtain ⟨j,hj,hne,hm⟩ := h.many.shared hi (mem_atSource.mpr him)
  obtain ⟨_,hb,_,q,hq,hd,hd'⟩ := mem_atSource.mp hm
  have hh := (h.data j hj).all q hq hd
  exact ⟨j,hj,hne,q,hq,hd,hd',hh.1,hb,hb.trans hh.2.1⟩

lemma ValueFamily.charge (h : ValueFamily l A b S X₂ Y₂) (hi : i ∈ S)
    (hp : p.Prime) (hd : p ∣ X₂ i)
    (hc : (p*c-32).Prime) (hle : p*c ≤ Y₂ i) (hm : Small A (p*c)) :
    ∃ j ∈ S, j ≠ i ∧ ∃ q : ℕ, q.Prime ∧ q ∣ X₂ j ∧ q ∣ c ∧ q ≠ p ∧
      A^l < q ∧ p*c ≤ Y₂ j ∧ p*c ≤ q^l := by
  obtain ⟨j,hj,hne,q,hq,hqj,hqm,hgt,hmj,hb⟩ := h.other hi
    (show AtSource A (X₂ i) (Y₂ i) (p*c) from
      ⟨hc,hle,hm,p,hp,hd,dvd_mul_right _ _⟩)
  have hh : q ≠ p := fun he => hne (h.sep _ hj _ hi q hq hqj (by rwa [he]))
  exact ⟨j,hj,hne,q,hq,hqj,(hq.dvd_mul.mp hqm).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hh),hh,hgt,hmj,hb⟩

lemma ValueFamily.multiplicity (h : ValueFamily l A b S X₂ Y₂) (hl : 2 ≤ l)
    (hm : m ∈ S.biUnion fun i => atSource A (X₂ i) (Y₂ i)) :
    (S.filter fun i => m ∈ atSource A (X₂ i) (Y₂ i)).card ≤ l-1 := by
  obtain ⟨i,hi,him⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hpr,_,⟨t,ht,hta,htm⟩,_⟩ := mem_atSource.mp him
  let F := S.filter fun i => m ∈ atSource A (X₂ i) (Y₂ i)
  have hex : ∀ i ∈ F, ∃ p : ℕ, p.Prime ∧ p ∣ X₂ i ∧ p ∣ m ∧ m ≤ p^l ∧ t < p := by
    intro i hi
    obtain ⟨hi,hmem⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hmy,_,p,hp,hpi,hpm⟩ := mem_atSource.mp hmem
    have hh := (h.data i hi).all p hp hpi
    exact ⟨p,hp,hpi,hpm,hmy.trans hh.2.1,
      (hta.trans (Nat.le_self_pow (by omega : l ≠ 0) _)).trans_lt hh.1⟩
  choose! f hf using hex
  have hin : Set.InjOn f F := by
    intro i hi j hj he
    have hpi := hf i hi
    have hpj := hf j hj
    exact h.sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 _
      hpi.1 hpi.2.1 (by rw [he]; exact hpj.2.1)
  change F.card ≤ _
  rw [← Finset.card_image_of_injOn hin]
  apply count_with_small (by have := hpr.two_le; omega : 0 < m) ht htm _ _ hl
  intro q hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨(hf j hj).1,(hf j hj).2.2⟩

lemma ValueFamily.light (h : ValueFamily l A b S X₂ Y₂) (hl : 2 ≤ l) :
    ∃ i ∈ S, (atSource A (X₂ i) (Y₂ i)).card < l-1 :=
  h.many.light (by omega) (fun _ hm => h.multiplicity hl hm)
#print axioms ValueFamily.charge
#print axioms ValueFamily.light
