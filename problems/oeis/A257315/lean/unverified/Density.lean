import Charged
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t : ℕ}

open scoped Classical in
noncomputable def smallSet (A q Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).filter (fun m => q ∣ m ∧ (m-32).Prime ∧ Small A m)

open scoped Classical in
noncomputable def cleanSet (A q Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).filter (fun m => q^2 < m ∧ q ∣ m ∧ (m-32).Prime ∧ ¬Small A m)

def Surplus (A q Y k : ℕ) : Prop :=
  k*(smallSet A q Y).card < (cleanSet A q Y).card

lemma blemish_small (sc : Scale A U V W) (hw : W < q)
    (h : Shared q i) (hle : a (i+1) ≤ q^l)
    (hm : m ∈ smallSet A q (a (i+1))) : Blemish U V l (m,q) := by
  classical
  obtain ⟨hm',hdiv,hp,hsm⟩ := Finset.mem_filter.mp hm
  have hmy := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
  have := hp.two_le
  have he : m-32+32 = m := by omega
  obtain ⟨k,hk,hke⟩ := saturated_incl h.1 h.2.1 h.2.2.1 hp (by rwa [he]) (by rwa [he])
  rw [he] at hke
  have hh : W < a k := by
    rw [hke]
    exact hw.trans_le (Nat.le_of_dvd (by omega) hdiv)
  obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hsm)
  exact ⟨⟨j,hj.trans hke⟩,h.2.1,hdiv,hmy.trans hle⟩

lemma count_small_sum (Q : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ q ∈ Q, ∀ m ∈ smallSet A q (Y q), Blemish U V l (m,q)) :
    (∑ q ∈ Q, (smallSet A q (Y q)).card) ≤ l * Nat.card (Returns U V) := by
  classical
  let T (q : ℕ) := (smallSet A q (Y q)).image (fun m => (m,q))
  have hd : Set.PairwiseDisjoint (↑Q : Set ℕ) T := by
    intro q _ r _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Prod.snd he.symm)
  have ht (q : ℕ) : (smallSet A q (Y q)).card = (T q).card :=
    (Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)).symm
  simp_rw [ht]
  rw [← Finset.card_biUnion hd]
  apply blemish_count
  intro x hx
  obtain ⟨q,hq,hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx'
  exact h _ hq _ hm



lemma fiber_surplus (S : Finset ℕ) (q : ℕ) (Y : ℕ)
    (h : ∀ i ∈ S, joint i = q → a (i+1) ≤ Y ∧ Shared q i ∧ q^2 < a (i+1))
    (hn : (k+1)*(smallSet A q Y).card < (S.filter (fun i => joint i = q)).card) :
    Surplus A q Y k := by
  classical
  let T := S.filter (fun i => joint i = q)
  let f (i : ℕ) := a (i+1)
  have hinj : Function.Injective f := fun x y he =>
    Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos x))
      (Set.mem_Ici.mpr (Nat.succ_pos y)) he)
  have hsub : T.image f ⊆ smallSet A q Y ∪ cleanSet A q Y := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hle,hs,hq⟩ := h i hi' he
    have hmem : f i ∈ Finset.range (Y+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hp : (f i - 32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
    by_cases hsm : Small A (f i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem,hs.2.2.2,hp,hsm⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem,hq,hs.2.2.2,hp,hsm⟩)
  have ht := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn hinj.injOn] at ht
  rw [add_mul,one_mul] at hn
  unfold Surplus
  rw [add_comm] at ht
  exact Nat.lt_of_add_lt_add_right (hn.trans_le ht)

lemma concentrated_on (sc : Scale A (A^l) ((A^l)^l) (A^(l^3)))
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (S : Finset ℕ) (hs : (k+1)*l*retCount l A < S.card)
    (hp : ∀ i ∈ S, A^(l^3) < joint i ∧ joint i ≤ A^e ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1)) :
    ∃ i ∈ S, Surplus A (joint i) (a (i+1)) k := by
  classical
  let Q := S.image joint
  have hx (q : ℕ) (hq : q ∈ Q) : ∃ i ∈ S, joint i = q ∧
      ∀ j ∈ S, joint j = q → a (j+1) ≤ a (i+1) := by
    let T := S.filter (fun i => joint i = q)
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hq
    have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨u,hu,hh⟩ := Finset.exists_max_image T (fun i => a (i+1)) ht
    obtain ⟨hu',huq⟩ := Finset.mem_filter.mp hu
    exact ⟨u,hu',huq,fun j hj hj' => hh j (Finset.mem_filter.mpr ⟨hj,hj'⟩)⟩
  choose! f hf using hx
  let Y (q : ℕ) := a (f q+1)
  have hb (q : ℕ) (hq : q ∈ Q) (m : ℕ) (hm : m ∈ smallSet A q (Y q)) :
      Blemish (A^l) ((A^l)^l) l (m,q) := by
    obtain ⟨hw,_,hsh,_⟩ := (hp _ (hf q hq).1)
    rw [(hf q hq).2.1] at hw hsh
    have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
    exact blemish_small sc hw hsh
      ((hc _ haq.le).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 le_rfl) hm
  have ht := count_small_sum Q Y hb
  have htot : (∑ q ∈ Q, (k+1)*(smallSet A q (Y q)).card) <
      ∑ q ∈ Q, (S.filter (fun i => joint i = q)).card := by
    rw [← Finset.mul_sum,Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem (fun i hi => Finset.mem_image_of_mem joint hi)]
    rw [mul_assoc] at hs
    exact (Nat.mul_le_mul_left _ ht).trans_lt hs
  obtain ⟨q,hq,hlt⟩ := Finset.exists_lt_of_sum_lt htot
  refine ⟨f q,(hf q hq).1,?_⟩
  rw [(hf q hq).2.1]
  refine fiber_surplus S q (Y q) ?_ hlt
  intro i hi he
  have hh := (hp _ hi).2.2
  rw [he] at hh
  exact ⟨(hf q hq).2.2 i hi he,hh⟩

lemma concentrated (sc : Scale A (A^l) ((A^l)^l) (A^(l^3)))
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (S : Finset ℕ) (hs : (k+1)*l*retCount l A < S.card)
    (hp : ∀ i ∈ S, JointBand A l e i) :
    ∃ i ∈ S, Surplus A (joint i) (a (i+1)) k :=
  concentrated_on sc hc S hs (e := e) (fun i hi => (hp i hi).spec)

def Concentration (l e k : ℕ) : Prop :=
  ∀ D b : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^e ∧ q.Prime ∧
    ∃ Y, q^2 < Y ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ Surplus A q Y k

lemma density_limit (h : ¬Perm) (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (k : ℕ) :
    Concentration l (l^(3+(k+1)*l)) k := by
  classical
  intro D b
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let P (m : ℕ) := ∃ X ≥ max 35 (max M (max B D)), retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  let n := (k+1)*l
  obtain ⟨S,hs,hp⟩ := sample_joints hl sc.start hC hmin n
  have hlt : n * retCount l A < S.card :=
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos (Nat.succ_pos k) hl)).trans_le hs
  obtain ⟨i,hi,hden⟩ := concentrated sc hC S hlt (e := l^(3+n)) (k := k) hp
  have hband : JointBand A l (l^(3+n)) i := hp i hi
  obtain ⟨hw,hq,hsh,hbig⟩ := hband.spec
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
  have hle := (hC _ haq.le).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 le_rfl
  exact ⟨A,by omega,sc.start,joint i,hw,hq,hsh.2.1,a (i+1),hbig,hle,hsh.2.2.2,
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),
    clear_departure hM hsh.1 hsh.2.1 hsh.2.2.1 (by omega),hden⟩

theorem density_obstruction (h : ¬Perm) :
    ∃ l ≥ 1, ∀ k, Concentration l (l^(3+(k+1)*l)) k := by
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  exact ⟨l,hl,density_limit h hl hB⟩

theorem perm_of_density (h : ∀ l ≥ 1, ∃ k, ¬Concentration l (l^(3+(k+1)*l)) k) : Perm := by
  by_contra hn
  obtain ⟨l,hl,hc⟩ := density_obstruction hn
  obtain ⟨k,hk⟩ := h l hl
  exact hk (hc k)

#print axioms perm_of_density

