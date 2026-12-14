import Through
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e d r s t : ℕ}

def CleanAfter (A q m Y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → q ∣ p+32 → m < p+32 → p+32 ≤ Y → ¬Small A (p+32)

def Blemish (U V l : ℕ) (x : ℕ × ℕ) : Prop :=
  (∃ j : Returns U V, a (j.val+1) = x.1) ∧ x.2.Prime ∧ x.2 ∣ x.1 ∧ x.1 ≤ x.2^l

lemma blemish_count (S : Finset (ℕ × ℕ)) (h : ∀ x ∈ S, Blemish U V l x) :
    S.card ≤ l * Nat.card (Returns U V) := by
  classical
  let _ := Fintype.ofFinite (Returns U V)
  let T := (Finset.univ : Finset (Returns U V)).image (fun j => a (j.val+1))
  have ht : T.card ≤ Nat.card (Returns U V) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact Finset.card_image_le
  have hmem (x : ℕ × ℕ) (hx : x ∈ S) : x.1 ∈ T := by
    obtain ⟨j,hj⟩ := (h x hx).1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  refine le_trans ?_ (Nat.mul_le_mul_left l ht)
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) hmem
  intro m hm
  let K := S.filter (fun x => x.1 = m)
  have hinj : Set.InjOn Prod.snd (↑K : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have hpos : 0 < m := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact Nat.zero_lt_of_lt j.property.2.2.1
  rw [← Finset.card_image_of_injOn hinj]
  apply count_big_divisors hpos
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hxs,hxm⟩ := Finset.mem_filter.mp hx
  rw [← hxm]
  exact (h x hxs).2

lemma last_blemish (sc : Scale A U V W) (hw : W < q)
    (h : Shared q i) (hle : a (i+1) ≤ q^l)
    (hno : ¬ClearTo A q (a (i+1))) :
    ∃ m, Blemish U V l (m,q) ∧ m ≤ a (i+1) ∧ CleanAfter A q m (a (i+1)) := by
  classical
  unfold ClearTo at hno
  push Not at hno
  let S := {p : ℕ | p.Prime ∧ q ∣ p+32 ∧ p+32 ≤ a (i+1) ∧ Small A (p+32)}
  have hs : S.Nonempty := hno
  have hb : BddAbove S := ⟨a (i+1),fun p hp => (Nat.le_add_right p 32).trans hp.2.2.1⟩
  obtain ⟨hp,hd,hlt,hsm⟩ := Nat.sSup_mem hs hb
  obtain ⟨k,hk,hke⟩ := saturated_incl h.1 h.2.1 h.2.2.1 hp hd hlt
  have hh : W < a k := by
    rw [hke]
    exact hw.trans_le (Nat.le_of_dvd (by omega) hd)
  obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hsm)
  refine ⟨sSup S+32,⟨⟨j,hj.trans hke⟩,h.2.1,hd,hlt.trans hle⟩,hlt,?_⟩
  intro p hpp hpd hgt hple hps
  exact hgt.not_ge (Nat.add_le_add_right
    (le_csSup hb (show p ∈ S from ⟨hpp,hpd,hple,hps⟩)) 32)


def CommonGap (A l e k q m : ℕ) : Prop :=
  ∃ T : Finset ℕ, k < T.card ∧
    ∀ i ∈ T, JointBand A l e i ∧ joint i = q ∧ m ≤ a (i+1) ∧ CleanAfter A q m (a (i+1))

lemma common_gap (sc : Scale A (A^l) ((A^l)^l) (A^(l^3)))
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hn : ∀ q, A^(l^3) < q → q ≤ A^e → ¬HighTest A l q)
    (S : Finset ℕ) (hs : k*l*retCount l A < S.card) (hp : ∀ i ∈ S, JointBand A l e i) :
    ∃ q m, CommonGap A l e k q m := by
  classical
  let U := A^l
  let V := U^l
  have hex (i : ℕ) (hi : i ∈ S) :
      ∃ m, Blemish U V l (m,joint i) ∧ m ≤ a (i+1) ∧
        CleanAfter A (joint i) m (a (i+1)) := by
    obtain ⟨hw,hq,hsh,hbig⟩ := (hp i hi).spec
    have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
    have hle := (hc _ haq.le).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 le_rfl
    apply last_blemish sc hw hsh hle
    intro hcl
    obtain ⟨c,he⟩ := hsh.2.2.2
    have hqc : joint i < c :=
      Nat.lt_of_mul_lt_mul_left ((pow_two (joint i)).ge.trans_lt (hbig.trans_eq he))
    apply hn _ hw hq
    refine ⟨hsh.2.1,c,haq.trans hqc,he.ge.trans hle,?_,?_⟩
    · rw [← he]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
    rw [← he,max_eq_left hbig.le]
    exact hcl
  choose! m hm using hex
  let f (i : ℕ) := (m i,joint i)
  have ht := blemish_count (U := U) (V := V) (l := l) (S.image f) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hm i hi).1)
  have hex' : ∃ x ∈ S.image f, k < (S.filter (fun i => f i = x)).card := by
    by_contra! hall
    rw [mul_assoc] at hs
    exact hs.not_ge ((Finset.card_le_mul_card_image S k hall).trans (Nat.mul_le_mul_left k ht))
  obtain ⟨⟨z,q⟩,_,hbig⟩ := hex'
  refine ⟨q,z,_,hbig,?_⟩
  intro i hi
  obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
  have h1 : m i = z := congrArg Prod.fst he
  have h2 : joint i = q := congrArg Prod.snd he
  rw [← h1,← h2]
  exact ⟨hp i hi',rfl,(hm i hi').2⟩


def CleanRun (A b l k q : ℕ) : Prop :=
  q.Prime ∧ ∃ X Y, q^(2*l+2) < X^l ∧ X < Y ∧ Y ≤ q^l ∧
    ClearTo b q Y ∧ CleanAfter A q X Y ∧
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ y ∈ S, X < y ∧ y ≤ Y ∧ q ∣ y ∧ (y-32).Prime

lemma extract_run {b : ℕ} (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hm : ∀ i ≥ 1, ∀ s : ℕ, s.Prime → s ≤ b → s ∣ a i → a i ≤ A)
    (h : CommonGap A l e (k+2) q m) :
    A^(l^3) < q ∧ q ≤ A^e ∧ CleanRun A b l k q := by
  classical
  obtain ⟨T,ht,hp⟩ := h
  let i := T.min' (Finset.card_pos.mp (Nat.zero_lt_of_lt ht))
  have hi : i ∈ T := T.min'_mem _
  let T' := T.erase i
  have ht' : k+1 < T'.card := by unfold T'; rw [Finset.card_erase_of_mem hi]; omega
  let j := T'.min' (Finset.card_pos.mp (Nat.zero_lt_of_lt ht'))
  have hj' : j ∈ T' := T'.min'_mem _
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj'
  have hij := lt_of_le_of_ne (show i ≤ j from T.min'_le _ hj) (Ne.symm hji)
  have hhigh := JointBand.high_repeat hl ha hc (hp i hi).1 (hp j hj).1 hij
    ((hp i hi).2.1.trans (hp j hj).2.1.symm)
  rw [(hp j hj).2.1] at hhigh
  let R := T'.erase j
  have hr : k < R.card := by unfold R; rw [Finset.card_erase_of_mem hj']; omega
  let n := R.max' (Finset.card_pos.mp (Nat.zero_lt_of_lt hr))
  have hn : n ∈ R := R.max'_mem _
  have hsub : R ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hinc {u v : ℕ} (hu : u ∈ T) (hv : v ∈ T) (huv : u < v) :
      a (u+1) < a (v+1) :=
    joint_increases (hp u hu).1.spec.2.2.1.1 (hp v hv).1.spec.2.2.1.1 huv
      ((hp u hu).2.1.trans (hp v hv).2.1.symm)
  have hjlt (u : ℕ) (hu : u ∈ R) : j < u := by
    obtain ⟨hne,hu'⟩ := Finset.mem_erase.mp hu
    exact lt_of_le_of_ne (T'.min'_le _ hu') (Ne.symm hne)
  obtain ⟨hb,hq,_,hcl⟩ := hp n (hsub hn)
  obtain ⟨hw,hle,hs,_⟩ := hb.spec
  rw [hq] at hw hle hs
  have haq := (Nat.le_self_pow (pow_pos hl 3).ne' _).trans_lt hw
  have hupper := (hc _ haq.le).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl
  have hmin := (hp j hj).2.2.1
  let f (u : ℕ) := a (u+1)
  have hfinj : Function.Injective f := fun u v he =>
    Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos u))
      (Set.mem_Ici.mpr (Nat.succ_pos v)) he)
  refine ⟨hw,hle,hs.2.1,a (j+1),a (n+1),hhigh,hinc hj (hsub hn) (hjlt _ hn),hupper,
    clear_departure hm hs.1 hs.2.1 hs.2.2.1 haq,?_,R.image f,?_,?_⟩
  · intro p hpp hpd hlt hup
    exact hcl p hpp hpd (hmin.trans_lt hlt) hup
  · rwa [Finset.card_image_of_injOn hfinj.injOn]
  intro y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  have hs' := (hp u (hsub hu)).1.spec.2.2.1
  rw [(hp u (hsub hu)).2.1] at hs'
  refine ⟨hinc hj (hsub hu) (hjlt u hu),?_,hs'.2.2.2,sub_32_mapsTo
    (Set.mem_Ici.mpr (Nat.succ_pos u))⟩
  rcases (show u ≤ n from R.le_max' _ hu).eq_or_lt with he|hlt
  · exact le_of_eq (congrArg f he)
  exact (hinc (hsub hu) (hsub hn) hlt).le


def UnlimitedRuns (l : ℕ) : Prop :=
  ∀ k : ℕ, ∃ e > 0, ∀ D b : ℕ, ∃ A ≥ D, 35 ≤ A ∧
    ∃ q, A^(l^3) < q ∧ q ≤ A^e ∧ CleanRun A b l k q

lemma runs_of_missing (h : ¬Perm) (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hno : ∀ e > 0, ¬SquareOften l e) : UnlimitedRuns l := by
  classical
  intro k
  let n := (k+2)*l
  let e := l^(3+n)
  have hn := hno e (pow_pos hl _)
  unfold SquareOften at hn
  push Not at hn
  obtain ⟨N,hN⟩ := hn
  refine ⟨e,pow_pos hl _,?_⟩
  intro D b
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let P (m : ℕ) := ∃ X ≥ max 35 (max M (max B (max D N))), retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  obtain ⟨S,hs,hp⟩ := sample_joints hl sc.start hC hmin n
  have hlt : n * retCount l A < S.card :=
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos (by omega : 0 < k+2) hl)).trans_le hs
  obtain ⟨q,m,hgap⟩ := common_gap sc hC (hN A (by omega) sc.start) S hlt hp
  have hgap' : CommonGap A l e (k+2) q m := hgap
  exact ⟨A,by omega,sc.start,q,extract_run hl sc.start hC
    (fun u hu s hs hsb hd => (hM u hu s hs hsb hd).trans (by omega)) hgap'⟩

theorem runs_or_square (h : ¬Perm) :
    ∃ l ≥ 1, (∃ e > 0, SquareOften l e) ∨ (PrimeStars l ∧ UnlimitedRuns l) := by
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨l,hl,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  push Not at hn
  exact ⟨build_stars hl hB hn,runs_of_missing h hl hB hn⟩

#print axioms runs_or_square


