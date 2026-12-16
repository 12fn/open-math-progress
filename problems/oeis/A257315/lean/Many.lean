import Traffic
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Unlimited (e : ℕ) : Prop :=
  ∀ D K : ℕ, ∃ A ≥ D, ∃ S : Finset ℕ, K ≤ S.card ∧
    ∀ q ∈ S, A < q ∧ q ≤ A^e ∧ q.Prime ∧ Desert e q

def ShortRuns (b D e k : ℕ) : Prop :=
  ∃ Q : ℕ → ℕ, Function.Injective Q ∧
    ∀ i < k, D < Q i ∧ Edge b (Q i) (Q (i+1)) ∧ Desert e (Q i)

noncomputable def nrec (l X : ℕ) := Nat.card (Records X (X^l) ((X^l)^l))

variable {l A U V W e K B N C k : ℕ}

lemma count_missing {α : Type} [Fintype α] (he : 0 < e)
    (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (hctrl : Control A U)
    (f : α → ℕ) (hf : Function.Injective f)
    (hh : ∀ x, V < f x ∧ f x ≤ A^e ∧ (f x).Prime ∧ Launches A (f x))
    (hc : K + Nat.card (Records A U V) ≤ Fintype.card α) :
    ∃ S : Finset ℕ, K ≤ S.card ∧ ∀ q ∈ S, A < q ∧ q ≤ A^e ∧ q.Prime ∧ Desert e q := by
  classical
  let _ : Finite (Records A U V) := finite_records (hau.trans huv)
  let _ := Fintype.ofFinite (Records A U V)
  let s := Finset.univ.image f
  have hs : s.card = Fintype.card α := by
    rw [show s = _ from rfl,Finset.card_image_of_injOn hf.injOn,Finset.card_univ]
  have him (q : ℕ) (hq : q ∈ s) : V < q ∧ q ≤ A^e ∧ q.Prime ∧ Launches A q := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    exact hh x
  have hbound : (s.filter (Hit A)).card ≤ Nat.card (Records A U V) := by
    let g (x : ↥(s.filter (Hit A))) : Records A U V :=
      let hx := Finset.mem_filter.mp x.property
      ⟨x.val,launch_record ha hau huv hctrl le_rfl (him x.val hx.1).1
         (him x.val hx.1).2.2.2 hx.2⟩
    have hg : Function.Injective g := fun _ _ heq => Subtype.ext (congrArg (fun z : Records A U V => z.val) heq)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective g hg
  refine ⟨s.filter (fun q => ¬ Hit A q),?_,?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := s) (Hit A)
    omega
  intro q hq
  obtain ⟨hq',hno⟩ := Finset.mem_filter.mp hq
  obtain ⟨hgt,hle,hp,_⟩ := him q hq'
  exact ⟨by omega,hle,hp,desert_of_no_hit he hle hno⟩

lemma sample_above (_hl : 1 ≤ l) (hb : 35 ≤ B)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (hn : B ≤ N)
    (hK : K ≤ nrec l N) :
    ∃ f : Fin (K+1) → ℕ, Function.Injective f ∧ ∀ x,
      N < f x ∧ f x ≤ ((N^l)^l)^l ∧ (f x).Prime ∧ Launches N (f x) := by
  obtain ⟨hu,h1⟩ := hc N hn
  obtain ⟨hv,h2⟩ := hc (N^l) (by omega)
  obtain ⟨hw,h3⟩ := hc ((N^l)^l) (by omega)
  have hs : Scale N (N^l) ((N^l)^l) (((N^l)^l)^l) :=
    ⟨by omega,hu,hv,hw,h1,h2,h3⟩
  obtain ⟨f,g,hf,hh⟩ := sample_band (α := Fin (K+1)) hs
    (by rw [Fintype.card_fin]; exact Nat.add_le_add_right hK 1)
  exact ⟨f,hf,fun x => ⟨(hh x).qlarge,(hh x).small.1,(hh x).prime,(hh x).start⟩⟩


lemma Launches.lower {q : ℕ} (h : Launches N q) (hle : A ≤ N) : Launches A q := by
  obtain ⟨i,hi,hv⟩ := h
  exact ⟨i,hi,(Nat.mul_le_mul_left q hle).trans_lt hv⟩

lemma unlimited_of_large (hl : 1 ≤ l) (hb : 35 ≤ B)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hg : ∀ K : ℕ, ∃ D, ∀ X ≥ D, K ≤ nrec l X) : Unlimited (l^8) := by
  classical
  intro D K
  obtain ⟨D',hd⟩ := hg K
  let P (m : ℕ) := ∃ A ≥ max D (max B D'), nrec l A = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  let m := nrec l A
  have hmin (n : ℕ) (hn : A ≤ n) : m ≤ nrec l n :=
    he.le.trans (Nat.find_min' hex ⟨n,ha.trans hn,rfl⟩)
  have hkm : K ≤ m := hd A (by omega)
  let V := (A^l)^l
  let W := ((V^l)^l)^l
  obtain ⟨hu,hctrl⟩ := hc A (by omega)
  have hv := (hc (A^l) (by omega)).1
  have hav : A ≤ V := hu.trans hv
  have hvw : V ≤ W := by
    have hp (t : ℕ) := Nat.le_self_pow (by omega : l ≠ 0) t
    exact (hp V).trans ((hp _).trans (hp _))
  have heq : ((W^l)^l)^l = A^(l^8) := by
    unfold W V
    simp only [← pow_mul]
    congr 1
    ring
  obtain ⟨f,hf,hf'⟩ := sample_above hl hb hc (by omega : B ≤ V) (hmin V hav)
  obtain ⟨g,hg',hg''⟩ := sample_above hl hb hc (by omega : B ≤ W) (hmin W (hav.trans hvw))
  have hsep (x y : Fin (m+1)) : f x < g y := lt_of_le_of_lt (hf' x).2.1 (hg'' y).1
  let F : Fin (m+1) ⊕ Fin (m+1) → ℕ := Sum.elim f g
  have hinj : Function.Injective F := by
    rintro (x|x) (y|y) hxy
    · exact congrArg Sum.inl (hf hxy)
    · exact ((hsep x y).ne hxy).elim
    · exact ((hsep y x).ne hxy.symm).elim
    exact congrArg Sum.inr (hg' hxy)
  refine ⟨A,by omega,?_⟩
  apply count_missing (pow_pos hl 8) (by omega) hu hv hctrl F hinj
  · rintro (x|y)
    · have hwb : W ≤ A^(l^8) := by
        rw [← heq]
        have hp (t : ℕ) := Nat.le_self_pow (by omega : l ≠ 0) t
        exact (hp W).trans ((hp _).trans (hp _))
      exact ⟨(hf' x).1,(hf' x).2.1.trans hwb,(hf' x).2.2.1,
        (hf' x).2.2.2.lower hav⟩
    exact ⟨hvw.trans_lt (hg'' y).1,(hg'' y).2.1.trans heq.le,(hg'' y).2.2.1,
      (hg'' y).2.2.2.lower (hav.trans hvw)⟩
  rw [Fintype.card_sum,Fintype.card_fin]
  change K+m ≤ m+1+(m+1)
  omega


structure ControlledPath (b l B : ℕ) (Q : ℕ → ℕ) : Prop where
  inj : Function.Injective Q
  edge : ∀ i, Edge b (Q i) (Q (i+1))
  launches : ∀ i X, X < Q (i+1) → Launches X (Q i)
  bound : ∀ i X, B ≤ X → Q i ≤ X → Q (i+1) ≤ X^l

lemma controlled_path (h : ¬Perm) (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (b : ℕ) : ∃ Q, ControlledPath b l B Q := by
  obtain ⟨Q,T,ht,hf,hs⟩ := final_path h
  obtain ⟨M,hm⟩ := small_factor_bound h b
  obtain ⟨N,_,hn⟩ := tail h M
  have large (i : ℕ) : M < Q (N+i) :=
    (hn _ ((Nat.le_add_right _ i).trans (ht.id_le _))).trans_le
      (Nat.minFac_le_of_dvd (hf _).1.2.1.two_le (hf _).1.2.2.1)
  refine ⟨fun i => Q (N+i),?_,?_,?_,?_⟩
  · intro i j he
    apply Nat.add_left_cancel (n := N)
    apply ht.injective
    change Q (N+i) = Q (N+j) at he
    exact le_antisymm ((hf _).2 _ (he ▸ (hf (N+i)).1))
      ((hf _).2 _ (he.symm ▸ (hf (N+j)).1))
  · intro i
    exact edge_of_final hm (hf (N+i)) (hs (N+i)) (large i) (large (i+1))
  · intro i X hx
    exact launches_path hf hs (N+i) hx
  intro i X hX hq
  have hsh := (hf (N+i)).1
  have hr := hs (N+i)
  have hg := (a_odd_and_ge_35 hr.1).2
  exact (Nat.le_of_dvd (by omega) hr.2.2.1).trans
    ((hc X hX).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 hq)

lemma gap_blocks {P : ℕ → Prop} (h :
    ∀ s : Fin (C+1), ∃ j < k, P (s.val*k+j)) :
    ∃ f : Fin (C+1) → ℕ, Function.Injective f ∧ ∀ i, f i < (C+1)*k ∧ P (f i) := by
  choose j hj using h
  let f (i : Fin (C+1)) := i.val*k+j i
  have he (i : Fin (C+1)) : f i < (i.val+1)*k := by
    unfold f
    rw [Nat.add_mul,one_mul]
    exact Nat.add_lt_add_left (hj i).1 _
  have hmono : StrictMono f := by
    intro i i' hlt
    exact (he i).trans_le ((Nat.mul_le_mul_right _ (show i.val+1 ≤ i'.val from hlt)).trans
      (Nat.le_add_right _ _))
  exact ⟨f,hmono.injective,fun i => ⟨(he i).trans_le (Nat.mul_le_mul_right _ i.isLt),
    (hj i).2⟩⟩

lemma run_without_hits {Q : ℕ → ℕ} {b : ℕ} (hp : ControlledPath b l B Q)
    (hb : 35 ≤ B) (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (ha : B ≤ A) (hcount : nrec l A ≤ C)
    (hQ : ∀ i, (A^l)^l < Q i) (k : ℕ) :
    ∃ s < C+1, ∀ j < k, ¬ Hit A (Q (s*k+j)) := by
  classical
  by_contra! h
  obtain ⟨f,hf,hf'⟩ := gap_blocks (C := C) (k := k) (P := fun i => Hit A (Q i))
    (fun s => h s.val s.isLt)
  obtain ⟨hu,hctrl⟩ := hc A ha
  have hv := (hc _ (ha.trans hu)).1
  let g (x : Fin (C+1)) : Records A (A^l) ((A^l)^l) :=
    ⟨Q (f x),launch_record (hb.trans ha) hu hv hctrl le_rfl (hQ _)
      (hp.launches _ _ ((hu.trans hv).trans_lt (hQ _))) (hf' x).2⟩
  have hg : Function.Injective g :=
    fun _ _ he => hf (hp.inj (congrArg Subtype.val he))
  let _ : Finite (Records A (A^l) ((A^l)^l)) := finite_records (hu.trans hv)
  have hle := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fin] at hle
  exact (Nat.lt_succ_self C).not_ge (hle.trans hcount)


lemma ControlledPath.shift {Q : ℕ → ℕ} {b : ℕ} (hp : ControlledPath b l B Q) (t : ℕ) :
    ControlledPath b l B (fun i => Q (t+i)) :=
  ⟨fun _ _ h => Nat.add_left_cancel (hp.inj h),fun i => hp.edge (t+i),
    fun i => hp.launches (t+i),fun i => hp.bound (t+i)⟩

lemma runs_of_small (h : ¬Perm) (hl : 1 ≤ l) (hb : 35 ≤ B)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (hC : ∀ D : ℕ, ∃ A ≥ D, nrec l A ≤ C)
    (k b D : ℕ) : ShortRuns b D (l^(2+(C+1)*k)) k := by
  obtain ⟨Q,hp⟩ := controlled_path h hc b
  obtain ⟨A,ha,hcA⟩ := hC (max B (max D (Q 0)))
  have hA : B ≤ A := by omega
  have hav := (hc A hA).1.trans (hc (A^l) (hA.trans (hc A hA).1)).1
  obtain ⟨n,hn,hgt⟩ := last_small hp.inj ((show Q 0 ≤ A by omega).trans hav)
  let P (i : ℕ) := Q (n+1+i)
  have hg (i : ℕ) : (A^l)^l < P i := hgt _ (by omega)
  have hpath : ControlledPath b l B P := hp.shift (n+1)
  obtain ⟨s,hs,hs'⟩ := run_without_hits hpath hb hc hA hcA hg k
  have hbound (i : ℕ) : Q (n+i) ≤ A^(l^(2+i)) := by
    induction i with
    | zero =>
      rw [Nat.add_zero,Nat.add_zero,pow_two,pow_mul]
      exact hn
    | succ i ih =>
      rw [← Nat.add_assoc 2 i 1,pow_succ l,pow_mul]
      have hpow : A ≤ A^(l^(2+i)) := Nat.le_self_pow (pow_pos hl _).ne' _
      exact hp.bound (n+i) _ (hA.trans hpow) ih
  have hblock := hpath.shift (s*k)
  refine ⟨_,hblock.inj,?_⟩
  intro i hi
  have hd : D < P (s*k+i) := (le_trans (by omega : D ≤ A) hav).trans_lt (hg _)
  refine ⟨hd,hblock.edge i,desert_of_no_hit (pow_pos hl _) ?_ (hs' i hi)⟩
  have hit : 1+(s*k+i) ≤ (C+1)*k := by
    have hle := Nat.mul_le_mul_right k (show s+1 ≤ C+1 from hs)
    rw [Nat.add_mul s,one_mul] at hle
    omega
  unfold P
  rw [Nat.add_assoc]
  exact (hbound _).trans (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right hl (Nat.add_le_add_left hit 2)))

theorem many_or_runs :
    ∃ l : ℕ, 1 ≤ l ∧ (¬Perm → Unlimited (l^8) ∨
      ∃ C : ℕ, ∀ k b D, ShortRuns b D (l^(2+(C+1)*k)) k) := by
  obtain ⟨l,hl,hc⟩ := polynomial_escape
  refine ⟨l,hl,?_⟩
  intro h
  obtain ⟨B,hB⟩ := hc h
  have hb : 35 ≤ max 35 B := le_max_left _ _
  have hc' (n : ℕ) (hn : max 35 B ≤ n) := hB n (by omega)
  by_cases hg : ∀ K : ℕ, ∃ D, ∀ X ≥ D, K ≤ nrec l X
  · exact Or.inl (unlimited_of_large hl hb hc' hg)
  push Not at hg
  obtain ⟨K,hK⟩ := hg
  right
  refine ⟨K,runs_of_small h hl hb hc' ?_⟩
  intro D
  obtain ⟨A,ha,hlt⟩ := hK D
  exact ⟨A,ha,hlt.le⟩

#print axioms many_or_runs

