import Linear
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Control (N T : ℕ) : Prop :=
  ∀ i ≥ 2, ∀ d : ℕ, d.Prime → d ∣ a i → d ≤ N → a (i+1) ≤ T

def Exit (T i : ℕ) : Prop :=
  2 ≤ i ∧ a i ≤ T ∧ T < a (i+1) ∧ T < a (i+2)

def Exits (T : ℕ) := {i // Exit T i}

instance finite_exits (T : ℕ) : Finite (Exits T) := by
  have him : a '' {i | Exit T i} ⊆ Set.Iic T := by
    rintro _ ⟨i,h,rfl⟩
    exact h.2.1
  have hf := ((Set.finite_Iic T).subset him).of_finite_image
    (a_injOn.mono (by intro i hi; exact Set.mem_Ici.mpr (le_trans (by decide) hi.1)))
  exact hf.to_subtype

variable {N T V i j q : ℕ}

lemma last_below (hT : 35 ≤ T) :
    ∃ i, Exit T i ∧ ∀ j > i, T < a j := by
  let S : Set ℕ := {i | 2 ≤ i ∧ a i ≤ T}
  have hm : 2 ∈ S := ⟨le_rfl,hT⟩
  have him : a '' S ⊆ Set.Iic T := by
    rintro _ ⟨i,h,rfl⟩
    exact h.2
  have hb := (((Set.finite_Iic T).subset him).of_finite_image
    (a_injOn.mono (by intro i hi; exact Set.mem_Ici.mpr (le_trans (by decide) hi.1)))).bddAbove
  obtain ⟨h2,hv⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,hm⟩) hb
  have ht (j : ℕ) (hj : sSup S < j) : T < a j :=
    lt_of_not_ge fun hle => hj.not_ge (le_csSup hb (show j ∈ S from ⟨by omega,hle⟩))
  exact ⟨sSup S,⟨h2,hv,ht _ (by omega),ht _ (by omega)⟩,ht⟩

lemma exit_unique (h : Exit T i) (h' : Exit T j)
    (hi : Shared q i) (hj : Shared q j) : i = j := by
  rcases lt_trichotomy i j with hl | he | hg
  · exact ((h.2.2.1).not_ge ((later_ge h.1 hl hi.2.1 hi.2.2.1 hj.2.2.1).trans h'.2.1)).elim
  · exact he
  exact ((h'.2.2.1).not_ge ((later_ge h'.1 hg hj.2.1 hj.2.2.1 hi.2.2.1).trans h.2.1)).elim

lemma exit_product (h : Control T V) (he : Exit V i) (hs : Shared q i) :
    T < q ∧ q ≤ V ∧ q*T < a (i+1) := by
  obtain ⟨hi,hq,hd,⟨d,hd'⟩⟩ := hs
  have hg := (a_odd_and_ge_35 hi).2
  have hqv := (Nat.le_of_dvd (by omega) hd).trans he.2.1
  have hlo := he.2.2.1
  have hdT : T < d := by
    by_contra! hle
    have hne : d ≠ 1 := by intro h1; rw [h1,mul_one] at hd'; omega
    have hpos : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hd'; omega)
    have hdv : d.minFac ∣ a (i+1) := by
      rw [hd']; exact (Nat.minFac_dvd d).trans (dvd_mul_left _ _)
    exact he.2.2.2.not_ge (h (i+1) (by omega) d.minFac (Nat.minFac_prime hne) hdv
      ((Nat.minFac_le hpos).trans hle))
  refine ⟨lt_of_not_ge (fun hle => hlo.not_ge (h i hi q hq hd hle)),hqv,?_⟩
  rw [hd']
  exact Nat.mul_lt_mul_of_pos_left hdT hq.pos

def ReturnAt (T j : ℕ) : Prop :=
  2 ≤ j ∧ T < a j ∧ T < a (j+1) ∧ a (j+2) ≤ T

def SmallHit (N T V : ℕ) : Prop :=
  ∀ q, T < q → q ≤ V → q.Prime → Odd q → ∃ c ≤ N, Makes q c

lemma prior_return (hn : 35 ≤ N) (hnt : N ≤ T) (h1 : Control N T)
    (h2 : Control T V) (hh : SmallHit N T V) (he : Exit V i) :
    ∃ j q c, ReturnAt T j ∧ Shared q i ∧ T < q ∧ c ≤ N ∧ a (j+1) = q*c := by
  obtain ⟨q,hs⟩ := has_shared i he.1
  obtain ⟨hg,hle,hbig⟩ := exit_product h2 he hs
  have hp := hs.2.1
  obtain ⟨c,hc,hm,p,hpp,heq⟩ :=
    hh q hg hle hp ((a_odd_and_ge_35 he.1).1.of_dvd_nat hs.2.2.1)
  have hlt : p+32 < a (i+1) := by
    rw [← heq]
    exact (Nat.mul_le_mul_left q (hc.trans hnt)).trans_lt hbig
  obtain ⟨k,hk,_,hak⟩ := saturated he.1 hp hs.2.2.1 hpp
    (by rw [← heq]; exact dvd_mul_right _ _) hlt
  have hkc := hak.trans heq.symm
  have hkt : T < a k := by
    rw [hkc]
    exact hg.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hk3 : 3 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hj,hsp,hds,hds'⟩ := has_shared j (by omega)
  rw [hkc] at hds'
  have hjt : T < a j := by
    rcases hsp.dvd_mul.mp hds' with hsq | hsc
    · have hge := (a_odd_and_ge_35 hj).2
      have he' := (Nat.prime_dvd_prime_iff_eq hsp hp).mp hsq
      exact (hg.trans_le he'.symm.le).trans_le (Nat.le_of_dvd (by omega) hds)
    exact (hkt.not_ge (h1 j hj s hsp hds
      ((Nat.le_of_dvd (by omega) hsc).trans hc))).elim
  have hdm : c.minFac ∣ a (j+1) := by
    rw [hkc]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hv := h1 (j+1) (by omega) _ (Nat.minFac_prime (by omega)) hdm
    ((Nat.minFac_le (by omega)).trans hc)
  exact ⟨j,q,c,⟨hj,hjt,hkt,hv⟩,hs,hg,hc,hkc⟩

lemma return_exit (hT : 35 ≤ T) (h : ReturnAt T j) :
    ∃ i, Exit T i ∧ i < j ∧ ∀ k, i < k → k ≤ j → T < a k := by
  obtain ⟨hj,hv,hv',_⟩ := h
  have hj2 : 2 < j := by
    by_contra! hle
    have : j = 2 := by omega
    subst j
    exact hv.not_ge hT
  obtain ⟨i,hi,hij,hai,hmax⟩ := final_before (P := fun l => a l ≤ T)
    (show a 2 ≤ T from hT) hj2
  have high (k : ℕ) (hik : i < k) (hkj : k ≤ j) : T < a k := by
    rcases hkj.eq_or_lt with rfl | hl
    · exact hv
    exact lt_of_not_ge (hmax k hik hl)
  refine ⟨i,⟨hi,hai,high _ (by omega) hij,?_⟩,hij,high⟩
  rcases eq_or_lt_of_le (show i+1 ≤ j from hij) with he | hl
  · exact (show i+2 = j+1 by omega).symm ▸ hv'
  exact high _ (by omega) hl

theorem exit_decay (hn : 35 ≤ N) (hnt : N ≤ T) (h1 : Control N T)
    (h2 : Control T V) (hh : SmallHit N T V) :
    Nat.card (Exits V) < Nat.card (Exits T) := by
  classical
  have hT := hn.trans hnt
  have hret (x : Exits V) := prior_return hn hnt h1 h2 hh x.property
  choose j q c hj using hret
  have hex (x : Exits V) := return_exit hT (hj x).1
  choose i hi using hex
  obtain ⟨m,hm,hlast⟩ := last_below hT
  have hne (x : Exits V) : i x ≠ m := by
    intro he
    have hij := (hi x).2.1
    exact (hlast (j x+2) (by omega)).not_ge (hj x).1.2.2.2
  have hinj : Function.Injective i := by
    intro x y hxy
    have he : j x = j y := by
      rcases lt_trichotomy (j x) (j y) with hl | he | hg
      · have hy := (hi y).2.2
        have hx := (hi x).2.1
        rcases (show j x+1 ≤ j y from hl).eq_or_lt with he | hl'
        · have hv := (hj y).1.2.2.1
          rw [← he] at hv
          exact (hv.not_ge (hj x).1.2.2.2).elim
        exact ((hy (j x+2) (by omega) hl').not_ge (hj x).1.2.2.2).elim
      · exact he
      · have hx := (hi x).2.2
        have hy := (hi y).2.1
        rcases (show j y+1 ≤ j x from hg).eq_or_lt with he | hg'
        · have hv := (hj x).1.2.2.1
          rw [← he] at hv
          exact (hv.not_ge (hj y).1.2.2.2).elim
        exact ((hx (j y+2) (by omega) hg').not_ge (hj y).1.2.2.2).elim
    have hqxd : q x ∣ q y*c y := by
      rw [← (hj y).2.2.2.2,← he,(hj x).2.2.2.2]
      exact dvd_mul_right _ _
    have hsx := (hj x).2.1
    have hsy := (hj y).2.1
    have hqe : q x = q y := by
      rcases hsx.2.1.dvd_mul.mp hqxd with hdiv | hdiv
      · exact (Nat.prime_dvd_prime_iff_eq hsx.2.1 hsy.2.1).mp hdiv
      have hcy := (hj y).2.2.2.1
      have hg := (a_odd_and_ge_35 (by have := (hj y).1.1; omega : 2 ≤ j y+1)).2
      have he' := (hj y).2.2.2.2
      have hpos : 0 < c y := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he'; omega)
      exact ((hj x).2.2.1.not_ge ((Nat.le_of_dvd hpos hdiv).trans (hcy.trans hnt))).elim
    exact Subtype.ext (exit_unique x.property y.property hsx (hqe.symm ▸ hsy))
  let f : Option (Exits V) → Exits T
    | none => ⟨m,hm⟩
    | some x => ⟨i x,(hi x).1⟩
  have hf : Function.Injective f := by
    intro x y he
    have hv := congrArg Subtype.val he
    cases x <;> cases y
    · rfl
    · exact (hne _ hv.symm).elim
    · exact (hne _ hv).elim
    exact congrArg some (hinj hv)
  let _ := Fintype.ofFinite (Exits T)
  let _ := Fintype.ofFinite (Exits V)
  have hc := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card,Fintype.card_option] at hc ⊢
  omega

theorem empty_scale {H : ℕ → ℕ} {D : ℕ}
    (hH : ∀ N ≥ D, N ≤ H N ∧ Control N (H N)) (K : ℕ) :
    ∃ N ≥ K, ∃ q, H N < q ∧ q ≤ H (H N) ∧ q.Prime ∧ Odd q ∧
      ∀ c ≤ N, ¬Makes q c := by
  classical
  let P (m : ℕ) := ∃ N ≥ max (max D 35) K, Nat.card (Exits (H N)) = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨N,hn,he⟩ := Nat.find_spec hex
  obtain ⟨hnt,h1⟩ := hH N (by omega)
  have h2 := (hH (H N) (by omega)).2
  have hmin := Nat.find_min' hex
    (show P (Nat.card (Exits (H (H N)))) from ⟨H N,by omega,rfl⟩)
  have hno : ¬SmallHit N (H N) (H (H N)) := fun hh =>
    (exit_decay (by omega) hnt h1 h2 hh).not_ge (he.le.trans hmin)
  unfold SmallHit at hno
  push Not at hno
  exact ⟨N,by omega,hno⟩

def Majorizes (B N T : ℕ) : Prop :=
  N ≤ T ∧ ∀ d ≤ N, d.Prime → Odd d → ¬ClearTo B d T

lemma control_of_majorant (h : ¬Perm) (B : ℕ) :
    ∃ D, ∀ N ≥ D, ∀ T, Majorizes B N T → Control N T := by
  obtain ⟨K,_,hreg⟩ := regular_tail h B
  refine ⟨(L K).sum,?_⟩
  intro N hN T hT i hi d hdp hd hdN
  rcases le_or_gt i K with hle | hgt
  · exact (List.le_sum_of_mem ((mem_L_iff_exists_a K _).mpr
      ⟨i+1,by omega,by omega,rfl⟩)).trans (hN.trans hT.1)
  have hdo := (a_odd_and_ge_35 hi).1.of_dvd_nat hd
  by_contra! hlt
  exact hT.2 d hdN hdp hdo ((hreg i hgt.le d hdp hd).mono hlt.le)

lemma majorant_exists {B : ℕ} (hb : 3 ≤ B) (N : ℕ) : ∃ T, Majorizes B N T := by
  obtain ⟨C,hC⟩ := uniform_dirichlet 0 N
  refine ⟨max N C,le_max_left _ _,?_⟩
  intro d hd _ ho hc
  obtain ⟨p,hp,_,hdp,h3,hpc⟩ := hC d hd ho
  exact hc p hp hdp (hpc.trans (le_max_right _ _)) ⟨3,Nat.prime_three,hb,h3⟩

noncomputable def leastBound (B N : ℕ) := sInf {T : ℕ | Majorizes B N T}

lemma leastBound_spec {B : ℕ} (hb : 3 ≤ B) (N : ℕ) :
    Majorizes B N (leastBound B N) :=
  Nat.sInf_mem (show {T | Majorizes B N T}.Nonempty from majorant_exists hb N)

theorem arithmetic_gap (h : ¬Perm) {B : ℕ} (hb : 3 ≤ B) (K : ℕ) :
    ∃ N ≥ K, ∃ q, leastBound B N < q ∧ q ≤ leastBound B (leastBound B N) ∧
      q.Prime ∧ Odd q ∧ ∀ c ≤ N, 2 ≤ c → ¬(q*c-32).Prime := by
  obtain ⟨D,hD⟩ := control_of_majorant h B
  have hc (N : ℕ) (hn : D ≤ N) :=
    And.intro (leastBound_spec hb N).1 (hD N hn _ (leastBound_spec hb N))
  obtain ⟨N,hn,q,hq,hqu,hp,ho,hem⟩ := empty_scale hc K
  refine ⟨N,hn,q,hq,hqu,hp,ho,?_⟩
  intro c hc h2 hpr
  have := hpr.two_le
  exact hem c hc ⟨h2,q*c-32,hpr,by omega⟩
