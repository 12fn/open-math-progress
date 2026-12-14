import RootBudget
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}

def RootArrow (l b p q : ℕ) : Prop :=
  q.Prime ∧ (q-32).Prime ∧ p^2 < q ∧
    ∃ d c, 2 ≤ d ∧ d < c ∧ c^2 < q ∧ p ∣ d ∧
      p^3 < q*d ∧ q*d ≤ p^l ∧ (q*d-32).Prime ∧ (q*c-32).Prime ∧
      ClearTo b p (q*d) ∧ ClearTo b q (q*c) ∧ Clean (l*2*l^2) q (q*c) ∧
      (∀ v, 2 ≤ v → v < c → (q*v-32).Prime → q*v ≤ v^l) ∧
      ((earlierSet q d c).card : ℝ) * logStep l <
        2 * (height (q*c) - height (q*d))

lemma TinySpike.arrow (ht : TinySpike l p i) (hs : Sealed b D) (hp : D < p) :
    RootArrow l b p (a i) := by
  obtain ⟨ht,he,hi,hg,hlow,_,hcheap,hsh,hlt,_,hub⟩ := ht
  obtain ⟨_,d,c,hd,hdc,hc,h1,h2,hpd,hdp,hcp⟩ := ht.shape hi hg
  rw [he] at hpd
  have hp2 := (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < d) hpd).trans hdc.le) 2).trans_lt hc
  have hcube := ht.cube hi hg
  rw [he,h1] at hcube
  rw [h1] at hub
  obtain ⟨hq,hq',j,hj,hje,d',c',_,_,_,hd',hc',_,_,hcl,hv,hr⟩ := hcheap
  have hji := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ j))
    (Set.mem_Ici.mpr (by omega : 1 ≤ i)) hje
  subst j
  have ed := Nat.eq_of_mul_eq_mul_left hq.pos (hd'.symm.trans h1)
  have ec := Nat.eq_of_mul_eq_mul_left hq.pos (hc'.symm.trans h2)
  subst d'
  subst c'
  refine ⟨hq,hq',hp2,d,c,hd,hdc,hc,hpd,hcube,hub,hdp,hcp,?_,?_,hcl,hv,hr⟩
  · have hpos := (a_odd_and_ge_35 hsh.1).2
    have hh := Nat.le_of_dvd (by omega) hsh.2.2.1
    have hclear := hs.2 _ hsh.1 (hp.trans_le hh) p hsh.2.1 hsh.2.2.1
    rwa [show i-2+1 = i-1 by omega,h1] at hclear
  · have hclear := hs.2 i (by omega) (hp.trans hlt) _ hq (dvd_refl _)
    rwa [h2] at hclear

def RootReach (b p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∀ t : ℕ, t.Prime → p ∣ t+32 → (t+32)^2 ≤ p^3 → ¬Small b (t+32)

lemma ActiveRoot.reach (ha : ActiveRoot N p) (hs : Sealed b D) (hp : D < p) :
    RootReach b p := by
  obtain ⟨hp',i,_,hi,hd,hb⟩ := ha
  have hx := (a_odd_and_ge_35 hi).2
  have hh := Nat.le_of_dvd (by omega) hd
  have hc := hs.2 _ hi (hp.trans_le hh) p hp' hd
  exact ⟨hp',(a_odd_and_ge_35 hi).1.of_dvd_nat hd,fun t ht htd hpow =>
    hc t ht htd ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hpow.trans hb))⟩


def RootFan (l b p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, RootArrow l b p q

lemma RootDeficit.fan (h : RootDeficit l b n p) (hs : Sealed b D) (hp : D < p) :
    ∃ S : Finset ℕ, RootFan l b p S ∧
      rootCredit b n p < 2 * (Real.log l + S.card * Real.log 2) := by
  classical
  obtain ⟨T,hT,hlt⟩ := h
  have hsum : ∑ i ∈ T, gain i ≤ T.card * Real.log 2 := by
    have hh (i : ℕ) (hi : i ∈ T) : gain i ≤ Real.log 2 := by
      obtain ⟨_,_,hi4,hg,hlo,_⟩ := hT i hi
      exact (gain_prime (by omega) hg hlo.1 hlo.2).2
    simpa using Finset.sum_le_sum hh
  have hinj : Set.InjOn a ↑T := by
    apply a_injOn.mono
    intro i hi
    exact Set.mem_Ici.mpr ((by decide : 1 ≤ 4).trans (hT i hi).2.2.1)
  refine ⟨T.image a,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact (hT i hi).arrow hs hp
  rw [Finset.card_image_of_injOn hinj]
  linarith

lemma fan_constant (hl : 2 ≤ l) (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ b p : ℕ, ∀ S : Finset ℕ,
      rootCredit b n p < 2 * (Real.log l + S.card * Real.log 2) →
        (regularHits b n p).card ≤ K * (S.card + 1) := by
  have hg := logStep_pos (by omega : 1 ≤ n)
  have hl' := Real.log_pos (by exact_mod_cast (by omega : 1 < l) : (1:ℝ) < l)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*Real.log l+2*Real.log 2+logStep n) / logStep n)
  have hK' := (div_lt_iff₀ hg).mp hK
  have hk : 0 < K := by
    by_contra! hu
    rw [show K = 0 by omega,Nat.cast_zero] at hK'
    linarith
  refine ⟨K,hk,fun b p S hh => ?_⟩
  unfold rootCredit at hh
  have hs := mul_le_mul_of_nonneg_left
    (show 2 * Real.log 2 ≤ K * logStep n by linarith) (Nat.cast_nonneg (α := ℝ) S.card)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ hg
  linarith

theorem root_fan_obstruction (hn : ¬Perm) :
    ∃ l ≥ 2, ∀ n ≥ 2, ∃ K ≥ 1, ∀ b M : ℕ, ∃ p > M, RootReach b p ∧
      ∃ S : Finset ℕ, RootFan l b p S ∧ (regularHits b n p).card ≤ K * (S.card+1) := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  refine ⟨l,hr.1,fun n hn' => ?_⟩
  obtain ⟨K,hK,hf⟩ := fan_constant hr.1 hn'
  refine ⟨K,hK,fun b M => ?_⟩
  obtain ⟨D,hs⟩ := seal_exists hn b
  obtain ⟨p,hp,⟨N,ha⟩,hd⟩ := find_root_deficit hn hr hn' b (max M D)
  obtain ⟨S,hS,hle⟩ := hd.fan hs (by omega)
  exact ⟨p,by omega,ha.reach hs (by omega),S,hS,hf b p S hle⟩

#print axioms root_fan_obstruction

