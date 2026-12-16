import CubeIterate
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {S T w : ℕ}

structure CubeBad (p c : ℕ) : Prop where
  lo : 2 ≤ c
  hi : c < p
  ok : (p*c-32).Prime
  test : ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ t^4 ≤ p ∧
    (t^6 ≤ p ∨ c^3 ≤ p^2 ∨ ∀ r : ℕ, r.Prime → r ∣ c → r^2 ≤ p ∨ t^3 < r)

open scoped Classical in
noncomputable def cubeBad (p : ℕ) := (Finset.range p).filter (CubeBad p)

lemma mem_cubeBad : c ∈ cubeBad p ↔ CubeBad p c := by
  simp only [cubeBad,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨h.hi,h⟩⟩

lemma CubeBad.fee (h : CubeBad p c) (hu : p ≤ S^2) : CubeFee S p c := by
  obtain ⟨t,ht,hd,h4,hcase⟩ := h.test
  have hts : t^2 ≤ S := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [← pow_mul]; exact h4.trans hu)
  refine ⟨h.lo,h.hi,h.ok,t,ht,hd,hts,fun r hr hrd hsr => ?_⟩
  have hgt : p < r^2 := hu.trans_lt (Nat.pow_lt_pow_left hsr (by decide))
  rcases hcase with h6 | h3 | hw
  · apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact h6.trans_lt hgt
  · have hne : r ≠ t := ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans hts).trans_lt hsr |>.ne'
    have he := ((Nat.coprime_primes hr ht).mpr hne).mul_dvd_of_dvd_of_dvd hrd hd
    have hle := Nat.pow_le_pow_left (Nat.le_of_dvd (by have := h.lo; omega : 0 < c) he) 3
    rw [mul_pow] at hle
    apply Nat.lt_of_mul_lt_mul_left _ (a := r^3)
    exact (hle.trans h3).trans_lt (by
      rw [← pow_succ,show r^4 = (r^2)^2 from pow_mul _ 2 2]
      exact Nat.pow_lt_pow_left hgt (by decide))
  exact (hw _ hr hrd).resolve_left hgt.not_ge

lemma CubeBad.short (h2 : 2 ≤ c) (hpr : (p*c-32).Prime)
    (hsq : c^2 ≤ p) (hb : ¬c.Prime ∨ c^4 ≤ p) : CubeBad p c := by
  have hc : c < c^2 := by
    rw [pow_two]; simpa using Nat.mul_lt_mul_of_pos_left (show 1 < c from h2) (by omega : 0 < c)
  have hlt := hc.trans_le hsq
  have h3 : c^3 ≤ p^2 := by
    rw [pow_succ,pow_two p]
    exact Nat.mul_le_mul hsq hlt.le
  refine ⟨h2,hlt,hpr,c.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,?_,Or.inr (Or.inl h3)⟩
  rcases hb with h|h
  · rw [show c.minFac^4 = (c.minFac^2)^2 from pow_mul _ 2 2]
    exact (Nat.pow_le_pow_left (Nat.minFac_sq_le_self (by omega) h) 2).trans hsq
  exact (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _).trans h

#print axioms CubeBad.fee
#print axioms CubeBad.short


def CubePair (b p : ℕ) : Prop :=
  ∃ d > p, d ≤ p^2 ∧ (p*d-32).Prime ∧ ClearTo b p (p*d) ∧
    ((p-32).Prime ∨ ∃ q : ℕ, q.Prime ∧ q < d ∧ p*d ≤ q^3 ∧ (p*q-32).Prime ∧
      ClearTo b q (p*d))

lemma CubeSource.pair (h : CubeSource S p) (hc : CubeBand S (S^2))
    (hs : Sealed b D) (hd : D ≤ S) : CubePair b p := by
  obtain ⟨hp,hsp,hu⟩ := h.props hc
  obtain ⟨i,hi,rfl⟩ := h
  have hi3 := hi.1
  have hj := joint_spec (by omega : 2 ≤ i)
  obtain ⟨_,he,ht⟩ := hi.depart
  have hlo := hd.trans_lt (hsp.trans_le (Nat.le_of_dvd
    ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hj.1).2) hj.2.2.1))
  have hle := (hi.band hc).2.1
  rw [show joint i ^ 3 = joint i * joint i ^ 2 from pow_succ' _ 2,he] at hle
  refine ⟨incoming (i+1),hu.trans_lt hi.2.2,Nat.le_of_mul_le_mul_left hle hp.pos,?_,?_,?_⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  · rw [← he]
    exact hs.2 i hj.1 hlo _ hp hj.2.2.1
  have hx := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
  rcases hi.shape hc with hy | ⟨q,hq,hq',hqu,hy⟩
  · exact Or.inl (by rwa [← hy])
  have hqd : q ∣ a i := by rw [hy]; exact dvd_mul_left _ _
  refine Or.inr ⟨q,hq,hqu.trans_lt hi.2.2,?_,?_,?_⟩
  · rw [← he]
    exact (le_max_iff.mp (hc.2 i hj.1 _ hq.two_le hqu hqd)).resolve_left
      ((Nat.le_self_pow (by decide : 3 ≠ 0) S).trans_lt (hi.band hc).2.2).not_ge
  · rwa [← hy]
  rw [← he]
  exact hs.2 i hj.1 hlo _ hq hqd

def CubicTest (b n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ (¬CubeShort b p ∨ (cubeBad p).card^n < p ∧ CubePair b p)

lemma cube_local (hnp : ¬Perm) (hr : Regime l B) (hs : Sealed b D) (hx : B ≤ X)
    (hd : D ≤ X) (hi : incoming 3 ≤ X) (hn : 1 ≤ n) (hk : 2*n ≤ 2^k) :
    ∃ p > X, p ≤ X^(l*2^k*2) ∧ CubicTest b n p := by
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  rw [pow_mul,pow_mul]
  by_cases h : ∀ p > X, p ≤ ((X^l)^(2^k))^2 → p.Prime → Odd p → CubeShort b p
  · have hc := cube_band hr hs hx hd le_rfl h
    obtain ⟨S,hS,hS',p,hp,hc'⟩ := cube_sparse hnp hc (hi.trans hle) hn hk
    have hb := hc.raise hS hS'
    obtain ⟨hpr,hsp,hu⟩ := hp.props hb
    refine ⟨p,(hle.trans hS).trans_lt hsp,hu.trans hS',hpr,?_,
      Or.inr ⟨?_,hp.pair hb hs (hd.trans (hle.trans hS))⟩⟩
    · obtain ⟨i,hh,rfl⟩ := hp
      have hi2 : 2 ≤ i := by have := hh.1; omega
      exact (a_odd_and_ge_35 hi2).1.of_dvd_nat (joint_spec hi2).2.2.1
    have hsub : cubeBad p ⊆ cubeFees S p :=
      fun c hc => mem_cubeFees.mpr ((mem_cubeBad.mp hc).fee hu)
    exact (Nat.pow_le_pow_left (Finset.card_le_card hsub) _).trans_lt hc'
  push Not at h
  obtain ⟨p,hp,hup,hpr,ho,hn⟩ := h
  exact ⟨p,hp,hup,hpr,ho,Or.inl hn⟩

#print axioms cube_local


def CubeWindows (l : ℕ) : Prop :=
  ∀ b : ℕ, ∃ M, ∀ X ≥ M, ∀ n ≥ 1, ∀ k : ℕ, 2*n ≤ 2^k →
    ∃ p > X, p ≤ X^(l*2^k*2) ∧ CubicTest b n p

lemma Regime.cube_windows (hr : Regime l B) (hnp : ¬Perm) : CubeWindows l := by
  intro b
  obtain ⟨D,hs⟩ := seal_exists hnp b
  exact ⟨max B (max D (incoming 3)),fun _ hh _ hn _ hk =>
    cube_local hnp hr hs (by omega) (by omega) (by omega) hn hk⟩

theorem cube_windows (hnp : ¬Perm) : ∃ l ≥ 2, CubeWindows l := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  exact ⟨l,hr.1,hr.cube_windows hnp⟩

lemma f_minimum (M : ℕ) : ∃ S ≥ M, ∀ T ≥ S, fCount S ≤ fCount T := by
  let Z := {k | ∃ S ≥ M, fCount S = k}
  obtain ⟨S,hS,he⟩ := Nat.sInf_mem (show Z.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨S,hS,fun T hT => he.le.trans
    (Nat.sInf_le (show fCount T ∈ Z from ⟨T,hS.trans hT,rfl⟩))⟩

def CubeEmpty (b p : ℕ) : Prop := p.Prime ∧ Odd p ∧ CubePair b p ∧ ∀ c, ¬ CubeBad p c

lemma cube_empty (hnp : ¬Perm) (hr : Regime l B) (hs : Sealed b D) (hx : B ≤ X)
    (hd : D ≤ X) (hi : incoming 3 ≤ X)
    (h : ∀ p > X, p.Prime → Odd p → CubeShort b p) :
    ∃ p > X, CubeEmpty b p := by
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  obtain ⟨S,hS,hm⟩ := f_minimum (X^l)
  have hc := cube_band (Y := S^2) hr hs hx hd hS (fun p hp _ => h p hp)
  have hex : ∃ p, CubeSource S p ∧ ¬0 < (cubeFees S p).card := by
    by_contra! hh
    exact (hm (S^2) (Nat.le_self_pow (by decide) S)).not_gt
      (cube_descend hnp hc (hi.trans (hle.trans hS)) hh)
  obtain ⟨p,hp,hne⟩ := hex
  obtain ⟨hpr,hsp,hu⟩ := hp.props hc
  refine ⟨p,(hle.trans hS).trans_lt hsp,hpr,?_,hp.pair hc hs (hd.trans (hle.trans hS)),
    fun c hh => hne (Finset.card_pos.mpr ⟨c,mem_cubeFees.mpr (hh.fee hu)⟩)⟩
  obtain ⟨i,hh,rfl⟩ := hp
  have hi2 : 2 ≤ i := by have := hh.1; omega
  exact (a_odd_and_ge_35 hi2).1.of_dvd_nat (joint_spec hi2).2.2.1

theorem cubic_alternative (hnp : ¬Perm) :
    (∀ b M : ℕ, ∃ p > M, p.Prime ∧ Odd p ∧ ¬CubeShort b p) ∨
    (∀ b M : ℕ, ∃ p > M, CubeEmpty b p) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  push Not at hn
  obtain ⟨b₀,M₀,h⟩ := hn
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  intro b M
  obtain ⟨D,hs⟩ := seal_exists hnp (max b b₀)
  let X := max (max M M₀) (max B (max D (incoming 3)))
  have hx : M ≤ X ∧ M₀ ≤ X ∧ B ≤ X ∧ D ≤ X ∧ incoming 3 ≤ X := by unfold X; omega
  have hg (p : ℕ) (hp : X < p) (hpr : p.Prime) (ho : Odd p) : CubeShort (max b b₀) p := by
    obtain ⟨z,hz,hd,hle,q,hq,hq',hqd⟩ := h p (by omega) hpr ho
    exact ⟨z,hz,hd,hle,q,hq,by omega,hqd⟩
  obtain ⟨p,hp,hpr,ho,⟨d,hd,hu,hok,hc,hq⟩,he⟩ := cube_empty hnp hr hs (by omega) (by omega) (by omega) hg
  have f (q : ℕ) (hh : ClearTo (max b b₀) q (p*d)) : ClearTo b q (p*d) := by
    rintro z hz hzd hle ⟨r,hr,hb,hd⟩
    exact hh z hz hzd hle ⟨r,hr,by omega,hd⟩
  refine ⟨p,by omega,hpr,ho,⟨d,hd,hu,hok,f _ hc,hq.imp_right ?_⟩,he⟩
  rintro ⟨q,hpr,hlt,hpd,hpq,hcl⟩
  exact ⟨q,hpr,hlt,hpd,hpq,f _ hcl⟩

#print axioms cubic_alternative
#print axioms cube_windows

