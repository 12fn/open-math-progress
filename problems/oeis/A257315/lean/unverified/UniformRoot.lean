import PeakCount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

def rootWidth (l k : ℕ) := (2*l)*((2*l*l+1)*k)
def rootBottom (l A : ℕ) := A^(2*l)
def rootTop (l k A : ℕ) := A^(rootWidth l k)

lemma lg_root_bottom (l A : ℕ) : lg (rootBottom l A) = 2*l*lg A := by
  unfold rootBottom
  rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]

lemma lg_root_top (l k A : ℕ) :
    lg (rootTop l k A) = 2*l*lg (A^((2*l*l+1)*k)) := by
  unfold rootTop rootWidth
  rw [lg_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,lg_pow,mul_assoc]

lemma root_limits (hl : 2 ≤ l) (hk : 1 ≤ k) (ha : 35 ≤ A) :
    0 < lg (rootBottom l A) ∧ lg A ≤ lg (rootBottom l A) ∧
      lg (rootBottom l A) ≤ lg (rootTop l k A) := by
  have hpos : 1 < A := by omega
  have hle : A ≤ rootBottom l A := Nat.le_self_pow (by omega) _
  have hw : 2*l ≤ rootWidth l k := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨lg_pos (hpos.trans_le hle),lg_le (by omega) hle,
    lg_le (by omega) (Nat.pow_le_pow_right (by omega) hw)⟩

lemma power_of_terminal (hl : 2 ≤ l) (ha : 35 ≤ A) (hd : divisions l n < A)
    (hp : CapSource l (lg (rootTop l k A)) p)
    (hs : x ≤ divisions l n * (rootBottom l A)^l + 1) :
    x^k < p := by
  have ht : A^((2*l*l+1)*k) < p := by
    apply lt_of_lg hp.prime.pos
    have hh := hp.lo
    rw [lg_root_top] at hh
    exact lt_of_mul_lt_mul_left hh (by positivity)
  have hx : x ≤ A^(2*l*l+1) := by
    unfold rootBottom at hs
    rw [pow_succ',pow_mul A (2*l)]
    have hh := Nat.mul_le_mul_right ((A^(2*l))^l) hd
    rw [Nat.succ_mul] at hh
    have hh' : 0 < (A^(2*l))^l := by positivity
    omega
  apply lt_of_le_of_lt _ ht
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx _

lemma HighEnough.up (h : HighEnough l B J) (hJ : J ≤ H) : HighEnough l B H :=
  ⟨h.positive.trans_le hJ,h.start.trans hJ,h.floor.trans hJ⟩

lemma terminal_choice (hnp : ¬Perm) (hr : Regime l B)
    (ht : HighEnough l B (lg (rootTop l k A))) (hn : 2 ≤ n)
    (hs : Sealed b D) (hD : 2*l*lg D ≤ lg (rootTop l k A)) (h3 : a 3 ≤ D)
    (ha : 35 ≤ A) (hd : divisions l n < A)
    (hc : ∀ J ≤ lg (rootTop l k A), capCount J ≤ (rootBottom l A)^l) :
    ∃ p, CapSource l (lg (rootTop l k A)) p ∧ (regularHits b n p).card^k < p := by
  obtain ⟨T,he,hT⟩ := cap_up_set hnp ht.start
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hp := (hT i hi).source hr ht
  exact ⟨_,hp,power_of_terminal hr.1 ha hd hp
    (hp.mesh_cap hnp hr.1 ht.positive hn hs hD h3 hc)⟩


def RootConclusion (l b n k p : ℕ) : Prop :=
  RootReach b p ∧ ((regularHits b n p).card^k < p ∨
    ∃ S : Finset ℕ, (∀ q ∈ S, CubicFriend l b p q) ∧
      (regularHits b n p).card ≤ divisions l n * (S.card+1))

lemma root_choice (hnp : ¬Perm) (hr : Regime l B) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hs : Sealed b D) (hb : B ≤ D) (h3 : a 3 ≤ D) (hA : D ≤ A)
    (ha : capped 4 ≤ A) (hd : divisions l n < A) :
    ∃ p > A, p ≤ rootTop l k A ∧ RootConclusion l b n k p := by
  have ha35 := hs.1.trans hA
  have hlog := lg_le (by have := hs.1; omega : 0 < D) hA
  have hb' := lg_le (by have := hr.2.1; omega : 0 < B) hb
  obtain ⟨hp,hl,hu⟩ := root_limits hr.1 hk ha35
  have ht : HighEnough l B (lg (rootBottom l A)) := by
    refine ⟨hp,(lg_le (capped_pos (by decide)) ha).trans hl,?_⟩
    rw [lg_root_bottom]
    exact mul_le_mul_of_nonneg_left (hb'.trans hlog) (by positivity)
  have hD : 2*l*lg D ≤ lg (rootBottom l A) := by
    rw [lg_root_bottom]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  suffices hx : ∃ H, lg (rootBottom l A) ≤ H ∧ H ≤ lg (rootTop l k A) ∧
      ∃ p, CapSource l H p ∧ ((regularHits b n p).card^k < p ∨
        ∃ S : Finset ℕ, (∀ q ∈ S, CubicFriend l b p q) ∧
          (regularHits b n p).card ≤ divisions l n * (S.card+1)) by
    obtain ⟨H,h1,h2,p,hp',hh⟩ := hx
    obtain ⟨N,hact⟩ := hp'.active
    have hgt := hp'.big hr.1 (by rwa [← lg_root_bottom] : 2*l*lg A ≤ H)
    have htop : p ≤ rootTop l k A := by
      apply le_of_lg (by unfold rootTop; positivity)
      linarith [hp'.hi]
    exact ⟨p,hgt,htop,hact.reach hs (hA.trans_lt hgt),hh⟩
  have hbase := hb'.trans (hlog.trans hl)
  obtain ⟨J,hj,hmax⟩ := cap_peak hnp hr (hbase.trans hu)
  rcases le_total (lg (rootBottom l A)) J with hh|hh
  · obtain ⟨p,hp',hf⟩ := peak_choice hnp hr (ht.up hh) hn hs hb (hD.trans hh) h3
      (fun R hR => hmax R (hR.trans hj))
    exact ⟨J,hh,hj,p,hp',Or.inr hf⟩
  have hcap := cap_uniform hnp hr hbase hh
  have hpos : (0:ℝ) < rootBottom l A := by unfold rootBottom; positivity
  rw [lg,Real.exp_log hpos,Nat.floor_natCast] at hcap
  obtain ⟨p,hp',hc⟩ := terminal_choice hnp hr (ht.up hu) hn hs (hD.trans hu) h3
    ha35 hd (fun R hR => (hmax R hR).trans hcap)
  exact ⟨_,hu,le_rfl,p,hp',Or.inl hc⟩

theorem uniform_root_obstruction (hnp : ¬Perm) :
    ∃ l ≥ 2, ∀ k ≥ 1, ∀ n ≥ 2, ∀ b : ℕ, ∃ T, ∀ A ≥ T, ∃ p > A,
      p ≤ A^(rootWidth l k) ∧ RootConclusion l b n k p := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,fun k hk n hn b => ?_⟩
  obtain ⟨M,hs⟩ := seal_exists hnp b
  let D := max M (max B (a 3))
  have hm : M ≤ D := le_max_left _ _
  have hD : max B (a 3) ≤ D := le_max_right _ _
  have hs' : Sealed b D :=
    ⟨hs.1.trans hm,fun i hi hh => hs.2 i hi (hm.trans_lt hh)⟩
  refine ⟨max D (max (capped 4) (divisions l n + 1)),fun A hA => ?_⟩
  exact root_choice hnp hr hn hk hs' (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms uniform_root_obstruction

