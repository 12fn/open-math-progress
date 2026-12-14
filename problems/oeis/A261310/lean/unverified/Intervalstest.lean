import Prune
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def few (r : ℕ) := ∀ p, Nat.Prime p → p ∣ r → p = 3 ∨ p = 7 ∨ p = 11

theorem few.decomp {r : ℕ} (hf : few r) (hd : ¬ r ∣ 1440747) :
    729 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r := by
  by_contra! hu
  apply hd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have h1 := hf p hp (dvd_trans (dvd_pow_self _ hz) hk)
  rcases h1 with rfl|rfl|rfl
  · have : k ≤ 5 := by
      by_contra! h
      exact hu.1 ((pow_dvd_pow 3 (show 6 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 3 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.1 ((pow_dvd_pow 7 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 7 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2 ((pow_dvd_pow 11 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 11 this).trans (by decide)

theorem few.small {r : ℕ} (hf : few r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 11 ∧ q ∣ r := by
  have hp := Nat.minFac_prime hr.ne'
  have hv := Nat.minFac_dvd r
  exact ⟨_,hp.one_lt,by have := hf _ hp hv; omega,hv⟩

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem word_between {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp,by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,he⟩ := ih (by omega)
    have hs := h.advance (hu.trans_le ht) hi
    have hg := h.pos_g (hu.trans_le ht) hi
    have hj := jmono ht
    by_cases he' : 1 < g t
    · have hx : (X t).Coprime 10 := by
        rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,J.eq_2 t,if_pos he']; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,J.eq_2 t,if_neg he',add_zero]
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem interval_short {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → g i ∣ 1440747) : J t < J u + 8 := by
  obtain ⟨l,hw,hl,he⟩ := h.word_between hu ht hi
  have hv := hw.short_smooth (by
    intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := he r hr
    exact ⟨h3,hf i h1 h2 h3⟩)
  omega


theorem elapsed {i j d : ℕ} (hi : b < i) (hij : i ≤ j) (hj : j < n)
    (hgi : 1 < g i) (hgj : 1 < g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g t) :
    j + J i*d ≤ i + J j*d := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases hij.eq_or_lt with he|he
    · subst j; exact le_rfl
    obtain ⟨u,hu,huj,hju,_,hh,hq⟩ := h.previous (hi.trans he) hj.le
    have hui : i < u := by
      by_contra! hle
      have hv := jmono hle
      have hw := jmono (show i+1 ≤ j from he)
      rw [J.eq_2 i,if_pos hgi] at hw
      omega
    obtain ⟨p,hp,hpd,hpg⟩ := hf j he le_rfl hgj
    have hs := hq p hp (hpg.trans (dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)))
    rcases hh with hh|⟨v,hv,hgv,rfl⟩
    · omega
    have hh := ih v huj (by omega) (by omega) hgv
      (fun t ht ht' => hf t ht (by omega))
    rw [J.eq_2 v,if_pos hgv] at hju
    rw [← hju,Nat.add_mul,one_mul]
    omega

theorem first_out {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 8 ≤ J t) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 ∧ J i < J u + 8 := by
  classical
  have hex : ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 := by
    by_contra! hh
    exact (not_lt_of_ge hk) (h.interval_short hu ht hi hh)
  obtain ⟨h1,h2,h3,h4⟩ := Nat.find_spec hex
  refine ⟨_,h1,h2,h3,h4,h.interval_short hu h1 (h2.le.trans hi) ?_⟩
  intro i h5 h6 h7
  by_contra hv
  exact Nat.find_min hex h6 ⟨h5,h6.trans h2,h7,hv⟩


omit h in
theorem too_close {a b c d r s t u : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < a+343) (hr : r ∣ g a) (hs : s ∣ g b) (ht : t ∣ g c) (hu : u ∣ g d)
    (hr' : r=729 ∨ r=343 ∨ r=1331) (hs' : s=729 ∨ s=343 ∨ s=1331)
    (ht' : t=729 ∨ t=343 ∨ t=1331) (hu' : u=729 ∨ u=343 ∨ u=1331) : False := by
  have neq {i j p q : ℕ} (hi : a ≤ i) (hj : j ≤ d) (hij : i < j)
      (hp : p ∣ g i) (hq : q ∣ g j) (hlo : 343 ≤ p) : p ≠ q := by
    rintro rfl
    have := spacing_dvd hp hq hij
    omega
  have h1' := neq le_rfl (by omega) h1 hr hs (by omega)
  have h2' := neq le_rfl (by omega) (h1.trans h2) hr ht (by omega)
  have h3' := neq le_rfl le_rfl (h1.trans (h2.trans h3)) hr hu (by omega)
  have h4' := neq (by omega) (by omega) h2 hs ht (by omega)
  have h5' := neq (by omega) le_rfl (h2.trans h3) hs hu (by omega)
  have h6' := neq (by omega) le_rfl h3 ht hu (by omega)
  grind

theorem short_few {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → few (g i)) : J t < J u + 32 := by
  by_contra! hk
  have aux {i : ℕ} (hui : u ≤ i) (hit : i ≤ t) (hki : J i+8 ≤ J t) :
      ∃ j r, i ≤ j ∧ j < t ∧ 1 < g j ∧ J j < J i + 8 ∧ r ∣ g j ∧
        (r=729 ∨ r=343 ∨ r=1331) := by
    obtain ⟨j,h1,h2,h3,h4,h5⟩ := h.first_out (hu.trans_le hui) hit hi hki
    have hv := (hf j (hui.trans h1) h2 h3).decomp h4
    rcases hv with hv|hv|hv
    · exact ⟨j,729,h1,h2,h3,h5,hv,by simp⟩
    · exact ⟨j,343,h1,h2,h3,h5,hv,by simp⟩
    · exact ⟨j,1331,h1,h2,h3,h5,hv,by simp⟩
  obtain ⟨i,r,h1,h2,h3,h4,h5,h6⟩ := aux le_rfl ht (by omega)
  have h7 : J i.succ = J i+1 := by rw [J.eq_2 i,if_pos h3]
  obtain ⟨j,s,g1,g2,g3,g4,g5,g6⟩ := aux (by omega) h2 (by omega)
  have g7 : J j.succ = J j+1 := by rw [J.eq_2 j,if_pos g3]
  obtain ⟨k,v,f1,f2,f3,f4,f5,f6⟩ := aux (by omega) g2 (by omega)
  have f7 : J k.succ = J k+1 := by rw [J.eq_2 k,if_pos f3]
  obtain ⟨l,w,e1,e2,e3,e4,e5,e6⟩ := aux (by omega) f2 (by omega)
  have hh := h.elapsed (d:=11) (hu.trans_le h1) (show i ≤ l by omega)
    (by omega) h3 e3 (fun z hzi hzl hz => (hf z (by omega) (by omega) hz).small hz)
  exact too_close g1 f1 e1 (by omega) h5 g5 f5 e5 h6 g6 f6 e6


theorem has_prime {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 32 ≤ J t) :
    ∃ i p, u ≤ i ∧ i < t ∧ 1 < g i ∧ 13 ≤ p ∧ Nat.Prime p ∧ p ∣ g i := by
  have hv := mt (h.short_few hu ht hi) (not_lt_of_ge hk)
  unfold few at hv
  push Not at hv
  obtain ⟨i,h1,h2,h3,p,h4,h5,h6,h7,h8⟩ := hv
  refine ⟨i,p,h1,h2,h3,?_,h4,h5⟩
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hp := hx.of_dvd_left (h5.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _))
  by_contra! hh
  interval_cases p <;> first | contradiction | revert h4 hp; decide

end Cycle
end ZeroSpacing


