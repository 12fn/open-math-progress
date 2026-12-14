import RoundTwo
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def cap (r s : ℕ) : ℕ :=
  let m := Nat.gcd r (s-1)
  if 1 < m then min s.minFac (m.minFac-1) else s.minFac

def windowBound (t d : ℕ) : Prop :=
  ∀ q, 1 < q → q ∣ C t → d + a t % q ≤ q

theorem windowBound.self (t : ℕ) : windowBound t 1 := by
  intro q hq _
  have := Nat.mod_lt (a t) (by omega : 0 < q)
  omega

theorem windowBound.strict {t p d : ℕ} (hw : windowBound t d)
    (hp : 1 < p) (hd : p ∣ C t) (hn : ¬p ∣ g t) : d < p := by
  have hh := hw p hp hd
  have hnd : ¬p ∣ a t := by
    intro ha
    exact hn (Nat.dvd_gcd ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right ha 10)).mpr hd))
  have : a t % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd
  omega

theorem windowBound.limit {t r d : ℕ} (hw : windowBound t d)
    (hg : 1 < g t) (hr : r ∣ C (t+1)) (he : C t = C (t+1)+10*(g t-1)) :
    d ≤ cap r (g t) := by
  have hgt := (jump_coords.mp (dvd_refl (g t))).2
  have h1 : d ≤ (g t).minFac := by
    have hv := hw _ (Nat.minFac_prime hg.ne').one_lt ((Nat.minFac_dvd _).trans hgt)
    omega
  unfold cap
  dsimp only
  split
  · rename_i hm
    apply le_min h1
    have hp := (Nat.minFac_prime hm.ne').one_lt
    have hd := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right r (g t-1))
    have hq := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left r (g t-1))
    have hc : (Nat.gcd r (g t-1)).minFac ∣ C t := by
      rw [he]; exact dvd_add (hq.trans hr) (dvd_mul_of_dvd_right hd _)
    have hv := hw.strict hp hc (by
      intro hn
      have hh := Nat.dvd_sub hn hd
      rw [show g t-(g t-1)=1 by omega] at hh
      have := Nat.eq_one_of_dvd_one hh
      omega)
    omega
  · exact h1

inductive Logbook (u : ℕ) : ℕ → List ℕ → Prop
  | nil (t : ℕ) : Logbook u t []
  | step {t i : ℕ} {l : List ℕ}
    (hi : u ≤ i) (hit : i < t) (hg : 1 < g i)
    (he : C (i+1) = C t) (hw : windowBound t (t-i))
    (prev : Logbook u i l) : Logbook u t (g i::l)


theorem Logbook.idle {u t : ℕ} {l : List ℕ} (h : Logbook u t l)
    (ha : a (t+1)+1 = a t) (hg : g t = 1) : Logbook u (t+1) l := by
  cases h with
  | nil => exact .nil _
  | @step t i l hi hit hp he hw prev =>
    have hc : C (t+1) = C t := by unfold C X; omega
    refine .step hi (by omega) hp (he.trans hc.symm) ?_ prev
    intro q hq hd
    rw [hc] at hd
    have hv := hw q hq hd
    have hnd : ¬q ∣ a (t+1)+1 := by
      rw [ha]
      intro hdiv
      have hv : q ∣ g t := Nat.dvd_gcd hdiv
        ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hdiv 10)).mpr hd)
      rw [hg] at hv
      have := Nat.eq_one_of_dvd_one hv
      omega
    rw [← ha, dec_mod hq hnd] at hv
    omega

namespace Cycle
variable {b n u t : ℕ} (h : Cycle b n)
include h

theorem shift_single (ht : b < t) (hi : t < n) : C t = C (t+1)+10*(g t-1) := by
  have := h.advance ht hi
  have := h.pos_g ht hi
  unfold C X
  omega

theorem record {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n) :
    ∃ l, Logbook u t l ∧ l.length = J t-J u := by
  induction t, hut using Nat.le_induction with
  | base => exact ⟨[],.nil _,by simp⟩
  | succ t hut ih =>
    obtain ⟨l,hl,he⟩ := ih (by omega)
    have hm := jmono hut
    by_cases hg : 1 < g t
    · exact ⟨_,.step hut (Nat.lt_succ_self t) hg rfl (by simpa using windowBound.self (t+1)) hl,
        by rw [List.length_cons,he,J.eq_2 t,if_pos hg]; omega⟩
    · have hv := h.pos_g (hu.trans_le hut) ht
      have hs := h.advance (hu.trans_le hut) ht
      exact ⟨_,hl.idle (by omega) (by omega),by rw [he,J.eq_2 t,if_neg hg,add_zero]⟩

theorem record_word {l : List ℕ} (hl : Logbook u t l) (hu : b < u) (ht : t ≤ n) :
    Word (C t) l := by
  induction hl with
  | nil => exact .nil _
  | @step t i l hi hit hg he hw prev ih =>
    have hs := h.shift_single (hu.trans_le hi) (hit.trans_le ht)
    have hp : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
    have hd : g i ∣ X i := Nat.gcd_dvd_right _ _
    have hv := (jump_coords.mp (dvd_refl (g i))).2
    rw [← he]
    refine .link hg (by unfold C X; omega) ?_ (hp.of_dvd_left hd) ?_
    · have hh := Nat.dvd_sub hv (dvd_mul_of_dvd_right (dvd_refl (g i)) 10)
      rwa [show C i-10*g i = C (i+1)-10 by omega] at hh
    · rw [← hs]; exact ih (by omega)

end Cycle


def enough (r : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | prev, D, s::l => decide (Nat.gcd r s ≤ D) && enough r s (D+cap prev s) l

def timely : ℕ → List ℕ → Bool
  | _, [] => true
  | next, r::l => enough r r (cap next r) l && timely r l

namespace Cycle
variable {b n u t : ℕ} (h : Cycle b n)
include h

theorem gap_checks {l : List ℕ} (hl : Logbook u t l) (hu : b < u)
    (ht : t < n) (hg : 1 < g t) {i next D : ℕ} (hti : t ≤ i) (hn : next ∣ C (t+1))
    (hD : i-t+cap next (g t) ≤ D) : enough (g i) (g t) D l = true := by
  induction hl generalizing i next D with
  | nil => rfl
  | @step t j l hj hjt hgj he hw prev ih =>
    have hc := hw.limit hg hn (h.shift_single (hu.trans_le (hj.trans hjt.le)) ht)
    have hs := spacing_dvd (Nat.gcd_dvd_right (g i) (g j)) (Nat.gcd_dvd_left (g i) (g j))
      (hjt.trans_le hti)
    have hn' : g t ∣ C (j+1) := by rw [he]; exact (jump_coords.mp (dvd_refl (g t))).2
    rw [enough, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih (i:=i) (by omega) hgj (by omega) hn' (by omega)⟩

theorem passes_timing {l : List ℕ} (hl : Logbook u t l) (hu : b < u)
    (ht : t ≤ n) {next : ℕ} (hn : next ∣ C t) : timely next l = true := by
  induction hl generalizing next with
  | nil => rfl
  | @step t j l hj hjt hgj he hw prev ih =>
    rw [← he] at hn
    rw [timely,Bool.and_eq_true]
    exact ⟨h.gap_checks prev hu (by omega) hgj (le_refl j) hn (by simp),
      ih (by omega) (jump_coords.mp (dvd_refl (g j))).2⟩

end Cycle


theorem Logbook.take {u t : ℕ} {l : List ℕ} (hl : Logbook u t l) (k : ℕ) :
    Logbook u t (l.take k) := by
  induction hl generalizing k with
  | nil => simp only [List.take_nil]; exact .nil _
  | step hi hit hg he hw _ ih =>
    cases k with
    | zero => exact .nil _
    | succ k => exact .step hi hit hg he hw (ih k)

theorem Logbook.mem {u t r : ℕ} {l : List ℕ} (hl : Logbook u t l) (hr : r ∈ l) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction hl with
  | nil => simp at hr
  | step hi hit hg _ _ _ ih =>
    rcases List.mem_cons.mp hr with hr | hr
    · exact ⟨_,hi,hit,hg,hr⟩
    obtain ⟨i,h1,h2,h3,h4⟩ := ih hr
    exact ⟨i,h1,h2.trans hit,h3,h4⟩

def timePrune (a : List ℕ) : ℕ → List ℕ → Bool
  | 0, l => !(timely 1 l)
  | k+1, l => (options a l).all (fun r => !(fits r (r-1) l) || timePrune a k (r::l))

theorem Word.passes_both {c : ℕ} {l a : List ℕ} (h : Word c l) (hl : ∀ r ∈ l, r ∈ a)
    (htm : timely 1 l = true) {u w : List ℕ} (he : l = u++w) :
    timePrune a u.length w = false := by
  subst l
  induction u using List.reverseRecOn generalizing w with
  | nil => simpa [timePrune] using htm
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at h hl htm
    have ht := (Word.split h).2
    have hr : r ∈ a := hl r (by simp)
    have hh := ih h hl htm
    cases ht with
    | link _ hc hd hp ht =>
      have hf := ht.fits_of_dvd hc hd hp
      rw [List.length_append,List.length_singleton,timePrune]
      apply Bool.eq_false_iff.mpr
      intro ht'
      have := List.all_eq_true.mp ht' r (options_complete hr hf)
      simp [hf,hh] at this

theorem Cycle.timed_runs {b n k : ℕ} {alpha : List ℕ} {A : ℕ → Prop} (h : Cycle b n)
    (ha : ∀ r, 1 < r → A r → r ∈ alpha) (hk : timePrune alpha k [] = true) :
    shortRuns b n A k := by
  intro u t hu hut ht hf
  by_contra! hn
  obtain ⟨l,hl,he⟩ := h.record hu hut ht
  have hp := hl.take k
  have hm : ∀ r ∈ l.take k, r ∈ alpha := by
    intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hp.mem hr
    exact ha _ h3 (hf i h1 h2 h3)
  have hh := (h.record_word hp hu ht).passes_both hm (h.passes_timing hp hu ht (one_dvd _))
    (u:=l.take k) (w:=[]) (by simp)
  rw [List.length_take,min_eq_left (by omega : k ≤ l.length),hk] at hh
  contradiction

end ZeroSpacing

