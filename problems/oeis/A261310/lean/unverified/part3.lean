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

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def tchecks (l : List ℕ) := l.all (fun r => timePrune moreAlpha 10 [r])
theorem combine_tchecks {l u : List ℕ} (hl : tchecks l = true) (hu : tchecks u = true) :
    tchecks (l++u) = true := by
  simpa only [tchecks,List.all_append,Bool.and_eq_true] using And.intro hl hu

set_option maxHeartbeats 18000000 in
theorem tchecks_0 : tchecks [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_1 : tchecks [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_2 : tchecks [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_3 : tchecks [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_4 : tchecks [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_5 : tchecks [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_6 : tchecks [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_7 : tchecks [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_8 : tchecks [121, 539, 13689, 5577, 42471, 552123, 351351] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_9 : tchecks [169, 567, 20449, 5733, 43659, 670761, 429429] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_10 : tchecks [21, 637, 231, 6237, 50193, 1002001, 567567] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_11 : tchecks [33, 847, 273, 7007, 51597, 1656369, 693693] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_12 : tchecks [39, 891, 429, 7371, 53361, 3003, 819819] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_13 : tchecks [63, 1053, 693, 7623, 61347, 9009, 891891] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_14 : tchecks [77, 1089, 819, 10647, 68607, 21021, 1054053] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_15 : tchecks [91, 1183, 1001, 11011, 74529, 27027, 1288287] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_16 : tchecks [99, 1323, 1287, 11583, 77077, 33033, 2081079] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_17 : tchecks [117, 1521, 1617, 13013, 91091, 39039, 2459457] = true := by decide +kernel
end ZeroSpacing
namespace ZeroSpacing
set_option maxHeartbeats 15000000 in
theorem timed_short : timePrune moreAlpha 11 [] = true := by
  change tchecks moreAlpha = true
  have he : ∀ r ∈ moreAlpha, r ∈ cuts := by
    intro r hr
    have ho : moreAlpha.all (fun x => cuts.contains x) = true := by decide +kernel
    simpa using List.all_eq_true.mp ho r hr
  have hc :=
    combine_tchecks tchecks_0 ( combine_tchecks tchecks_1 ( combine_tchecks tchecks_2 ( combine_tchecks tchecks_3 ( combine_tchecks tchecks_4 ( combine_tchecks tchecks_5 ( combine_tchecks tchecks_6 ( combine_tchecks tchecks_7 ( combine_tchecks tchecks_8 ( combine_tchecks tchecks_9 ( combine_tchecks tchecks_10 ( combine_tchecks tchecks_11 ( combine_tchecks tchecks_12 ( combine_tchecks tchecks_13 ( combine_tchecks tchecks_14 ( combine_tchecks tchecks_15 ( combine_tchecks tchecks_16 (tchecks_17)))))))))))))))))
  exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hc r (he r hr))
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem many_slots {A B : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (S : Finset ℕ) (hs : ∀ r ∈ S, L*S.card*d < r)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → B (g i))
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → J i < J u + L*(S.card+1) →
      A (g i) ∨ ∃ r ∈ S, r ∣ g i) : J t < J u + L*(S.card+1) := by
  classical
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    let E := (Ico u t).filter (fun i => 1 < g i ∧ ¬ A (g i))
    have mem (i : ℕ) : i ∈ E ↔ (u ≤ i ∧ i < t) ∧ 1 < g i ∧ ¬ A (g i) := by simp [E]
    rw [Nat.mul_add,mul_one]
    by_cases hn : E.Nonempty
    · let i := E.min' hn
      obtain ⟨⟨hui,hit⟩,hgi,hna⟩ := (mem i).mp (min'_mem _ hn)
      have hl : J i < J u + L := by
        apply ha _ _ hu hui (by omega)
        intro j hj hj' hgj
        by_contra hbad
        have : i ≤ j := min'_le _ _ ((mem j).mpr ⟨⟨hj,by omega⟩,hgj,hbad⟩)
        omega
      obtain ⟨r,hr,hrg⟩ := (hc i hui hit hgi (by rw [Nat.mul_add,mul_one]; omega)).resolve_left hna
      have h1 : (S.erase r).card+1 = S.card := card_erase_add_one hr
      have h2 : J (i+1) = J i+1 := by rw [J.eq_2,if_pos hgi]
      have h3 : J t < J (i+1) + L*((S.erase r).card+1) := by
        refine ih (S.erase r) (erase_ssubset hr) ?_ (by omega : b < i+1) hit
          (fun j hj => hf j (by omega)) ?_
        · intro s hs'
          have := hs s (mem_erase.mp hs').2
          exact lt_of_le_of_lt (Nat.mul_le_mul_right d
            (Nat.mul_le_mul_left L (by omega))) this
        · intro j hij hj hgj hjr
          rw [h1] at hjr
          rcases hc j (by omega) hj hgj (by rw [Nat.mul_add,mul_one]; omega) with hA|⟨s,hs',hsg⟩
          · exact Or.inl hA
          refine Or.inr ⟨s,mem_erase.mpr ⟨?_,hs'⟩,hsg⟩
          intro he
          subst s
          have hel := h.elapsed (d:=d) (hu.trans_le hui) (by omega : i ≤ j)
            (hj.trans_le ht) hgi hgj (fun x hx hxj hg =>
              hd _ hg (hf x (by omega) (by omega) hg))
          have hm := Nat.mul_le_mul_right d (show J j ≤ J i + L*S.card by omega)
          rw [Nat.add_mul] at hm
          have := spacing_dvd hrg hsg hij
          have := hs r hr
          omega
      rw [h1] at h3
      omega
    · have hl := ha _ _ hu hut ht (by
        intro j hj hj' hgj
        by_contra hbad
        exact hn ⟨j,(mem j).mpr ⟨⟨hj,hj'⟩,hgj,hbad⟩⟩)
      omega

theorem extend_many {A B : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (S : Finset ℕ) (hs : ∀ r ∈ S, L*S.card*d < r)
    (hc : ∀ x, B x → A x ∨ ∃ r ∈ S, r ∣ x) : shortRuns b n B (L*(S.card+1)) :=
  fun _ _ hu hut ht hf => h.many_slots ha hd S hs hu hut ht hf
    (fun i hi hit hgi _ => hc _ (hf i hi hit hgi))


theorem four_improved : shortRuns b n four 132 := by
  let P := fun r => four r ∧ r ∣ 81162081
  have h0 : shortRuns b n P 11 := h.timed_runs (fun _ hr hh => more_mem hr hh.2) timed_short
  let P1 := fun r => four r ∧ (r ∣ 81162081 ∨ 243 ∣ r)
  have h1 : shortRuns b n P1 22 :=
    h.extend_runs h0 (by decide : 13*11 < 243) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P2 := fun r => four r ∧ ((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r)
  have h2 : shortRuns b n P2 44 :=
    h.extend_runs h1 (by decide : 13*22 < 343) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  have hx : 132 = 44*(({1331,2197} : Finset ℕ).card+1) := by decide
  rw [hx]
  apply h.extend_many h2 (d:=13) (fun _ hr hh => hh.small hr) {1331,2197}
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide
  · intro r hh
    rcases hh.decompose with h|h|h|h|h
    · exact Or.inl ⟨hh,Or.inl (Or.inl h)⟩
    · exact Or.inl ⟨hh,Or.inl (Or.inr h)⟩
    · exact Or.inl ⟨hh,Or.inr h⟩
    · exact Or.inr ⟨1331,by simp,h⟩
    · exact Or.inr ⟨2197,by simp,h⟩

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def clip (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, min V (2^d*f i)

theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    2*clip V d f S ≤ clip V (d+1) f S + (level 2 V (d+1) f S).card * V := by
  have hs : (level 2 V (d+1) f S).card * V =
      ∑ i ∈ S, if V ≤ 2^(d+1)*f i then V else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  rw [hs,clip,clip, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show 2^(d+1)*f i = 2*(2^d*f i) by ring]
  split <;> omega

theorem clip_limit {V d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hc : ∀ t, 4*(level 2 V (d+t) f S).card ≤ t^2 + 3*t + 2)
    (t : ℕ) : 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V := by
  suffices ∀ k t : ℕ, 4*S.card ≤ k+t → 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V from
    this (4*S.card) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    have hv : clip V (d+t) f S ≤ S.card*V := by
      simpa [clip] using (sum_le_sum (s:=S) (fun i _ => min_le_left V (2^(d+t)*f i)))
    calc
      _ ≤ 4 * (S.card * V) := by omega
      _ = 4*S.card*V := by ring
      _ ≤ _ := Nat.mul_le_mul_right V (by omega)
  | succ k ih =>
    intro t ht
    have hh := ih (t+1) (by omega)
    have hl := clip_step V (d+t) f S
    rw [Nat.add_assoc] at hl
    have hv := Nat.mul_le_mul_right V (hc (t+1))
    rw [mul_assoc 4] at hv
    have he : ((t+1)^2+7*(t+1)+14)*V + ((t+1)^2+3*(t+1)+2)*V =
        2*((t^2+7*t+14)*V) := by ring
    omega

theorem pivot_count {P d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hs : 14*P < 2^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level 2 (4*P) (d+t) f S).card = k+1 ∧ t*(t+3) ≤ 4*k := by
  by_contra! hh
  have hc (t : ℕ) : 4*(level 2 (4*P) (d+t) f S).card ≤ t^2+3*t+2 := by
    cases he : (level 2 (4*P) (d+t) f S).card with
    | zero => omega
    | succ k =>
      have hv := hh t k he
      have hev : Even (t*(t+3)) := by
        rcases Nat.even_or_odd t with he|ho
        · exact he.mul_right _
        · exact Even.mul_left (ho.add_odd (by decide : Odd 3)) _
      obtain ⟨u,hu⟩ := hev
      rw [show t^2+3*t=t*(t+3) by ring]
      omega
  have hl := clip_limit hc 0
  have he : clip (4*P) d f S = 2^d * ∑ i ∈ S, f i := by
    rw [clip,mul_sum]
    apply sum_congr rfl
    intro i hi
    apply min_eq_right
    by_contra! hv
    have hp : 0 < (level 2 (4*P) (d+0) f S).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv.le⟩⟩
    have := hc 0
    omega
  rw [Nat.add_zero,he] at hl
  omega

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem enough_middle {x y k t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y) (hk : t*(t+3) ≤ 4*k) :
    t*(x+y+t) ≤ k*x*y := by
  by_cases ht : t = 0
  · simp [ht]
  have hn : 4*(x+y+t) ≤ (t+3)*x*y := by
    have h1 : 4*(2+3+t) ≤ (t+3)*2*3 := by omega
    have h2 : 4*(2+y+t) ≤ (t+3)*2*y := by
      nlinarith only [h1, Nat.mul_le_mul_left t hy]
    nlinarith only [h2, Nat.mul_le_mul hy (show 4 ≤ t+3 by omega),
      Nat.mul_le_mul_right ((t+3)*y) hx,
      Nat.mul_le_mul (show 2 ≤ x by omega) (show 4 ≤ (t+3)*y by nlinarith)]
  nlinarith only [Nat.mul_le_mul_left t hn, Nat.mul_le_mul_right (x*y) hk]

set_option maxHeartbeats 800000 in
theorem area_split {M x y k l r s t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y := by
  let z := x+y+t
  have hp : 0 < z := by unfold z; omega
  have h1 := Nat.mul_le_mul_right (y*z) hl
  have h2 := Nat.mul_le_mul_right (x*z) hr
  have h3 := Nat.mul_le_mul_right (x*y) hs
  have h4 := Nat.mul_le_mul_right (M+z^2) (enough_middle hx hy hk)
  have h5 := Nat.zero_le (t*z*(x*y+z*t))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold z at *
  linarith only [h1,h2,h3,h4,h5]

theorem area_top {M k l s t : ℕ} (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (2+(4+t))^2+5*l*2*(4+t))
    (hs : k*(M+(4+t)^2) ≤ 5*s*(4+t)^2) : M ≤ 40*(l+s+1) := by
  let z := 4+t
  have he : z*z ≤ 4*z+8*k := by unfold z; nlinarith
  have hf : (2+z)^2 ≤ 2*z*(5+k) := by
    have hn : k*8 ≤ k*2*z := Nat.mul_le_mul_left k (show 8 ≤ 2*z by unfold z; omega) |>.trans_eq (by ring)
    unfold z at *
    nlinarith
  have hg := Nat.mul_le_mul_left M he
  have hh := Nat.mul_le_mul_left z hl
  have hi := Nat.mul_le_mul_left z hf
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < z by unfold z; omega) 2)
  unfold z at *
  linarith only [hg,hh,hi,hs]

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def weightAt (E : Finset ℕ) (b x i : ℕ) := i ∈ E ∧ 4*X b ≤ 2^x*g i

def betweenCount (E : Finset ℕ) (i j : ℕ) := ignored E j - ignored E (i+1)

theorem weightAt.count {E : Finset ℕ} {b x i : ℕ} (hm : weightAt E b x i) :
    ignored E (i+1) = ignored E i + 1 := by rw [next_ignored, if_pos hm.1]

theorem between_exact {E : Finset ℕ} {i j : ℕ} (hij : i < j) :
    ignored E j = ignored E (i+1) + betweenCount E i j := by
  have := mono_ignored E (show i+1 ≤ j from hij)
  unfold betweenCount
  omega

theorem between_split {E : Finset ℕ} {b x i u v j : ℕ} (hi : i < u) (hu : u ≤ v)
    (hv : v < j) (hm : weightAt E b x v) :
    betweenCount E i j = betweenCount E i u + betweenCount E v j +
      (ignored E v - ignored E u) + 1 := by
  have := mono_ignored E (show i+1 ≤ u from hi)
  have := mono_ignored E hu
  have := mono_ignored E (show v+1 ≤ j from hv)
  have := hm.count
  unfold betweenCount
  omega

theorem middle_spread {E S : Finset ℕ} {b k N z x : ℕ} (hk : S.card = k+1)
    (hm : ∀ i ∈ S, weightAt E b x i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j →
      N^2 ≤ (z+z)^2+5*betweenCount E i j*z*z) :
    ∃ u ∈ S, ∃ v ∈ S, u ≤ v ∧ k*(N^2+z^2) ≤ 5*(ignored E v-ignored E u)*z^2 := by
  let f := fun i => 5*ignored E i*z^2
  have hf : ∀ i ∈ S, ∀ j ∈ S, i < j → f i + (N^2+z^2) ≤ f j := by
    intro i hi j hj hij
    have he := between_exact (E:=E) hij
    rw [(hm i hi).count] at he
    unfold f
    rw [he]
    linarith only [hg i hi j hj hij]
  obtain ⟨u,hu,v,hv,huv,hh⟩ := spread f (show k < S.card by omega) hf
  refine ⟨u,hu,v,hv,huv,?_⟩
  have he : ignored E v = ignored E u + (ignored E v-ignored E u) := by
    have := mono_ignored E huv
    omega
  unfold f at hh
  rw [he] at hh
  linarith only [hh]

theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 4 ≤ N)
    (hc : 2^N * D ≤ P) (hs : 16*P^2 ≤ (P+D)*2^d*(D+S)) :
    14*P < 2^d*S := by
  have hd := (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_right (by decide : 0 < 2) hnd)).trans hc
  have hu : 16*D ≤ P := (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_right (by decide : 0 < 2) hN)).trans hc
  by_contra! hl
  have hq : 2^d * (D+S) ≤ 15*P := by rw [mul_add]; omega
  have hv : 16*(P+D)*(2^d*(D+S)) ≤ 17*P*(15*P) :=
    Nat.mul_le_mul (by omega) hq
  nlinarith only [hv,hs,sq_pos_of_pos hp]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem inside_mass {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2^N * expense E b n ≤ X b) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hxy : x+y ≤ N)
    (hi' : i = b ∨ weightAt E b x i) (hj : weightAt E b y j) :
    14*X b < 2^(x+y) * ∑ w ∈ bucket E (i+1) j, g w := by
  let D := expense E b n
  let S := ∑ w ∈ bucket E (i+1) j, g w
  let r := if i = b then X b else g i
  have hb := h.bucket_grow E (u:=i+1) (by omega) ij hi.le
  have hk := mono_kept E b hi.le
  have hm : r*g j ≤ (X b+D)*(D+S) := by
    unfold r
    split
    · rename_i he
      subst i
      have h0 : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
      have := (h.hstep ij hi).2
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      unfold S D expense
      omega
    · have hu : b < i := by omega
      have := (h.hstep hu (ij.trans hi)).1
      apply (h.separation hu ij hi).trans
      apply Nat.mul_le_mul
      · unfold D expense X; omega
      · unfold D S expense; omega
  have hv : 4*X b ≤ 2^x * r := by
    unfold r
    split
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
    · exact (hi'.resolve_left (by assumption)).2
  apply bound_mass (by unfold X; omega) hxy (by omega) hc
  calc
    _ = (4*X b)*(4*X b) := by ring
    _ ≤ (2^x*r)*(2^y*g j) := Nat.mul_le_mul hv hj.2
    _ = 2^(x+y)*(r*g j) := by rw [pow_add]; ring
    _ ≤ 2^(x+y)*((X b+D)*(D+S)) := Nat.mul_le_mul_left _ hm
    _ = (X b+D)*2^(x+y)*(D+S) := by ring

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem inner_square {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2^N * expense E b n ≤ X b) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n)
    (hi' : i = b ∨ weightAt E b x i) (hj : weightAt E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hnd : N ≤ x+y
    · exact le_trans (Nat.pow_le_pow_left hnd 2) (Nat.le_add_right _ _)
    obtain ⟨t,k,hk,ht⟩ := pivot_count (h.inside_mass hc hx hy lo ij hi (by omega) hi' hj)
    let z := x+y+t
    have hz : 3 ≤ z := by unfold z; omega
    let S := level 2 (4*X b) z g (bucket E (i+1) j)
    have hs (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ weightAt E b z u := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hu
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
      exact ⟨h1,h2,h3,hg⟩
    have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
        N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
      intro u hu v hv huv
      obtain ⟨h1,h2,h3⟩ := hs u hu
      obtain ⟨h4,h5,h6⟩ := hs v hv
      exact ih (v-u) (by omega) (by omega) hz (by omega) huv (h5.trans hi) (Or.inr h3) h6 rfl
    obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2) hg
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    have hl := ih (u-i) (by omega) hx hz lo h1 (h2.trans hi) hi' h3 rfl
    have hr := ih (j-v) (by omega) (by omega) hy (by omega) h5 hi (Or.inr h6) hj rfl
    rw [between_split h1 huv h5 h6]
    exact area_split hx hy ht hl hr hd

theorem square_cost {E : Finset ℕ} {N : ℕ} (hc : 2^N * expense E b n ≤ X b) :
    N^2 ≤ 40*(E.card+1) := by
  by_cases hn : N ≤ 4
  · have := Nat.pow_le_pow_left hn 2
    omega
  have he : 16*expense E b n ≤ X b := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ N))).trans hc
  have hm : 14*X b < 2^4 * ∑ w ∈ bucket E (b+1) n, g w := by
    have := h.bucket_total E
    have : 0 < X b := by unfold X; omega
    omega
  obtain ⟨t,k,hk,ht⟩ := pivot_count hm
  let z := 4+t
  have hz : 3 ≤ z := by unfold z; omega
  let S := level 2 (4*X b) z g (bucket E (b+1) n)
  have hs (u : ℕ) (hu : u ∈ S) : b < u ∧ u < n ∧ weightAt E b z u := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hu
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
      N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
    intro u hu v hv huv
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    exact h.inner_square hc (by omega) hz h1.le huv h5 (Or.inr h3) h6
  obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2) hg
  obtain ⟨h1,h2,h3⟩ := hs u hu
  have hl := h.inner_square hc (le_refl 2) hz le_rfl h1 h2 (Or.inl rfl) h3
  have hp := area_top ht hl hd
  have := mono_ignored E huv
  have : ignored E v ≤ E.card := card_filter_le _ _
  unfold betweenCount at hp
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

def level (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  S.filter fun i => 20^d*V ≤ 21^d*f i

def clip (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, min (20^d*V) (21^d*f i)

theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    21*clip V d f S ≤ clip V (d+1) f S + (level V (d+1) f S).card * (20^d*V) := by
  have hs : (level V (d+1) f S).card * (20^d*V) =
      ∑ i ∈ S, if 20^(d+1)*V ≤ 21^(d+1)*f i then (20^d*V) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  rw [hs,clip,clip, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show 21^(d+1)*f i = 21*(21^d*f i) by ring, show 20^(d+1)*V = 20*(20^d*V) by ring]
  split <;> omega

def ceiling (a t : ℕ) := (t*(t+a)+965)/966

def poly (a t : ℕ) := t^2+(42+a)*t+21*(41+a)+966

def estimate (a : ℕ) : ℕ → ℕ → ℕ
  | 0, t => poly a t
  | k+1, t => (20*estimate a k (t+1)+966*ceiling a (t+1)+20)/21

theorem estimate_middle : estimate 65 60 0 = 2783 := by decide +kernel
theorem estimate_root : estimate 42 60 0 = 2342 := by decide +kernel

variable {V a d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
theorem clip_down {t A B : ℕ} (hh : (level V (d+(t+1)) f S).card ≤ ceiling a (t+1))
    (hi : 966*clip V (d+(t+1)) f S ≤ B*(20^(d+(t+1))*V))
    (ha : 20*B+966*ceiling a (t+1) ≤ 21*A) :
    966*clip V (d+t) f S ≤ A*(20^(d+t)*V) := by
  have hs := clip_step V (d+t) f S
  rw [Nat.add_assoc] at hs
  have he := Nat.mul_le_mul_right (20^(d+t)*V) hh
  have hv := Nat.mul_le_mul_right (20^(d+t)*V) ha
  rw [← Nat.add_assoc,pow_succ,Nat.add_assoc d t 1] at hi
  linarith only [hs,hi,he,hv]

theorem clip_poly (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (t : ℕ) : 966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V) := by
  suffices ∀ k t : ℕ, 966*S.card ≤ k+t →
      966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V) from
    this (966*S.card) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    have hv : clip V (d+t) f S ≤ S.card*(20^(d+t)*V) := by
      simpa [clip] using (sum_le_sum (s:=S) (fun i _ => min_le_left (20^(d+t)*V) (21^(d+t)*f i)))
    calc
      _ ≤ 966 * (S.card * (20^(d+t)*V)) := by omega
      _ = 966*S.card*(20^(d+t)*V) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold poly; nlinarith)
  | succ k ih =>
    intro t ht
    apply clip_down (h (t+1)) (ih (t+1) (by omega))
    have hm : 966*ceiling a (t+1) ≤ (t+1)*(t+1+a)+965 := by unfold ceiling; omega
    unfold poly
    linarith only [hm]

theorem clip_estimate (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (k t : ℕ) : 966*clip V (d+t) f S ≤ estimate a k t*(20^(d+t)*V) := by
  induction k generalizing t with
  | zero => exact clip_poly h t
  | succ k ih =>
    apply clip_down (h (t+1)) (ih (t+1))
    rw [estimate]
    omega

theorem pivot_count (hs : estimate a 60 0 * (20^d*V) < 966*21^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level V (d+t) f S).card = k+1 ∧ t*(t+a) ≤ 966*k := by
  by_contra! hh
  have hc (t : ℕ) : (level V (d+t) f S).card ≤ ceiling a t := by
    cases he : (level V (d+t) f S).card with
    | zero => omega
    | succ k =>
      have hv := hh t k he
      unfold ceiling
      omega
  have hl := clip_estimate hc 60 0
  have he : clip V d f S = 21^d * ∑ i ∈ S, f i := by
    rw [clip,mul_sum]
    apply sum_congr rfl
    intro i hi
    apply min_eq_right
    by_contra! hv
    have hp : 0 < (level V (d+0) f S).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv.le⟩⟩
    have := hc 0
    unfold ceiling at this
    omega
  rw [Nat.add_zero,he,← mul_assoc] at hl
  exact not_lt_of_ge hl hs

end ZeroSpacing.Fine

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

theorem enough_middle {x y k t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y) (hk : t*(t+65) ≤ 966*k) :
    t*(x+y+t) ≤ k*x*y := by
  have hn : 966*(x+y+t) ≤ (t+65)*x*y := by
    have h2 : 966*(23+y+t) ≤ (t+65)*23*y := by
      nlinarith only [hy, Nat.mul_le_mul_left t hy]
    have ha : 966 ≤ (t+65)*y := by nlinarith
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    linarith only [h2, Nat.mul_le_mul_left u ha]
  nlinarith only [Nat.mul_le_mul_left t hn, Nat.mul_le_mul_right (x*y) hk]

set_option maxHeartbeats 800000 in
theorem area_split {M x y k l r s t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y)
    (hk : t*(t+65) ≤ 966*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y := by
  let z := x+y+t
  have hp : 0 < z := by unfold z; omega
  have h1 := Nat.mul_le_mul_right (y*z) hl
  have h2 := Nat.mul_le_mul_right (x*z) hr
  have h3 := Nat.mul_le_mul_right (x*y) hs
  have h4 := Nat.mul_le_mul_right (M+z^2) (enough_middle hx hy hk)
  have h5 := Nat.zero_le (t*z*(x*y+z*t))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold z at *
  linarith only [h1,h2,h3,h4,h5]

theorem area_top {M k l s t : ℕ} (hk : t*(t+42) ≤ 966*k)
    (hl : M ≤ (23+(42+t))^2+5*l*23*(42+t))
    (hs : k*(M+(42+t)^2) ≤ 5*s*(42+t)^2) : M ≤ 4830*(l+s+1) := by
  let z := 42+t
  have he : z*z ≤ 42*z+966*k := by unfold z; nlinarith
  have hf : (23+z)^2 ≤ 23*z*(5+k) := by
    have hn : k*966 ≤ k*23*z := Nat.mul_le_mul_left k (show 966 ≤ 23*z by unfold z; omega) |>.trans_eq (by ring)
    unfold z at *
    nlinarith
  have hg := Nat.mul_le_mul_left M he
  have hh := Nat.mul_le_mul_left z hl
  have hi := Nat.mul_le_mul_left z hf
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < z by unfold z; omega) 2)
  unfold z at *
  linarith only [hg,hh,hi,hs]

end ZeroSpacing.Fine


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

def eligible (E : Finset ℕ) (b x i : ℕ) :=
  i ∈ E ∧ 20^x*(21^23*X b) ≤ 21^x*(20^23*g i)

theorem eligible.coarse {E : Finset ℕ} {b x i : ℕ} (he : eligible E b x i) :
    weightAt E b (4*X b) i := by
  have hp : 0 < 20^x*(21^23*X b) := by unfold X; positivity
  have hg : 0 < g i := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (hp.trans_le he.2))
  exact ⟨he.1,(Nat.lt_two_pow_self (n:=4*X b)).le.trans (Nat.le_mul_of_pos_right _ hg)⟩

theorem ratio_mono {D P d N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hd : d ≤ N) :
    2*21^d*D ≤ 20^d*P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 20^k by positivity)
  calc
    _ ≤ 2*21^d*D*21^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2*21^(d+k)*D := by rw [pow_add]; ring
    _ ≤ _ := hc
    _ = _ := by rw [pow_add]; ring

theorem ratio_small {D P N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hn : 160 ≤ N) :
    1000*D ≤ P := by
  have hu := ratio_mono hc hn
  have hd : 1000*20^160 ≤ 2*21^160 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20^160 by positivity)
  rw [← mul_assoc,mul_comm _ 1000]
  exact (Nat.mul_le_mul_right D hd).trans hu

set_option maxHeartbeats 800000 in
theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P)
    (hs : (20^d*21^46)*P^2 ≤ (21^d*20^46)*((P+D)*(D+S))) :
    2783*(20^d*(21^23*P)) < 966*21^d * (20^23*S) := by
  have hd := ratio_mono hc hnd
  have hu := ratio_small hc hN
  have hf : 1000*(P+D) ≤ 1001*P := by omega
  have hv := Nat.mul_le_mul_left (21^d*20^46) (Nat.mul_le_mul_right (D+S) hf)
  have hh : 1000*(20^d*21^46)*P ≤ 1001*(21^d*20^46)*(D+S) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [hs,hv]
  have hpos : 0 < 20^d*P := by positivity
  linarith only [hd,hh,hpos]

theorem full_mass {P D S N : ℕ} (hp : 0 < P) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P) (hs : P ≤ D+S) :
    2342*(20^42*(21^23*P)) < 966*21^42 * (20^23*S) := by
  have hu := ratio_small hc hN
  linarith only [hu,hs,hp]

end ZeroSpacing.Fine

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_inside {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (_hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hxy : x+y ≤ N)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    Fine.estimate 65 60 0 * (20^(x+y)*(21^23*X b)) <
    966*21^(x+y) * ∑ w ∈ bucket E (i+1) j, 20^23*g w := by
  let D := expense E b n
  let S := ∑ w ∈ bucket E (i+1) j, g w
  let r := if i = b then X b else g i
  have hb := h.bucket_grow E (u:=i+1) (by omega) ij hi.le
  have hk := mono_kept E b hi.le
  have hm : r*g j ≤ (X b+D)*(D+S) := by
    unfold r
    split
    · rename_i he
      subst i
      have h0 : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
      have := (h.hstep ij hi).2
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      unfold S D expense
      omega
    · have hu : b < i := by omega
      have := (h.hstep hu (ij.trans hi)).1
      apply (h.separation hu ij hi).trans
      apply Nat.mul_le_mul
      · unfold D expense X; omega
      · unfold D S expense; omega
  have hv : 20^x*(21^23*X b) ≤ 21^x*(20^23*r) := by
    unfold r
    split
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [pow_add,pow_add]
      have ha := Nat.mul_le_mul_left (20^23*21^23*X b) (Nat.pow_le_pow_left (by decide : 20 ≤ 21) k)
      linarith only [ha]
    · exact (hi'.resolve_left (by assumption)).2
  rw [Fine.estimate_middle,← mul_sum]
  apply Fine.bound_mass (by unfold X; omega) hxy hN hc
  calc
    _ = (20^x*(21^23*X b))*(20^y*(21^23*X b)) := by rw [pow_add]; ring
    _ ≤ (21^x*(20^23*r))*(21^y*(20^23*g j)) := Nat.mul_le_mul hv hj.2
    _ = (21^(x+y)*20^46)*(r*g j) := by rw [pow_add]; ring
    _ ≤ (21^(x+y)*20^46)*((X b+D)*(D+S)) := Nat.mul_le_mul_left _ hm

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_inner_square {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hnd : N ≤ x+y
    · exact le_trans (Nat.pow_le_pow_left hnd 2) (Nat.le_add_right _ _)
    obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count (h.fine_inside hc hN hx hy lo ij hi (by omega) hi' hj)
    let z := x+y+t
    have hz : 42 ≤ z := by unfold z; omega
    let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (i+1) j)
    have hs (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ Fine.eligible E b z u := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hu
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
      exact ⟨h1,h2,h3,hg⟩
    have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
        N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
      intro u hu v hv huv
      obtain ⟨h1,h2,h3⟩ := hs u hu
      obtain ⟨h4,h5,h6⟩ := hs v hv
      exact ih (v-u) (by omega) (by omega) hz (by omega) huv (h5.trans hi) (Or.inr h3) h6 rfl
    obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    have hl := ih (u-i) (by omega) hx hz lo h1 (h2.trans hi) hi' h3 rfl
    have hr := ih (j-v) (by omega) (by omega) hy (by omega) h5 hi (Or.inr h6) hj rfl
    rw [between_split h1 huv h5 h6.coarse]
    exact Fine.area_split hx hy ht hl hr hd

theorem fine_square_cost {E : Finset ℕ} {N : ℕ} (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N) :
    N^2 ≤ 4830*(E.card+1) := by
  have hm : Fine.estimate 42 60 0 * (20^42*(21^23*X b)) <
      966*21^42 * ∑ w ∈ bucket E (b+1) n, 20^23*g w := by
    rw [Fine.estimate_root,← mul_sum]
    exact Fine.full_mass (by unfold X; omega) hN hc (h.bucket_total E)
  obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count hm
  let z := 42+t
  have hz : 42 ≤ z := by unfold z; omega
  let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (b+1) n)
  have hs (u : ℕ) (hu : u ∈ S) : b < u ∧ u < n ∧ Fine.eligible E b z u := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hu
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
      N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
    intro u hu v hv huv
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    exact h.fine_inner_square hc hN (by omega) hz h1.le huv h5 (Or.inr h3) h6
  obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
  obtain ⟨h1,h2,h3⟩ := hs u hu
  have hl := h.fine_inner_square hc hN (le_refl 23) hz le_rfl h1 h2 (Or.inl rfl) h3
  have hp := Fine.area_top ht hl hd
  have := mono_ignored E huv
  have : ignored E v ≤ E.card := card_filter_le _ _
  unfold betweenCount at hp
  omega

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def overRoot (b t : ℕ) := (Ico (b+1) t).filter fun i => B b < g i

theorem root_card {b t : ℕ} (ht : b < t) : (overRoot b t).card = G b t := by
  induction t, ht using Nat.le_induction with
  | base => simp [overRoot,G]
  | succ t ht ih =>
    have hm := mono_L b (show b+1 ≤ t from ht)
    by_cases hg : B b < g t
    · have he : overRoot b (t+1) = insert t (overRoot b t) := by
        ext i
        by_cases hi : i=t
        · subst i; simp [overRoot,ht,hg]
        · simp [overRoot,hi,show i < t+1 ↔ i < t by omega]
      rw [he,card_insert_of_notMem (by simp [overRoot]),ih,G,G,L.eq_2 b t,if_pos hg]
      omega
    · have he : overRoot b (t+1) = overRoot b t := by
        ext i
        by_cases hi : i=t
        · subst i; simp [overRoot,hg]
        · simp [overRoot,show i < t+1 ↔ i < t by omega]
      rw [he,ih,G,G,L.eq_2 b t,if_neg hg,add_zero]

theorem root_kept {b t n : ℕ} (ht : b < t) (hn : t ≤ n) :
    kept (overRoot b n) b t ≤ K b t * B b := by
  induction t, ht using Nat.le_induction with
  | base => simp [kept,K]
  | succ t ht ih =>
    specialize ih (by omega)
    have hj := jmono (show b+1 ≤ t from ht)
    rw [next_kept _ ht]
    unfold K at *
    rw [J.eq_2 t]
    by_cases hg : 1 < g t
    · rw [if_pos hg,show J t+1-J (b+1)=J t-J (b+1)+1 by omega, Nat.add_mul, one_mul]
      apply Nat.add_le_add ih
      split
      · rename_i h
        by_contra! hv
        exact h.2 (mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hn⟩,hv⟩)
      · omega
    · rw [if_neg hg,if_neg (fun h => hg h.1),add_zero,add_zero]
      exact ih

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 4830*(E.card+1) := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.fine_square_cost _ hN
  suffices (2*21^N*expense E b n)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

theorem fine_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*(G b n+1) := by
  rw [← root_card h.lt]
  apply h.fine_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  unfold expense
  linarith only [h1,h2,h3,Nat.mul_le_mul_right (B b) hk]

theorem fine_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*((exceptional b n).card+1) := by
  apply h.fine_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (k+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (kept_threshold h.lt (le_refl n)).trans (Nat.mul_le_mul hk h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < k+1 by omega)]

theorem jumps387 (hc : ¬(X n).Prime) : 387 ≤ K b n := by
  by_contra! hk
  have := h.fine_heavy hc (show K b n ≤ 386 by omega) (by decide : 160 ≤ 1368)
    (by decide +kernel)
  have := (counts_le h.lt).1
  omega


theorem above376 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 376 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1348) (by decide +kernel)
  omega

theorem incomparable327 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    327 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 1257) (by decide +kernel)
  omega

theorem above301 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 301 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1207) (by decide +kernel)
  omega

theorem incomparable196 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    196 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 974) (by decide +kernel)
  omega

theorem above234 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : 234 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1065) (by decide +kernel)
  omega

theorem incomparable98 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    98 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 691) (by decide +kernel)
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_thin {N k j w : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j)
    (hj : j ≤ 2^k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((14+2*w*k)*(j+1)))^2 ≤ (20^N)^2*X N₂)
    (hw : thin b n w) : N^2 ≤ 4830*(w+1) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw.large 1))
  apply h.fine_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (j+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (hw.mass h.lt (hk.trans hj)).trans (Nat.mul_le_mul_left _ h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < j+1 by omega)]

theorem width177 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : ¬ thin b n 176 := by
  intro hw
  have := h.fine_thin hc hk (by decide : 10^9 ≤ 2^30) (by decide : 160 ≤ 926)
    (by decide +kernel) hw
  omega

theorem width237 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : ¬ thin b n 236 := by
  intro hw
  have := h.fine_thin hc hk (by decide : 10^6 ≤ 2^20) (by decide : 160 ≤ 1070)
    (by decide +kernel) hw
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem refined_base (r : ℕ) : 21^(70*(r+1)) ≤ 20^(70*(r+1))*2^(5*(r+1)) := by
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) _

theorem log_from_power {p d : ℕ} (hp : 0 < p) (hh : p < 2^d) : Nat.log 2 p < d := by
  by_contra! hn
  exact not_lt_of_ge (Nat.pow_le_of_le_log hp.ne' hn) hh

theorem sqrt_envelope (t : ℕ) :
    20+11*t ≤ 2^(2*t.sqrt+6) := by
  have hs : t < (t.sqrt+1)*(t.sqrt+1) := Nat.lt_succ_sqrt t
  have hu := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=t.sqrt)) (Nat.lt_two_pow_self (n:=t.sqrt))
  rw [pow_add,two_mul,pow_add]
  nlinarith only [hs,hu,Nat.one_le_pow t.sqrt 2 (by decide),Nat.zero_le t]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem precise_drop (E : Finset ℕ) :
    X b < 2^(5*(max E.card.sqrt 2+1)+1) * expense E b n := by
  let r := max E.card.sqrt 2
  have hr : E.card.sqrt ≤ r := le_max_left _ _
  have hr2 : 2 ≤ r := le_max_right _ _
  have hs : E.card < (E.card.sqrt+1)*(E.card.sqrt+1) := Nat.lt_succ_sqrt _
  by_contra! hh
  have h1 : 2*21^(70*(r+1))*expense E b n ≤ 20^(70*(r+1))*X b := by
    calc
      _ ≤ 2*(20^(70*(r+1))*2^(5*(r+1)))*expense E b n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (refined_base r))
      _ = 20^(70*(r+1))*(2^(5*(r+1)+1)*expense E b n) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  have h2 := h.fine_square_cost h1 (by omega)
  nlinarith only [hs,h2,Nat.mul_le_mul (Nat.succ_le_succ hr) (Nat.succ_le_succ hr)]

theorem precise_time :
    Nat.log 2 (X b) < 7*max (T b n).sqrt 2 + 12 := by
  let E := Ico (b+1) n
  have he : E.card = T b n := Nat.card_Ico _ _
  have hh : kept E b n = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun h => h.2 hi)
  have hv := h.precise_drop E
  rw [expense,hh,add_zero,he] at hv
  apply log_from_power (by unfold X; omega)
  apply hv.trans_le
  apply (Nat.mul_le_mul_left _ (sqrt_envelope (T b n))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem precise_large (hc : ¬(X n).Prime) :
    X b < 2^(10*max (G b n).sqrt 2+24)*(K b n+1)^2 := by
  let r := max (G b n).sqrt 2
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have hs : B b^2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X; omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  have hd : expense (overRoot b n) b n ≤ 12*(K b n+1)*B b := by
    unfold expense
    linarith only [h1,h2,h3]
  have hv := h.precise_drop (overRoot b n)
  rw [root_card h.lt] at hv
  have hp : 0 < X b := by unfold X; omega
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ < (2^(5*(r+1)+1)*(12*(K b n+1)*B b))^2 :=
      Nat.pow_lt_pow_left (hv.trans_le (Nat.mul_le_mul_left _ hd)) (by decide)
    _ = 2^((5*(r+1)+1)*2)*(K b n+1)^2*(12^2*(B b)^2) := by rw [pow_mul]; ring
    _ ≤ 2^((5*(r+1)+1)*2)*(K b n+1)^2*(12^2*(12*X b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ ≤ 2^(10*r+24)*(K b n+1)^2*X b := by
      rw [show 10*r+24 = (5*(r+1)+1)*2+12 by omega,pow_add]
      nlinarith only [Nat.zero_le (2^((5*(r+1)+1)*2)*(K b n+1)^2*X b)]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem square_le_exp {u : ℕ} (hu : 6 ≤ u) : (u+1)^2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 2 u]; nlinarith

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem log_lower (hc : ¬(X n).Prime) : 222 ≤ Nat.log 2 (X b) := by
  have hx : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by unfold X; omega)).mpr
    ((show 2^222 ≤ X N₂ by decide +kernel).trans hx)

theorem count_log (hc : ¬(X n).Prime) :
    (Nat.log 2 (X b))^2 < 196*K b n := by
  have hmin := h.log_lower hc
  have hs : 19 ≤ (K b n).sqrt := Nat.le_sqrt.mpr (by have := h.jumps387 hc; omega)
  have hk : K b n+1 ≤ 2^(K b n).sqrt := by
    apply le_trans _ (square_le_exp (by omega))
    rw [sq]
    exact Nat.lt_succ_sqrt _
  have hr : max (G b n).sqrt 2 ≤ (K b n).sqrt := max_le (Nat.sqrt_le_sqrt (counts_le h.lt).1)
    (by omega)
  have h1 := (h.precise_large hc).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))
  rw [← pow_mul,← pow_add] at h1
  have h2 := log_from_power (by unfold X; omega) h1
  have h3 : Nat.log 2 (X b) < 14*(K b n).sqrt := by omega
  have h4 := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
  rw [mul_pow,sq (K b n).sqrt] at h4
  exact h4.trans_le (Nat.mul_le_mul_left 196 (Nat.sqrt_le _))

theorem large_log (hc : ¬(X n).Prime) (hk : (K b n)^4 ≤ X b) :
    (Nat.log 2 (X b))^2 < 729*G b n := by
  have hl := h.log_lower hc
  have hp : 0 < X b := by unfold X; omega
  have hmin : 1 ≤ K b n := by have := h.jumps387 hc; omega
  have h1 : (K b n+1)^4 ≤ 16*X b := by
    calc
      _ ≤ (2*K b n)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*(K b n)^4 := by rw [mul_pow]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  have h2 := Nat.pow_lt_pow_left (h.precise_large hc) (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul] at h2
  have he : (X b)^2 < 2^(10*max (G b n).sqrt 2*2+52)*X b := by
    apply h2.trans_le
    rw [show 10*max (G b n).sqrt 2*2+52=(10*max (G b n).sqrt 2+24)*2+4 by omega,
      pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ h1
  rw [sq] at he
  have h3 := log_from_power hp (Nat.lt_of_mul_lt_mul_right he)
  have hv : Nat.log 2 (X b) < 27*(G b n).sqrt := by omega
  have h4 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  rw [mul_pow,sq (G b n).sqrt] at h4
  exact h4.trans_le (Nat.mul_le_mul_left 729 (Nat.sqrt_le _))

end Cycle

theorem of_fine_growth (hf : ∀ b n, Restrictions b n →
    196*K b n ≤ (Nat.log 2 (X b))^2 ∨
    ((K b n)^4 ≤ X b ∧ 729*G b n ≤ (Nat.log 2 (X b))^2)) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  rcases hf b n hr with h|⟨hk,hg⟩
  · exact not_lt_of_ge h (hr.chain.count_log hc)
  · exact not_lt_of_ge hg (hr.chain.large_log hc hk)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

namespace Prior
variable {c v s d : ℕ} (h : Prior c v s d)
include h

theorem prime_to_ten (hc : c.Coprime 10) : s.Coprime 10 := by
  apply Nat.Coprime.of_dvd_left h.divisor
  have hr := h.room
  rw [show c = c-10+10 by omega, Nat.coprime_add_self_left] at hc
  exact hc

omit h in
theorem next_coprime (hc : c.Coprime 10) : (c+10*(s-1)).Coprime 10 := by
  rw [Nat.coprime_add_mul_left_left]
  exact hc

theorem project {k m z : ℕ} (he : (k+10*m)*v = m*c+z) :
    s ∣ z+(k+10*m)*d+10*m ∧
    (k+10*m)*(v+d+s) = m*(c+10*(s-1)) + (z+(k+10*m)*d+10*m+k*s) := by
  have hr := h.room
  have hn := h.nontriv
  constructor
  · have hv := dvd_mul_of_dvd_right h.val (k+10*m)
    have hx := dvd_mul_of_dvd_right h.divisor m
    rw [show (k+10*m)*(v+d) = m*(c-10)+(z+(k+10*m)*d+10*m) by
      rw [Nat.mul_sub_left_distrib]
      have hh : m*10 ≤ m*c := Nat.mul_le_mul_left m (by omega)
      linarith only [he, Nat.sub_add_cancel hh]] at hv
    exact (Nat.dvd_add_iff_right hx).mpr hv
  · have hh : m*1 ≤ m*s := Nat.mul_le_mul_left m (by omega)
    have hs : m*(s-1)+m=m*s := by rw [Nat.mul_sub_left_distrib]; simpa using Nat.sub_add_cancel hh
    linarith only [he,hs]

theorem mod_three (hc : 3 ∣ c) :
    d+v%3 < 3 ∧ (s%3 = 2 ∨ (s%3 = 1 ∧ d+v%3 < 2 ∧
      (v+d+s)%3 = d+v%3+1 ∧ 3 ∣ c+10*(s-1))) := by
  have h1 := h.clear_run 3 (by decide) hc
  have h2 : ¬3 ∣ s := by
    intro hs
    have := hs.trans h.divisor
    have := h.room
    omega
  refine ⟨h1,?_⟩
  by_cases hs : s%3=2
  · exact Or.inl hs
  have hv : s%3=1 := by omega
  have hm : 3 ∣ c+10*(s-1) := by omega
  have h3 : ¬3 ∣ v+d+s := by
    intro hh
    exact h2 (h.exact_gcd ▸ Nat.dvd_gcd hh hm)
  exact Or.inr ⟨hv,by omega,by omega,hm⟩

end Prior


def CleanThree (n : ℕ) := ∀ s, s ∣ n → s.Coprime 10 → s%3 = 1

theorem CleanThree.of_pow {n a : ℕ} (h : n ∣ 10^a) : CleanThree n := by
  intro s hs hc
  rw [(hc.pow_right a).eq_one_of_dvd (hs.trans h)]

theorem CleanThree.of_prime {n : ℕ} (hp : n.Prime) (hn : n%3=1) : CleanThree n := by
  intro s hs _
  rcases (Nat.dvd_prime hp).mp hs with rfl|rfl
  · decide
  · exact hn

theorem CleanThree.mul {a b : ℕ} (ha : CleanThree a) (hb : CleanThree b) :
    CleanThree (a*b) := by
  intro s hs hc
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hs
  rw [Nat.mul_mod,ha x hx (hc.of_dvd_left (dvd_mul_right x y)),
    hb y hy (hc.of_dvd_left (dvd_mul_left y x))]

structure BlockedSlope (k m : ℕ) : Prop where
  smooth : ∃ e : ℕ, m ∣ 10^e
  mod3 : 3 ∣ k+10*m
  prime : (k+20*m).Prime
  residue : (k+20*m)%3=1
  even_case : CleanThree (k+15*m)
  odd_case : CleanThree (k*(k+20*m+1)+30*m)

theorem BlockedSlope.forbid {k m c v : ℕ} (h : BlockedSlope k m) (hc : c.Coprime 10)
    (hm : 3 ∣ c) (he : (k+10*m)*v = m*c) : ¬ Trace c v 2 := by
  rw [Trace]
  rintro ⟨s,d,hp,ht⟩
  obtain ⟨hs,he'⟩ := hp.project (k:=k) (m:=m) (z:=0) (by simpa using he)
  obtain ⟨hd,h3⟩ := hp.mod_three hm
  have hn := hp.nontriv
  have hcop := hp.prime_to_ten hc
  have hd2 : d < 3 := by omega
  interval_cases d
  · simp only [mul_zero,zero_add] at hs
    obtain ⟨e,he⟩ := h.smooth
    have hv := (hcop.pow_right (e+1)).eq_one_of_dvd (hs.trans (by
      rw [pow_succ']; exact mul_dvd_mul_left _ he))
    omega
  · rw [show 0+(k+10*m)*1+10*m=k+20*m by ring] at hs he'
    have hv := (Nat.dvd_prime h.prime).mp hs
    have hv' : s=k+20*m := by omega
    have hu := h.residue
    obtain ⟨_,_,hz,hh⟩ := h3.resolve_left (by omega)
    rw [Trace] at ht
    obtain ⟨t,e,hq,_⟩ := ht
    obtain ⟨he0,ht3⟩ := hq.mod_three hh
    have h2 : t%3 = 2 := ht3.resolve_right (by omega)
    have heq : e=0 := by omega
    subst e
    have hdv := (hq.project he').1
    rw [show k+20*m+k*s+(k+10*m)*0+10*m=k*(k+20*m+1)+30*m by rw [hv'];ring] at hdv
    have := h.odd_case t hdv (hq.prime_to_ten (Prior.next_coprime hc))
    omega
  · rw [show 0+(k+10*m)*2+10*m=2*(k+15*m) by ring] at hs
    have ht2 : CleanThree 2 := CleanThree.of_pow (a:=1) (by decide)
    have := (ht2.mul h.even_case) s hs hcop
    omega

theorem Cycle.no_slope {b n i k m : ℕ} (h : Cycle b n) (hi : b < i) (hin : i ≤ n)
    (hj : 2 ≤ K b i) (hs : BlockedSlope k m) {r : ℕ} (hk : X i = k*r) (hm : a i = m*r) :
    False := by
  have he : C i = (k+10*m)*r := by rw [C,hk,hm]; ring
  have hc : (C i).Coprime 10 := by rw [C,Nat.coprime_add_mul_left_left,X,add_comm,
    Nat.coprime_add_mul_left_left]; decide
  apply hs.forbid hc _ _ (h.has_trace hi hin hj)
  · rw [he]; exact dvd_mul_of_dvd_left hs.mod3 _
  · rw [he,hm]; ring

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem slope17_1 : BlockedSlope 17 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_pow (a:=1) (n:=2) (by decide)))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide)))))⟩

theorem slope41_1 : BlockedSlope 41 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=7) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=643) (by norm_num) (by decide))))⟩

theorem slope59_1 : BlockedSlope 59 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=37) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))))⟩

theorem slope119_1 : BlockedSlope 119 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=67) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=1669) (by norm_num) (by decide))))⟩

theorem slope137_1 : BlockedSlope 137 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=5419) (by norm_num) (by decide))))⟩

theorem slope179_1 : BlockedSlope 179 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=97) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=3583) (by norm_num) (by decide))))⟩

theorem slope209_1 : BlockedSlope 209 1 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=7) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=37) (by norm_num) (by decide)))))))⟩

theorem slope41_25 : BlockedSlope 41 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=5743) (by norm_num) (by decide))))⟩

theorem slope161_25 : BlockedSlope 161 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=67) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=26833) (by norm_num) (by decide))))⟩

theorem slope233_25 : BlockedSlope 233 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=19) (by norm_num) (by decide))))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=42943) (by norm_num) (by decide))))⟩

theorem slope239_25 : BlockedSlope 239 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=307) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=17761) (by norm_num) (by decide))))⟩

theorem slope257_25 : BlockedSlope 257 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=79) (by norm_num) (by decide))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=48889) (by norm_num) (by decide))))⟩

theorem slope353_25 : BlockedSlope 353 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_prime (n:=7) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=13) (by norm_num) (by decide)))))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=75553) (by norm_num) (by decide))))⟩

theorem slope359_25 : BlockedSlope 359 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=367) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul (CleanThree.of_prime (n:=30949) (by norm_num) (by decide))))⟩

theorem slope419_25 : BlockedSlope 419 25 :=
  ⟨⟨2,by decide⟩,by decide,by decide +kernel,by decide,
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul (CleanThree.of_prime (n:=397) (by norm_num) (by decide))),
    ((CleanThree.of_pow (a:=1) (n:=2) (by decide)).mul ((CleanThree.of_pow (a:=1) (n:=5) (by decide)).mul ((CleanThree.of_prime (n:=13) (by norm_num) (by decide)).mul (CleanThree.of_prime (n:=2971) (by norm_num) (by decide)))))⟩

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Seven

def param (j : ℕ) := 858517660*j+26142769
def output (j : ℕ) := 51*param j+10

theorem small {j w s d : ℕ} (hw : 3 ≤ w) (hw' : w ≤ 9)
    (hs : Prior (output j+20) w s d) : False := by
  have hd := hs.clear_run 3 (by decide) (by unfold output; omega)
  have hv := hs.val
  have hm := hs.divisor
  have h1 := hs.nontriv
  have h2 : s ≤ 11 := (Nat.le_of_dvd (by omega) hv).trans (by omega)
  unfold output param at hm
  interval_cases s <;> omega

theorem middle {j s d : ℕ} (hs : Prior (output j+160) 17 s d) : False := by
  have hd := hs.clear_run 11 (by decide) (by unfold output param; omega)
  have hv := hs.val
  have hm := hs.divisor
  have h1 := hs.nontriv
  have h2 : s ≤ 21 := (Nat.le_of_dvd (by omega) hv).trans (by omega)
  unfold output param at hm
  interval_cases s <;> omega

theorem forced {p c r s d : ℕ} (hc : c.Coprime 10) (hr : r ∣ c)
    (hp : 1 < p) (hd : p ∣ c) (hm : r%p+1=p) (hs : Prior c r s d) : False := by
  have := hs.clear_run p hp hd
  have he : d=0 := by omega
  subst d
  have h1 : s ∣ c := hs.val.trans hr
  have h2 := Nat.dvd_sub h1 hs.divisor
  rw [show c-(c-10)=10 by have := hs.room; omega] at h2
  exact hs.nontriv.ne ((hs.prime_to_ten hc).eq_one_of_dvd h2).symm



theorem six_cases {j r u : ℕ} (hp : (param j).Prime) (hr : Prior (output j) 0 r u) :
    r=3 ∨ r=17 ∨ r=51 ∨ r=param j ∨ r=3*param j ∨ r=17*param j := by
  have hd := hr.divisor
  rw [output,Nat.add_sub_cancel] at hd
  have hn := hr.nontriv
  have hu : r < 51*param j := by have := hr.room; unfold output at *; omega
  obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
  have hh : x=1 ∨ x=3 ∨ x=17 ∨ x=51 := by
    obtain ⟨a,b,ha,hb,hx⟩ := Nat.dvd_mul.mp (show x ∣ 3*17 from hx)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hb with rfl|rfl <;> omega
  rcases hh with rfl|rfl|rfl|rfl <;> rcases (Nat.dvd_prime hp).mp hy with h|h <;>
    rw [h] at he <;> omega

theorem no_three (j : ℕ) (hp : (param j).Prime) : ¬Trace (output j) 0 3 := by
  rw [Trace]
  rintro ⟨r,u,hr,ht⟩
  have hu := hr.clear_run 7 (by decide) (by unfold output param; omega)
  have hd : r ∣ u := by simpa using hr.val
  by_cases hr3 : r=3
  · subst r
    rw [Trace] at ht
    obtain ⟨s,d,hs,_⟩ := ht
    exact small (by omega) (by omega) hs
  have hrr := (six_cases hp hr).resolve_left hr3
  have hr6 : 6 < r := by unfold param at hrr; omega
  have hu0 : u=0 := by
    by_contra! hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
    omega
  subst u
  rw [zero_add,zero_add] at ht
  have hc : (output j+10*(r-1)).Coprime 10 := by
    rw [Nat.coprime_add_mul_left_left]
    unfold output param
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    rw [show (51*(858517660*j+26142769)+10)%10=9 by omega]
    decide
  have hrc : r ∣ output j+10*(r-1) := by
    have := hr.nontriv
    rw [show output j+10*(r-1)=(output j-10)+10*r by unfold output; omega]
    exact dvd_add hr.divisor (dvd_mul_left _ _)
  by_cases hb : r=3*param j
  · refine slope17_1.forbid hc ?_ ?_ ht
    · unfold output; omega
    · unfold output; omega
  rw [Trace] at ht
  obtain ⟨s,d,hs,_⟩ := ht
  rcases hrr with h|h|h|h|h
  · subst r
    exact middle hs
  · exact forced hc hrc (by decide : 1 < 13) (by unfold output param; omega)
      (by omega) hs
  · exact forced hc hrc (by decide : 1 < 61) (by unfold output param at *; omega)
      (by unfold param at h; omega) hs
  · contradiction
  · exact forced hc hrc (by decide : 1 < 13) (by unfold output param at *; omega)
      (by unfold param at h; omega) hs


theorem excluded {j n : ℕ} (hp : (param j).Prime) (he : X n = output j) : a n ≠ 0 := by
  have hn : 1 ≤ n := by unfold X output param at *; omega
  have hc : ¬(X n).Prime := by
    intro h
    have h7 : 7 ∣ X n := by rw [he]; unfold output param; omega
    have hlt : 7 < X n := by unfold X; omega
    exact hlt.ne (((Nat.dvd_prime h).mp h7).resolve_left (by decide))
  intro hz
  obtain ⟨b,_,h,_⟩ := tail_necessary hn hz hc
  apply no_three j hp
  rw [← he]
  exact h.zero_trace (by have := h.jumps387 hc; omega)

theorem arbitrarily_large (N : ℕ) :
    ∃ n > N, n%2 = 0 ∧ 7 ∣ X n ∧ X n%3=1 ∧
      (∃ p : ℕ, p.Prime ∧ X (n-1)=51*p) ∧ a n ≠ 0 := by
  obtain ⟨p,hp,hpr,hq⟩ := Nat.forall_exists_prime_gt_and_modEq (10*N+10)
    (by decide : 858517660 ≠ 0)
    (by decide +kernel : Nat.Coprime 26142769 858517660)
  let j := p / 858517660
  have hparam : p = param j := by unfold Nat.ModEq at hq; unfold param j; omega
  let n := (51*p+1)/10
  have he : X n = output j := by unfold X n output; unfold param at *; omega
  have hh := excluded (hparam ▸ hpr : (param j).Prime) he
  refine ⟨n,?_,?_,?_,?_,⟨p,hpr,?_⟩,hh⟩ <;> unfold n X output param at * <;> omega

end ZeroSpacing.Seven

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bitSum (b n : ℕ) := ∑ i ∈ events b n, Nat.log 2 (g i)
def volume (b n : ℕ) := ∏ i ∈ events b n, g i

theorem bit_floor {b n : ℕ} (ht : b < n) : K b n ≤ bitSum b n := by
  rw [← card_events ht]
  have hl (i : ℕ) (hi : i ∈ events b n) : 1 ≤ Nat.log 2 (g i) := by
    have hg := (mem_events.mp hi).2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using (show 2 ≤ g i from hg))
  simpa [bitSum] using sum_le_sum hl

theorem volume_lower (b n : ℕ) : 2^bitSum b n ≤ volume b n := by
  rw [bitSum,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun i hi =>
    Nat.pow_log_le_self 2 (by have := (mem_events.mp hi).2; omega))

theorem bit_root {b n h : ℕ} (ht : b < n) (hl : 8*h ≤ Nat.log 2 (X b)) :
    G b n*(4*h) ≤ bitSum b n := by
  have hb : 2^(4*h) ≤ B b := by
    apply Nat.le_sqrt.mpr
    rw [← sq,← pow_mul,show 4*h*2=8*h by omega]
    have := Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega) hl
    omega
  have hp : 1 ≤ B b := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hb
  have hs : overRoot b n ⊆ events b n := by
    intro i hi
    obtain ⟨hi',hg⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',hp.trans_lt hg⟩
  have hl' (i : ℕ) (hi : i ∈ overRoot b n) : 4*h ≤ Nat.log 2 (g i) := by
    have hg := (mem_filter.mp hi).2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (hb.trans hg.le)
  have hx := sum_le_sum hl'
  rw [sum_const,smul_eq_mul,root_card ht] at hx
  exact hx.trans (sum_le_sum_of_subset hs)

theorem cube_exp {h : ℕ} (hh : 27 ≤ h) : 2^12*(h+1)^3 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 2 h]
    have hv := Nat.mul_le_mul_left (h*h) hh
    have hx := Nat.mul_le_mul_left h hh
    nlinarith only [ih,hh,hv,hx]

theorem cube_fraction {h : ℕ} (hh : 27 ≤ h) : 25*(h+1)^3 < 36*h^3 := by
  have hv := Nat.mul_le_mul_left (h*h) hh
  have hx := Nat.mul_le_mul_left h hh
  nlinarith only [hh,hv,hx]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem cubic_weight (hc : ¬ (X n).Prime) : (Nat.log 2 (X b))^3 < 512*bitSum b n := by
  let L := Nat.log 2 (X b)
  let u := L/8
  have hl : 222 ≤ L := h.log_lower hc
  have hu : 27 ≤ u := by unfold u; omega
  have hu1 : 8*u ≤ L := by unfold u; omega
  have hu2 : L < 8*(u+1) := by unfold u; omega
  have hlp := Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega)
    (show 8*u ≤ Nat.log 2 (X b) from hu1)
  suffices (u+1)^3 ≤ bitSum b n by
    have hv := Nat.pow_lt_pow_left hu2 (by decide : 3 ≠ 0)
    rw [mul_pow] at hv
    exact hv.trans_le (Nat.mul_le_mul_left 512 this)
  by_contra! hw
  have hk : 2^12*(K b n+1) ≤ 2^u :=
    (Nat.mul_le_mul_left _ (show K b n+1 ≤ (u+1)^3 from (bit_floor h.lt).trans_lt hw)).trans
      (cube_exp hu)
  let r := max (G b n).sqrt 2
  have he : 2^(8*u+24) < 2^(10*r+24+2*u) := by
    calc
      _ = 2^(8*u)*2^24 := pow_add _ _ _
      _ < 2^(10*r+24)*(K b n+1)^2*2^24 :=
        Nat.mul_lt_mul_of_pos_right (hlp.trans_lt (h.precise_large hc)) (by decide)
      _ = 2^(10*r+24)*(2^12*(K b n+1))^2 := by rw [mul_pow]; ring
      _ ≤ 2^(10*r+24)*(2^u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
      _ = 2^(10*r+24+2*u) := by rw [← pow_mul,← pow_add]; congr 1; omega
  have hr : 8*u+24 < 10*r+24+2*u := lt_of_not_ge fun hh =>
    not_lt_of_ge (Nat.pow_le_pow_right (by decide) hh) he
  have hg : 3*u < 5*(G b n).sqrt := by unfold r at hr; omega
  have hg2 : 9*u^2 < 25*G b n := by
    have hv := Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow,sq (G b n).sqrt] at hv
    exact hv.trans_le (Nat.mul_le_mul_left 25 (Nat.sqrt_le _))
  have hm := Nat.mul_lt_mul_of_pos_right hg2 (show 0 < 4*u by omega)
  linarith only [hw,cube_fraction hu,hm,bit_root h.lt (h:=u) hu1]

end Cycle
end ZeroSpacing

open Finset OMA.S_oeis_a261310

namespace ZeroSpacing

theorem layers {b a : ℕ} (h : a ≤ b) :
    (∑ j ∈ range b, if j < a then 1 else 0) = a := by
  have he : ((range b).filter fun j => j < a) = range a := by
    ext j; simp; omega
  rw [← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

theorem count_layer (S : Finset ℕ) (f : ℕ → ℕ) (h e : ℕ) :
    (2*e+1)*(∑ i ∈ S, if h < f i then 1 else 0) ≤ e*(e+1) +
      ∑ i ∈ S, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0 := by
  let q := ∑ i ∈ S, if h < f i then 1 else 0
  have he : (∑ i ∈ S, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0) = q*q := by
    unfold q
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [lt_min_iff]
    split_ifs <;> simp_all
  rw [he]
  change (2*e+1)*q ≤ _
  rcases le_or_gt q e with hh|hh
  · nlinarith
  · nlinarith

theorem count_overlap (S : Finset ℕ) (f : ℕ → ℕ) (b e : ℕ) (hf : ∀ i ∈ S, f i ≤ b) :
    (2*e+1)*(∑ i ∈ S, f i) ≤ e*(e+1)*b +
      ∑ i ∈ S, ∑ j ∈ S, min (f i) (f j) := by
  have hs := sum_le_sum (s:=range b) (fun h _ => count_layer S f h e)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm b,sum_comm] at hs
  have h₁ : (∑ i ∈ S, ∑ h ∈ range b, if h < f i then 1 else 0) = ∑ i ∈ S, f i :=
    sum_congr rfl (fun i hi => layers (hf i hi))
  rw [h₁,sum_comm (s:=range b)] at hs
  have h₂ : (∑ i ∈ S, ∑ h ∈ range b, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0) =
      ∑ i ∈ S, ∑ j ∈ S, min (f i) (f j) := by
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => layers ((min_le_left _ _).trans (hf i hi)))
  rwa [h₂] at hs

theorem common_product {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ} (e : ℕ)
    (hm : M ≠ 0) (hf : ∀ i ∈ S, f i ∣ M) :
    (∏ i ∈ S, f i)^(2*e+1) ∣ M^(e*(e+1)) * ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
  have hp (i) (hi : i ∈ S) : f i ≠ 0 := by
    intro he
    have := hf i hi
    rw [he,zero_dvd_iff] at this
    contradiction
  have hg (i) (hi : i ∈ S) (j : ℕ) (_ : j ∈ S) : Nat.gcd (f i) (f j) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hp i hi))).ne'
  have h1 := prod_ne_zero_iff.mpr hp
  have h2 (i) (hi : i ∈ S) := prod_ne_zero_iff.mpr (hg i hi)
  have h3 := prod_ne_zero_iff.mpr h2
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ h1) (mul_ne_zero (pow_ne_zero _ hm) h3)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_pow,Nat.factorization_mul (pow_ne_zero _ hm) h3,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_prod_apply hp,Nat.factorization_prod_apply h2]
  apply le_trans (count_overlap S (fun i => (f i).factorization p) (M.factorization p) e
    (fun i hi => Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (hp i hi) hm).mpr (hf i hi)) p))
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  rw [Nat.factorization_prod_apply (hg i hi)]
  apply sum_le_sum
  intro j hj
  rw [Nat.factorization_gcd (hp i hi) (hp j hj)]
  exact le_rfl


theorem diagonal {S : Finset ℕ} {f : ℕ → ℕ} {e T : ℕ}
    (hs : S.card=2*e+1) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    (∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(2*e*(2*e+1)) * ∏ i ∈ S, f i := by
  have hj (i : ℕ) (hi : i ∈ S) : (∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(2*e)*f i := by
    rw [← prod_erase_mul S _ hi, Nat.gcd_self]
    apply Nat.mul_le_mul_right
    have hx := prod_le_prod' (s:=S.erase i) (fun j hj =>
      hg i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1))
    rwa [prod_const,card_erase_of_mem hi,hs,Nat.add_sub_cancel] at hx
  have hv := prod_le_prod' hj
  rwa [prod_mul_distrib,prod_const,hs,← pow_mul] at hv

theorem pack_common {S : Finset ℕ} {f : ℕ → ℕ} {M e T U : ℕ}
    (he : 0 < e) (hm : M ≠ 0) (hs : S.card=2*e+1)
    (hf : ∀ i ∈ S, f i ∣ M) (hu : ∀ i ∈ S, U ≤ f i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    U^(4*e+2) ≤ M^(e+1)*T^(4*e+2) := by
  let P := ∏ i ∈ S, f i
  have hp : 0 < P := prod_pos (fun i hi => Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
  have hprod : P^(2*e+1) ≤ M^(e*(e+1))*(T^(2*e*(2*e+1))*P) := by
    have h1 : 0 < ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
      apply prod_pos
      intro i hi
      apply prod_pos
      intro j _
      exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
    exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hm) _) h1)
      (common_product e hm hf)).trans (Nat.mul_le_mul_left _ (diagonal hs hg))
  have h1 : P^(2*e) ≤ M^(e*(e+1))*T^(2*e*(2*e+1)) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rwa [mul_assoc,← pow_succ]
  have h2 : U^(2*e+1) ≤ P := by
    have := prod_le_prod' hu
    rwa [prod_const,hs] at this
  have hv : (U^(4*e+2))^e ≤ (M^(e+1)*T^(4*e+2))^e := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show (4*e+2)*e=(2*e+1)*(2*e) by ring,pow_mul,mul_comm (e+1) e,
      mul_comm (2*e+1) (2*e)]
    exact (Nat.pow_le_pow_left h2 _).trans h1
  exact le_of_not_gt (fun hh => not_lt_of_ge hv (Nat.pow_lt_pow_left hh he.ne'))

theorem pack_jumps {b n e M U : ℕ} {S : Finset ℕ}
    (he : 0 < e) (hm : M ≠ 0) (hs : S.card=2*e+1) (hi : S ⊆ events b n)
    (hf : ∀ i ∈ S, g i ∣ M) (hu : ∀ i ∈ S, U ≤ g i) :
    U^(4*e+2) ≤ M^(e+1)*(T b n)^(4*e+2) := by
  apply pack_common he hm hs hf hu
  intro i h1 j h2 hn
  have := (mem_events.mp (hi h1)).1
  have := (mem_events.mp (hi h2)).1
  have hd := Nat.gcd_dvd_left (g i) (g j)
  have hd' := Nat.gcd_dvd_right (g i) (g j)
  unfold T
  rcases lt_or_gt_of_ne hn with h|h
  · have := spacing_dvd hd hd' h; omega
  · have := spacing_dvd hd' hd h; omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def outside (b n M R : ℕ) := (events b n).filter fun i => R*Nat.gcd (g i) M < g i

theorem shared_factor {b n M A R e : ℕ} {S : Finset ℕ}
    (he : 0 < e) (hm : M ≠ 0) (ha : M^(e+1) ≤ A^(4*e+2))
    (hi : S ⊆ events b n)
    (hs : ∀ i ∈ S, g i ≤ R*Nat.gcd (g i) M)
    (hu : ∀ i ∈ S, R*(A*T b n) < g i) : S.card ≤ 2*e := by
  by_contra! hn
  obtain ⟨F,hf,hcard⟩ := exists_subset_card_eq (show 2*e+1 ≤ S.card from hn)
  let f := fun i => Nat.gcd (g i) M
  have h1 (i) (hh : i ∈ F) : f i ∣ M := Nat.gcd_dvd_right _ _
  have h2 (i) (hh : i ∈ F) : A*T b n+1 ≤ f i :=
    Nat.lt_of_mul_lt_mul_left ((hu i (hf hh)).trans_le (hs i (hf hh)))
  have h3 (i) (hh : i ∈ F) (j) (hj : j ∈ F) (hne : i ≠ j) :
      Nat.gcd (f i) (f j) ≤ T b n := by
    have := (mem_events.mp (hi (hf hh))).1
    have := (mem_events.mp (hi (hf hj))).1
    have hd := (Nat.gcd_dvd_left (f i) (f j)).trans (Nat.gcd_dvd_left (g i) M)
    have hd' := (Nat.gcd_dvd_right (f i) (f j)).trans (Nat.gcd_dvd_left (g j) M)
    unfold T
    rcases lt_or_gt_of_ne hne with h|h
    · have := spacing_dvd hd hd' h; omega
    · have := spacing_dvd hd' hd h; omega
  have hv := (pack_common he hm hcard h1 h2 h3).trans
    (Nat.mul_le_mul_right ((T b n)^(4*e+2)) ha)
  rw [← mul_pow] at hv
  exact not_lt_of_ge hv (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))

theorem kept_cap {b n U : ℕ} {E : Finset ℕ} (ht : b < n)
    (hu : ∀ i ∈ events b n, i ∉ E → g i ≤ U) : kept E b n ≤ K b n * U := by
  have he : kept E b n = ∑ i ∈ events b n, if i ∉ E then g i else 0 := by
    simp only [kept,events,sum_filter,ite_and]
  have hm (i) (hi : i ∈ events b n) : (if i ∉ E then g i else 0) ≤ U := by
    split
    · exact hu i hi (by assumption)
    · omega
  rw [he]
  have := sum_le_sum hm
  rwa [sum_const,smul_eq_mul,card_events ht] at this

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem packed_bound {M A R e : ℕ} (hc : ¬(X n).Prime)
    (he : 0 < e) (hm : M ≠ 0) (ha : M^(e+1) ≤ A^(4*e+2)) :
    X b ≤ 2^((outside b n M R).card+2*e) *
      (10+22*B b+12*(K b n * (R*(A*T b n)))) := by
  let E := outside b n M R
  let S := (events b n).filter (fun i => i ∉ E ∧ R*(A*T b n) < g i)
  have hs : S.card ≤ 2*e := by
    apply shared_factor he hm ha (filter_subset _ _) _ (fun i hi => (mem_filter.mp hi).2.2)
    intro i hi
    obtain ⟨hi,hne,_⟩ := mem_filter.mp hi
    by_contra! hl
    exact hne (mem_filter.mpr ⟨hi,hl⟩)
  have hk : kept (E ∪ S) b n ≤ K b n*(R*(A*T b n)) := by
    apply kept_cap h.lt
    intro i hi hh
    by_contra! hl
    exact hh (mem_union_right _ (mem_filter.mpr
      ⟨hi,(fun he => hh (mem_union_left _ he)),hl⟩))
  apply (h.kept_necessary hc (E ∪ S)).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    ((card_union_le E S).trans (Nat.add_le_add_left hs _)))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem pack_exponent {M e k a : ℕ} (hc : ¬(X n).Prime) (he : 0 < e)
    (hm : M ≠ 0) (hk : K b n+1 ≤ 2^k) (r : ℕ) (ha : M^(e+1) ≤ (2^a)^(4*e+2)) :
    Nat.log 2 (X b) < 2*(outside b n M (2^r)).card+4*e+12+4*k+2*r+2*a := by
  let w := (outside b n M (2^r)).card
  let d := w+2*e+4+2*k+r+a
  have hb : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have hs : B b^2 ≤ 12*X b := by
    rw [sq]
    apply (Nat.sqrt_le _).trans
    have := h.pos
    unfold X; omega
  have ht : T b n ≤ 2^k*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have h1 : K b n*(2^r*(2^a*T b n)) ≤ 2^(2*k+r+a)*B b := by
    calc
      _ ≤ 2^k*(2^r*(2^a*(2^k*B b))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
      _ = _ := by rw [pow_add,pow_add,two_mul,pow_add]; ring
  have hv : 6 ≤ 2^(2*k+r+a) := by
    have := h.jumps387 hc
    exact le_trans (by omega : 6 ≤ 2^k) (Nat.pow_le_pow_right (by decide) (by omega))
  have hv' := Nat.mul_le_mul_right (B b) hv
  have h2 : X b ≤ 2^d*B b := by
    apply (h.packed_bound (R:=2^r) hc he hm ha).trans
    calc
      _ ≤ 2^(w+2*e)*(2^4*(2^(2*k+r+a)*B b)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by
        rw [show d=w+2*e+(4+(2*k+r+a)) by unfold d; omega,
          pow_add _ (w+2*e),pow_add _ 4]
        ring
  have hp : 0 < X b := by unfold X; omega
  apply log_from_power hp
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ ≤ (2^d*B b)^2 := Nat.pow_le_pow_left h2 _
    _ ≤ (2^d)^2*(12*X b) := by rw [mul_pow];exact Nat.mul_le_mul_left _ hs
    _ < (2^d)^2*(2^4*X b) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by decide) hp) (by positivity)
    _ = 2^(2*w+4*e+12+4*k+2*r+2*a)*X b := by
      rw [← pow_mul,← mul_assoc,← pow_add]
      congr 2
      unfold d
      omega

theorem pack_log {M e k : ℕ} (hc : ¬(X n).Prime) (he : 0 < e)
    (hm : M ≠ 0) (hk : K b n+1 ≤ 2^k) (r : ℕ) :
    (2*e+1)*Nat.log 2 (X b) < (e+1)*(Nat.log 2 M+1) +
      (2*e+1)*(2*(outside b n M (2^r)).card+4*e+14+4*k+2*r) := by
  let m := Nat.log 2 M
  let a := (m+1)*(e+1)/(4*e+2)+1
  have ha : M^(e+1) ≤ (2^a)^(4*e+2) := by
    apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le _).trans
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.lt_mul_div_succ _ (by omega : 0 < 4*e+2)).le.trans_eq (Nat.mul_comm _ _)
  have h1 := Nat.mul_lt_mul_of_pos_left (h.pack_exponent hc he hm hk r ha)
    (show 0 < 2*e+1 by omega)
  have h2 : a*(4*e+2) ≤ (m+1)*(e+1)+(4*e+2) := by
    unfold a; rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold m at *
  linarith only [h1,h2]


theorem common_lower {M : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ 1000)
    (hm : M ≠ 0) (hf : ∀ i ∈ events b n, g i ∣ M) : 2^50*X b < M := by
  have hx : outside b n M (2^0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    rw [Nat.gcd_eq_left (hf i hi),pow_zero,one_mul] at hl
    omega
  have hp := h.pack_log hc (by decide : 0 < 4) hm (by omega : K b n+1 ≤ 2^10) 0
  rw [hx,card_empty] at hp
  have hl := h.log_lower hc
  have hq : 50+(Nat.log 2 (X b)+1) ≤ Nat.log 2 M := by omega
  calc
    _ < 2^50*2^(Nat.log 2 (X b)+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    _ = 2^(50+(Nat.log 2 (X b)+1)) := (pow_add _ _ _).symm
    _ ≤ M := Nat.pow_le_of_le_log hm hq

theorem outside_lower {M : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ 1000)
    (hm : M ≠ 0) (hs : M ≤ X b) (r : ℕ) : 15 ≤ (outside b n M (2^r)).card + r := by
  have hp := h.pack_log hc (by decide : 0 < 4) hm (by omega : K b n+1 ≤ 2^10) r
  have hl := h.log_lower hc
  have hv := Nat.log_mono_right (b:=2) hs
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m c D U R d r t x : ℕ} {S : Finset ℕ} {l : List ℕ}

def offsets (c D m r t : ℕ) :=
  (range m).filter fun d => 0 < (hits c D r t d).card

theorem offset_congr (hp : place r t d x) : d % (r.gcd t) = 1 % (r.gcd t) := by
  obtain ⟨hx,h1,h2,h3,h4⟩ := hp
  have h5 := (Nat.gcd_dvd_left r t).trans h1
  have h6 := (Nat.gcd_dvd_right r t).trans h2
  have h7 := h4.of_dvd_left (Nat.gcd_dvd_left r t)
  by_cases hz : d=0
  · have hv := Nat.dvd_sub h5 h6
    rw [show x-(x+10*d-10)=10 by omega] at hv
    rw [h7.eq_one_of_dvd hv,hz]
  · have hv := Nat.dvd_sub h6 h5
    rw [show x+10*d-10-x=10*(d-1) by omega] at hv
    have hm := h7.dvd_of_dvd_mul_left hv
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mpr hm |>.symm

theorem offsets_card (hr : 0 < r) : (offsets c D m r t).card * r.gcd t ≤ m := by
  let h := r.gcd t
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hr
  by_cases he : h=1
  · rw [show r.gcd t=1 from he,mul_one]
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  let E := offsets c D m r t
  have key (d) (hd : d ∈ E) : d < m ∧ d%h = 1 ∧ d ≠ 1 := by
    obtain ⟨hm,hp⟩ := mem_filter.mp hd
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hv := (mem_filter.mp hx).2
    exact ⟨mem_range.mp hm,(offset_congr hv).trans (Nat.mod_eq_of_lt (by omega : 1 < h)),hv.2.2.2.1⟩
  by_cases hz : E.card = 0
  · change E.card*h ≤ _
    rw [hz,zero_mul]; omega
  have hl (i) (hi : i ∈ E) (j) (hj : j ∈ E) (hij : i < j) : i+h ≤ j := by
    have he : i ≡ j [MOD h] := (key i hi).2.1.trans (key j hj).2.1.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((Nat.modEq_iff_dvd' hij.le).mp he)
    omega
  obtain ⟨u,hu,v,hv,_,hgap⟩ :=
    spread id (show E.card-1<E.card by omega) hl
  obtain ⟨h1,h2,h3⟩ := key u hu
  have h4 := (key v hv).1
  have h5 : h ≤ u := by
    by_contra! hu
    rw [Nat.mod_eq_of_lt hu] at h2
    contradiction
  change E.card*h ≤ _
  simp only [id_eq] at hgap
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ E.card),add_mul,one_mul]
  omega

theorem hits_scale (c D r t d : ℕ) :
    ((hits c D r t d).card-1)*(r*t) ≤ 10*D*r.gcd t := by
  let E := hits c D r t d
  by_cases he : E.card = 0
  · change (E.card-1)*(r*t) ≤ _
    rw [he];simp
  obtain ⟨x,hx,y,hy,_,hz⟩ :=
    spread id (S:=E) (R:=r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => place_gap (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  simp only [id_eq] at hz
  have h4 : (E.card-1)*r.lcm t ≤ 10*D := by omega
  have hh := Nat.mul_le_mul_right (r.gcd t) h4
  rwa [mul_assoc,Nat.lcm_mul_gcd] at hh


theorem pay_offsets (m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (hits c D r t d).card*(2*t)) ≤ m*(2*U*R+20*D) := by
  let E := offsets c D m r t
  let H := fun d => (hits c D r t d).card
  have he : (∑ d ∈ range m, H d*(2*t)) = ∑ d ∈ E, H d*(2*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hne
    have : H i=0 := Nat.eq_zero_of_not_pos (fun h => hne (mem_filter.mpr ⟨hi,h⟩))
    rw [this,zero_mul]
  have h1 (d) (_ : d ∈ E) :
      U*(H d*(2*t)) ≤ 2*U*R+20*D*(r.gcd t) := by
    have hv : (H d-1)*(U*t) ≤ 10*D*r.gcd t :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (hits_scale c D r t d)
    calc
      _ ≤ U*((H d-1+1)*(2*t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*U*t+2*((H d-1)*(U*t)) := by ring
      _ ≤ 2*U*R+2*(10*D*r.gcd t) := Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        (Nat.mul_le_mul_left _ hv)
      _ = _ := by ring
  have h2 : E.card ≤ m := (card_le_card (filter_subset _ _)).trans (by simp)
  have h3 : E.card*r.gcd t ≤ m := offsets_card (hu.trans_le hr)
  change U*(∑ d ∈ range m, H d*(2*t)) ≤ _
  rw [he,mul_sum]
  apply (sum_le_sum h1).trans
  rw [sum_const,smul_eq_mul]
  linarith only [Nat.mul_le_mul_right (2*U*R) h2,Nat.mul_le_mul_right (20*D) h3]

theorem efficient_paid (m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*paid S m c D ≤ S.card^2*m*(2*U*R+20*D) := by
  rw [paid_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, m*(2*U*R+20*D) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      exact sum_le_sum (fun t ht => pay_offsets m c D hu (hS r hr).1 (hS t ht).2)
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

theorem linear_separation (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.paid_total hm hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_paid m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]

end ZeroSpacing.Word


open Finset
namespace ZeroSpacing.Word
variable {m i s A R t c d B : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem linear_peel (hm : 0 < m) (h0 : A*m ≤ A^(2^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ A*M ≤ A^(2^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M ≤ r := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  induction len : S.card using Nat.strong_induction_on generalizing S m i with
  | h len ih =>
    by_cases he : ∃ r ∈ S, r < A*m
    · obtain ⟨r,hr,hl⟩ := he
      have he := card_erase_of_mem hr
      have hv := card_pos.mpr ⟨r,hr⟩
      have ht := hs r hr
      have h1 : A*(m*r) ≤ A^(2^(i+1)) := by
        calc
          _ = (A*m)*r := (Nat.mul_assoc _ _ _).symm
          _ ≤ (A^(2^i))*(A^(2^i)) := Nat.mul_le_mul h0 (hl.le.trans h0)
          _ = A^(2^(i+1)) := by rw [pow_succ 2, pow_mul, sq]
      obtain ⟨M,h2,h3,h4,V,h5,h6,h7⟩ := ih (S.erase r).card (by omega) (S := S.erase r)
        (Nat.mul_pos hm (by omega)) h1 (by omega) (fun t ht => hs t (mem_erase.mp ht).2) rfl
      refine ⟨M,h2,h3,(dvd_mul_right m r).trans h4,V,h5.trans (erase_subset _ _),?_,h7⟩
      intro t ht
      by_cases hrt : t = r
      · subst t; exact .inl ((dvd_mul_left r m).trans h4)
      · exact h6 t (mem_erase.mpr ⟨hrt,ht⟩)
    · refine ⟨m,hm,h0.trans (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega))),dvd_refl _,S,Subset.rfl,fun _ hr => .inr hr,?_⟩
      exact fun r hr => le_of_not_gt (fun h => he ⟨r,hr,h⟩)



theorem small_shift (h : Word c l) (hp : 0 < R) (hr : R ∈ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(2^(S.card-1))*R := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans ha
  have ha0 : 0 < A := by omega
  obtain ⟨m,hm,h0,_,V,hv,h1,h2⟩ := linear_peel (i := 0) (m := 1) (S := S.erase R)
    (s:=S.card-1) (A:=A) (by decide) (by simp)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha)
    (by rw [card_erase_of_mem hr]; omega) (fun r hr => (hs r (mem_erase.mp hr).2).1)
  apply le_trans _ (Nat.mul_le_mul_right R h0)
  have hu : m ≤ A*m := Nat.le_mul_of_pos_left m ha0
  by_cases hR : R < A*m
  · have hm' : ∀ x ∈ l, x ∣ m*R := by
      intro x hx
      by_cases hxr : x = R
      · subst x; exact dvd_mul_left _ _
      rcases h1 x (mem_erase.mpr ⟨hxr,hl x hx⟩) with hh|hh
      · exact dvd_mul_of_dvd_left hh _
      · have := h2 x hh
        have := (hs x (hl x hx)).2
        omega
    exact (h.under hm' (Nat.mul_pos hm hp)).le.trans (Nat.mul_le_mul_right _ hu)
  let U := insert R V
  have hv' : U ⊆ S := insert_subset hr (hv.trans (erase_subset _ _))
  have hn : 40*(U.card+1)^2 ≤ A := le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card hv') _) _)) ha
  have h1' (x : ℕ) (hx : x ∈ l) : x ∣ m ∨ x ∈ U := by
    by_cases he : x=R
    · subst x; exact Or.inr (mem_insert_self _ _)
    exact (h1 x (mem_erase.mpr ⟨he,hl x hx⟩)).imp_right (fun hv => mem_insert_of_mem hv)
  have h2' (x : ℕ) (hx : x ∈ U) : A*m ≤ x ∧ x ≤ R := by
    refine ⟨?_,(hs x (hv' hx)).2⟩
    rcases mem_insert.mp hx with h|h
    · omega
    · exact h2 _ h
  have hx := h.linear_separation hm h1' h2' hu
    (Nat.mul_le_mul_right _ (by nlinarith only [hn,Nat.zero_le U.card]))
  apply hx.trans
  have hle : 6+4*U.card^2 ≤ A := by nlinarith only [hn,Nat.zero_le U.card]
  have h3 := Nat.le_mul_of_pos_right m hp
  have h4 := Nat.le_mul_of_pos_left R hm
  nlinarith only [Nat.mul_le_mul_right (m*R) hle,h3,h4]

theorem size_sharp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(2^S.card+S.card) := by
  have hp : 40 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) ha
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(2^(S.card-1)+1) := by
        let C := A^(2^(S.card-1))
        have h2 : distance l ≤ C*R := h.small_shift (by omega) hr
          (fun r h => ⟨hs _ h,le_max' S r h⟩) hl ha
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2, mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ A (2^(S.card-1)), mul_comm]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      have h6 : l.length+1 ≤ (l.count R+1)*A^(2^(S.card-1)+(S.card-1)) := by
        apply h.divide_at hl
        intro d u hw hu
        rw [← card_erase_of_mem hr]
        apply ih (S.erase R).card (by omega) hw hu
          (fun x hx => hs _ (mem_erase.mp hx).2) _ rfl
        rw [h5]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha
      apply h6.trans
      calc
        _ ≤ A^(2^(S.card-1)+1)*A^(2^(S.card-1)+(S.card-1)) := Nat.mul_le_mul_right _ h1
        _ = A^(2^(S.card-1)+1+(2^(S.card-1)+(S.card-1))) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right ha0 (by
          have : 0 < S.card := card_pos.mpr he
          have heq : 2^S.card = 2^(S.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel this]
          omega)
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem count_sharp : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(2^(sizes b n).card+(sizes b n).card) := by
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  rw [← he]
  apply hw.size_sharp _ _ le_rfl
  · intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hi r hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)
  · intro r hr
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp h1).2

end ZeroSpacing.Cycle


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def gapTime (b n i : ℕ) := i-previousAt (events b n) b i
def gapProd (b n : ℕ) := ∏ i ∈ events b n, gapTime b n i
def fast (b n s : ℕ) := (events b n).filter fun i => 2^s*(B b+1) < g i

theorem gapPos {b n i : ℕ} (hi : i ∈ events b n) : 0 < gapTime b n i :=
  Nat.sub_pos_of_lt (previousAt_bound _ (mem_events.mp hi).1.1).2

theorem gapProd_pos (b n : ℕ) : 0 < gapProd b n := prod_pos (fun _ hi => gapPos hi)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem gap_window {i : ℕ} (hi : b < i) (hn : i ≤ n) : windowBound i (gapTime b n i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [gapTime,previousAt_base _ le_rfl,show b.succ-b=1 by omega]
    exact windowBound.self _
  | succ i hi ih =>
    specialize ih (by omega)
    rw [gapTime,previousAt.eq_2]
    split
    · rw [show i+1-i=1 by omega]; exact windowBound.self _
    · rename_i hh
      have hg : g i = 1 := by
        have := h.pos_g hi hn
        by_contra! hne
        have hv : 1 < g i := by omega
        exact hh ⟨hi,mem_events.mpr ⟨⟨hi,hn⟩,hv⟩,hv⟩
      have ha : a (i+1)+1 = a i := by have := h.advance hi hn; omega
      have hc : C (i+1) = C i := by unfold C X; omega
      intro q hq hd
      rw [hc] at hd
      have hv := ih q hq hd
      have hnd : ¬ q ∣ a (i+1)+1 := by
        rw [ha]
        intro hq'
        have hqd : q ∣ g i := Nat.dvd_gcd hq'
          ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hq' 10)).mpr hd)
        rw [hg] at hqd
        have := Nat.eq_one_of_dvd_one hqd
        omega
      rw [← ha,dec_mod hq hnd] at hv
      unfold gapTime at hv
      have := (previousAt_bound (events b n) (show b < i from hi)).2
      omega

theorem gap_control {i : ℕ} (hi : i ∈ events b n) :
    gapTime b n i ≤ g i ∧ gapTime b n i*g i ≤ C i := by
  obtain ⟨⟨hb,hn⟩,hg⟩ := mem_events.mp hi
  have hw := h.gap_window hb hn.le
  have hd := (jump_coords.mp (dvd_refl (g i))).2
  obtain ⟨q,hq⟩ := hd
  have hc : g i < C i := by
    have := Nat.le_of_dvd (by unfold X; omega : 0 < X i) (Nat.gcd_dvd_right (a i) _)
    change g i ≤ X i at this
    have := h.mid i hb hn
    unfold C; omega
  have hq' : 1 < q := by
    by_contra! hn'
    have := Nat.mul_le_mul_left (g i) hn'
    omega
  have hv := hw _ hg ⟨_,hq⟩
  have hv' := hw _ hq' ⟨_,hq.trans (mul_comm _ _)⟩
  refine ⟨by omega,?_⟩
  rw [hq,mul_comm (g i)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fast_jump {i s : ℕ} (hi : i ∈ fast b n s) :
    2^(2*s)*gapTime b n i < g i := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨⟨hb,hn⟩,hp⟩ := mem_events.mp hi
  have hc : gapTime b n i*g i < (B b+1)^2 :=
    (h.gap_control hi).2.trans_lt ((h.candidate_cap hb hn.le).trans_lt
      (by rw [sq]; exact Nat.lt_succ_sqrt _))
  have hv := Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,mul_comm s 2] at hv
  apply Nat.lt_of_mul_lt_mul_right
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left hc (by positivity : 0 < (2:ℕ)^(2*s))).trans
    (hv.trans_eq (sq _))


theorem fast_product (s : ℕ) :
    2^(2*s*(fast b n s).card)*gapProd b n ≤ volume b n := by
  let p := fun i => 2^s*(B b+1) < g i
  have hv (i : ℕ) (hi : i ∈ events b n) :
      (if p i then 2^(2*s) else 1)*gapTime b n i ≤ g i := by
    split
    · rename_i hp
      exact (h.fast_jump (s:=s) (mem_filter.mpr ⟨hi,hp⟩)).le
    · rw [one_mul]; exact (h.gap_control hi).1
  have hh := prod_le_prod' hv
  rw [prod_mul_distrib,← prod_filter,prod_const,← pow_mul] at hh
  exact hh

theorem fast_log {k : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k) (s : ℕ) :
    Nat.log 2 (X b) < 10*max (fast b n s).card.sqrt 2+24+2*k+2*s := by
  let r := max (fast b n s).card.sqrt 2
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X; omega
  have hs : B b^2 ≤ 12*X b := by
    rw [sq]
    apply (Nat.sqrt_le _).trans
    have := h.pos
    unfold X; omega
  have h2 : n-(b+1) ≤ 2^k*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have h3 : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1)) := by
    apply kept_cap h.lt
    intro i hi hn
    by_contra! hh
    exact hn (mem_filter.mpr ⟨hi,hh⟩)
  have ht : 2^k ≤ 2^(k+s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : expense (fast b n s) b n ≤ 16*2^(k+s)*B b := by
    have hv := (Nat.mul_le_mul_right (B b) ht)
    have hu : K b n*(2^s*(B b+1)) ≤ 2^(k+s)*(2*B b) := by
      rw [pow_add,mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    have hr := Nat.le_mul_of_pos_left (B b) (show 0 < 2^k by positivity)
    unfold expense
    linarith only [h1,h2,h3,hu,hv,hr]
  have hx := (h.precise_drop (fast b n s)).trans_le (Nat.mul_le_mul_left _ hd)
  have hp : 0 < X b := by unfold X;omega
  apply log_from_power hp
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ < (2^(5*(r+1)+1)*(16*2^(k+s)*B b))^2 := Nat.pow_lt_pow_left hx (by decide)
    _ = 2^((5*(r+1)+1)*2+(k+s)*2)*(16^2*(B b)^2) := by rw [pow_add _ _ ((k+s)*2),pow_mul _ _ 2,pow_mul _ (k+s) 2]; ring
    _ ≤ 2^((5*(r+1)+1)*2+(k+s)*2)*(16^2*(12*X b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ ≤ 2^(10*r+24+2*k+2*s)*X b := by
      rw [show 10*r+24+2*k+2*s=(5*(r+1)+1)*2+(k+s)*2+12 by omega,pow_add _ _ 12]
      linarith only [Nat.zero_le (2^((5*(r+1)+1)*2+(k+s)*2)*X b)]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem ratio_scale {u : ℕ} (hu : 5 ≤ u) : 40*u^3 < 2^(5*u-12) := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [show 5*(u+1)-12=5*u-12+5 by omega,pow_add]
    have hh : (u+1)^3 ≤ (2*u)^3 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [hh,ih,Nat.zero_le (u^3)]

theorem ratio_power {u P : ℕ} (hu : 5 ≤ u) (hl : Nat.log 2 P < 40*(u+1)) :
    P^20 ≤ 2^(40*u^3) := by
  have hh : 20*(u+1) ≤ u^3 := by
    have := Nat.pow_le_pow_left hu 2
    nlinarith
  apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) P).le 20).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem ratio_lower {k u : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hu : 1 ≤ u) (hl : 30*u+24+2*k ≤ Nat.log 2 (X b)) :
    2^(40*u^3)*gapProd b n < volume b n := by
  have hh := h.fast_log hc hk (5*u)
  let M := (fast b n (5*u)).card
  have hm : 2*u < M.sqrt := by unfold M; omega
  have hv := (Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0))
  rw [sq M.sqrt] at hv
  have h1 := hv.trans_le (Nat.sqrt_le _)
  have he : 40*u^3 < 2*(5*u)*M := by
    linarith only [Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < 10*u)]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) he)
    (gapProd_pos b n)).trans_le (h.fast_product _)

theorem cubic_ratio (hc : ¬(X n).Prime) :
    2^(40*(Nat.log 2 (X b)/40)^3)*gapProd b n < 2^K b n * volume b n := by
  let u := Nat.log 2 (X b)/40
  have hl := h.log_lower hc
  have hu : 5 ≤ u := by unfold u; omega
  by_cases hk : K b n+1 ≤ 2^(5*u-12)
  · have hv := h.ratio_lower hc hk (by omega : 1 ≤ u)
      (by unfold u; omega)
    exact hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hv : gapProd b n ≤ volume b n := by simpa using h.fast_product 0
  have ht : 40*u^3 < K b n := (ratio_scale hu).trans_le (by omega)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) ht)
    (gapProd_pos b n)).trans_le (Nat.mul_le_mul_left _ hv)

theorem ratio_twenty (hc : ¬(X n).Prime) :
    (X b)^20*gapProd b n < 2^K b n*volume b n := by
  have hl := h.log_lower hc
  have hu := ratio_power (P:=X b) (u:=Nat.log 2 (X b)/40) (by omega) (by omega)
  exact (Nat.mul_le_mul_right _ hu).trans_lt (h.cubic_ratio hc)

theorem ratio_twenty' (hc : ¬(X n).Prime) (hk : K b n ≤ 2^20) :
    (X b)^20*gapProd b n < volume b n := by
  have hl := h.log_lower hc
  have hk' : K b n+1 ≤ 2^21 := by omega
  by_cases hn : Nat.log 2 (X b) < 250
  · have hpow : (X b)^20 ≤ 2^(40*5^3) := by
      apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).le 20).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right _ hpow).trans_lt
      (h.ratio_lower hc hk' (by decide : 1 ≤ 5) (by omega))
  let u := Nat.log 2 (X b)/40
  have hu := ratio_power (P:=X b) (u:=u) (by unfold u; omega) (by unfold u; omega)
  exact (Nat.mul_le_mul_right _ hu).trans_lt
    (h.ratio_lower hc hk' (by unfold u; omega : 1 ≤ u) (by unfold u; omega))

end Cycle

theorem of_ratio (hf : ∀ b n, Restrictions b n →
    2^K b n*volume b n ≤ (X b)^20*gapProd b n ∨
      (K b n ≤ 2^20 ∧ volume b n ≤ (X b)^20*gapProd b n)) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  rcases hf b n hr with h|⟨hk,hg⟩
  · exact not_lt_of_ge h (hr.chain.ratio_twenty hc)
  · exact not_lt_of_ge hg (hr.chain.ratio_twenty' hc hk)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def crossLevel (b j : ℕ) := 6*X b+5*(j+1)
def reached (b t q : ℕ) (S : Finset ℕ) :=
  S.filter fun j => crossLevel b j + 5*q + 5 ≤ X t+5*a t+5*(a t%q)

theorem reached_step {b t q : ℕ} {S : Finset ℕ} (hq : 1 < q) (_hg : 1 < g t)
    (ha : a (t+1) + g t = a t)
    {j : ℕ} (hj : j ∈ reached b (t+1) q S) (hn : j ∉ reached b t (g t) S) :
    crossLevel b j = X t+5*a (t+1) := by
  obtain ⟨hm,hv⟩ := mem_filter.mp hj
  have hw : ¬crossLevel b j + 5*g t + 5 ≤ X t+5*a t+5*(a t%g t) :=
    fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have := Nat.mod_lt (a (t+1)) (by omega : 0 < q)
  unfold crossLevel X at *
  omega


def Charges (b : ℕ) (S : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  ∀ j ∈ S, ∀ r : ℕ, 1 < r → r.Coprime 10 → r ∣ crossLevel b j → W j < r

theorem charges_step {b t q : ℕ} {S : Finset ℕ} {W : ℕ → ℕ}
    (hf : Charges b S W) (hq : 1 < q) (hg : 1 < g t) (ha : a (t+1)+g t = a t) :
    ∑ j ∈ reached b (t+1) q S, W j ≤ (∑ j ∈ reached b t (g t) S, W j) + (g t - 1) := by
  by_cases hs : reached b (t+1) q S ⊆ reached b t (g t) S
  · exact (sum_le_sum_of_subset hs).trans (Nat.le_add_right _ _)
  obtain ⟨j,hj,hn⟩ := not_subset.mp hs
  have he := reached_step hq hg ha hj hn
  have hs : reached b (t+1) q S ⊆ insert j (reached b t (g t) S) := by
    intro k hk
    rw [mem_insert]
    by_cases h' : k ∈ reached b t (g t) S
    · exact Or.inr h'
    have := reached_step hq hg ha hk h'
    left
    unfold crossLevel at this he
    omega
  have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
  have hc : (X t).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  have hva : g t ∣ a (t+1) := by
    rw [show a (t+1) = a t-g t by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl _)
  have hw := hf j (mem_filter.mp hj).1 _ hg (hc.of_dvd_left hd)
    (by rw [he];exact dvd_add hd (dvd_mul_of_dvd_right hva _))
  apply (sum_le_sum_of_subset hs).trans
  rw [sum_insert hn]
  omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem level_cost {S : Finset ℕ} {W : ℕ → ℕ} (hf : Charges b S W)
    {t : ℕ} (ht : b+1 ≤ t) (hn : t ≤ n) :
    ∀ q : ℕ, 1 < q → q ∣ C t →
    (∑ j ∈ reached b t q S, W j) + a t + (t-(b+1)) ≤ X b := by
  induction t,ht using Nat.le_induction with
  | base =>
    intro q hq hd
    have hr := reset h.pos h.start
    have he : reached b (b+1) q S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hv := (mem_filter.mp hj).2
      have := Nat.mod_lt (a (b+1)) (show 0 < q by omega)
      unfold crossLevel X at hv
      unfold X at hr
      omega
    rw [he,sum_empty,hr]
    omega
  | succ i hi ih =>
    intro q hq hd
    have ha := h.advance hi hn
    have hg := h.pos_g hi hn
    rcases eq_or_lt_of_le (show 1 ≤ g i from hg) with he|he
    · have hC : C (i+1)=C i := by unfold C X;omega
      rw [hC] at hd
      specialize ih (by omega) q hq hd
      have hnd : ¬ q ∣ a (i+1)+1 := by
        rw [show a (i+1)+1 = a i by omega]
        intro hv
        have hqd : q ∣ g i := Nat.dvd_gcd hv
          ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv 10)).mpr hd)
        rw [← he] at hqd
        have := Nat.eq_one_of_dvd_one hqd
        omega
      have hm := dec_mod hq hnd
      rw [show a (i+1)+1 = a i by omega] at hm
      have hs : reached b (i+1) q S = reached b i q S := by
        have hev : X (i+1)+5*a (i+1)+5*(a (i+1)%q) = X i+5*a i+5*(a i%q) := by
          unfold X; omega
        unfold reached
        simp only [hev]
      rw [hs]
      omega
    · specialize ih (by omega) (g i) he (jump_coords.mp (dvd_refl (g i))).2
      have := charges_step hf hq he ha
      omega


end Cycle

def excessTime (b n : ℕ) := 2*T b n-X b-B b

theorem Cycle.crossing_cost {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {S : Finset ℕ} (hs : S ⊆ range (excessTime b n))
    {W : ℕ → ℕ} (hf : Charges b S W) :
    (∑ j ∈ S, W j) + T b n ≤ X b := by
  have hn : 1 < X n := by unfold X;omega
  have hp := (Nat.minFac_prime hn.ne').one_lt
  have he : C n = X n := by rw [C,h.stop,mul_zero,add_zero]
  have hq : (X n).minFac ≤ B b :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans
      (he ▸ h.candidate_cap h.lt le_rfl : X n ≤ 11*X b+10))
  have hv := h.level_cost hf h.lt le_rfl _ hp (by rw [he];exact Nat.minFac_dvd _)
  have hr : reached b n (X n).minFac S = S := by
    apply filter_true_of_mem
    intro j hj
    have hj' := mem_range.mp (hs hj)
    have := h.lt
    unfold excessTime T X at hj'
    unfold crossLevel X
    unfold X at hq
    omega
  rw [hr,h.stop,add_zero] at hv
  exact hv


theorem Cycle.no_cross_prime {b n j : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hj : j < excessTime b n) : ¬(crossLevel b j).Prime := by
  intro hp
  have hf : Charges b {j} (fun _ => crossLevel b j - 1) := by
    intro i hi r hr _ hd
    obtain rfl := mem_singleton.mp hi
    have := (hp.dvd_iff_eq (by omega)).mp hd
    dsimp only
    omega
  have hv := h.crossing_cost hc (singleton_subset_iff.mpr (mem_range.mpr hj)) hf
  rw [sum_singleton] at hv
  unfold crossLevel X at hv
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def smallSet (H : ℕ) := (range (H+1)).filter fun p => p.Prime ∧ p.Coprime 10
def survivors (S : Finset ℕ) (u d N : ℕ) :=
  (range N).filter fun i => ∀ p ∈ S, ¬ p ∣ u + d*i

theorem smallSet_mem {p H : ℕ} :
    p ∈ smallSet H ↔ p ≤ H ∧ p.Prime ∧ p.Coprime 10 := by
  simp only [smallSet,mem_filter,mem_range,Nat.lt_succ_iff]

theorem survivors_mem {S : Finset ℕ} {u d N i : ℕ} :
    i ∈ survivors S u d N ↔ i < N ∧ ∀ p ∈ S, ¬ p ∣ u+d*i := by
  simp only [survivors,mem_filter,mem_range]

theorem Cycle.crossing_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (H : ℕ) :
    H * (survivors (smallSet H) (6*X b+5) 5 (excessTime b n)).card + T b n ≤ X b := by
  let S := survivors (smallSet H) (6*X b+5) 5 (excessTime b n)
  have hf : Charges b S (fun _ => H) := by
    intro j hj r hr hc' hd
    by_contra! hle
    have hd' := Nat.minFac_dvd r
    have hp := Nat.minFac_prime hr.ne'
    have hm := (Nat.minFac_le (by omega : 0 < r)).trans hle
    apply (survivors_mem.mp hj).2 _ (smallSet_mem.mpr ⟨hm,hp,hc'.of_dvd_left hd'⟩)
    rw [show 6*X b+5+5*j = crossLevel b j by unfold crossLevel;omega]
    exact hd'.trans hd
  have hv := h.crossing_cost hc (filter_subset _ _) hf
  rw [sum_const,smul_eq_mul,mul_comm] at hv
  exact hv


theorem progression_residue {p d : ℕ} (hp : 0 < p) (hd : p.Coprime d) (u : ℕ) :
    ∃ z < p, ∀ i : ℕ, p ∣ u+d*i ↔ i%p=z := by
  let f := fun i => (u+d*i)%p
  have hinj {i j : ℕ} (he : f i = f j) : i%p = j%p :=
    Nat.ModEq.cancel_left_of_coprime hd
      ((Nat.ModEq.refl u).add_left_cancel (show u+d*i ≡ u+d*j [MOD p] from he))
  have him : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · apply le_of_eq
      symm
      apply card_image_of_injOn
      intro i hi j hj he
      simpa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)]
        using hinj he
  obtain ⟨z,hz,hf⟩ := mem_image.mp (show 0 ∈ (range p).image f by rw [him];exact mem_range.mpr hp)
  have hz' := mem_range.mp hz
  refine ⟨z,hz',fun i => ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  change f i = _ ↔ _
  rw [← hf]
  constructor
  · intro he
    exact (hinj he).trans (Nat.mod_eq_of_lt hz')
  · intro he
    have hm : i ≡ z [MOD p] := he.trans (Nat.mod_eq_of_lt hz').symm
    exact (hm.mul_left d).add_left u

def residueLen (z p N : ℕ) := (N+p-(z+1))/p

theorem residueLen_iff {j z p N : ℕ} (hz : z < p) :
    j < residueLen z p N ↔ z+p*j < N := by
  rw [residueLen,←Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.succ_mul,mul_comm j]
  omega


theorem residueLen_error {z p : ℕ} (hz : z < p) (N : ℕ) :
    N ≤ p*residueLen z p N + p ∧ p*residueLen z p N ≤ N+p := by
  have h1 := Nat.mul_div_le (N+p-(z+1)) p
  have h2 := Nat.lt_mul_div_succ (N+p-(z+1)) (show 0 < p by omega)
  rw [mul_add,mul_one] at h2
  unfold residueLen
  omega

theorem survivors_residue (S : Finset ℕ) (u d N : ℕ) {p z : ℕ}
    (hz : z < p) (hf : ∀ i, p ∣ u+d*i ↔ i%p=z) :
    (survivors S (u+d*z) (d*p) (residueLen z p N)).card =
      ((survivors S u d N).filter fun i => p ∣ u+d*i).card := by
  have hmem (j : ℕ) : j ∈ survivors S (u+d*z) (d*p) (residueLen z p N) ↔
      z+p*j ∈ survivors S u d N := by
    rw [survivors_mem,survivors_mem,residueLen_iff hz,
      show u+d*z+d*p*j = u+d*(z+p*j) by ring]
  apply card_bij (fun j _ => z+p*j)
  · intro j hj
    exact mem_filter.mpr ⟨(hmem _).mp hj,(hf _).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz])⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel he)
  · intro i hi
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    have he : z+p*(i/p)=i := by rw [← (hf i).mp hd,Nat.mod_add_div]
    exact ⟨i/p,(hmem _).mpr (he.symm ▸ hm),he⟩

theorem survivors_insert (S : Finset ℕ) (u d N : ℕ) {p : ℕ}
    (hp : 0 < p) (hd : p.Coprime d) :
    ∃ z < p, (survivors (insert p S) u d N).card +
      (survivors S (u+d*z) (d*p) (residueLen z p N)).card = (survivors S u d N).card := by
  obtain ⟨z,hz,hf⟩ := progression_residue hp hd u
  refine ⟨z,hz,?_⟩
  have he : survivors (insert p S) u d N =
      (survivors S u d N).filter fun i => ¬ p ∣ u+d*i := by
    ext i
    rw [mem_filter,survivors_mem,survivors_mem,forall_mem_insert]
    tauto
  rw [survivors_residue S u d N hz hf,he,add_comm]
  exact card_filter_add_card_filter_not (fun i => p ∣ u+d*i)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def sieveD (S : Finset ℕ) := ∏ p ∈ S, p
def sieveA (S : Finset ℕ) := ∏ p ∈ S, (p-1)

theorem sieve_le (S : Finset ℕ) : sieveA S ≤ sieveD S :=
  prod_le_prod' (fun i _ => Nat.sub_le i 1)

def Accurate (D A E c N : ℕ) :=
  D*c+D ≤ A*N+D*E ∧ A*N+D ≤ D*c+D*E

theorem accuracy_step {D A E p c c' w N M : ℕ} (h0 : A ≤ D) (hp : 0 < p)
    (hc : c'+w=c) (hm : N ≤ p*M+p ∧ p*M ≤ N+p)
    (h1 : Accurate D A E c N) (h2 : Accurate D A E w M) :
    Accurate (p*D) ((p-1)*A) (2*E) c' N := by
  subst c
  have h3 : (p-1)*A*N+A*N=p*A*N := by
    rw [←add_mul,←Nat.succ_mul,show (p-1).succ=p by omega]
  have h4 := Nat.mul_le_mul_left p h1.1
  have h5 := Nat.mul_le_mul_left p h1.2
  have h6 := Nat.mul_le_mul_left p h2.1
  have h7 := Nat.mul_le_mul_left p h2.2
  have h8 := Nat.mul_le_mul_left A hm.1
  have h9 := Nat.mul_le_mul_left A hm.2
  have h10 := Nat.mul_le_mul_left p h0
  constructor
  · linarith only [h4,h7,h8,h10,h3]
  · linarith only [h5,h6,h9,h10,h3]


theorem sieve_accuracy (S : Finset ℕ) (u d N : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime d) :
    Accurate (sieveD S) (sieveA S) (2^S.card) (survivors S u d N).card N := by
  induction S using Finset.induction_on generalizing u d N with
  | empty => simp [sieveD,sieveA,Accurate,survivors]
  | @insert p S hn ih =>
    obtain ⟨hp,hd⟩ := hs p (mem_insert_self _ _)
    obtain ⟨z,hz,hc⟩ := survivors_insert S u d N hp.pos hd
    have hs' : ∀ q ∈ S, Nat.Prime q ∧ Nat.Coprime q d := fun q hq =>
      hs q (mem_insert_of_mem hq)
    have hs'' : ∀ q ∈ S, Nat.Prime q ∧ Nat.Coprime q (d*p) := by
      intro q hq
      obtain ⟨hq',hco⟩ := hs' q hq
      exact ⟨hq',hco.mul_right ((Nat.coprime_primes hq' hp).mpr (by rintro rfl;contradiction))⟩
    rw [show sieveD (insert p S) = p*sieveD S by rw [sieveD,prod_insert hn];rfl,
      show sieveA (insert p S) = (p-1)*sieveA S by rw [sieveA,prod_insert hn];rfl,
      card_insert_of_notMem hn,pow_succ']
    exact accuracy_step (sieve_le S) hp.pos hc (residueLen_error hz N)
      (ih _ _ _ hs') (ih _ _ _ hs'')

theorem smallSet_data (H : ℕ) : ∀ p ∈ smallSet H, Nat.Prime p ∧ Nat.Coprime p 5 := by
  intro p hp
  obtain ⟨_,h1,h2⟩ := smallSet_mem.mp hp
  exact ⟨h1,h2.of_dvd_right (by decide)⟩


theorem sieve_charge {R H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    R*N + H ≤ H*(survivors (smallSet H) u 5 N).card + H*2^(smallSet H).card := by
  have hd : 0 < sieveD (smallSet H) :=
    prod_pos fun i hi => ((smallSet_data _ i hi).1.pos)
  have h1 := Nat.mul_le_mul_right N hr
  have h2 := Nat.mul_le_mul_left H (sieve_accuracy _ u _ N (smallSet_data H)).2
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [h1,h2]

theorem Cycle.time_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {R H : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    (2*R+1)*T b n+H ≤ (R+1)*X b + R*B b + H*2^(smallSet H).card := by
  have hv := h.crossing_sieve hc H
  have hh := sieve_charge (u:=6*X b+5) (N:=excessTime b n) hr
  have hg := Nat.mul_le_mul_left R (show 2*T b n ≤ excessTime b n+X b+B b by unfold excessTime;omega)
  linarith only [hv,hh,hg]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem smallSet_next (n : ℕ) :
    smallSet (n+1) = if (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (smallSet n) else smallSet n := by
  ext i
  split
  · rename_i h
    rw [smallSet_mem,mem_insert,smallSet_mem]
    constructor
    · rintro ⟨hi,hm⟩
      rcases eq_or_lt_of_le hi with he|he
      · exact Or.inl he
      · exact Or.inr ⟨by omega,hm⟩
    · rintro (rfl|⟨hi,hm⟩)
      · exact ⟨le_rfl,h⟩
      · exact ⟨by omega,hm⟩
  · rename_i h
    rw [smallSet_mem,smallSet_mem]
    constructor
    · rintro ⟨hi,hm⟩
      have hn : i ≠ n+1 := fun he => h (he ▸ hm)
      exact ⟨by omega,hm⟩
    · rintro ⟨hi,hm⟩
      exact ⟨by omega,hm⟩

theorem smallSet_even (n : ℕ) : smallSet (2*n+2) = smallSet (2*n+1) := by
  rw [show 2*n+2=2*n+1+1 by omega,smallSet_next,if_neg]
  rintro ⟨_,hc⟩
  have h2 : Nat.Coprime 2 10 := hc.of_dvd_left (by omega)
  exact absurd h2 (by decide)

theorem smallSet_one : smallSet 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h1,h2,_⟩ := smallSet_mem.mp hp
  exact h2.one_lt.not_ge h1


theorem sieve_square (n : ℕ) :
    sieveD (smallSet (2*n+1)) ^ 2 ≤ (2*n+1)*sieveA (smallSet (2*n+1)) ^ 2 := by
  induction n with
  | zero => simp [smallSet_one,sieveD,sieveA]
  | succ n ih =>
    rw [show 2*n.succ+1=2*n+2+1 by omega,smallSet_next,smallSet_even]
    split
    · have hn : 2*n+2+1 ∉ smallSet (2*n+1) := by rw [smallSet_mem];omega
      unfold sieveA sieveD at *
      rw [prod_insert hn,prod_insert hn,mul_pow,mul_pow]
      refine (Nat.mul_le_mul_left _ ih).trans ?_
      rw [←mul_assoc,←mul_assoc]
      apply Nat.mul_le_mul_right
      rw [show 2*n+2+1-1 = 2*n+2 by omega]
      nlinarith
    · exact ih.trans (Nat.mul_le_mul_right _ (by omega))

theorem sieve_general_ratio (R : ℕ) :
    R * sieveD (smallSet (2*R^2+1)) ≤ (2*R^2+1)*sieveA (smallSet (2*R^2+1)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_left _ (sieve_square (R^2))).trans
  rw [←mul_assoc, sq (2*R^2+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem Cycle.half_time {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (R : ℕ) :
    (2*R+1)*T b n+(2*R^2+1) ≤ (R+1)*X b + R*B b +
      (2*R^2+1)*2^(smallSet (2*R^2+1)).card :=
  h.time_sieve hc (sieve_general_ratio R)


theorem sieve_sqrt_bound {b R : ℕ} (hp : 13*R^2 ≤ X b) : R*B b ≤ X b := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [mul_pow]
  have hs : B b^2 ≤ 13*X b := by
    apply (Nat.le_sqrt'.mp (show B b ≤ (11*X b+10).sqrt from le_rfl)).trans
    unfold X;omega
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [←mul_assoc,mul_comm _ 13,sq (X b)]
  exact Nat.mul_le_mul_right _ hp

theorem half_time_eventually (L : ℕ) : ∃ P : ℕ, ∀ b n, P ≤ X b →
    Cycle b n → ¬(X n).Prime → 2*L*T b n ≤ (L+1)*X b := by
  let H := 2*(3*L)^2+1
  refine ⟨max (13*(3*L)^2) (H*2^(smallSet H).card),?_⟩
  intro b n hp h hc
  obtain ⟨h1,h2⟩ := max_le_iff.mp hp
  have hv := h.half_time hc (3*L)
  have hu := sieve_sqrt_bound h1
  unfold H at h2
  linarith only [h2,hv,hu,Nat.zero_le (T b n),Nat.zero_le (L^2)]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def cutPrime (p : ℕ) : Bool :=
  if 34 < p ∧ p ≤ 1200 then decide (p.gcd (Nat.factorial 34) = 1)
  else decide p.Prime

theorem cutPrime_ok (p : ℕ) : cutPrime p = true ↔ p.Prime := by
  unfold cutPrime
  split
  · rename_i h
    rw [decide_eq_true_eq]
    change p.Coprime _ ↔ _
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hp := Nat.minFac_prime (by omega : p ≠ 1)
      have hl : p.minFac ≤ 34 := by nlinarith [h.2]
      exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd p)))
        (hp.dvd_factorial.mpr hl)
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · rw [decide_eq_true_eq]


def sieveVec : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,0)
  | k+1 =>
    let p := 2*k+3
    let w := sieveVec k
    if cutPrime p ∧ p.Coprime 10 then
      (p*w.1,(p-1)*w.2.1,w.2.2+1)
    else w

def cutTest (n k r c : ℕ) : Bool :=
  let v := sieveVec n
  decide (r*v.1 ≤ k*v.2.1 ∧ v.2.2 = c)


theorem sieveVec_correct (n : ℕ) :
    sieveVec n = (sieveD (smallSet (2*n+1)),sieveA (smallSet (2*n+1)),(smallSet (2*n+1)).card) := by
  induction n with
  | zero => simp [sieveVec,sieveD,sieveA,smallSet_one]
  | succ n ih =>
    rw [show 2*n.succ+1=2*n+2+1 by omega,smallSet_next,smallSet_even,sieveVec]
    rw [ih,show 2*n+3 = 2*n+2+1 by omega]
    simp only [cutPrime_ok]
    split
    · have hn : 2*n+2+1 ∉ smallSet (2*n+1) := by rw [smallSet_mem];omega
      rw [card_insert_of_notMem hn]
      unfold sieveD sieveA
      rw [prod_insert hn,prod_insert hn]
    · rfl

theorem cutTest_ok {n k r c : ℕ} (h : cutTest n k r c = true) :
    r*sieveD (smallSet (2*n+1)) ≤ k*sieveA (smallSet (2*n+1)) ∧
    (smallSet (2*n+1)).card = c := by
  simp only [cutTest,sieveVec_correct,decide_eq_true_eq] at h
  exact h



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cut_small : 82*sieveD (smallSet 343) ≤ 343*sieveA (smallSet 343) ∧
    (smallSet 343).card = 66 :=
  cutTest_ok (n:=171) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cut_large : 169*sieveD (smallSet 1200) ≤ 857*sieveA (smallSet 1200) ∧
    (smallSet 1200).card = 194 := by
  rw [show 1200 = 2*599+2 by decide,smallSet_even]
  exact cutTest_ok (n:=599) (by decide +kernel)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
theorem cut_charge {R k H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ k*sieveA (smallSet H)) :
    R*N + k ≤ k*(survivors (smallSet H) u 5 N).card + k*2^(smallSet H).card := by
  have hd : 0 < sieveD (smallSet H) :=
    prod_pos fun i hi => ((smallSet_data _ i hi).1.pos)
  have h1 := Nat.mul_le_mul_right N hr
  have h2 := Nat.mul_le_mul_left k (sieve_accuracy _ u _ N (smallSet_data H)).2
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [h1,h2]


def cutPay (u H k j : ℕ) :=
  if ∀ p ∈ smallSet H, ¬p ∣ u+5*j then k else 0

theorem cut_sum (u H k N : ℕ) : ∑ j ∈ range N, cutPay u H k j =
    k * (survivors (smallSet H) u 5 N).card := by
  unfold cutPay survivors
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]

theorem small_dvd_level {b j r H : ℕ} (hr : 1 < r) (hc : r.Coprime 10)
    (hd : r ∣ crossLevel b j) (hle : r ≤ H) (k : ℕ) : cutPay (6*X b+5) H k j = 0 := by
  unfold cutPay
  apply if_neg
  intro hf
  have hd' := Nat.minFac_dvd r
  have hp := Nat.minFac_prime hr.ne'
  have hm := (Nat.minFac_le (by omega : 0 < r)).trans hle
  apply hf _ (smallSet_mem.mpr ⟨hm,hp,hc.of_dvd_left hd'⟩)
  rw [show 6*X b+5+5*j = crossLevel b j by unfold crossLevel;omega]
  exact hd'.trans hd

theorem cut_bound (u H k j : ℕ) : cutPay u H k j ≤ k := by
  unfold cutPay
  split <;> omega

theorem two_cuts (b N : ℕ) : Charges b (range N)
    (fun j => cutPay (6*X b+5) 343 343 j + cutPay (6*X b+5) 1200 857 j) := by
  intro j _ r hr hc hd
  dsimp only
  have := cut_bound (6*X b+5) 343 343 j
  have := cut_bound (6*X b+5) 1200 857 j
  by_cases h1 : r ≤ 1200
  · rw [small_dvd_level hr hc hd h1 857]
    by_cases h2 : r ≤ 343
    · rw [small_dvd_level hr hc hd h2 343]
      omega
    · omega
  · omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem time_cut (hc : ¬(X n).Prime) :
    503*T b n+1200 ≤ 252*X b + 251*B b + 343*2^66 + 857*2^194 := by
  have hv := h.crossing_cost hc (Subset.refl _) (two_cuts b (excessTime b n))
  rw [sum_add_distrib,cut_sum,cut_sum] at hv
  have h1 := cut_charge (u:=6*X b+5) (N:=excessTime b n) cut_small.1
  have h2 := cut_charge (u:=6*X b+5) (N:=excessTime b n) cut_large.1
  rw [cut_small.2] at h1
  rw [cut_large.2] at h2
  unfold excessTime at *
  omega

theorem time501 (hc : ¬(X n).Prime) : 1000*T b n < 501*X b := by
  have hv := h.time_cut hc
  have hp := h.starts_after hc
  unfold N₂ at hp
  have hs := sieve_sqrt_bound (b:=b) (R:=251000) (by unfold X;omega)
  unfold X at *
  omega

theorem output601 (hc : ¬(X n).Prime) : 100*X n < 601*X b := by
  have hv := h.time_cut hc
  have hp := h.starts_after hc
  unfold N₂ at hp
  have hs := sieve_sqrt_bound (b:=b) (R:=251000) (by unfold X;omega)
  unfold T at hv
  unfold X at *
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem gap_telescopes {b n t : ℕ} (ht : b < t) :
    (∑ i ∈ Ico (b+1) t, if i ∈ events b n then gapTime b n i else 0) + b =
       previousAt (events b n) b t := by
  induction t,ht using Nat.le_induction with
  | base => simp [previousAt_base _ (show b.succ ≤ b+1 from le_rfl)]
  | succ t ht ih =>
    rw [sum_Ico_succ_top (show b+1 ≤ t from ht),previousAt.eq_2]
    by_cases hi : t ∈ events b n
    · have hh : b < t ∧ selectAt (events b n) t := ⟨ht,hi,(mem_events.mp hi).2⟩
      rw [if_pos hi,if_pos hh,gapTime]
      have := (previousAt_bound (events b n) ht).2
      omega
    · have hh : ¬ (b < t ∧ selectAt (events b n) t) := fun h => hi h.2.1
      rw [if_neg hi,if_neg hh,add_zero,ih]

def highRatio (b n s : ℕ) := (events b n).filter fun i => 2^s*gapTime b n i ≤ g i

theorem kept_waits {b n : ℕ} (hn : b < n) (s : ℕ) :
    kept (highRatio b n s) b n ≤ 2^s * T b n := by
  let f := fun i => if i ∈ events b n then gapTime b n i else 0
  have ht : ∑ i ∈ Ico (b+1) n, f i ≤ T b n := by
    have ht := gap_telescopes (n:=n) hn
    have := (previousAt_bound (events b n) hn).2
    unfold T f; omega
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  split
  · rename_i hh
    have hm := mem_events.mpr (show (b < i ∧ i < n) ∧ 1 < g i from ⟨mem_Ico.mp hi,hh.1⟩)
    simp only [f,if_pos hm]
    exact le_of_not_ge (fun hv => hh.2 (mem_filter.mpr ⟨hm,hv⟩))
  · exact Nat.zero_le _


def RatioFour (b n : ℕ) := volume b n ≤ (X b)^4*gapProd b n

theorem Cycle.filtered_ratio {b n : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (p : ℕ → Prop) [DecidablePred p] {A D : ℕ}
    (hp : ∀ i ∈ events b n, p i → A*gapTime b n i ≤ D*g i) :
    A^((events b n).filter p).card ≤ (X b)^4 * D^((events b n).filter p).card := by
  have hi (i : ℕ) (hv : i ∈ events b n) :
      (if p i then A else 1)*gapTime b n i ≤ (if p i then D else 1)*g i := by
    by_cases hh : p i
    · simpa only [if_pos hh] using hp i hv hh
    · simp only [if_neg hh,one_mul]
      exact (h.gap_control hv).1
  have hs := prod_le_prod' hi
  rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,prod_const,prod_const] at hs
  apply Nat.le_of_mul_le_mul_right _ (gapProd_pos b n)
  apply hs.trans
  rw [mul_comm ((X b)^4) (D^_),mul_assoc (D^_) ((X b)^4)]
  exact Nat.mul_le_mul_left _ hr

theorem Cycle.high_count {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 0 < m) (hl : Nat.log 2 (X b) < m^3) :
    (highRatio b n (4*m)).card ≤ m^2 := by
  have hh : 2^(4*m*(highRatio b n (4*m)).card) ≤ (X b)^4 := by
    rw [pow_mul]
    simpa only [highRatio,one_pow,mul_one] using
      (h.filtered_ratio hr (fun i => 2^(4*m)*gapTime b n i ≤ g i)
        (A:=2^(4*m)) (D:=1) (fun _ _ hh => by simpa only [one_mul] using hh))
  have hp : X b < 2^(m^3) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) hl)
  have he := hh.trans (Nat.pow_le_pow_left hp.le 4)
  rw [←pow_mul,Nat.pow_le_pow_iff_right (by decide),show m^3*4=4*m*m^2 by ring] at he
  exact Nat.le_of_mul_le_mul_left he (by positivity)


theorem Cycle.time_of_four {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 2 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+11) * (T b n + 1) := by
  have h1 := h.high_count hr (by omega : 0 < m) hl
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left hm _))
  rw [Nat.sqrt_eq'] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+5)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_add]
    have h2 := Nat.le_mul_of_pos_left (T b n) (show 0 < (2:ℕ)^(4*m) by positivity)
    have h3 : 1 ≤ (2:ℕ)^(4*m) := Nat.one_le_pow _ _ (by decide)
    linarith only [hk,h2,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+5)=9*m+11 by omega]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem ratio_bernoulli (w k : ℕ) : (w+k)*w^k ≤ w*(w+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (w+1) ih,Nat.zero_le (k*w^k)]

theorem ratio_double {w : ℕ} (hw : 0 < w) : 2*w^w ≤ (w+1)^w := by
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [ratio_bernoulli w w]

theorem ratio_block {w c : ℕ} (hw : 0 < w) (k : ℕ) (hc : w*k ≤ c) :
    2^k*w^c ≤ (w+1)^c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add,pow_add,←mul_assoc,pow_mul,pow_mul,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ratio_double hw) _) (Nat.pow_le_pow_left (by omega) _)

def loose (b n w : ℕ) :=
  (events b n).filter fun i => (w+1)*gapTime b n i ≤ w*g i

theorem Cycle.loose_card {b n w : ℕ} (h : Cycle b n) (hr : RatioFour b n) (hw : 0 < w) :
    (loose b n w).card < w*(4*(Nat.log 2 (X b)+1)) := by
  by_contra! hn
  have hf : (w+1)^(loose b n w).card ≤ (X b)^4*w^(loose b n w).card :=
    h.filtered_ratio hr _ (fun _ _ h => h)
  have hh := Nat.le_of_mul_le_mul_right ((ratio_block hw _ hn).trans hf) (by positivity)
  rw [mul_comm 4, pow_mul] at hh
  exact (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b))
    (by decide : 4 ≠ 0)).not_ge hh


def closePrime (b n w i : ℕ) : Prop :=
  (g i).Prime ∧ ∃ e : ℕ, gapTime b n i + e = g i ∧ (w+1)*e < g i ∧
    X (previousAt (events b n) b i) % g i = 10*e

theorem Cycle.close_prime {b n w i : ℕ} (h : Cycle b n) (hw : 10 ≤ w)
    (hi : i ∈ events b n) (hni : i ∉ loose b n w) : closePrime b n w i := by
  have hh : w*g i < (w+1)*gapTime b n i :=
    lt_of_not_ge fun he => hni (mem_filter.mpr ⟨hi,he⟩)
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hq := (h.gap_control hi).1
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hq
  have hc : (w+1)*e < g i := by linarith only [hh,he,congrArg (w * ·) he]
  have he' : 10*e < g i := (Nat.mul_le_mul_right e (by omega : 10 ≤ w+1)).trans_lt hc
  refine ⟨?_,e,he.symm,hc,?_⟩
  · by_contra hn
    have hp := (Nat.minFac_prime hg.ne').one_lt
    have hd := (Nat.minFac_dvd (g i)).trans (jump_coords.mp (dvd_refl (g i))).2
    have hu := h.gap_window hl hr.le _ hp hd
    have hs := Nat.minFac_sq_le_self (by omega : 0 < g i) hn
    have h2 : 2*(g i).minFac ≤ g i :=
      (Nat.mul_le_mul_right _ (show 2 ≤ (g i).minFac from hp)).trans (by rw [←sq]; exact hs)
    omega
  · have hv : X (previousAt (events b n) b i)+10*g i = X i+10*e := by
      have := (previousAt_bound (events b n) hl).2
      unfold gapTime at he
      unfold X; omega
    have hd : g i ∣ X i := Nat.gcd_dvd_right _ _
    rw [←Nat.add_mul_mod_self_right _ 10 (g i),hv,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
      zero_add,Nat.mod_mod,Nat.mod_eq_of_lt he']

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def shortIndex (b n : ℕ) (A : ℕ → Prop) (L : ℕ) :=
  ∀ u t, b < u → u ≤ t → t ≤ n →
    (∀ i, u ≤ i → i < t → 1 < g i → A i) → J t < J u + L

theorem shortIndex.bound {b n L : ℕ} {A : ℕ → Prop} (h : shortIndex b n A L)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (E : Finset ℕ) (he : ∀ i ∈ E, u ≤ i ∧ i < t)
    (ha : ∀ i, u ≤ i → i < t → 1 < g i → i ∉ E → A i) :
    J t < J u + L*(E.card+1) := by
  induction hcE : E.card using Nat.strong_induction_on generalizing E t with
  | h c ih =>
    by_cases hn : E.Nonempty
    · let j := E.max' hn
      have hj : j ∈ E := max'_mem _ _
      obtain ⟨huj,hjt⟩ := he j hj
      have hv : J t < J (j+1)+L := by
        apply h _ _ (by omega) hjt ht
        intro i hi hit hg
        exact ha i (by omega) hit hg (fun hi' => by
          have hhi : i ≤ j := le_max' _ _ hi'
          omega)
      have hc := card_erase_of_mem hj
      have hpos := card_pos.mpr hn
      have hh := ih (E.erase j).card (by omega) huj (by omega) (E.erase j)
        (fun i hi => by
          have hi' : i ∈ E := mem_of_mem_erase hi
          have hhi : i ≤ j := le_max' _ _ hi'
          exact ⟨(he i hi').1,lt_of_le_of_ne hhi (mem_erase.mp hi).1⟩)
        (fun i hi hij hg hi' => ha i hi (hij.trans hjt) hg
          (fun he' => hi' (mem_erase.mpr ⟨hij.ne,he'⟩))) rfl
      rw [show (E.erase j).card+1=c by omega] at hh
      rw [Nat.mul_succ]
      rw [J.eq_2 j] at hv
      split at hv <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hcE
      subst c
      simpa using h u t hu hut ht (fun i hi hit hg => ha i hi hit hg (fun hv => hn ⟨i,hv⟩))


def PrimeStretch (b n z : ℕ) : Prop :=
  ∃ u t, b < u ∧ u ≤ t ∧ t ≤ n ∧ J u + 2^z ≤ J t ∧
    ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n (2^(2*z)) i

theorem Cycle.no_stretch {b n z : ℕ} (h : Cycle b n) (hz : 2 ≤ z) (hn : ¬ PrimeStretch b n z) :
    K b n + 1 ≤ 2^z*((loose b n (2^(2*z))).card+1) := by
  let w : ℕ := 2^(2*z)
  have hw : 10 ≤ w := le_trans (by decide : 10 ≤ (2:ℕ)^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hshort : shortIndex b n (closePrime b n w) (2^z) := by
    intro u t hu hut ht hf
    exact lt_of_not_ge fun hv => hn ⟨u,t,hu,hut,ht,hv,hf⟩
  have hh := hshort.bound (show b < b+1 by omega) h.lt le_rfl (loose b n w)
    (fun _ hi => (mem_events.mp (mem_filter.mp hi).1).1)
    (fun _ h1 h2 h3 h4 => h.close_prime hw (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩) h4)
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K w at *
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem cubic_ceiling {m : ℕ} (hm : 7 ≤ m) : m^3 ≤ 2^(m+2) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m.succ+2=(m+2)+1 by omega,pow_succ 2]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    linarith only [ih,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem sqrt_log_cap {b : ℕ} (hb : 1 ≤ b) :
    B b ≤ 2^(Nat.log 2 (X b)/2+3) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  have hs : B b^2 ≤ 16*X b := by
    apply (Nat.le_sqrt'.mp (show B b ≤ (11*X b+10).sqrt from le_rfl)).trans
    unfold X;omega
  apply hs.trans
  apply (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).le).trans
  rw [show 16=(2:ℕ)^4 by decide,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem few_if_no_stretch (hr : RatioFour b n)
    {z m : ℕ} (hz : 2 ≤ z) (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hn : ¬PrimeStretch b n z) : K b n+1 ≤ 2^(3*z+m+4) := by
  have hv := h.loose_card hr (by positivity : 0 < (2:ℕ)^(2*z))
  have hg := h.no_stretch hz hn
  calc
    _ ≤ 2^z * (2^(2*z)*(4*(Nat.log 2 (X b)+1))) := hg.trans (Nat.mul_le_mul_left _ hv)
    _ ≤ 2^z * (2^(2*z)*(4*2^(m+2))) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((show Nat.log 2 (X b)+1 ≤ m^3 from hl).trans (cubic_ceiling hm))))
    _ = _ := by
      rw [show 4 = (2:ℕ)^2 by decide,←pow_add,←pow_add,←pow_add,
        show z+(2*z+(2+(m+2)))=3*z+m+4 by omega]
      rfl


theorem must_stretch (hc : ¬(X n).Prime) (hr : RatioFour b n)
    {z m : ℕ} (hz : 2 ≤ z) (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hx : 10*m+3*z+19 ≤ Nat.log 2 (X b)/2) : PrimeStretch b n z := by
  by_contra hn
  have hh := h.few_if_no_stretch hr hz hm hl hn
  have ht : T b n ≤ 2^(3*z+m+4+(Nat.log 2 (X b)/2+3)) := by
    rw [pow_add]
    exact (h.time_bound hc).trans (Nat.mul_le_mul hh (sqrt_log_cap h.pos))
  have hu : T b n+1 ≤ 2^(3*z+m+4+(Nat.log 2 (X b)/2+3)+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow (3*z+m+4+(Nat.log 2 (X b)/2+3)) 2 (by decide)
    omega
  have hv := (h.time_of_four hr (by omega : 2 ≤ m) hl).trans_le (Nat.mul_le_mul_left _ hu)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega

end Cycle

def stretchExp (b : ℕ) := 7+(Nat.log 2 (X b)-222)/12

theorem stretch_scale {L : ℕ} (hl : 222 ≤ L) :
    L < (7+(L-222)/48)^3 ∧ 10*(7+(L-222)/48)+3*(7+(L-222)/12)+19 ≤ L/2 := by
  constructor
  · have hv : L < 270+48*((L-222)/48) := by omega
    exact hv.trans_le (by linarith only [Nat.zero_le ((L-222)/48),Nat.zero_le (((L-222)/48)^2),       Nat.zero_le (((L-222)/48)^3)])
  · omega

theorem Cycle.prime_stretch {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hr : RatioFour b n) : PrimeStretch b n (stretchExp b) := by
  obtain ⟨h1,h2⟩ := stretch_scale (h.log_lower hc)
  exact h.must_stretch hc hr (by unfold stretchExp;omega) (by omega) h1 h2

theorem of_prime_stretch (hf : ∀ b n, Restrictions b n →
    RatioFour b n ∧ ¬PrimeStretch b n (stretchExp b)) :
    ∀ n, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  obtain ⟨h1,h2⟩ := hf b n hr
  exact h2 (hr.chain.prime_stretch hc h1)

end ZeroSpacing

open Finset
namespace ZeroSpacing.Word

variable {l u v z : List ℕ} {c m t r L W A R B U : ℕ} {S : Finset ℕ}

def segmentOf (u l : List ℕ) : Prop := ∃ a b, l = a ++ u ++ b

theorem segmentOf.self (l : List ℕ) : segmentOf l l := ⟨[],[],by simp⟩
theorem segmentOf.left (u v : List ℕ) : segmentOf u (u++v) := ⟨[],v,by simp⟩
theorem segmentOf.right (u v : List ℕ) (t : ℕ) : segmentOf v (u++t::v) :=
  ⟨u++[t],[],by simp⟩
theorem segmentOf.trans (h : segmentOf u v) (hh : segmentOf v l) : segmentOf u l := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,y,rfl⟩ := hh
  exact ⟨x++a,b++y,by simp⟩
theorem segmentOf.subset (h : segmentOf u l) : u ⊆ l := by
  obtain ⟨a,b,rfl⟩ := h
  intro x hx
  simp [hx]

def smallOffsets (S : Finset ℕ) (m : ℕ) (l : List ℕ) : Prop :=
  ∀ u, segmentOf u l → (∀ t ∈ u, t ∉ S) → distance u < m

theorem smallOffsets.inside (h : smallOffsets S m l) (hv : segmentOf v l) :
    smallOffsets S m v := fun u hu => h u (hu.trans hv)

theorem first_large (h : Word c l) (hs : smallOffsets S m l) :
    distance l < m ∨ ∃ d t v, d < m ∧ d ≠ 1 ∧ t ∈ S ∧
      distance l = d+(t-1)+distance v ∧ v.length < l.length ∧ segmentOf v l ∧
      Word (c+10*d) (t::v) := by
  by_cases he : ∃ t ∈ l, t ∈ S
  · obtain ⟨u,t,v,hu,ht,hl⟩ : ∃ u t v, (∀ r ∈ u, r ∉ S) ∧ t ∈ S ∧ l=u++t::v := by
      clear h hs
      induction l with
      | nil => simp at he
      | cons x l ih =>
        by_cases hx : x ∉ S
        · obtain ⟨u,t,v,hu,ht,hl⟩ := ih (by simpa [hx] using he)
          refine ⟨x::u,t,v,?_,ht,by rw [hl]; rfl⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact hx
          · exact hu _ hr
        · exact ⟨[],x,l,by simp,not_not.mp hx,rfl⟩
    subst l
    obtain ⟨h1,h2⟩ := h.split
    exact .inr ⟨distance u,t,v,hs u (segmentOf.left _ _) hu,h1.not_one,ht,
      by simp [distance,add_assoc],by simp; omega,segmentOf.right _ _ _,h2⟩
  · exact .inl (hs l (segmentOf.self l) (fun t ht h' => he ⟨t,ht,h'⟩))


theorem segment_after (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + paid S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (hs.inside h6) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ paid S m c (d+(t-1)) :=
        (income_ge hr h3 h1 he).trans (single_le_sum (f := income S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem segment_total (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+paid S m c (distance l) := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.segment_after (hs.inside h6) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem segment_separation (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.segment_total hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_paid m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]


end ZeroSpacing.Word

open Finset
namespace ZeroSpacing.Word
variable {l u : List ℕ} {c L W A R i B : ℕ} {S : Finset ℕ}

def shortSmall (l : List ℕ) (W L : ℕ) : Prop :=
  ∀ u, segmentOf u l → (∀ x ∈ u, x ≤ W) → u.length < L

theorem shortSmall.inside (h : shortSmall l W L) (hu : segmentOf u l) :
    shortSmall u W L := fun v hv => h v (hv.trans hu)

theorem threshold (S : Finset ℕ) (i : ℕ) (ha : 0 < A) :
    ∃ j ≤ i+S.card, i ≤ j ∧ ∀ x ∈ S, x ≤ A^j ∨ A^(j+1) ≤ x := by
  induction cnt : S.card using Nat.strong_induction_on generalizing i S with
  | h cnt ih =>
    by_cases hh : ∃ r ∈ S, r < A^(i+1)
    · obtain ⟨r,hr,hr'⟩ := hh
      have hc := card_erase_of_mem hr
      have hp := card_pos.mpr (show S.Nonempty from ⟨r,hr⟩)
      obtain ⟨j,h1,h2,h3⟩ := ih (S.erase r).card (by omega) (S.erase r) (i+1) rfl
      refine ⟨j,by omega,by omega,?_⟩
      intro x hx
      by_cases he : x=r
      · subst x
        exact Or.inl (hr'.le.trans (Nat.pow_le_pow_right ha h2))
      · exact h3 x (mem_erase.mpr ⟨he,hx⟩)
    · exact ⟨i,by omega,le_rfl,fun x hx => .inr (le_of_not_gt fun ht => hh ⟨x,hx,ht⟩)⟩

theorem distance_size (hl : ∀ x ∈ l, x ≤ W) : distance l ≤ l.length * W := by
  induction l with
  | nil => simp [distance]
  | cons x l ih =>
    have hh := ih (fun y hy => hl y (by simp [hy]))
    have := hl x (by simp)
    simp only [distance,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega


theorem guarded_shift (h : Word c l) (hg : shortSmall l W L) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, x ≤ R) (hr : 0 < R) (hp : 0 < L)
    (ha : 40*(S.card+1)^2*L ≤ A) (hw : A^S.card ≤ W) :
    distance l ≤ A^(S.card+1)*R := by
  have ha0 : 0 < A := lt_of_lt_of_le (by positivity) ha
  obtain ⟨j,hj,_,hh⟩ := threshold S 0 ha0
  rw [zero_add] at hj
  let V := S.filter (fun x => A^(j+1) ≤ x)
  let m := L*A^j
  have hm : 0 < m := by unfold m;positivity
  have hv : V.card ≤ S.card := card_le_card (filter_subset _ _)
  have hu : 40*(V.card+1)^2*m ≤ A^(j+1) := by
    rw [pow_succ' A j,show 40*(V.card+1)^2*m = 40*(V.card+1)^2*L*A^j by unfold m;ring]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))).trans ha
  have hs' : ∀ t ∈ V, A^(j+1) ≤ t ∧ t ≤ R :=
    fun t ht => ⟨(mem_filter.mp ht).2,hs t (mem_filter.mp ht).1⟩
  have hoff : smallOffsets V m l := by
    intro u he hn
    have h2 (x : ℕ) (hx : x ∈ u) : x ≤ A^j := by
      have hh' := hl x (he.subset hx)
      exact (hh x hh').resolve_right fun hh => hn _ hx (mem_filter.mpr ⟨hh',hh⟩)
    have h3 := hg u he (fun x hx =>
      (h2 x hx).trans ((Nat.pow_le_pow_right ha0 hj).trans hw))
    exact (distance_size h2).trans_lt (Nat.mul_lt_mul_of_pos_right h3 (by positivity))
  have h4 : m ≤ A^(j+1) :=
    (Nat.le_mul_of_pos_left _ (show 0 < 40*(V.card+1)^2 by positivity)).trans hu
  apply (h.segment_separation hm hoff hs' h4
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))).trans hu)).trans
  have h5 : 6+4*V.card^2 ≤ 40*(V.card+1)^2 := by nlinarith
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.pow_le_pow_right ha0 (Nat.succ_le_succ hj)))
  have h6 := Nat.le_mul_of_pos_left R hm
  have h7 := Nat.le_mul_of_pos_right m hr
  change _ ≤ A^(j+1)*R
  linarith only [Nat.mul_le_mul_right (m*R) h5,Nat.mul_le_mul_right R hu,h6,h7]

theorem divide_small (h : Word c l) (hg : shortSmall l W L) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → shortSmall u W L → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    rw [← len]
    by_cases hm : R ∈ l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      rw [List.length_append,List.length_cons] at len ⊢
      obtain ⟨hu,hv⟩ := h.split
      have hl1 := ih u.length (by omega) hu (hg.inside (segmentOf.left _ _)) (fun x hx => hl _ (by simp [hx])) rfl
      have hl2 := ih v.length (by omega) hv.next (hg.inside (segmentOf.right _ _ _)) (fun x hx => hl _ (by simp [hx])) rfl
      rw [List.count_append,List.count_cons_self,
        show u.count R + (v.count R+1)+1 = (u.count R+1)+(v.count R+1) by omega,Nat.add_mul]
      omega
    · rw [List.count_eq_zero_of_not_mem hm,zero_add,one_mul]
      exact hb h hg (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx,hl x hx⟩)



theorem guarded_count (h : Word c l) (hg : shortSmall l W L)
    (hl : ∀ x ∈ l, x ∈ S) (hs : ∀ x ∈ S, 1 < x) (hp : 0 < L)
    (ha : 40*(S.card+1)^2*L ≤ A) (hw : A^S.card ≤ W) :
    l.length+1 ≤ A^(S.card*(S.card+2)) := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans
    ((Nat.le_mul_of_pos_right _ hp).trans ha)
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(S.card+2) := by
        let C := A^(S.card+1)
        have h2 : distance l ≤ C*R := h.guarded_shift hg hl
          (fun r h => le_max' S r h) (by omega) hp ha hw
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2,mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ' A (S.card+1)]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      let k := (S.erase R).card
      have h6 : l.length+1 ≤ (l.count R+1)*A^(k*(k+2)) := by
        apply h.divide_small hg hl
        intro d u hu hv ht
        exact ih (S.erase R).card (by omega) hu hv ht (fun x hx => hs _ (mem_erase.mp hx).2)
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by omega) _))).trans ha)
          ((Nat.pow_le_pow_right ha0 (by omega)).trans hw) rfl
      apply h6.trans
      apply (Nat.mul_le_mul_right _ (show l.count R+1 ≤ A^(S.card+2) from h1)).trans
      rw [←pow_add]
      apply Nat.pow_le_pow_right ha0
      rw [show S.card=k+1 from h5.symm]
      nlinarith
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

inductive Records (u : ℕ) : ℕ → List ℕ → Prop
  | start : Records u u []
  | idle {t : ℕ} {l : List ℕ} (h : Records u t l) (hg : g t = 1) : Records u (t+1) l
  | hit {t : ℕ} {l : List ℕ} (h : Records u t l) (hg : 1 < g t) : Records u (t+1) (g t :: l)

namespace Records
variable {u t : ℕ} {l x y : List ℕ}

theorem le (h : Records u t l) : u ≤ t := by
  induction h <;> omega

theorem size (h : Records u t l) : J t = J u+l.length := by
  induction h with
  | start => simp
  | @idle t l h hg ih => rw [J.eq_2 t,if_neg (by omega),ih,add_zero]
  | @hit t l h hg ih => rw [J.eq_2 t,if_pos hg,ih,List.length_cons,add_assoc]

theorem cut (h : Records u t l) (he : l = x++y) :
    ∃ v, Records u v y ∧ Records v t x := by
  induction h generalizing x with
  | start =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨u,.start,.start⟩
  | idle _ hg ih =>
    obtain ⟨v,h1,h2⟩ := ih he
    exact ⟨v,h1,h2.idle hg⟩
  | @hit t l h hg ih =>
    cases x with
    | nil =>
      simp at he
      subst y
      exact ⟨t+1,h.hit hg,.start⟩
    | cons r x =>
      obtain ⟨rfl,hh⟩ := List.cons.inj he
      obtain ⟨v,h1,h2⟩ := ih hh
      exact ⟨v,h1,h2.hit hg⟩

theorem block (h : Records u t l) (hs : Word.segmentOf x l) :
    ∃ i j, u ≤ i ∧ j ≤ t ∧ Records i j x := by
  obtain ⟨a,b,rfl⟩ := hs
  obtain ⟨i,h1,h2⟩ := h.cut rfl
  obtain ⟨j,h3,h4⟩ := h2.cut rfl
  exact ⟨i,j,h1.le,h4.le,h3⟩

theorem mem (h : Records u t l) {r : ℕ} (hr : r ∈ l) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction h with
  | start => simp at hr
  | idle _ _ ih =>
    obtain ⟨i,h1,h2,h3,h4⟩ := ih hr
    exact ⟨i,h1,by omega,h3,h4⟩
  | @hit t l h hg ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨t,h.le,by omega,hg,rfl⟩
    obtain ⟨i,h1,h2,h3,h4⟩ := ih hr
    exact ⟨i,h1,by omega,h3,h4⟩
end Records


theorem Cycle.full_record {b n u t : ℕ} (h : Cycle b n) (hu : b < u)
    (ht : u ≤ t) (hi : t ≤ n) : ∃ l, Records u t l ∧ Word (C t) l := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.start,.nil _⟩
  | succ t ht ih =>
    obtain ⟨l,hr,hw⟩ := ih (by omega)
    have hs := h.advance (hu.trans_le ht) hi
    have hg := h.pos_g (hu.trans_le ht) hi
    by_cases he : 1 < g t
    · have hx : (X t).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,hr.hit he,Word.link he (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
    · exact ⟨l,hr.idle (by omega),(show C t = C (t+1) by unfold C X; omega) ▸ hw⟩

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nextLevel (b n t : ℕ) := X t + 5*a t - 5*gapTime b n t

theorem Cycle.idle_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n) (hg : g t = 1) :
    nextLevel b n (t+1) = nextLevel b n t := by
  have ha := h.advance ht hn
  have he : ¬(b < t ∧ selectAt (events b n) t) := by unfold selectAt;omega
  have := (previousAt_bound (events b n) ht).2
  unfold nextLevel gapTime X
  rw [previousAt.eq_2,if_neg he]
  omega

theorem Cycle.exact_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n)
    (hg : 1 < g t) (hd : gapTime b n t = g t) :
    nextLevel b n (t+1) = nextLevel b n t + 5 ∧ g t ∣ nextLevel b n t := by
  have ha := h.advance ht hn
  have he : b < t ∧ selectAt (events b n) t :=
    ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hg⟩,hg⟩
  have h1 : nextLevel b n t = X t + 5*a (t+1) := by rw [nextLevel,hd];omega
  rw [h1]
  constructor
  · rw [nextLevel,gapTime,previousAt.eq_2,if_pos he]
    unfold X;omega
  · apply dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right _ _)
    exact (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
      (ha.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))

theorem Cycle.exact_cover {b n u t : ℕ} {l : List ℕ} (h : Cycle b n) (hrec : Records u t l)
    (hu : b < u) (ht : t ≤ n)
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → gapTime b n i = g i) :
    nextLevel b n t = nextLevel b n u + 5*l.length ∧
    ∀ j < l.length, ∃ p ∈ l, p ∣ nextLevel b n u + 5*j := by
  induction hrec with
  | start => simp
  | @idle t l hr hg ih =>
    rw [h.idle_level (hu.trans_le hr.le) ht hg]
    exact ih (by omega) (fun i hi hi' => hc i hi (by omega))
  | @hit t l hr hg ih =>
    obtain ⟨h1,h2⟩ := ih (by omega) (fun i hi hi' => hc i hi (by omega))
    obtain ⟨h3,h4⟩ := h.exact_level (hu.trans_le hr.le) ht hg (hc t hr.le (by omega) hg)
    rw [h1] at h4
    rw [List.length_cons]
    refine ⟨by omega,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (show j ≤ l.length by omega) with rfl|hl
    · exact ⟨g t,by simp,h4⟩
    · obtain ⟨p,hp,hd⟩ := h2 j hl
      exact ⟨p,List.mem_cons_of_mem _ hp,hd⟩


theorem sieve_coarse {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5) :
    sieveD S ≤ 2^S.card * sieveA S := by
  have hh : ∀ p ∈ S, p ≤ 2*(p-1) := by
    intro p hp
    have := (hs p hp).1.one_lt
    omega
  have hv := prod_le_prod' hh
  rw [prod_mul_distrib,prod_const] at hv
  exact hv

theorem covered_length {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5)
    {u N : ℕ} (hc : ∀ j < N, ∃ p ∈ S, p ∣ u+5*j) : N < 4^S.card := by
  have he : survivors S u 5 N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hl,hnd⟩ := survivors_mem.mp hj
    obtain ⟨p,hp,hd⟩ := hc j hl
    exact hnd p hp hd
  have hd : 0 < sieveD S := prod_pos (fun p hp => (hs p hp).1.pos)
  have hv := (sieve_accuracy S u 5 N hs).2
  rw [he,card_empty,mul_zero,zero_add] at hv
  apply Nat.lt_of_mul_lt_mul_left
  calc
    sieveA S * N < sieveD S * 2^S.card := by omega
    _ ≤ (2^S.card*sieveA S)*2^S.card := Nat.mul_le_mul_right _ (sieve_coarse hs)
    _ = sieveA S * 4^S.card := by rw [show 4=2*2 by decide,mul_pow];ring

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem Records.contains {u t i : ℕ} {l : List ℕ} (h : Records u t l)
    (hu : u ≤ i) (ht : i < t) (hi : 1 < g i) : g i ∈ l := by
  induction h with
  | start => omega
  | @idle t l h hg ih =>
    have hn : i ≠ t := by rintro rfl;omega
    exact ih (by omega)
  | @hit t l h hg ih =>
    rcases eq_or_lt_of_le (show i ≤ t by omega) with rfl|hl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl)

theorem closePrime.exact {b n w i : ℕ} (h : closePrime b n w i) (hl : g i ≤ w+1) :
    gapTime b n i = g i := by
  obtain ⟨_,e,he,he',_⟩ := h
  by_cases hp : 0 < e
  · have := Nat.le_mul_of_pos_right (w+1) hp
    omega
  omega

theorem Records.primes {b n w u t : ℕ} {l : List ℕ} (h : Records u t l)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i) :
    ∀ p ∈ l.toFinset, Nat.Prime p ∧ Nat.Coprime p 5 := by
  intro p hp
  obtain ⟨i,h1,h2,h3,rfl⟩ := h.mem (List.mem_toFinset.mp hp)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  exact ⟨(he i h1 h2 h3).1,(hx.of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right (by decide)⟩

theorem Cycle.short_exact {b n w u t : ℕ} {l : List ℕ} (h : Cycle b n)
    (hu : b < u) (ht : t ≤ n) (hr : Records u t l)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i) :
    Word.shortSmall l w (4^l.toFinset.card) := by
  intro v hv ha
  obtain ⟨x,y,hx,hy,hv'⟩ := hr.block hv
  have hc : ∀ i, x ≤ i → i < y → 1 < g i → gapTime b n i = g i := by
    intro i h1 h2 hg
    exact (he i (hx.trans h1) (h2.trans_le hy) hg).exact ((ha _ (hv'.contains h1 h2 hg)).trans (by omega))
  have hh := (h.exact_cover hv' (hu.trans_le hx) (hy.trans ht) hc).2
  apply covered_length (hr.primes he) (u:=nextLevel b n x)
  intro j hj
  obtain ⟨p,hp,hd⟩ := hh j hj
  exact ⟨p,List.mem_toFinset.mpr (hv.subset hp),hd⟩


def alphabetBase (s : ℕ) := 40*(s+1)^2*4^s
def alphabetBound (s : ℕ) := alphabetBase s ^ (s*(s+2))

theorem base_pos (s : ℕ) : 0 < alphabetBase s := by unfold alphabetBase; positivity

theorem alphabet_mono {s r : ℕ} (hs : s ≤ r) : alphabetBound s ≤ alphabetBound r := by
  apply le_trans (Nat.pow_le_pow_left (show alphabetBase s ≤ alphabetBase r from
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_right (by decide) hs)) _)
  exact Nat.pow_le_pow_right (base_pos _) (Nat.mul_le_mul hs (by omega))

theorem Cycle.diverse {b n z : ℕ} (h : Cycle b n) (hs : PrimeStretch b n z) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧ (∀ p ∈ S, Nat.Prime p) ∧ 2^z < alphabetBound S.card := by
  obtain ⟨u,t,hu,hut,ht,hj,he⟩ := hs
  obtain ⟨l,hr,hw⟩ := h.full_record hu hut ht
  let S := l.toFinset
  have hp := hr.primes he
  refine ⟨S,?_,fun p hv => (hp p hv).1,?_⟩
  · intro p hv
    obtain ⟨i,h1,h2,hg,rfl⟩ := hr.mem (List.mem_toFinset.mp hv)
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hu.trans_le h1,h2.trans_le ht⟩,hg⟩)
  have hl : 2^z ≤ l.length := by have := hr.size;omega
  by_cases hc : alphabetBase S.card^S.card ≤ 2^(2*z)
  · have hh := h.short_exact hu ht hr he
    have h1 := hw.guarded_count hh (fun _ hx => List.mem_toFinset.mpr hx)
      (fun p h => (hp p h).1.one_lt) (by positivity) le_rfl hc
    exact (Nat.lt_succ_of_le hl).trans_le h1
  · have hh : 2^z ≤ (2:ℕ)^(2*z) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (hh.trans_lt (not_le.mp hc)).trans_le (Nat.pow_le_pow_right (base_pos _)
      (Nat.le_mul_of_pos_right _ (by omega)))

def primeEvents (b n : ℕ) := (sizes b n).filter Nat.Prime

theorem Cycle.diverse_count {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hr : RatioFour b n) : 2^(stretchExp b) < alphabetBound (primeEvents b n).card := by
  obtain ⟨S,h1,h2,h3⟩ := h.diverse (h.prime_stretch hc hr)
  exact h3.trans_le (alphabet_mono (card_le_card (show S ⊆ primeEvents b n from
    fun p hp => mem_filter.mpr ⟨h1 hp,h2 p hp⟩)))

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def farSet (H : ℕ) := (smallSet H).filter fun p => 11 < p
def farWeight (p : ℕ) := (100000+p-1)/p

theorem farSet_next (n : ℕ) :
    farSet (n+1) = if 11 < n+1 ∧ (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (farSet n) else farSet n := by
  unfold farSet
  rw [smallSet_next]
  by_cases h : (n+1).Prime ∧ (n+1).Coprime 10
  · rw [if_pos h,filter_insert]
    by_cases hp : 11 < n+1
    · rw [if_pos hp,if_pos ⟨hp,h⟩]
    · rw [if_neg hp,if_neg (fun hh => hp hh.1)]
  · simp [h]

def farVec : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := 2*n+3
    let v := farVec n
    if 11 < p ∧ cutPrime p ∧ p.Coprime 10 then
      (v.1+1,farWeight p + v.2)
    else v

theorem farVec_ok (n : ℕ) :
    farVec n = ((farSet (2*n+1)).card,∑ p ∈ farSet (2*n+1), farWeight p) := by
  induction n with
  | zero => simp [farVec,farSet,smallSet_one]
  | succ n ih =>
    have he : farSet (2*n+2) = farSet (2*n+1) := by unfold farSet;rw [smallSet_even]
    rw [show 2*n.succ+1=2*n+2+1 by omega,farSet_next,he,farVec]
    rw [ih,show 2*n+3=2*n+2+1 by omega]
    simp only [cutPrime_ok]
    split
    · have hn : 2*n+2+1 ∉ farSet (2*n+1) := by rw [farSet,mem_filter,smallSet_mem];omega
      rw [card_insert_of_notMem hn,sum_insert hn]
    · rfl

theorem core_data : sieveD (smallSet 11) = 231 ∧ sieveA (smallSet 11) = 120 ∧
    (smallSet 11).card = 3 := by
  have hh := (sieveVec_correct 5).symm.trans (show sieveVec 5 = (231,120,3) by decide +kernel)
  exact Prod.mk.inj hh |>.imp_right (fun h => Prod.mk.inj h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem far_data : (farSet 1024).card = 167 ∧ (∑ p ∈ farSet 1024, farWeight p) = 93574 := by
  have hh := (farVec_ok 511).symm.trans (show farVec 511 = (167,93574) by decide +kernel)
  have he : farSet 1024 = farSet (2*511+1) := by unfold farSet;exact congrArg (Finset.filter (fun p => 11 < p)) (smallSet_even 511)
  rw [he]
  exact Prod.mk.inj hh

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem far_weight_bound {p : ℕ} (hp : 0 < p) : 100000 ≤ p*farWeight p := by
  have := Nat.lt_mul_div_succ (100000+p-1) hp
  rw [mul_add,mul_one] at this
  unfold farWeight;omega

def coreClass (u N p : ℕ) :=
  (survivors (smallSet 11) u 5 N).filter fun i => p ∣ u+5*i

theorem core_class_bound {H : ℕ} (u N : ℕ) {p : ℕ} (hp : p ∈ farSet H) :
    100000*231*(coreClass u N p).card ≤ 120*N*farWeight p + 100000*1737 := by
  obtain ⟨he,hp'⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := smallSet_data _ _ he
  obtain ⟨z,hz,hf⟩ := progression_residue h1.pos h2 u
  have hs : ∀ q ∈ smallSet 11, Nat.Prime q ∧ Nat.Coprime q (5*p) := by
    intro q hq
    have := (smallSet_mem.mp hq).1
    obtain ⟨ha,hb⟩ := smallSet_data _ _ hq
    exact ⟨ha,hb.mul_right ((Nat.coprime_primes ha h1).mpr (by omega))⟩
  have hv := (sieve_accuracy _ (u+5*z) _ (residueLen z p N) hs).1
  rw [survivors_residue _ u 5 N hz hf,core_data.1,core_data.2.1,core_data.2.2] at hv
  have hh : 100000*residueLen z p N ≤ N*farWeight p + 100000 := by
    apply Nat.le_of_mul_le_mul_left _ h1.pos
    linarith only [Nat.mul_le_mul_left N (far_weight_bound h1.pos),
      Nat.mul_le_mul_left 100000 (residueLen_error hz N).2]
  unfold coreClass
  linarith only [hh,hv]


theorem no_full_cover {H u N : ℕ} (hf : (farSet H).card = 167 ∧ (∑ p ∈ farSet H, farWeight p) = 93574) (hc : ∀ i < N, ∃ p ∈ smallSet H, p ∣ u+5*i) :
    N < 65536 := by
  have hs : survivors (smallSet 11) u 5 N ⊆ (farSet H).biUnion (coreClass u N) := by
    intro i hi
    obtain ⟨h1,h2⟩ := survivors_mem.mp hi
    obtain ⟨p,hp,hd⟩ := hc i h1
    have hm : 11 < p := by
      by_contra! hn
      exact h2 _ (smallSet_mem.mpr ⟨hn,(smallSet_mem.mp hp).2⟩) hd
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hm⟩,mem_filter.mpr ⟨hi,hd⟩⟩
  have hh := Nat.mul_le_mul_left (100000*231) ((card_le_card hs).trans card_biUnion_le)
  rw [mul_sum] at hh
  have hv := hh.trans (sum_le_sum (fun p hp => core_class_bound u N hp))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,hf.1,hf.2] at hv
  have hl := (sieve_accuracy _ u 5 N (smallSet_data 11)).2
  rw [core_data.1,core_data.2.1,core_data.2.2] at hl
  omega

theorem Cycle.bounded_close_gen {H b n u t : ℕ} (hf : (farSet H).card = 167 ∧ (∑ p ∈ farSet H, farWeight p) = 93574) (h : Cycle b n)
    (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n H i ∧ g i ≤ H) :
    J t < J u + 65536 := by
  obtain ⟨l,hr,_⟩ := h.full_record hu hut ht
  have hh := (h.exact_cover hr hu ht (by
    intro i hi hti hg
    obtain ⟨h1,h2⟩ := he i hi hti hg
    exact h1.exact (by omega))).2
  rw [hr.size]
  apply Nat.add_lt_add_left
  apply no_full_cover (u:=nextLevel b n u) hf
  intro j hj
  obtain ⟨p,hp,hd⟩ := hh j hj
  obtain ⟨i,h1,h2,h3,rfl⟩ := hr.mem hp
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  obtain ⟨hc,hg⟩ := he i h1 h2 h3
  exact ⟨_,smallSet_mem.mpr ⟨hg,hc.1,hx.of_dvd_left (Nat.gcd_dvd_right _ _)⟩,hd⟩

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bigPrimes (b n : ℕ) :=
  (events b n).filter fun i => (g i).Prime ∧ 1024 < g i

theorem Cycle.cuts1024 {b n : ℕ} (h : Cycle b n) :
    K b n+1 ≤ 65536*((loose b n 1024).card+(bigPrimes b n).card+1) := by
  let A := fun i => closePrime b n 1024 i ∧ g i ≤ 1024
  have hs : shortIndex b n A 65536 :=
    fun _ _ hu hut ht he => Cycle.bounded_close_gen (H:=1024) far_data h hu hut ht he
  let E := loose b n 1024 ∪ bigPrimes b n
  have hE : E ⊆ events b n := union_subset (filter_subset _ _) (filter_subset _ _)
  have hv := hs.bound (show b < b+1 by omega) h.lt le_rfl E
    (fun i hi => (mem_events.mp (hE hi)).1) (by
      intro i hi hit hg hn
      have hm := mem_events.mpr (show (b < i ∧ i < n) ∧ 1 < g i from ⟨⟨hi,hit⟩,hg⟩)
      have hc := h.close_prime (by decide : 10 ≤ 1024) hm (fun h => hn (mem_union_left _ h))
      exact ⟨hc,le_of_not_gt (fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hm,hc.1,h⟩)))⟩)
  have : E.card ≤ (loose b n 1024).card+(bigPrimes b n).card := card_union_le _ _
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K;omega

theorem Cycle.time_four_stronger {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+7) * (T b n + 1) := by
  have h1 := h.high_count hr (by omega : 0 < m) hl
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.sqrt_eq'] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+1)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_succ]
    have h3 : 20 ≤ (2:ℕ)^(4*m) := le_trans (by decide : 20 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    linarith only [hk,Nat.mul_le_mul_right (T b n) h3,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+1)=9*m+7 by omega]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem count_four {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+10 ≤ Nat.log 2 (X b)/2) : 2^j ≤ K b n+1 := by
  by_contra! hk
  have hs : 0 < B b := Nat.le_sqrt.mpr (by unfold X;omega : 1*1 ≤ 11*X b+10)
  have ht : T b n+1 ≤ 2^(j+(Nat.log 2 (X b)/2+3)) := by
    have h1 : T b n ≤ (K b n+1)*B b := h.time_bound hc
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (by omega : K b n+1+1 ≤ 2^j) (sqrt_log_cap h.pos))
    rw [Nat.succ_mul]
    omega
  have hv := (h.time_four_stronger hr hm hl).trans_le (Nat.mul_le_mul_left _ ht)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega

theorem many_big {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (bigPrimes b n).card := by
  have hk := h.count_four hc hr hm hl (by omega : 9*m+(j+17)+10 ≤ Nat.log 2 (X b)/2)
  have hv : (loose b n 1024).card < 2^j := by
    apply (h.loose_card hr (by decide : 0 < 1024)).trans_le
    have h1 : 1024*(4*(Nat.log 2 (X b)+1)) ≤ 1024*(4*2^(m+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hl (cubic_ceiling hm)))
    apply h1.trans
    rw [show 1024*(4*2^(m+2)) = 2^(m+14) by
      rw [show m+14=m+2+12 by omega,pow_add 2 (m+2) 12]; ring]
    exact Nat.pow_le_pow_right (by decide) hmj
  have hh := h.cuts1024
  rw [pow_add 2 j 17] at hk
  omega

theorem two_million (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (bigPrimes b n).card := by
  have hl := h.log_lower hc
  let m := 7+(Nat.log 2 (X b)-222)/48
  have hm : 7 ≤ m := by unfold m;omega
  have hv := h.many_big hc hr hm (stretch_scale hl).1
    (by unfold m;omega : 9*m+(m+14)+27 ≤ Nat.log 2 (X b)/2) le_rfl
  exact le_trans (show 2097152 = (2:ℕ)^21 by decide).le
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hv)

end Cycle

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nearlyMax (b n : ℕ) := bigPrimes b n \ loose b n 1024
def correction (b m : ℕ) := 2^(Nat.log 2 (X b)/2-10*m-31)
def logScale (b : ℕ) := 7+(Nat.log 2 (X b)-222)/48

theorem Cycle.cuts_tight {b n : ℕ} (h : Cycle b n) :
    K b n+1 ≤ 65536*((loose b n 1024).card+(nearlyMax b n).card+1) := by
  let A := fun i => closePrime b n 1024 i ∧ g i ≤ 1024
  have hs : shortIndex b n A 65536 :=
    fun _ _ hu hut ht he => Cycle.bounded_close_gen (H:=1024) far_data h hu hut ht he
  let E := loose b n 1024 ∪ bigPrimes b n
  have hE : E ⊆ events b n := union_subset (filter_subset _ _) (filter_subset _ _)
  have hv := hs.bound (show b < b+1 by omega) h.lt le_rfl E
    (fun i hi => (mem_events.mp (hE hi)).1) (by
      intro i hi hit hg hn
      have hm := mem_events.mpr (show (b < i ∧ i < n) ∧ 1 < g i from ⟨⟨hi,hit⟩,hg⟩)
      have hc := h.close_prime (by decide : 10 ≤ 1024) hm (fun h => hn (mem_union_left _ h))
      exact ⟨hc,le_of_not_gt (fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hm,hc.1,h⟩)))⟩)
  have this : E.card ≤ (loose b n 1024).card+(nearlyMax b n).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    simp only [E,mem_union,nearlyMax,mem_sdiff] at *
    tauto
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K;omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem tight_count (hc : ¬(X n).Prime) (hr : RatioFour b n)
    {m : ℕ} (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    correction b m * (4*(Nat.log 2 (X b)+1)) ≤ (nearlyMax b n).card := by
  let d := Nat.log 2 (X b)/2-10*m-31
  have hd : 10 ≤ d := by unfold d;omega
  have hk := h.count_four hc hr hm hl (by unfold d;omega :
    9*m+(d+(m+4)+17)+10 ≤ Nat.log 2 (X b)/2)
  have h1 : 4*(Nat.log 2 (X b)+1) ≤ 2^(m+4) := by
    have hh : Nat.log 2 (X b)+1 ≤ 2^(m+2) := le_trans hl (cubic_ceiling hm)
    rw [show m+4=m+2+2 by omega,pow_add 2 (m+2)]
    omega
  have hv := h.loose_card hr (by decide : 0 < 1024)
  have h2 : 1024 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have h3 := hv.trans_le (Nat.mul_le_mul h2 h1)
  have hh := h.cuts_tight
  rw [pow_add 2 _ 17,pow_add 2 d] at hk
  apply le_trans (Nat.mul_le_mul_left (2^d) h1)
  omega


theorem correction_ratio (hc : ¬(X n).Prime)
    {m : ℕ} (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    correction b m ^ (nearlyMax b n).card * ((X b)^4*gapProd b n) <
      (correction b m+1)^(nearlyMax b n).card * volume b n := by
  let D := correction b m
  let M := (nearlyMax b n).card
  have hd : 0 < D := by unfold D correction; positivity
  by_cases hr : RatioFour b n
  · have hh := ratio_block hd _ (h.tight_count hc hr hm hl hj)
    have hp : (X b)^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have hv : gapProd b n ≤ volume b n := by simpa using h.fast_product 0
    calc
      _ = ((X b)^4*D^M)*gapProd b n := by rw [←mul_assoc,mul_comm (correction b m ^ _)]
      _ < (D+1)^M*gapProd b n := Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < D^M)).trans_le hh)
        (gapProd_pos _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  · exact (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hr)
      (by positivity : 0 < D^M)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end Cycle

def adjustedBound (b n : ℕ) :=
  (correction b (logScale b)+1)^(nearlyMax b n).card * volume b n ≤
    correction b (logScale b) ^ (nearlyMax b n).card * ((X b)^4*gapProd b n)

theorem Cycle.adjusted {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) : ¬adjustedBound b n := by
  have hh := h.log_lower hc
  exact not_le.mpr (h.correction_ratio hc (by unfold logScale; omega : 7 ≤ logScale b)
    (stretch_scale hh).1 (by unfold logScale;omega))

theorem of_adjusted (hf : ∀ b n, Restrictions b n → adjustedBound b n) :
    ∀ n, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  exact by_contra fun hc => hr.chain.adjusted hc (hf b n hr)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def lostTime (b n u t : ℕ) :=
  ∑ i ∈ Ico u t, if 1 < g i then g i-gapTime b n i else 0

def jumpLevel (i : ℕ) := X i + 5*a (i+1)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem level_at_jump {i : ℕ} (hi : i ∈ events b n) :
    nextLevel b n (i+1) = jumpLevel i+5 ∧ g i ∣ jumpLevel i := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have he : b < i ∧ selectAt (events b n) i := ⟨hl,hi,hg⟩
  constructor
  · rw [nextLevel,gapTime,previousAt.eq_2,if_pos he]
    unfold jumpLevel X;omega
  · have ha := h.advance hl hr
    apply dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right _ _)
    exact (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr
      (ha.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))

theorem level_balance {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n) :
    nextLevel b n t + 5*lostTime b n u t + 5*J u =
      nextLevel b n u + 5*J t := by
  induction t,hut using Nat.le_induction with
  | base => simp [lostTime]
  | succ t hut ih =>
    specialize ih (by omega)
    have hl := hu.trans_le hut
    unfold lostTime at *
    rw [sum_Ico_succ_top hut,J.eq_2 t]
    by_cases he : 1 < g t
    · rw [if_pos he,if_pos he]
      have hi := mem_events.mpr (show (b < t ∧ t < n) ∧ 1 < g t from ⟨⟨hl,ht⟩,he⟩)
      rw [(h.level_at_jump hi).1]
      have ha := h.advance hl ht
      have hh := (h.gap_control hi).1
      unfold nextLevel jumpLevel at *
      omega
    · have hg : g t = 1 := by have := h.pos_g hl ht;omega
      rw [if_neg he,if_neg he,h.idle_level hl ht hg]
      omega

theorem repeated_balance {i j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j) :
    jumpLevel j + 5*lostTime b n (i+1) (j+1) = jumpLevel i + 5*(J (j+1)-J (i+1)) := by
  have hl := (mem_events.mp hi).1.1
  have hv := h.level_balance (by omega : b < i+1) (show i+1 ≤ j+1 by omega) (mem_events.mp hj).1.2
  rw [(h.level_at_jump hi).1,(h.level_at_jump hj).1] at hv
  have := jmono (show i+1 ≤ j+1 by omega)
  omega


theorem repeat_congr {i j p : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i ≤ j) (hp : p ∣ g i) (hq : p ∣ g j) :
    lostTime b n (i+1) (j+1) ≡ J (j+1)-J (i+1) [MOD p] := by
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  have hc : p.Coprime 5 :=
    (hx.of_dvd_left (hp.trans (Nat.gcd_dvd_right _ _))).of_dvd_right (by decide)
  have h1 := Nat.modEq_zero_iff_dvd.mpr (hp.trans (h.level_at_jump hi).2)
  have h2 := Nat.modEq_zero_iff_dvd.mpr (hq.trans (h.level_at_jump hj).2)
  exact Nat.ModEq.cancel_left_of_coprime hc ((h2.trans h1.symm).add_left_cancel
    (by rw [h.repeated_balance hi hj hij]))

end Cycle

theorem loss_cap {b n u t w R : ℕ} (hut : u ≤ t)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i ∧ g i ≤ R) :
    (w+1)*lostTime b n u t ≤ (J t - J u)*R := by
  induction t,hut using Nat.le_induction with
  | base => simp [lostTime]
  | succ t hut ih =>
    specialize ih (fun i hi ht => hf i hi (by omega))
    unfold lostTime at *
    rw [sum_Ico_succ_top hut,J.eq_2 t]
    by_cases hg : 1 < g t
    · rw [if_pos hg,if_pos hg,Nat.mul_add]
      obtain ⟨⟨_,e,he,he',_⟩,hR⟩ := hf t hut (by omega) hg
      have := jmono hut
      rw [show g t-gapTime b n t = e by omega,
        show J t+1-J u=J t-J u+1 by omega,Nat.succ_mul (J t-J u) R]
      omega
    · rw [if_neg hg,if_neg hg,add_zero,add_zero]
      exact ih


theorem Cycle.return_level {b n i j w p R : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j)
    (hp : p ∣ g i) (hq : p ∣ g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ R)
    (hk : J (j+1)-J (i+1) < p) (hc : (J (j+1)-J (i+1))*R < (w+1)*p) :
    lostTime b n (i+1) (j+1) = J (j+1)-J (i+1) ∧
    jumpLevel j = jumpLevel i ∧ a (j+1)+2*(j-i) = a (i+1) := by
  have hv := loss_cap (b:=b) (n:=n) (w:=w) (R:=R) (show i+1 ≤ j+1 by omega)
    (fun t ht ht' => hf t ht (by omega))
  have hl := Nat.lt_of_mul_lt_mul_left (hv.trans_lt hc)
  have he := (h.repeat_congr hi hj hij hp hq).eq_of_lt_of_lt hl hk
  have hh := h.repeated_balance hi hj hij
  unfold jumpLevel X at *
  omega

theorem Cycle.return_max {b n i j w : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j) (he : g i = g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ g i)
    (hk : J (j+1)-J (i+1) ≤ w) (hw : w < g i) :
    lostTime b n (i+1) (j+1) = J (j+1)-J (i+1) ∧
    jumpLevel j = jumpLevel i ∧ a (j+1)+2*(j-i) = a (i+1) :=
  h.return_level hi hj hij (dvd_refl (g i)) (dvd_of_eq he) hf (by omega)
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem x_coprime (t : ℕ) : (X t).Coprime 10 := by
  rw [X,add_comm,Nat.coprime_add_mul_left_left];decide

theorem x_time_mod {i j p : ℕ} (hij : i ≤ j) (hp : p.Coprime 10)
    (hx : X i ≡ X j [MOD p]) : p ∣ j-i := by
  have hd := (Nat.modEq_iff_dvd' (by unfold X;omega : X i ≤ X j)).mp hx
  rw [show X j-X i=10*(j-i) by unfold X;omega] at hd
  exact hp.dvd_of_dvd_mul_left hd

theorem drift_even (i j : ℕ) : 2 ∣ drift i j := by
  apply Finset.dvd_sum
  intro t _
  have hc : (g t).Coprime 10 := (x_coprime t).of_dvd_left (Nat.gcd_dvd_right _ _)
  have hn : ¬2 ∣ g t := by
    intro h
    exact absurd (hc.of_dvd_left h) (by decide)
  omega

theorem drift_card {i j p : ℕ} (hij : i ≤ j)
    (hf : ∀ t, i ≤ t → t < j → 1 < g t → g t ≤ p) :
    drift i j ≤ (J j-J i)*(p-1) := by
  induction j,hij using Nat.le_induction with
  | base => simp [drift]
  | succ j hij ih =>
    specialize ih (fun t h1 h2 => hf t h1 (by omega))
    unfold drift at *
    rw [sum_Ico_succ_top hij,J.eq_2 j]
    by_cases hg : 1 < g j
    · have := jmono hij
      have := hf j hij (by omega) hg
      rw [if_pos hg,show J j+1-J i=J j-J i+1 by omega,Nat.succ_mul]
      omega
    · rw [if_neg hg,add_zero]
      omega


theorem Cycle.return_pair {b n i j w q : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i < j) (he : g i = g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ g i)
    (hk : J (j+1)-J (i+1) ≤ w) (hw : w < g i)
    (hq : q.Coprime 10) (hq' : 0 < q) (hpq : (g i).Coprime q) (hx : X i % q = X j % q) :
    2*q < J (j+1)-J (i+1) := by
  have h0 := (h.return_max hi hj hij.le he hf hk hw).2.2
  obtain ⟨⟨hl,_⟩,hg⟩ := mem_events.mp hi
  have h1 := h.shift_candidate (by omega : b < i+1) (by omega : i+1 ≤ j+1)
    (mem_events.mp hj).1.2
  have hd : drift (i+1) (j+1) = j-i := by unfold C X at h1;omega
  have ha : 2 ∣ j-i := hd ▸ drift_even _ _
  have hp : (g i).Coprime 10 := (x_coprime i).of_dvd_left (Nat.gcd_dvd_right _ _)
  have h2 := x_time_mod hij.le hp (by
    change X i % g i = X j % g i
    rw [Nat.mod_eq_zero_of_dvd (show g i ∣ X i from Nat.gcd_dvd_right _ _),he,
      Nat.mod_eq_zero_of_dvd (show g j ∣ X j from Nat.gcd_dvd_right _ _)])
  have h3 := x_time_mod hij.le hq hx
  have hc : (2*q).Coprime (g i) :=
    (hp.symm.of_dvd_left (by decide : 2 ∣ 10)).mul_left hpq.symm
  have h4 := hc.mul_dvd_of_dvd_of_dvd
    ((hq.symm.of_dvd_left (by decide : 2 ∣ 10)).mul_dvd_of_dvd_of_dvd ha h3) h2
  have h5 := drift_card (p:=g i) (by omega : i+1 ≤ j+1)
    (fun t ht ht' hu => (hf t ht (by omega) hu).2)
  have h6 := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) h4
  rw [hd] at h5
  by_contra! hh
  have h7 := Nat.mul_le_mul_right (g i-1) hh
  have h8 := Nat.mul_lt_mul_of_pos_left (by omega : g i-1 < g i) (by positivity : 0 < 2*q)
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
theorem many_near {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (nearlyMax b n).card := by
  have hk := h.count_four hc hr hm hl (by omega : 9*m+(j+17)+10 ≤ Nat.log 2 (X b)/2)
  have hv : (loose b n 1024).card < 2^j := by
    apply (h.loose_card hr (by decide : 0 < 1024)).trans_le
    have h1 : 1024*(4*(Nat.log 2 (X b)+1)) ≤ 1024*(4*2^(m+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hl (cubic_ceiling hm)))
    apply h1.trans
    rw [show 1024*(4*2^(m+2)) = 2^(m+14) by
      rw [show m+14=m+2+12 by omega,pow_add 2 (m+2) 12]; ring]
    exact Nat.pow_le_pow_right (by decide) hmj
  have hh := h.cuts_tight
  rw [pow_add 2 j 17] at hk
  omega

theorem million_near (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (nearlyMax b n).card := by
  have hl := h.log_lower hc
  let m := 7+(Nat.log 2 (X b)-222)/48
  have hm : 7 ≤ m := by unfold m;omega
  have hv := h.many_near hc hr hm (stretch_scale hl).1
    (by unfold m;omega : 9*m+(m+14)+27 ≤ Nat.log 2 (X b)/2) le_rfl
  exact le_trans (show 2097152 = (2:ℕ)^21 by decide).le
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hv)


end Cycle

structure NarrowCycle (b n : ℕ) : Prop extends Restrictions b n where
  late : 222 ≤ Nat.log 2 (X b)
  short_time : 1000*T b n < 501*X b
  small_output : 100*X n < 601*X b
  no_level : ∀ j < excessTime b n, ¬(crossLevel b j).Prime
  count' : 387 ≤ K b n
  log_count : (Nat.log 2 (X b))^2 < 196*K b n
  log_large : (K b n)^4 ≤ X b → (Nat.log 2 (X b))^2 < 729*G b n
  log_weight : (Nat.log 2 (X b))^3 < 512*bitSum b n
  min376 : K b n ≤ 1000 → 376 ≤ G b n
  min301 : K b n ≤ 10^6 → 301 ≤ G b n
  min234 : K b n ≤ 10^9 → 234 ≤ G b n
  outside327 : K b n ≤ 1000 → 327 ≤ (exceptional b n).card
  min_width : K b n ≤ 10^9 → ¬ thin b n 176
  min_width' : K b n ≤ 10^6 → ¬ thin b n 236
  drop : ∀ E, X b < 2^(5*(max E.card.sqrt 2+1)+1)*expense E b n
  volume_waits : (X b)^20 * gapProd b n < 2^K b n * volume b n
  unscaled : K b n ≤ 2^20 → (X b)^20*gapProd b n < volume b n
  long_run : RatioFour b n → PrimeStretch b n (stretchExp b)
  prime_count : RatioFour b n → 2097152 ≤ (nearlyMax b n).card
  alphabet : RatioFour b n → 2^(stretchExp b) < alphabetBound (primeEvents b n).card
  packing : ∀ M e k, 0 < e → M ≠ 0 → K b n + 1 ≤ 2^k → ∀ r,
    (2*e+1)*Nat.log 2 (X b) < (e+1)*(Nat.log 2 M+1) +
      (2*e+1)*(2*(outside b n M (2^r)).card+4*e+14+4*k+2*r)

theorem narrow_cycle {b n : ℕ} (hr : Restrictions b n) (hc : ¬(X n).Prime) :
    NarrowCycle b n := by
  have h := hr.chain
  exact ⟨hr,h.log_lower hc,h.time501 hc,h.output601 hc,fun _ hj => h.no_cross_prime hc hj,
    h.jumps387 hc,h.count_log hc,h.large_log hc,h.cubic_weight hc,h.above376 hc,
    h.above301 hc,h.above234 hc,h.incomparable327 hc,h.width177 hc,h.width237 hc,
    h.precise_drop,h.ratio_twenty hc,h.ratio_twenty' hc,h.prime_stretch hc,
    h.million_near hc,h.diverse_count hc,fun _ _ _ he hm hk => h.pack_log hc he hm hk⟩


theorem narrow_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, NarrowCycle b n ∧ ¬adjustedBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,hc⟩ := restrictions_of_bad hb
  exact ⟨b,n,narrow_cycle hr hc,hr.chain.adjusted hc,hc⟩

theorem of_narrow_adjusted (hf : ∀ b n, NarrowCycle b n → adjustedBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,_⟩ := narrow_of_bad ⟨n,hn,hz,hc⟩
  exact ha (hf b t hr)

theorem of_narrow (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,ht⟩ := narrow_of_bad ⟨n,hn,hz,hc⟩
  exact ht (hf b t hr ha)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem time_rare {m : ℕ}
    (hm : 7 ≤ m) (h1 : (highRatio b n (4*m)).card ≤ m^2) :
    X b < 2^(9*m+7) * (T b n + 1) := by
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.sqrt_eq'] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+1)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_succ]
    have h3 : 20 ≤ (2:ℕ)^(4*m) := le_trans (by decide : 20 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    linarith only [hk,Nat.mul_le_mul_right (T b n) h3,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+1)=9*m+7 by omega]


theorem count_rare {m j : ℕ} (hc : ¬(X n).Prime) 
    (hm : 7 ≤ m) 
    (hj : 9*m+j+10 ≤ Nat.log 2 (X b)/2) (he : (highRatio b n (4*m)).card ≤ m^2) : 2^j ≤ K b n+1 := by
  by_contra! hk
  have hs : 0 < B b := Nat.le_sqrt.mpr (by unfold X;omega : 1*1 ≤ 11*X b+10)
  have ht : T b n+1 ≤ 2^(j+(Nat.log 2 (X b)/2+3)) := by
    have h1 : T b n ≤ (K b n+1)*B b := h.time_bound hc
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (by omega : K b n+1+1 ≤ 2^j) (sqrt_log_cap h.pos))
    rw [Nat.succ_mul]
    omega
  have hv := (h.time_rare hm he).trans_le (Nat.mul_le_mul_left _ ht)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega


theorem fifty (hc : ¬(X n).Prime) (hk : K b n+1 < 2^38) :
    50 ≤ (highRatio b n 28).card := by
  have hl := h.log_lower hc
  by_contra! hu
  exact not_lt_of_ge (h.count_rare hc (by decide : 7 ≤ 7)
    (by omega : 9*7+38+10 ≤ Nat.log 2 (X b)/2)
    (by simpa using (show (highRatio b n 28).card ≤ 49 by omega))) hk

end Cycle

def rareD (b m : ℕ) := 2^(Nat.log 2 (X b)/2-10*m-15)
def restrictedVolume (b n m : ℕ) := ∏ i ∈ highRatio b n (4*m), g i
def restrictedWait (b n m : ℕ) := ∏ i ∈ highRatio b n (4*m), gapTime b n i

theorem restricted_lower (b n m : ℕ) :
    2^(4*m*(highRatio b n (4*m)).card)*restrictedWait b n m ≤ restrictedVolume b n m := by
  have h1 := prod_le_prod' (s:=highRatio b n (4*m))
    (f:=fun i => 2^(4*m)*gapTime b n i) (g:=g) (fun _ hi => (mem_filter.mp hi).2)
  rw [prod_mul_distrib,prod_const,←pow_mul] at h1
  exact h1

theorem Cycle.rare_lower {b n m : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    rareD b m ^ K b n * ((X b)^4 * restrictedWait b n m) <
      (rareD b m+1)^K b n * restrictedVolume b n m := by
  let D := rareD b m
  let E := highRatio b n (4*m)
  have hd : 0 < D := by unfold D rareD; positivity
  have hw : 0 < restrictedWait b n m := prod_pos fun i hi => gapPos (mem_filter.mp hi).1
  have hv := restricted_lower b n m
  by_cases he : E.card ≤ m^2
  · let d := Nat.log 2 (X b)/2-10*m-15
    have hk := h.count_rare hc hm (by unfold d;omega :
      9*m+(d+(m+4)+1)+10 ≤ Nat.log 2 (X b)/2) he
    have h1 : 4*(Nat.log 2 (X b)+1) ≤ 2^(m+4) := by
      have hh : Nat.log 2 (X b)+1 ≤ 2^(m+2) := le_trans hl (cubic_ceiling hm)
      rw [show m+4=m+2+2 by omega,pow_add 2 (m+2)]
      omega
    have h2 : D*(4*(Nat.log 2 (X b)+1)) ≤ K b n := by
      apply le_trans (Nat.mul_le_mul_left (2^d) h1)
      rw [pow_succ,pow_add 2 d] at hk
      omega
    have hh := ratio_block hd _ h2
    have hp : (X b)^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    calc
      _ = ((X b)^4*D^K b n)*restrictedWait b n m := by rw [←mul_assoc,mul_comm (rareD b m ^ _)]
      _ < (D+1)^K b n*restrictedWait b n m := Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < D^K b n)).trans_le hh) hw
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans hv)
  · have hs : 4*(Nat.log 2 (X b)+1) ≤ 4*m*(highRatio b n (4*m)).card := by
      apply le_trans (Nat.mul_le_mul_left 4 (show Nat.log 2 (X b)+1 ≤ m^3 from hl))
      rw [show 4*m^3=4*m*m^2 by ring]
      exact Nat.mul_le_mul_left _ (not_le.mp he).le
    have hp : (X b)^4 < 2^(4*m*(highRatio b n (4*m)).card) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hs)
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    exact (Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_right hp hw).trans_le hv)
      (by positivity : 0 < D^K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))


def rareBound (b n : ℕ) :=
  (rareD b (logScale b)+1)^K b n * restrictedVolume b n (logScale b) ≤
    rareD b (logScale b)^K b n * ((X b)^4 * restrictedWait b n (logScale b))

theorem Cycle.no_rare {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬ rareBound b n := by
  have hh := h.log_lower hc
  exact not_le.mpr (h.rare_lower hc (by unfold logScale;omega : 7 ≤ logScale b)
    (stretch_scale hh).1 (by unfold logScale;omega))

theorem joint_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, NarrowCycle b n ∧ ¬adjustedBound b n ∧ ¬rareBound b n ∧
      (2^38 ≤ K b n+1 ∨ 50 ≤ (highRatio b n 28).card) ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hc⟩ := narrow_of_bad hb
  exact ⟨b,n,hr,ha,hr.chain.no_rare hc,
    or_iff_not_imp_left.mpr (fun hk => hr.chain.fifty hc (not_le.mp hk)),hc⟩

theorem of_rare (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → rareBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,hv,_⟩ := joint_obstruction ⟨n,hn,hz,hc⟩
  exact hv (hf b t hr ha)

theorem of_fifty (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → ¬rareBound b n →
    K b n+1 < 2^38 ∧ (highRatio b n 28).card < 50) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,hv,hk,_⟩ := joint_obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨h1,h2⟩ := hf b t hr ha hv
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem slope_link {g r k l m s δ : ℕ} (hs : 0 < s) (hδ : 0 < δ)
    (hx : k*g + 10*δ = l*r) (hv : m*g+1 = s*r+δ) :
    0 < m*l-k*s ∧
    (k+10*m)*δ = k+(m*l-k*s)*r ∧
    (l+10*s)*δ = l+(m*l-k*s)*g := by
  have hz : k*s*g + l*δ + 10*s*δ = m*l*g + l := by
    linarith only [congrArg (s * ·) hx,congrArg (l * ·) hv]
  have hlt : k*s < m*l := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g)
    have := Nat.le_mul_of_pos_right l hδ
    have hp : 0 < 10*s*δ := by positivity
    omega
  have hh := Nat.sub_add_cancel hlt.le
  exact ⟨Nat.sub_pos_of_lt hlt,by
    linarith only [congrArg (m * ·) hx,congrArg (k * ·) hv,congrArg (· * r) hh],
    by linarith only [hz,congrArg (· * g) hh]⟩


namespace Cycle
variable {b n i j : ℕ} (h : Cycle b n)
include h

theorem neighbors_coprime (hi : i ∈ events b n) (he : C (i+1) = C j) :
    (g j).Coprime (g i) := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hi
  have hc := h.shift_single hl hr
  rw [he] at hc
  apply Nat.coprime_of_dvd
  intro p hp hh hv
  have h1 := hh.trans (jump_coords.mp (dvd_refl (g j))).2
  have h2 := hv.trans (jump_coords.mp (dvd_refl (g i))).2
  have h3 : p ∣ C i+10 := by
    rw [show C i+10=C j+10*g i by have := h.pos_g hl hr; omega]
    exact dvd_add h1 (dvd_mul_of_dvd_right hv _)
  have h4 := (x_coprime i).of_dvd_left (hv.trans (Nat.gcd_dvd_right _ _))
  exact hp.ne_one (h4.eq_one_of_dvd ((Nat.dvd_add_iff_right h2).mpr h3))

theorem link_determinant {k m l s : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i < j) (he : C (i+1) = C j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j) :
    0 < m*l-k*s ∧
    (k+10*m)*(j-i) = k+(m*l-k*s)*g j ∧
    (l+10*s)*(j-i) = l+(m*l-k*s)*g i ∧
    Nat.gcd ((k+10*m)*(j-i)-k) ((l+10*s)*(j-i)-l) = m*l-k*s := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have hp : 0 < s := Nat.pos_of_ne_zero fun h0 => h.mid j hb hn (by rw [hs,h0,zero_mul])
  have hx : k*g i+10*(j-i)=l*g j := by rw [←hk,←hl];unfold X;omega
  have hv : m*g i+1=s*g j+(j-i) := by rw [←hm,←hs];unfold C X at he;omega
  obtain ⟨h1,h2,h3⟩ := slope_link hp (Nat.sub_pos_of_lt hij) hx hv
  refine ⟨h1,h2,h3,?_⟩
  rw [h2,h3,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_left,
    (h.neighbors_coprime hi he).gcd_eq_one,mul_one]

theorem linked_high {k m l s A : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i < j) (he : C (i+1) = C j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j)
    (hA : A*(j-i) ≤ g j) : (m*l-k*s)*A < k+10*m := by
  have h1 := (h.link_determinant hi hj hij he hk hm hl hs).2.1
  have h2 : 0 < k := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at hk
    unfold X at hk;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=j-i)
  rw [mul_assoc,h1]
  exact (Nat.mul_le_mul_left _ hA).trans_lt (by omega)

end Cycle
end ZeroSpacing

