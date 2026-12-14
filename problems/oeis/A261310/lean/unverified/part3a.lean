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

