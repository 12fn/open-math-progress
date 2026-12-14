import LocalShort
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

open Density
theorem Density.Frame.cut_blocks {S : Finset ℕ} {l : List ℕ} {c m : ℕ}
    (f : Density.Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : Trio.letters S r l) (hl : m*Density.L ≤ l.length) (hv : 10*v ≤ Density.U*r) :
    m*v ≤ Density.mass v l := by
  induction m generalizing c t l with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hl ⊢
    have ht' : timely t (l.take Density.L ++ l.drop Density.L) = true := by
      rwa [List.take_append_drop]
    obtain ⟨t',ht''⟩ := Trio.timely_after ht'
    have hm := f.enough_distance (h.cut Density.L).1 (Trio.timely_part ht')
      (fun x hx => ha x (List.take_subset _ _ hx)) (by simp;omega)
    have hd := Density.distance_min (l.take Density.L) v
    have hh := ih (h.cut Density.L).2 ht'' (fun x hx => ha x (List.drop_subset _ _ hx))
      (by rw [List.length_drop];exact Nat.le_sub_of_add_le hl)
    rw [Density.mass_cut l Density.L]
    omega


namespace Inside
variable (h : Inside b n)
include h

theorem subrun {A : ℕ → Prop} {L : ℕ}
    (hf : ∀ {x y}, Cycle x y → shortRuns x y A L) (hg : ∀ i ∈ events b n, A (g i)) :
    K b n < L := by
  obtain ⟨x,y,H,hx,hy⟩ := h.cover
  have hh := hf H (b+1) n (by omega) h.lt hy
    (fun i hi hn hg' => hg i (mem_events.mpr ⟨⟨hi,hn⟩,hg'⟩))
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K
  omega

theorem need_three (hk : 7 ≤ K b n) : 3 ≤ (bases b n).card := by
  by_contra! he
  exact hk.not_gt (h.subrun (fun H => H.two_primes (S:=bases b n) (by omega))
    (fun _ hi => uses_bases hi))

theorem middle_clock (hf : ∀ p ∈ bases b n, p ≤ r) (hv : v ≤ n) :
    ∀ i, b+1 ≤ i → i < v → 1 < g i → i ≤ b+1+K b v*r := by
  intro i hi hi' hg
  have he : i ∈ events b n := mem_events.mpr ⟨⟨hi,hi'.trans_le hv⟩,hg⟩
  have hh := h.prev_time (u:=b) (q:=r) le_rfl he hi (by
    intro j hj hji hj'
    exact hf _ (uses_bases (mem_events.mpr ⟨⟨hj,by omega⟩,hj'⟩) _
      (Nat.minFac_prime hj'.ne') (Nat.minFac_dvd _)))
  have := jmono (show i+1 ≤ v from hi')
  have := Nat.mul_le_mul_right r (show J (i+1)-J (b+1) ≤ K b v by unfold K;omega)
  omega

theorem high_forbidden (hs : (bases b n).card ≤ 3) (hk : 2^30 ≤ K b n) :
    ∀ p ∈ bases b n, p < 2^153 := by
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Trio.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  have hh := h.subrun (fun H => Trio.three_runs hi H) (by
    rw [insert_erase hr]
    exact fun i hi => uses_bases hi)
  exact hk.not_gt (hh.trans_le (by decide))

set_option maxHeartbeats 800000 in
theorem low_max (hs : (bases b n).card ≤ 3) (hk : 2^40 ≤ K b n) :
    ∀ p ∈ bases b n, p < 2^47 := by
  obtain ⟨x,y,H,hx,hy⟩ := h.cover
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Density.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  obtain ⟨v,hv,hv',he⟩ := choose_jumps hk h.lt
  have hb : x < b+1 := by omega
  obtain ⟨l,hl,hl'⟩ := H.record hb hv (hv'.trans hy)
  have hk' : K b v = 2^40 := by unfold K;omega
  have hw := H.record_word hl hb (hv'.trans hy)
  have ht := H.passes_timing hl hb (hv'.trans hy) (one_dvd _)
  have ha : ∀ a ∈ l, usesPrimes (bases b n) a := by
    intro a ha
    obtain ⟨i,hi,hit,hg,rfl⟩ := hl.mem ha
    exact uses_bases (mem_events.mpr ⟨⟨hi,hit.trans_le hv'⟩,hg⟩)
  have hg : 2^40 ≤ l.length := by rw [hl'];exact hk'.ge
  have h₁ := hi.cut_blocks (m:=2^20) (v:=2^40*r) hw ht (by unfold Trio.letters;rw [insert_erase hr];exact ha) hg (by unfold Density.U;omega)
  have hf := h.middle_clock (r:=r) (fun q hq => le_max' _ q hq) hv'
  rw [hk'] at hf
  have hd : 2^40*r ≤ 2^202 :=
    (Nat.mul_le_mul_left (2^40) (h.high_forbidden hs (by omega) r hr).le).trans (by decide)
  have h₂ := mass_span (v:=2^40*r) (m:=202) hl hw ((by decide : 2 ≤ 2^40).trans hg) hf ha hs hd
  rw [show 1+3*(202+1)=610 by decide] at h₂
  have : 0 < r := (bases_prime hr).1.pos
  omega
end Inside
end ZeroSpacing
