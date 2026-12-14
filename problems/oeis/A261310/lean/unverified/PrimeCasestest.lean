import PrimePair
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U H : ℕ}

theorem letter_shape (h : Word c l) (f : PrimesOf l M R) (hx : x ∈ l) :
    x=3 ∨ x=7 ∨ x=11 ∨ x=13 ∨ 17≤x := by
  obtain ⟨ha,hb⟩ := h.letter_info hx
  have h2 : ¬ 2∣x := fun hd => absurd (hb.of_dvd_left hd) (by decide)
  have h5 : ¬ 5∣x := fun hd => absurd (hb.of_dvd_left hd) (by decide)
  have h9 : x≠9 := by
    intro he
    have hp := f.primes x hx
    rw [he] at hp
    exact absurd hp (by decide)
  omega

theorem odd_difference (h : Word c l) (hq : q ∈ l) (hx : x ∈ l) (he : q<x) :
    q+2 ≤ x := by
  have h2 : ¬ 2∣x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
  have h2' : ¬ 2∣q := fun hd => absurd ((h.letter_info hq).2.of_dvd_left hd) (by decide)
  omega

theorem tiny_with_three (h : Word c l) (f : PrimesOf l M R) (hp : 3∈l) (hq : q∈l)
    (ha : 3<q) (hb : ∀ x∈l, x≠3 → q≤x) :
    13*distance l < M+78*R := by
  by_cases h7 : 7∈l
  · apply h.pair_13_easy f hp h7 (by decide) (U:=11) _ (by decide)
    · intro c u h' hl
      exact (h'.two_small hl).le.trans (by decide)
    intro x hx hne hn
    have := h.letter_shape f hx;omega
  by_cases h13 : 13∈l
  · apply h.pair_13 f hp h13 (by decide) (U:=11) _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
    intro x hx hne hn
    have h7' : x≠7 := by rintro rfl;contradiction
    have := h.letter_shape f hx;omega
  by_cases h11 : 11∈l
  · apply h.pair_13_easy f hp h11 (by decide) (U:=17) _ (by decide)
    · intro c u h' hl
      have := h'.pair_bound (by decide : 1<3) (by decide : 3<11) hl
      omega
    intro x hx hne hn
    have h7' : x≠7 := by rintro rfl;contradiction
    have h13' : x≠13 := by rintro rfl;contradiction
    have := h.letter_shape f hx;omega
  have hv : 17≤q := by
    have := h.letter_shape f hq
    have h7' : q≠7 := by rintro rfl;contradiction
    have h11' : q≠11 := by rintro rfl;contradiction
    have h13' : q≠13 := by rintro rfl;contradiction
    omega
  apply h.pair_13 f hp hq ha (U:=q) _ (by decide) (by omega) (by omega) (by omega)
    (by change 13*3≤3*q;omega)
  exact fun x hx hne _ => hb x hx hne


theorem small_head (h : Word c l) (f : PrimesOf l M R) (hp : p∈l) (hq : q∈l)
    (ha : p<q) (hb : ∀ x∈l, x≠p → q≤x) (ht : p=7 ∨ p=11) :
    13*distance l < M+78*R := by
  have h0 := h.letter_shape f hq
  have hsize : 13*pairTries p≤p*q := by
    unfold pairTries;rw [if_neg (by omega)]
    rcases ht with rfl|rfl <;> omega
  by_cases hx : q=13
  · subst q
    apply h.pair_13 f hp hq ha (U:=17) _ (by omega) (by omega)
      (by omega) (by omega) hsize
    intro x hx hn he
    have := hb x hx hn
    have := h.letter_shape f hx;omega
  apply h.pair_13 f hp hq ha (U:=q+2) _ (by omega) (by omega)
    (by omega) (by omega) hsize
  intro x hx hn he
  exact h.odd_difference hq hx (lt_of_le_of_ne (hb x hx hn) (Ne.symm he))

theorem prime_barrier (h : Word c l) (f : PrimesOf l M R) :
    13*distance l < M+78*R := by
  have hm := f.positive
  by_cases hl : l.toFinset.Nonempty
  · let p := l.toFinset.min' hl
    have hp : p∈l := List.mem_toFinset.mp (min'_mem _ _)
    have ha : ∀ x∈l, p≤x := fun x hx => min'_le _ x (List.mem_toFinset.mpr hx)
    have hr := f.size p hp
    by_cases hh : 13≤p
    · have hd := h.omit_prime (fun x hx => ⟨ha x hx,f.divides x hx,f.primes x hx⟩) hp hm
      have := (Nat.mul_le_mul_right (M/p) hh).trans (Nat.mul_div_le M p)
      omega
    by_cases he : (l.toFinset.erase p).Nonempty
    · let q := (l.toFinset.erase p).min' he
      obtain ⟨hne,hu⟩ := mem_erase.mp (show q∈l.toFinset.erase p from min'_mem _ _)
      have hq := List.mem_toFinset.mp hu
      have hb : ∀ x∈l, x≠p → q≤x :=
        fun x hx hn => min'_le _ x (mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩)
      have hg := lt_of_le_of_ne (ha q hq) (Ne.symm hne)
      by_cases ht : p=3
      · rw [ht] at hp hg hb
        exact h.tiny_with_three f hp hq hg hb
      have := h.letter_shape f hp
      exact h.small_head f hp hq hg hb (by omega)
    have hsingle := h.only_one (p:=p) (by
      intro x hx;by_contra hn
      exact he ⟨x,mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩⟩) (f.primes p hp).pos
    omega
  have he : l=[] := by
    by_contra hn
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
    exact hl ⟨x,List.mem_toFinset.mpr hx⟩
  rw [he,distance_nil];omega

end ZeroSpacing.Word

