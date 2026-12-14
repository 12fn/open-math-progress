import HighRoot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {l : List ℕ}

theorem Cycle.push_word (h : Cycle b n) (hi : i ∈ events b n) (hw : Word (C i) l) :
    Word (C (i+1)) (g i::l) := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hi
  have hs := h.shift_single hl hn
  refine .link hg (by unfold C X;omega) ?_ (size_clean i) (by rwa [←hs])
  have hc := (jump_coords.mp (dvd_refl (g i))).2
  rw [show C (i+1)-10=C i-10*g i by omega]
  exact Nat.dvd_sub hc (dvd_mul_left _ _)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem actual (hs : Synced b n t p q r) (hu : t ≤ u) (hd : u+k*r ≤ t+8*r)
    (hl : Word (C (u+1)) l) : Route.possible p q r k (u-t) l = true := by
  induction k generalizing u l with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hd
    have hm := hs.base
    have hn := hs.room
    have hr := f.primes.2.2.1.pos
    obtain ⟨i,hi,h1,h2,h3,h4⟩ := f.advance_slot (by omega : b ≤ u) (by omega)
    have hg := (mem_events.mp hi).2
    have ha := f.sync_dvd hs hi (by omega) (by omega)
    have hx := Nat.minFac_dvd (g i)
    have hb := h4 _ (Nat.minFac_prime hg.ne') hx
    have hv := exact_offset (by omega) (hx.trans ha) (by omega : u-t < i-t) (by omega)
    have ha' := f.finite_box
    have hle := Nat.le_of_dvd (show 0 < i-t by omega) ha
    have hc := Route.covered (show 0 < g i by omega) ha (show g i < 3^(6+1) by omega) h4
    rw [Route.possible,List.any_eq_true]
    refine ⟨_,hb.1,?_⟩
    dsimp only
    rw [←hv,show i-t-(u-t)=i-u by omega,List.any_eq_true]
    refine ⟨_,hc,?_⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [←h3] at hl
    exact ⟨⟨hg,Route.compatible (c:=C i) (jump_coords.mp (dvd_refl (g i))).2
      (by simpa using hl)⟩,ih (by omega : t ≤ i) (by omega) (f.chain.push_word hi hl)⟩

theorem exists_path : Route.test p q r = true := by
  obtain ⟨t,hs⟩ := synchronized_all f
  simpa [Route.test] using f.actual (k:=8) hs le_rfl le_rfl (.nil _)

end TrioCycle
end ZeroSpacing

