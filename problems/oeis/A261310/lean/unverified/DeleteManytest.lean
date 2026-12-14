import DeleteStep
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

namespace Cycle
variable (h : Cycle b n)
include h
set_option maxHeartbeats 1000000 in
theorem after532 (hc : ¬(X n).Prime) (hk : E.card ≤ 532) : B b < 24*kept E b n := by
  by_contra! hh
  have lo0 : 0 ≤ highCount b n 9 := Nat.zero_le _
  have hi0 : 0 ≤ highCount b n 257 := Nat.zero_le _
  have lo472 := h.delete_step (c:=10652) (N:=1351) (v:=472) hc hh (by decide) hk lo0 hi0 lo0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi435 := h.delete_step (c:=142588) (N:=1297) (v:=435) hc hh (by decide) hk lo0 hi0 hi0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo502 := h.delete_step (c:=1282) (N:=1394) (v:=502) hc hh (by decide) hk lo472 hi435 lo472
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi459 := h.delete_step (c:=25671) (N:=1333) (v:=459) hc hh (by decide) hk lo472 hi435 hi435
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo511 := h.delete_step (c:=691) (N:=1407) (v:=511) hc hh (by decide) hk lo502 hi459 lo502
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi463 := h.delete_step (c:=19182) (N:=1339) (v:=463) hc hh (by decide) hk lo502 hi459 hi459
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo516 := h.delete_step (c:=518) (N:=1413) (v:=516) hc hh (by decide) hk lo511 hi463 lo511
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi464 := h.delete_step (c:=18062) (N:=1340) (v:=464) hc hh (by decide) hk lo511 hi463 hi463
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo519 := h.delete_step (c:=424) (N:=1417) (v:=519) hc hh (by decide) hk lo516 hi464 lo516
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo521 := h.delete_step (c:=368) (N:=1420) (v:=521) hc hh (by decide) hk lo519 hi464 lo519
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo522 := h.delete_step (c:=331) (N:=1422) (v:=522) hc hh (by decide) hk lo521 hi464 lo521
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo523 := h.delete_step (c:=312) (N:=1423) (v:=523) hc hh (by decide) hk lo522 hi464 lo522
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo524 := h.delete_step (c:=294) (N:=1424) (v:=524) hc hh (by decide) hk lo523 hi464 lo523
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo525 := h.delete_step (c:=275) (N:=1426) (v:=525) hc hh (by decide) hk lo524 hi464 lo524
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo526 := h.delete_step (c:=256) (N:=1427) (v:=526) hc hh (by decide) hk lo525 hi464 lo525
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo527 := h.delete_step (c:=238) (N:=1429) (v:=527) hc hh (by decide) hk lo526 hi464 lo526
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo528 := h.delete_step (c:=219) (N:=1430) (v:=528) hc hh (by decide) hk lo527 hi464 lo527
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo530 := h.delete_step (c:=200) (N:=1432) (v:=530) hc hh (by decide) hk lo528 hi464 lo528
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo533 := h.delete_step (c:=163) (N:=1436) (v:=533) hc hh (by decide) hk lo530 hi464 lo530
    (by decide) (by decide) (by decide +kernel) (by decide)

  have := lo533.trans (card_le_card (expensive_inside hh (by decide : 1 ≤ 9)))
  omega

theorem cuts533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (he : CutCover b n E M) :
    533 ≤ E.card := by
  by_contra! hh
  have hd := h.after532 hc (show E.card ≤ 532 by omega)
  have hv := (h.covered_kept he).trans (Nat.mul_le_mul_right (2*M) (show E.card+1 ≤ 533 by omega))
  omega

theorem outside533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (hp : 0 < M) :
    533 ≤ ((events b n).filter fun i => ¬ g i ∣ M).card := by
  apply h.cuts533 hc hM
  exact fixed_cover hp le_rfl (fun i hi he => by
    by_contra h
    exact he (mem_filter.mpr ⟨hi,h⟩))

end Cycle
end ZeroSpacing

