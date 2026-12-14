import DualFeed
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

set_option maxHeartbeats 1000000 in
theorem jumps533 (hc : ¬(X n).Prime) : 533 ≤ K b n := by
  by_contra! hh
  have hk : K b n ≤ 532 := by omega
  have lo0 : 0 ≤ highCount b n 9 := Nat.zero_le _
  have hi0 : 0 ≤ highCount b n 257 := Nat.zero_le _
  have lo472 := h.dual_step (c:=10652) (N:=1351) (v:=472) hc hk lo0 hi0 lo0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi435 := h.dual_step (c:=142588) (N:=1297) (v:=435) hc hk lo0 hi0 hi0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo502 := h.dual_step (c:=1282) (N:=1394) (v:=502) hc hk lo472 hi435 lo472
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi459 := h.dual_step (c:=25671) (N:=1333) (v:=459) hc hk lo472 hi435 hi435
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo511 := h.dual_step (c:=691) (N:=1407) (v:=511) hc hk lo502 hi459 lo502
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi463 := h.dual_step (c:=19182) (N:=1339) (v:=463) hc hk lo502 hi459 hi459
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo516 := h.dual_step (c:=518) (N:=1413) (v:=516) hc hk lo511 hi463 lo511
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi464 := h.dual_step (c:=18062) (N:=1340) (v:=464) hc hk lo511 hi463 hi463
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo519 := h.dual_step (c:=424) (N:=1417) (v:=519) hc hk lo516 hi464 lo516
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo521 := h.dual_step (c:=368) (N:=1420) (v:=521) hc hk lo519 hi464 lo519
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo522 := h.dual_step (c:=331) (N:=1422) (v:=522) hc hk lo521 hi464 lo521
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo523 := h.dual_step (c:=312) (N:=1423) (v:=523) hc hk lo522 hi464 lo522
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo524 := h.dual_step (c:=294) (N:=1424) (v:=524) hc hk lo523 hi464 lo523
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo525 := h.dual_step (c:=275) (N:=1426) (v:=525) hc hk lo524 hi464 lo524
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo526 := h.dual_step (c:=256) (N:=1427) (v:=526) hc hk lo525 hi464 lo525
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo527 := h.dual_step (c:=238) (N:=1429) (v:=527) hc hk lo526 hi464 lo526
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo528 := h.dual_step (c:=219) (N:=1430) (v:=528) hc hk lo527 hi464 lo527
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo530 := h.dual_step (c:=200) (N:=1432) (v:=530) hc hk lo528 hi464 lo528
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo533 := h.dual_step (c:=163) (N:=1436) (v:=533) hc hk lo530 hi464 lo530
    (by decide) (by decide) (by decide +kernel) (by decide)

  exact hh.not_ge (lo533.trans (high_bound h.lt _))
end Cycle
end ZeroSpacing


