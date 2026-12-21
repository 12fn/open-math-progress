# oeis-a274721

A274721: a(n) is the least k such that A051903(k^2+1) = n.

[Left to Solve](https://lefttosolve.com/p/oeis-a274721) · [OEIS A274721](https://oeis.org/A274721)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:34:21Z
- Time spent · 119 min
- Outcome · checkpoint → checkpoint

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 53/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T13:34:21Z · checkpoint · round 1 · closeness 48 · new-lemmas 169 · continue 1 · stall 0 · 119m
- 2026-12-15T11:43:13Z · checkpoint · round 1 · closeness 53 · new-lemmas 464 · continue 1 · stall 0 · 119m

**Lean files.** [`2026-12-14-01-All.lean`](lean/2026-12-14-01-All.lean), [`2026-12-14-01-Anchor.lean`](lean/2026-12-14-01-Anchor.lean), [`2026-12-14-01-Api.lean`](lean/2026-12-14-01-Api.lean), [`2026-12-14-01-BaA.lean`](lean/2026-12-14-01-BaA.lean), [`2026-12-14-01-BaB.lean`](lean/2026-12-14-01-BaB.lean), [`2026-12-14-01-BaC.lean`](lean/2026-12-14-01-BaC.lean), [`2026-12-14-01-BaD.lean`](lean/2026-12-14-01-BaD.lean), [`2026-12-14-01-BaE.lean`](lean/2026-12-14-01-BaE.lean), [`2026-12-14-01-BaF.lean`](lean/2026-12-14-01-BaF.lean), [`2026-12-14-01-BaG.lean`](lean/2026-12-14-01-BaG.lean), [`2026-12-14-01-BaH.lean`](lean/2026-12-14-01-BaH.lean), [`2026-12-14-01-BaI.lean`](lean/2026-12-14-01-BaI.lean), [`2026-12-14-01-BaJ.lean`](lean/2026-12-14-01-BaJ.lean), [`2026-12-14-01-BaK.lean`](lean/2026-12-14-01-BaK.lean), [`2026-12-14-01-BaL.lean`](lean/2026-12-14-01-BaL.lean), [`2026-12-14-01-BaM.lean`](lean/2026-12-14-01-BaM.lean), [`2026-12-14-01-BaN.lean`](lean/2026-12-14-01-BaN.lean), [`2026-12-14-01-BaO.lean`](lean/2026-12-14-01-BaO.lean), [`2026-12-14-01-BaP.lean`](lean/2026-12-14-01-BaP.lean), [`2026-12-14-01-Check.lean`](lean/unverified/2026-12-14-01-Check.lean), [`2026-12-14-01-Check10.lean`](lean/2026-12-14-01-Check10.lean), [`2026-12-14-01-Check11.lean`](lean/2026-12-14-01-Check11.lean), [`2026-12-14-01-Check12.lean`](lean/2026-12-14-01-Check12.lean), [`2026-12-14-01-Check13.lean`](lean/2026-12-14-01-Check13.lean), [`2026-12-14-01-Check14.lean`](lean/2026-12-14-01-Check14.lean), [`2026-12-14-01-Check2.lean`](lean/2026-12-14-01-Check2.lean), [`2026-12-14-01-Check3.lean`](lean/2026-12-14-01-Check3.lean), [`2026-12-14-01-Check4.lean`](lean/2026-12-14-01-Check4.lean), [`2026-12-14-01-Check5.lean`](lean/2026-12-14-01-Check5.lean), [`2026-12-14-01-Check6.lean`](lean/2026-12-14-01-Check6.lean), [`2026-12-14-01-Check6copy.lean`](lean/2026-12-14-01-Check6copy.lean), [`2026-12-14-01-Check7.lean`](lean/2026-12-14-01-Check7.lean), [`2026-12-14-01-Check8.lean`](lean/2026-12-14-01-Check8.lean), [`2026-12-14-01-Check9.lean`](lean/2026-12-14-01-Check9.lean), [`2026-12-14-01-Checked.lean`](lean/2026-12-14-01-Checked.lean), [`2026-12-14-01-DA.lean`](lean/2026-12-14-01-DA.lean), [`2026-12-14-01-DB.lean`](lean/2026-12-14-01-DB.lean), [`2026-12-14-01-DC.lean`](lean/2026-12-14-01-DC.lean), [`2026-12-14-01-DD.lean`](lean/2026-12-14-01-DD.lean), [`2026-12-14-01-DE.lean`](lean/2026-12-14-01-DE.lean), [`2026-12-14-01-DF.lean`](lean/2026-12-14-01-DF.lean), [`2026-12-14-01-DG.lean`](lean/2026-12-14-01-DG.lean), [`2026-12-14-01-DG0.lean`](lean/2026-12-14-01-DG0.lean), [`2026-12-14-01-DH.lean`](lean/2026-12-14-01-DH.lean), [`2026-12-14-01-DI.lean`](lean/2026-12-14-01-DI.lean), [`2026-12-14-01-DJ.lean`](lean/2026-12-14-01-DJ.lean), [`2026-12-14-01-Det.lean`](lean/2026-12-14-01-Det.lean), [`2026-12-14-01-Expo.lean`](lean/2026-12-14-01-Expo.lean), [`2026-12-14-01-Extra.lean`](lean/2026-12-14-01-Extra.lean), [`2026-12-14-01-GapA.lean`](lean/2026-12-14-01-GapA.lean), [`2026-12-14-01-GapB.lean`](lean/2026-12-14-01-GapB.lean), [`2026-12-14-01-GapC.lean`](lean/2026-12-14-01-GapC.lean), [`2026-12-14-01-GapChecks.lean`](lean/unverified/2026-12-14-01-GapChecks.lean), [`2026-12-14-01-GapChecks2.lean`](lean/unverified/2026-12-14-01-GapChecks2.lean), [`2026-12-14-01-GapD.lean`](lean/2026-12-14-01-GapD.lean), [`2026-12-14-01-GapE.lean`](lean/2026-12-14-01-GapE.lean), [`2026-12-14-01-GapF.lean`](lean/2026-12-14-01-GapF.lean), [`2026-12-14-01-GapG.lean`](lean/2026-12-14-01-GapG.lean), [`2026-12-14-01-Grid.lean`](lean/2026-12-14-01-Grid.lean), [`2026-12-14-01-HomA.lean`](lean/2026-12-14-01-HomA.lean), [`2026-12-14-01-HomB.lean`](lean/2026-12-14-01-HomB.lean), [`2026-12-14-01-HomC.lean`](lean/2026-12-14-01-HomC.lean), [`2026-12-14-01-HomChecks.lean`](lean/unverified/2026-12-14-01-HomChecks.lean), [`2026-12-14-01-HomD.lean`](lean/2026-12-14-01-HomD.lean), [`2026-12-14-01-HomE.lean`](lean/2026-12-14-01-HomE.lean), [`2026-12-14-01-IDs.lean`](lean/unverified/2026-12-14-01-IDs.lean), [`2026-12-14-01-Inter.lean`](lean/2026-12-14-01-Inter.lean), [`2026-12-14-01-MatrixAux.lean`](lean/2026-12-14-01-MatrixAux.lean), [`2026-12-14-01-MoveA.lean`](lean/2026-12-14-01-MoveA.lean), [`2026-12-14-01-MoveB.lean`](lean/2026-12-14-01-MoveB.lean), [`2026-12-14-01-MoveC.lean`](lean/2026-12-14-01-MoveC.lean), [`2026-12-14-01-MoveD.lean`](lean/2026-12-14-01-MoveD.lean), [`2026-12-14-01-Near.lean`](lean/2026-12-14-01-Near.lean), [`2026-12-14-01-OrA.lean`](lean/2026-12-14-01-OrA.lean), [`2026-12-14-01-OrAPI.lean`](lean/unverified/2026-12-14-01-OrAPI.lean), [`2026-12-14-01-OrAPI2.lean`](lean/2026-12-14-01-OrAPI2.lean), [`2026-12-14-01-OrB.lean`](lean/2026-12-14-01-OrB.lean), [`2026-12-14-01-OrC.lean`](lean/2026-12-14-01-OrC.lean), [`2026-12-14-01-OrD.lean`](lean/2026-12-14-01-OrD.lean), [`2026-12-14-01-OrE.lean`](lean/2026-12-14-01-OrE.lean), [`2026-12-14-01-OrF.lean`](lean/2026-12-14-01-OrF.lean), [`2026-12-14-01-OrG.lean`](lean/2026-12-14-01-OrG.lean), [`2026-12-14-01-OrH.lean`](lean/2026-12-14-01-OrH.lean), [`2026-12-14-01-OrI.lean`](lean/2026-12-14-01-OrI.lean), [`2026-12-14-01-OrJ.lean`](lean/2026-12-14-01-OrJ.lean), [`2026-12-14-01-OrK.lean`](lean/2026-12-14-01-OrK.lean), [`2026-12-14-01-OrL.lean`](lean/2026-12-14-01-OrL.lean), [`2026-12-14-01-OrM.lean`](lean/2026-12-14-01-OrM.lean), [`2026-12-14-01-OrN.lean`](lean/2026-12-14-01-OrN.lean), [`2026-12-14-01-OrO.lean`](lean/2026-12-14-01-OrO.lean), [`2026-12-14-01-OrP.lean`](lean/2026-12-14-01-OrP.lean), [`2026-12-14-01-OrthAPI.lean`](lean/unverified/2026-12-14-01-OrthAPI.lean), [`2026-12-14-01-PA.lean`](lean/2026-12-14-01-PA.lean), [`2026-12-14-01-PB.lean`](lean/2026-12-14-01-PB.lean), [`2026-12-14-01-PC.lean`](lean/2026-12-14-01-PC.lean), [`2026-12-14-01-PChecks.lean`](lean/unverified/2026-12-14-01-PChecks.lean), [`2026-12-14-01-PD.lean`](lean/2026-12-14-01-PD.lean), [`2026-12-14-01-PE.lean`](lean/2026-12-14-01-PE.lean), [`2026-12-14-01-PF.lean`](lean/2026-12-14-01-PF.lean), [`2026-12-14-01-PellAux.lean`](lean/2026-12-14-01-PellAux.lean), [`2026-12-14-01-PrA.lean`](lean/2026-12-14-01-PrA.lean), [`2026-12-14-01-PrB.lean`](lean/2026-12-14-01-PrB.lean), [`2026-12-14-01-PrC.lean`](lean/2026-12-14-01-PrC.lean), [`2026-12-14-01-PrD.lean`](lean/2026-12-14-01-PrD.lean), [`2026-12-14-01-PrE.lean`](lean/2026-12-14-01-PrE.lean), [`2026-12-14-01-PrF.lean`](lean/2026-12-14-01-PrF.lean), [`2026-12-14-01-PrF2.lean`](lean/2026-12-14-01-PrF2.lean), [`2026-12-14-01-PrG.lean`](lean/2026-12-14-01-PrG.lean), [`2026-12-14-01-PrG2.lean`](lean/2026-12-14-01-PrG2.lean), [`2026-12-14-01-PrGen.lean`](lean/2026-12-14-01-PrGen.lean), [`2026-12-14-01-PrH.lean`](lean/2026-12-14-01-PrH.lean), [`2026-12-14-01-PrH2.lean`](lean/2026-12-14-01-PrH2.lean), [`2026-12-14-01-PrI.lean`](lean/2026-12-14-01-PrI.lean), [`2026-12-14-01-PrI2.lean`](lean/2026-12-14-01-PrI2.lean), [`2026-12-14-01-PrJ.lean`](lean/2026-12-14-01-PrJ.lean), [`2026-12-14-01-PrK.lean`](lean/2026-12-14-01-PrK.lean), [`2026-12-14-01-PrL.lean`](lean/2026-12-14-01-PrL.lean), [`2026-12-14-01-PrM.lean`](lean/2026-12-14-01-PrM.lean), [`2026-12-14-01-PrN.lean`](lean/unverified/2026-12-14-01-PrN.lean), [`2026-12-14-01-PrO.lean`](lean/2026-12-14-01-PrO.lean), [`2026-12-14-01-PrP.lean`](lean/2026-12-14-01-PrP.lean), [`2026-12-14-01-PrQ.lean`](lean/2026-12-14-01-PrQ.lean), [`2026-12-14-01-PrTest2.lean`](lean/unverified/2026-12-14-01-PrTest2.lean), [`2026-12-14-01-PrTests.lean`](lean/unverified/2026-12-14-01-PrTests.lean), [`2026-12-14-01-Prefix.lean`](lean/2026-12-14-01-Prefix.lean), [`2026-12-14-01-Q.lean`](lean/unverified/2026-12-14-01-Q.lean), [`2026-12-14-01-QA.lean`](lean/2026-12-14-01-QA.lean), [`2026-12-14-01-QB.lean`](lean/2026-12-14-01-QB.lean), [`2026-12-14-01-QC.lean`](lean/2026-12-14-01-QC.lean), [`2026-12-14-01-QD.lean`](lean/2026-12-14-01-QD.lean), [`2026-12-14-01-QE.lean`](lean/2026-12-14-01-QE.lean), [`2026-12-14-01-QF.lean`](lean/2026-12-14-01-QF.lean), [`2026-12-14-01-QQ.lean`](lean/2026-12-14-01-QQ.lean), [`2026-12-14-01-Qcheck.lean`](lean/unverified/2026-12-14-01-Qcheck.lean), [`2026-12-14-01-Qdiag.lean`](lean/unverified/2026-12-14-01-Qdiag.lean), [`2026-12-14-01-Qtest.lean`](lean/unverified/2026-12-14-01-Qtest.lean), [`2026-12-14-01-Quad.lean`](lean/2026-12-14-01-Quad.lean), [`2026-12-14-01-Quality.lean`](lean/2026-12-14-01-Quality.lean), [`2026-12-14-01-R2Tests.lean`](lean/unverified/2026-12-14-01-R2Tests.lean), [`2026-12-14-01-R2TestsB.lean`](lean/unverified/2026-12-14-01-R2TestsB.lean), [`2026-12-14-01-R2TestsE.lean`](lean/unverified/2026-12-14-01-R2TestsE.lean), [`2026-12-14-01-R2TestsG.lean`](lean/unverified/2026-12-14-01-R2TestsG.lean), [`2026-12-14-01-RA.lean`](lean/2026-12-14-01-RA.lean), [`2026-12-14-01-RB.lean`](lean/2026-12-14-01-RB.lean), [`2026-12-14-01-RC.lean`](lean/2026-12-14-01-RC.lean), [`2026-12-14-01-RD.lean`](lean/2026-12-14-01-RD.lean), [`2026-12-14-01-RE.lean`](lean/2026-12-14-01-RE.lean), [`2026-12-14-01-RF.lean`](lean/2026-12-14-01-RF.lean), [`2026-12-14-01-RG.lean`](lean/2026-12-14-01-RG.lean), [`2026-12-14-01-RH.lean`](lean/2026-12-14-01-RH.lean), [`2026-12-14-01-RI.lean`](lean/2026-12-14-01-RI.lean), [`2026-12-14-01-RJ.lean`](lean/2026-12-14-01-RJ.lean), [`2026-12-14-01-RootBound.lean`](lean/2026-12-14-01-RootBound.lean), [`2026-12-14-01-Run.lean`](lean/2026-12-14-01-Run.lean), [`2026-12-14-01-SA.lean`](lean/2026-12-14-01-SA.lean), [`2026-12-14-01-SB.lean`](lean/2026-12-14-01-SB.lean), [`2026-12-14-01-SC.lean`](lean/2026-12-14-01-SC.lean), [`2026-12-14-01-SD.lean`](lean/2026-12-14-01-SD.lean), [`2026-12-14-01-SE.lean`](lean/2026-12-14-01-SE.lean), [`2026-12-14-01-SF.lean`](lean/2026-12-14-01-SF.lean), [`2026-12-14-01-SG.lean`](lean/2026-12-14-01-SG.lean), [`2026-12-14-01-SH.lean`](lean/2026-12-14-01-SH.lean), [`2026-12-14-01-SI.lean`](lean/2026-12-14-01-SI.lean), [`2026-12-14-01-SJ.lean`](lean/2026-12-14-01-SJ.lean), [`2026-12-14-01-SK.lean`](lean/2026-12-14-01-SK.lean), [`2026-12-14-01-Scheck.lean`](lean/unverified/2026-12-14-01-Scheck.lean), [`2026-12-14-01-SharpA.lean`](lean/2026-12-14-01-SharpA.lean), [`2026-12-14-01-SharpB.lean`](lean/2026-12-14-01-SharpB.lean), [`2026-12-14-01-SharpC.lean`](lean/2026-12-14-01-SharpC.lean), [`2026-12-14-01-SharpD.lean`](lean/2026-12-14-01-SharpD.lean), [`2026-12-14-01-SharpE.lean`](lean/2026-12-14-01-SharpE.lean), [`2026-12-14-01-SharpF.lean`](lean/2026-12-14-01-SharpF.lean), [`2026-12-14-01-SharpF2.lean`](lean/2026-12-14-01-SharpF2.lean), [`2026-12-14-01-SmallPolyA.lean`](lean/2026-12-14-01-SmallPolyA.lean), [`2026-12-14-01-SmallPolyB.lean`](lean/2026-12-14-01-SmallPolyB.lean), [`2026-12-14-01-SmallPolyC.lean`](lean/2026-12-14-01-SmallPolyC.lean), [`2026-12-14-01-Square.lean`](lean/2026-12-14-01-Square.lean), [`2026-12-14-01-SvA.lean`](lean/2026-12-14-01-SvA.lean), [`2026-12-14-01-SvB.lean`](lean/2026-12-14-01-SvB.lean), [`2026-12-14-01-SvC.lean`](lean/2026-12-14-01-SvC.lean), [`2026-12-14-01-SvD.lean`](lean/2026-12-14-01-SvD.lean), [`2026-12-14-01-SvE.lean`](lean/2026-12-14-01-SvE.lean), [`2026-12-14-01-SvF.lean`](lean/2026-12-14-01-SvF.lean), [`2026-12-14-01-SvG.lean`](lean/2026-12-14-01-SvG.lean), [`2026-12-14-01-SvH.lean`](lean/2026-12-14-01-SvH.lean), [`2026-12-14-01-SvI.lean`](lean/2026-12-14-01-SvI.lean), [`2026-12-14-01-SvJ.lean`](lean/2026-12-14-01-SvJ.lean), [`2026-12-14-01-SvK.lean`](lean/2026-12-14-01-SvK.lean), [`2026-12-14-01-SvL.lean`](lean/2026-12-14-01-SvL.lean), [`2026-12-14-01-SvM.lean`](lean/2026-12-14-01-SvM.lean), [`2026-12-14-01-SvN.lean`](lean/2026-12-14-01-SvN.lean), [`2026-12-14-01-SvO.lean`](lean/2026-12-14-01-SvO.lean), [`2026-12-14-01-T.lean`](lean/unverified/2026-12-14-01-T.lean), [`2026-12-14-01-T2.lean`](lean/2026-12-14-01-T2.lean), [`2026-12-14-01-TA.lean`](lean/2026-12-14-01-TA.lean), [`2026-12-14-01-TB.lean`](lean/2026-12-14-01-TB.lean), [`2026-12-14-01-TC.lean`](lean/2026-12-14-01-TC.lean), [`2026-12-14-01-TD.lean`](lean/2026-12-14-01-TD.lean), [`2026-12-14-01-TailBound.lean`](lean/2026-12-14-01-TailBound.lean), [`2026-12-14-01-TaylorAux.lean`](lean/2026-12-14-01-TaylorAux.lean), [`2026-12-14-01-Test.lean`](lean/unverified/2026-12-14-01-Test.lean), [`2026-12-14-01-TestA.lean`](lean/2026-12-14-01-TestA.lean), [`2026-12-14-01-TestB.lean`](lean/2026-12-14-01-TestB.lean), [`2026-12-14-01-TestC.lean`](lean/2026-12-14-01-TestC.lean), [`2026-12-14-01-TestD.lean`](lean/2026-12-14-01-TestD.lean), [`2026-12-14-01-TestE.lean`](lean/2026-12-14-01-TestE.lean), [`2026-12-14-01-TestF.lean`](lean/2026-12-14-01-TestF.lean), [`2026-12-14-01-TestG.lean`](lean/2026-12-14-01-TestG.lean), [`2026-12-14-01-TestH.lean`](lean/2026-12-14-01-TestH.lean), [`2026-12-14-01-Threshold.lean`](lean/2026-12-14-01-Threshold.lean), [`2026-12-14-01-Threshold2.lean`](lean/2026-12-14-01-Threshold2.lean), [`2026-12-14-01-TiltA.lean`](lean/2026-12-14-01-TiltA.lean), [`2026-12-14-01-TiltB.lean`](lean/2026-12-14-01-TiltB.lean), [`2026-12-14-01-TiltC.lean`](lean/2026-12-14-01-TiltC.lean), [`2026-12-14-01-TiltD.lean`](lean/2026-12-14-01-TiltD.lean), [`2026-12-14-01-TiltE.lean`](lean/2026-12-14-01-TiltE.lean), [`2026-12-14-01-TiltF.lean`](lean/2026-12-14-01-TiltF.lean), [`2026-12-14-01-TiltG.lean`](lean/2026-12-14-01-TiltG.lean), [`2026-12-14-01-TiltH.lean`](lean/2026-12-14-01-TiltH.lean), [`2026-12-14-01-TiltI.lean`](lean/2026-12-14-01-TiltI.lean), [`2026-12-14-01-TiltJ.lean`](lean/2026-12-14-01-TiltJ.lean), [`2026-12-14-01-Trial.lean`](lean/unverified/2026-12-14-01-Trial.lean), [`2026-12-14-01-Upper.lean`](lean/2026-12-14-01-Upper.lean), [`2026-12-14-01-WCheck.lean`](lean/unverified/2026-12-14-01-WCheck.lean), [`2026-12-14-01-WTest.lean`](lean/2026-12-14-01-WTest.lean), [`2026-12-14-01-Weight.lean`](lean/2026-12-14-01-Weight.lean), [`2026-12-14-01-Window.lean`](lean/2026-12-14-01-Window.lean), [`2026-12-14-01-base.lean`](lean/2026-12-14-01-base.lean), [`2026-12-14-01-columns.lean`](lean/2026-12-14-01-columns.lean), [`2026-12-14-01-faster.lean`](lean/2026-12-14-01-faster.lean), [`2026-12-14-01-inflight-1214.lean`](lean/2026-12-14-01-inflight-1214.lean), [`2026-12-14-01-intervals.lean`](lean/2026-12-14-01-intervals.lean), [`2026-12-14-01-partA.lean`](lean/2026-12-14-01-partA.lean), [`2026-12-14-01-partB.lean`](lean/2026-12-14-01-partB.lean), [`2026-12-14-01-partC.lean`](lean/2026-12-14-01-partC.lean), [`2026-12-14-01-partD.lean`](lean/2026-12-14-01-partD.lean), [`2026-12-14-01-partE.lean`](lean/2026-12-14-01-partE.lean), [`2026-12-14-01-partF.lean`](lean/2026-12-14-01-partF.lean), [`2026-12-14-01-Salvage.lean`](lean/2026-12-14-01-Salvage.lean), [`2026-12-14-01-salvage.r1.lean`](lean/2026-12-14-01-salvage.r1.lean), [`2026-12-14-01-sharpAPI.lean`](lean/unverified/2026-12-14-01-sharpAPI.lean), [`2026-12-14-01-stage10.lean`](lean/2026-12-14-01-stage10.lean), [`2026-12-14-01-stage2.lean`](lean/2026-12-14-01-stage2.lean), [`2026-12-14-01-stage3.lean`](lean/2026-12-14-01-stage3.lean), [`2026-12-14-01-stage4.lean`](lean/2026-12-14-01-stage4.lean), [`2026-12-14-01-stage5.lean`](lean/2026-12-14-01-stage5.lean), [`2026-12-14-01-stage6.lean`](lean/2026-12-14-01-stage6.lean), [`2026-12-14-01-stage7.lean`](lean/2026-12-14-01-stage7.lean), [`2026-12-14-01-stage8.lean`](lean/2026-12-14-01-stage8.lean), [`2026-12-14-01-stage9.lean`](lean/2026-12-14-01-stage9.lean), [`2026-12-14-01-startR2.lean`](lean/2026-12-14-01-startR2.lean)

### Attempt 2

- Date in UTC · 2026-12-15T09:35:50Z
- Time spent · 0 min
- Outcome · released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T09:35:50Z · released · 0m

**Lean files.** None published for this attempt.

## Lemma index

### [`2026-12-14-01-All.lean`](lean/2026-12-14-01-All.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

149 more declarations are in [`2026-12-14-01-All.lean`](lean/2026-12-14-01-All.lean).

### [`2026-12-14-01-Anchor.lean`](lean/2026-12-14-01-Anchor.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.exact_five` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

3 more declarations are in [`2026-12-14-01-Anchor.lean`](lean/2026-12-14-01-Anchor.lean).

### [`2026-12-14-01-Api.lean`](lean/2026-12-14-01-Api.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-14-01-BaA.lean`](lean/2026-12-14-01-BaA.lean)

**verified (not standalone, imports `Check6.lean`).**

- `OMA.A274721.Bands.pair_aux` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.pair_aux {m x y : ℝ} (hx : 0 < x) (hz : 0 < 2 * y - x) (hm : 2 * y ≤ m) :
  ((m - y) / y) ^ 2 ≤ (m - x) / x * ((m - (2 * y - x)) / (2 * y - x))
```

- `OMA.A274721.Bands.ratio_pair` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.ratio_pair {Q i : ℕ} (hq : 0 < Q) (hi : i < 45) (v u : Fin Q) :
  (↑(91 - i) / (↑i + 1)) ^ 2 ≤
    OMA.A274721.Bands.ratio Q (i * Q + ↑v + ↑u) * OMA.A274721.Bands.ratio Q (i * Q + ↑v.rev + ↑u.rev)
```

- `OMA.A274721.Bands.line_pos` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.line_pos {N Q i : ℕ} (_hq : 0 < Q) (hn : N + 1 = 92 * Q) (hi : i < 92) :
  0 < OMA.A274721.Bands.line N Q i
```

- `OMA.A274721.Bands.choose_step` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.choose_step {N Q : ℕ} (hn : N + 1 = 92 * Q) (h : ℕ) (hh : h < N) :
  OMA.A274721.Rotation.W N (h + 1) ^ 2 = OMA.A274721.Rotation.W N h ^ 2 * OMA.A274721.Bands.ratio Q h
```

### [`2026-12-14-01-BaB.lean`](lean/2026-12-14-01-BaB.lean)

**verified (not standalone, imports `BaA.lean`).**

- `OMA.A274721.Bands.telescope` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.telescope {N Q : ℕ} (hn : N + 1 = 92 * Q) (h k : ℕ) (hh : h + k ≤ N) :
  OMA.A274721.Rotation.W N (h + k) ^ 2 =
    OMA.A274721.Rotation.W N h ^ 2 * ∏ u ∈ Finset.range k, OMA.A274721.Bands.ratio Q (h + u)
```

- `OMA.A274721.Bands.line_box` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.line_box {N Q i : ℕ} (hn : N + 1 = 92 * Q) (hi : i < 45) :
  OMA.A274721.Bands.line N Q (i + 1) ^ 2 = OMA.A274721.Bands.line N Q i ^ 2 * OMA.A274721.Bands.box Q i
```

- `OMA.A274721.Bands.box_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.box_bound {Q i : ℕ} (hq : 0 < Q) (hi : i < 45) :
  (↑(91 - i) / (↑i + 1)) ^ (Q * Q) ≤ OMA.A274721.Bands.box Q i
```

- `OMA.A274721.Bands.val_test` · line 60 · verified · axioms none

```lean
OMA.A274721.Bands.val_test (i : Fin 46) :
  0 < OMA.A274721.Bands.value ↑i ∧ OMA.A274721.Bands.value (↑i + 1) * (↑i + 1) = OMA.A274721.Bands.value ↑i * (91 - ↑i)
```

### [`2026-12-14-01-BaC.lean`](lean/2026-12-14-01-BaC.lean)

**verified (not standalone, imports `BaB.lean`).**

- `OMA.A274721.Bands.band_lower` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.band_lower (h : ℕ) : h ≤ OMA.A274721.Bands.band h
```

- `OMA.A274721.Bands.band_hi` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.band_hi {h : ℕ} (hh : h < 36) : OMA.A274721.Bands.band h < 46
```

- `OMA.A274721.Bands.band_strict` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.band_strict : StrictMono OMA.A274721.Bands.band
```

- `OMA.A274721.Bands.increasing` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.increasing {N Q : ℕ} (hn : N + 1 = 92 * Q) (hq : 0 < Q) {a b : ℕ} (ha : a ≤ b) (hb : b < 46) :
  ↑(OMA.A274721.Bands.value b) ^ (Q * Q) * OMA.A274721.Bands.line N Q a ^ 2 ≤
    ↑(OMA.A274721.Bands.value a) ^ (Q * Q) * OMA.A274721.Bands.line N Q b ^ 2
```

- `OMA.A274721.Bands.mulN_prod` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.mulN_prod (f : ℕ → ℕ) (n : ℕ) : ∏ i, f ↑i = OMA.A274721.Bands.mulN f n
```

- `OMA.A274721.Bands.aux300` · line 46 · verified · axioms `propext`

```lean
OMA.A274721.Bands.aux300 :
  2 ^ 300 * OMA.A274721.Bands.mulN OMA.A274721.Bands.value 36 ≤
    OMA.A274721.Bands.mulN (fun i => OMA.A274721.Bands.value (OMA.A274721.Bands.band i)) 36
```

- `OMA.A274721.Bands.folded` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.folded {N Q : ℕ} (hn : N + 1 = 92 * Q) (hq : 0 < Q) :
  2 ^ (300 * (Q * Q)) * (∏ h, OMA.A274721.Bands.line N Q ↑h) ^ 2 ≤
    (∏ h, OMA.A274721.Bands.line N Q (OMA.A274721.Bands.band ↑h)) ^ 2
```

### [`2026-12-14-01-BaD.lean`](lean/2026-12-14-01-BaD.lean)

**verified (not standalone, imports `BaC.lean`).**

- `OMA.A274721.Bands.bounds` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.bounds (x : OMA.A274721.Bands.Cell) :
  OMA.A274721.Bands.group x < 12 ∧
    OMA.A274721.Bands.place x < 8 ∧
      OMA.A274721.Bands.index x < 92 ∧
        OMA.A274721.Bands.index x + 2 = 8 * OMA.A274721.Bands.group x + OMA.A274721.Bands.place x
```

- `OMA.A274721.Bands.inj_index` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.inj_index : Function.Injective OMA.A274721.Bands.index
```

- `OMA.A274721.Bands.e_bound` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.e_bound {N Q : ℕ} (hn : N + 1 = 92 * Q) (r : OMA.A274721.Bands.Rows Q) : OMA.A274721.Bands.E r ≤ N
```

- `OMA.A274721.Bands.e_inj` · line 54 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.e_inj {Q : ℕ} : Function.Injective OMA.A274721.Bands.E
```

- `OMA.A274721.Bands.rows_card` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.rows_card (Q : ℕ) : Fintype.card (OMA.A274721.Bands.Rows Q) = 72 * Q
```

- `OMA.A274721.Bands.mirror` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.mirror {N Q : ℕ} (hn : N + 1 = 92 * Q) {a : ℕ} (ha : a < 46) :
  OMA.A274721.Bands.line N Q (91 - a) = OMA.A274721.Bands.line N Q a
```

- `OMA.A274721.Bands.prod_rows` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.prod_rows {N Q : ℕ} (hn : N + 1 = 92 * Q) :
  ∏ r, OMA.A274721.Rotation.W N (OMA.A274721.Bands.E r) =
    (∏ i, OMA.A274721.Bands.line N Q (OMA.A274721.Bands.band ↑i)) ^ 2
```

### [`2026-12-14-01-BaE.lean`](lean/2026-12-14-01-BaE.lean)

**verified (not standalone, imports `BaD.lean`).**

- `OMA.A274721.Bands.low` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.low {N K Q : ℕ} (hn : N + 1 = 92 * Q) (hq : 0 < Q) (hk : K + 72 = 36 * Q) :
  ∏ i, OMA.A274721.Rotation.W N ↑i ≤ ∏ h, OMA.A274721.Bands.line N Q ↑h
```

- `OMA.A274721.Bands.wprod` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.wprod {N K Q : ℕ} (hn : N + 1 = 92 * Q) (hq : 0 < Q) (hk : K + 72 = 36 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  (∏ i, OMA.A274721.Rotation.W N (OMA.A274721.Interpolation.idx i)) * 2 ^ (300 * (Q * Q)) ≤
    (∏ i, OMA.A274721.Rotation.W N (OMA.A274721.Bands.E (f i))) * OMA.A274721.Rotation.Z N ^ 144
```

### [`2026-12-14-01-BaF.lean`](lean/2026-12-14-01-BaF.lean)

**verified (not standalone, imports `BaE.lean`).**

- `OMA.A274721.Bands.inner` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.inner {N K Q d : ℕ} {Y : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} (g : OMA.A274721.Split.Factors N d) {D : ℝ} (hD : 0 < D)
  (hq : √2 ^ (N - 2 * d) ≤ D * 96 ^ (2 * d)) (hd : 2 * d ≤ N) (hn : N + 1 = 92 * Q) (hu : 0 < Q) (hk : K + 72 = 36 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (he : Y = OMA.A274721.Bands.E ∘ ⇑f)
  (hE : ∀ (r : OMA.A274721.Interpolation.Col K), Y r ≤ N) (herr : ∀ (r : OMA.A274721.Interpolation.Col K), ‖err r‖ ≤ D)
  (s : OMA.A274721.Rotation.Pick K N) (h1 : (OMA.A274721.Split.first g Y err s).det ≠ 0)
  (t : OMA.A274721.Split.Take K N) :
  ‖(OMA.A274721.Split.second g Y err s t).det‖ ≤
    ↑(2 * K).factorial *
      (OMA.A274721.Rotation.Z N ^ (2 * K + 144) / 2 ^ (300 * (Q * Q)) * (D ^ K * (96 ^ (d * d) * √2 ^ (d * (d + 1)))))
```

- `OMA.A274721.Bands.det_bound` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.det_bound {N K Q d : ℕ} {Y : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {D : ℝ} (hD : 0 < D) (hq : √2 ^ (N - 2 * d) ≤ D * 96 ^ (2 * d))
  (hd : 2 * d ≤ N) (hn : N + 1 = 92 * Q) (hu : 0 < Q) (hk : K + 72 = 36 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (he : Y = OMA.A274721.Bands.E ∘ ⇑f)
  (hE : ∀ (r : OMA.A274721.Interpolation.Col K), Y r ≤ N)
  (herr : ∀ (r : OMA.A274721.Interpolation.Col K), ‖err r‖ ≤ D) :
  ‖(OMA.A274721.Rotation.m0 Y fun r => OMA.A274721.Rotation.A₀ ^ Y r + err r).det‖ ≤ OMA.A274721.Bands.cost N K d Q D
```

### [`2026-12-14-01-BaG.lean`](lean/2026-12-14-01-BaG.lean)

**verified (not standalone, imports `BaF.lean`).**

- `OMA.A274721.Bands.arg_step` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.arg_step {Q : ℕ} (s : OMA.A274721.Bands.Steps Q) :
  OMA.A274721.Bands.E (OMA.A274721.Bands.nextLine s) = OMA.A274721.Bands.E (OMA.A274721.Bands.base s) + 1
```

- `OMA.A274721.Bands.nodes_inj` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.nodes_inj (Q : ℕ) : Function.Injective fun s => ↑(OMA.A274721.Bands.E (OMA.A274721.Bands.base s))
```

- `OMA.A274721.Bands.many_steps` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.many_steps {K Q : ℕ} (hk : K + 72 = 36 * Q) : 2 * K < Fintype.card (OMA.A274721.Bands.Steps Q)
```

- `OMA.A274721.Bands.osc_step` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.osc_step {Q : ℕ} (n : ℕ) (c : GaussianInt) (s : OMA.A274721.Bands.Steps Q) :
  OMA.A274721.Bands.osc n c (OMA.A274721.Bands.nextLine s) =
    OMA.A274721.Rotation.A₀ * OMA.A274721.Bands.osc n c (OMA.A274721.Bands.base s)
```

- `OMA.A274721.Bands.osc_ne` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.osc_ne {n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1)
  (r : OMA.A274721.Bands.Rows Q) : OMA.A274721.Bands.osc n c r ≠ 0
```

- `OMA.A274721.Bands.no_relation` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.no_relation {K n Q : ℕ} {F G : Polynomial ℂ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1)
  (hk : K + 72 = 36 * Q) (hf : F.natDegree < K) (hg : G.natDegree < K)
  (rel :
    ∀ (r : OMA.A274721.Bands.Rows Q),
      Polynomial.eval (↑(OMA.A274721.Bands.E r)) F +
          OMA.A274721.Bands.osc n c r * Polynomial.eval (↑(OMA.A274721.Bands.E r)) G =
        0) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Bands.arg_form` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.arg_form {Q : ℕ} (r : OMA.A274721.Bands.Rows Q) :
  16 * OMA.A274721.Bands.E r + 32 * Q = OMA.A274721.Bands.remExp r + 128 * Q * OMA.A274721.Bands.group r.1
```

- `OMA.A274721.Bands.rem_upper` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.rem_upper {Q : ℕ} (r : OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.remExp r ≤ OMA.A274721.Bands.spanE Q
```

- `OMA.A274721.Bands.num_id` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.num_id {n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hn : n = 128 * Q)
  (r : OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Bands.numerator c r) =
    OMA.A274721.Interpolation.ι (OMA.A274721.Bands.den Q c) * OMA.A274721.Bands.osc n c r
```

### [`2026-12-14-01-BaH.lean`](lean/2026-12-14-01-BaH.lean)

**verified (not standalone, imports `BaG.lean`).**

- `OMA.A274721.Bands.integral_scale` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.integral_scale {K n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hk : n = 128 * Q)
  (r : OMA.A274721.Bands.Rows Q) (i : OMA.A274721.Interpolation.Col K) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Bands.integral Q K c r i) =
    OMA.A274721.Bands.scaleCol Q c i * OMA.A274721.Bands.grid n Q K c r i
```

- `OMA.A274721.Bands.grid_inj` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.grid_inj {K n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1)
  (hk : 0 < K ∧ K + 72 = 36 * Q) (hn : n = 128 * Q) (x : OMA.A274721.Interpolation.Col K → ℂ)
  (hx : (OMA.A274721.Bands.grid n Q K c).mulVec x = 0) : x = 0
```

- `OMA.A274721.Bands.scale_ne` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.scale_ne {K n : ℕ} (Q : ℕ) {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1)
  (i : OMA.A274721.Interpolation.Col K) : OMA.A274721.Bands.scaleCol Q c i ≠ 0
```

- `OMA.A274721.Bands.integral_inj` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.integral_inj {K n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1)
  (hk : 0 < K ∧ K + 72 = 36 * Q) (hn : n = 128 * Q) (x : OMA.A274721.Interpolation.Col K → ℂ)
  (hx : ((OMA.A274721.Bands.integral Q K c).map ⇑OMA.A274721.Interpolation.ι).mulVec x = 0) : x = 0
```

### [`2026-12-14-01-BaI.lean`](lean/2026-12-14-01-BaI.lean)

**verified (not standalone, imports `BaH.lean`).**

- `OMA.A274721.Bands.si` · line 10 · verified · axioms `Quot.sound`

```lean
OMA.A274721.Bands.si (a : Fin 36) : OMA.A274721.Bands.swap (Sum.inl a) = Sum.inr a
```

- `OMA.A274721.Bands.sj` · line 11 · verified · axioms `Quot.sound`

```lean
OMA.A274721.Bands.sj (a : Fin 36) : OMA.A274721.Bands.swap (Sum.inr a) = Sum.inl a
```

- `OMA.A274721.Bands.reflect_group` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.reflect_group {Q : ℕ} (r : OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.group ((OMA.A274721.Bands.flip Q) r).1 = 11 - OMA.A274721.Bands.group r.1
```

- `OMA.A274721.Bands.reflect_place` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.reflect_place {Q : ℕ} (r : OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.place ((OMA.A274721.Bands.flip Q) r).1 = 7 - OMA.A274721.Bands.place r.1
```

- `OMA.A274721.Bands.sumN_sum` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.sumN_sum (f : ℕ → ℕ) (n : ℕ) : ∑ i, f ↑i = OMA.A274721.Bands.sumN f n
```

- `OMA.A274721.Bands.sum_g` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.sum_g : ∑ a, (6 - OMA.A274721.Bands.group a) = 116
```

- `OMA.A274721.Bands.sum_p` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.sum_p : ∑ a, (7 - 2 * OMA.A274721.Bands.place a) = 112
```

- `OMA.A274721.Bands.sum_c` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.sum_c : (∑ a, if OMA.A274721.Bands.place a < 4 then 1 else 0) = 36
```

- `OMA.A274721.Bands.band_def` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.band_def (p Q : ℕ) :
  2 * ∑ v, (4 * Q - (p * Q + ↑v)) = (7 - 2 * p) * (Q * Q) + (if p < 4 then 1 else 0) * Q
```

- `OMA.A274721.Bands.total_def` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.total_def (Q : ℕ) : ∑ r, (4 * Q - (OMA.A274721.Bands.place r.1 * Q + ↑r.2)) = 56 * (Q * Q) + 18 * Q
```

### [`2026-12-14-01-BaJ.lean`](lean/2026-12-14-01-BaJ.lean)

**verified (not standalone, imports `BaI.lean`).**

- `OMA.A274721.Bands.first_cost` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.first_cost {K Q : ℕ} (f : Fin K ↪ OMA.A274721.Bands.Rows Q) :
  6 * K - 116 * Q ≤ ∑ i, OMA.A274721.Bands.group (f i).1
```

- `OMA.A274721.Bands.other_first` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.other_first {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q)
  (f : Fin K ↪ OMA.A274721.Bands.Rows Q) : 7 * K - 116 * Q ≤ ∑ i, (12 - OMA.A274721.Bands.group (f i).1)
```

- `OMA.A274721.Bands.exponent_cost` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.exponent_cost {K Q : ℕ} (f : Fin K ↪ OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.shared Q K ≤ ∑ i, OMA.A274721.Bands.remExp (f i)
```

- `OMA.A274721.Bands.other_cost` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.other_cost {K Q : ℕ} (f : Fin K ↪ OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.shared Q K ≤ ∑ i, (OMA.A274721.Bands.spanE Q - OMA.A274721.Bands.remExp (f i))
```

- `OMA.A274721.Bands.numerator_prod` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.numerator_prod {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : Fin K ↪ OMA.A274721.Bands.Rows Q) : OMA.A274721.Bands.common Q K c ∣ ∏ i, OMA.A274721.Bands.numerator c (f i)
```

- `OMA.A274721.Bands.shared_divisor` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.shared_divisor {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  OMA.A274721.Bands.common Q K c ∣ ((OMA.A274721.Bands.integral Q K c).submatrix (⇑f) id).det
```

### [`2026-12-14-01-BaK.lean`](lean/2026-12-14-01-BaK.lean)

**verified (not standalone, imports `BaJ.lean`).**

- `OMA.A274721.Bands.common_abs` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.common_abs (Q K : ℕ) (c : GaussianInt) :
  OMA.A274721.mag (OMA.A274721.Bands.common Q K c) =
    17 ^ OMA.A274721.Bands.shared Q K * OMA.A274721.mag c ^ (6 * K - 116 * Q + (7 * K - 116 * Q))
```

- `OMA.A274721.Bands.den_abs` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.den_abs (Q : ℕ) (c : GaussianInt) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.Bands.den Q c)‖ = 17 ^ (64 * Q) * OMA.A274721.mag c ^ 12
```

- `OMA.A274721.Bands.lower_grid` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.lower_grid {K n Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hq : 800000 ≤ Q)
  (hk : K + 72 = 36 * Q) (hn : n = 128 * Q) :
  ∃ f,
    1 ≤
      17 ^ OMA.A274721.Bands.pay Q * OMA.A274721.mag c ^ (232 * Q - K) *
        ‖((OMA.A274721.Bands.grid n Q K c).submatrix (⇑f) id).det‖
```

### [`2026-12-14-01-BaL.lean`](lean/2026-12-14-01-BaL.lean)

**verified (not standalone, imports `BaK.lean`).**

- `OMA.A274721.Bands.bpos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.bpos : 0 < OMA.A274721.Bands.B
```

- `OMA.A274721.Bands.scale265` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.scale265 {N Q : ℕ} (hn : N + 1 = 92 * Q) :
  √2 ^ (N - 2 * (22 * Q)) * 2 ^ (265 * Q) ≤ 96 ^ (2 * (22 * Q))
```

- `OMA.A274721.Bands.base265` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.base265 {Q : ℕ} (hq : 800000 ≤ Q) :
  22 * 2 ^ (265 * Q) ≤ (4123 / 1000) ^ (128 * Q) * OMA.A274721.Bands.B ^ (128 * Q)
```

- `OMA.A274721.Bands.small_error` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.small_error {Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1) (hr : 800000 ≤ Q)
  {j : ℕ} (hj : j < 12) :
  ‖OMA.A274721.Interpolation.twist (128 * Q) c ^ j - 1‖ ≤
    OMA.A274721.Bands.B ^ (128 * Q) / (2 ^ (265 * Q) * OMA.A274721.mag c)
```

### [`2026-12-14-01-BaM.lean`](lean/2026-12-14-01-BaM.lean)

**verified (not standalone, imports `BaL.lean`).**

- `OMA.A274721.Bands.upper_grid` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.upper_grid {N K Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1)
  (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q)
  (hc : OMA.A274721.mag c ≤ OMA.A274721.Bands.B ^ (128 * Q)) :
  ‖((OMA.A274721.Bands.grid (128 * Q) Q K c).submatrix (⇑f) id).det‖ ≤
    OMA.A274721.Bands.cost N K (22 * Q) Q (OMA.A274721.Bands.B ^ (128 * Q) / (2 ^ (265 * Q) * OMA.A274721.mag c))
```

- `OMA.A274721.Bands.compare` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.compare {N K Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1) (hq : 800000 ≤ Q)
  (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) (hc : OMA.A274721.mag c ≤ OMA.A274721.Bands.B ^ (128 * Q)) :
  1 ≤ OMA.A274721.Bands.raw N K Q
```

### [`2026-12-14-01-BaN.lean`](lean/2026-12-14-01-BaN.lean)

**verified (not standalone, imports `BaM.lean`).**

- `OMA.A274721.Bands.anchor` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.anchor {Q : ℕ} (hq : 800000 ≤ Q) : 17 ^ OMA.A274721.Bands.pay Q ≤ 2 ^ (3669 * (Q * Q))
```

- `OMA.A274721.Bands.shift_cost` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.shift_cost {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) :
  (OMA.A274721.Bands.B ^ (128 * Q)) ^ (232 * Q - K) ≤ 2 ^ (693 * (Q * Q))
```

- `OMA.A274721.Bands.r_cost` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.r_cost (Q : ℕ) : 96 ^ (22 * Q * (22 * Q)) ≤ 2 ^ (3190 * (Q * Q))
```

- `OMA.A274721.Bands.s_cost` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.s_cost {Q : ℕ} (hq : 800000 ≤ Q) : √2 ^ (22 * Q * (22 * Q + 1)) ≤ 2 ^ (243 * (Q * Q))
```

- `OMA.A274721.Bands.large_power` · line 45 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.large_power {r : ℕ} (hr : 30 ≤ r) : 20000 * (r + 1) ≤ 2 ^ r
```

- `OMA.A274721.Bands.poly_cost` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.poly_cost {N K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) :
  (↑N + 2) ^ (K + K) * ↑(2 * K).factorial ≤ 2 ^ (2 * (Q * Q))
```

### [`2026-12-14-01-BaO.lean`](lean/2026-12-14-01-BaO.lean)

**verified (not standalone, imports `BaN.lean`).**

- `OMA.A274721.Bands.exp1` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.exp1 {N K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) :
  K * (N + 1 - K) + 72 * N ≤ 2017 * (Q * Q)
```

- `OMA.A274721.Bands.exp2` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.exp2 {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) : 9814 * (Q * Q) < 300 * (Q * Q) + 265 * Q * K
```

- `OMA.A274721.Bands.raw_lt` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.raw_lt {N K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) :
  OMA.A274721.Bands.raw N K Q < 1
```

- `OMA.A274721.Bands.exponential` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.exponential {Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1)
  (hq : 800000 ≤ Q) : OMA.A274721.Bands.B ^ (128 * Q) < OMA.A274721.mag c
```

### [`2026-12-14-01-BaP.lean`](lean/2026-12-14-01-BaP.lean)

**verified (not standalone, imports `BaO.lean`).**

- `OMA.A274721.Bands.absorb` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.absorb {n Q : ℕ} (hr : 800000 ≤ Q) (hn : n ≤ 128 * Q + 127) :
  5 ^ 127 * OMA.A274721.Bands.G ^ n ≤ OMA.A274721.Bands.B ^ (128 * Q)
```

- `OMA.A274721.Bands.mag_floor` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.mag_floor {n : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hn : 105000000 < n) :
  (10187 / 10000) ^ n < OMA.A274721.mag c
```

- `OMA.A274721.Bands.large_root` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  (17 * (10187 / 10000) ^ 2) ^ n < ↑x ^ 2 + 1
```

- `OMA.A274721.Bands.root_size` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Bands.root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) : (42 / 10) ^ n < ↑x
```

### [`2026-12-14-01-Check.lean`](lean/unverified/2026-12-14-01-Check.lean)

**unverified — fails.**

First error

> Unknown constant `IsCoprime.pow_dvd_of_dvd_mul_left`

No named theorems or lemmas found.

### [`2026-12-14-01-Check10.lean`](lean/2026-12-14-01-Check10.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

608 more declarations are in [`2026-12-14-01-Check10.lean`](lean/2026-12-14-01-Check10.lean).

### [`2026-12-14-01-Check11.lean`](lean/2026-12-14-01-Check11.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

616 more declarations are in [`2026-12-14-01-Check11.lean`](lean/2026-12-14-01-Check11.lean).

### [`2026-12-14-01-Check12.lean`](lean/2026-12-14-01-Check12.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

711 more declarations are in [`2026-12-14-01-Check12.lean`](lean/2026-12-14-01-Check12.lean).

### [`2026-12-14-01-Check13.lean`](lean/2026-12-14-01-Check13.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

763 more declarations are in [`2026-12-14-01-Check13.lean`](lean/2026-12-14-01-Check13.lean).

### [`2026-12-14-01-Check14.lean`](lean/2026-12-14-01-Check14.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

836 more declarations are in [`2026-12-14-01-Check14.lean`](lean/2026-12-14-01-Check14.lean).

### [`2026-12-14-01-Check2.lean`](lean/2026-12-14-01-Check2.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

199 more declarations are in [`2026-12-14-01-Check2.lean`](lean/2026-12-14-01-Check2.lean).

### [`2026-12-14-01-Check3.lean`](lean/2026-12-14-01-Check3.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

273 more declarations are in [`2026-12-14-01-Check3.lean`](lean/2026-12-14-01-Check3.lean).

### [`2026-12-14-01-Check4.lean`](lean/2026-12-14-01-Check4.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

343 more declarations are in [`2026-12-14-01-Check4.lean`](lean/2026-12-14-01-Check4.lean).

### [`2026-12-14-01-Check5.lean`](lean/2026-12-14-01-Check5.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

434 more declarations are in [`2026-12-14-01-Check5.lean`](lean/2026-12-14-01-Check5.lean).

### [`2026-12-14-01-Check6.lean`](lean/2026-12-14-01-Check6.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

492 more declarations are in [`2026-12-14-01-Check6.lean`](lean/2026-12-14-01-Check6.lean).

### [`2026-12-14-01-Check6copy.lean`](lean/2026-12-14-01-Check6copy.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

492 more declarations are in [`2026-12-14-01-Check6copy.lean`](lean/2026-12-14-01-Check6copy.lean).

### [`2026-12-14-01-Check7.lean`](lean/2026-12-14-01-Check7.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

570 more declarations are in [`2026-12-14-01-Check7.lean`](lean/2026-12-14-01-Check7.lean).

### [`2026-12-14-01-Check8.lean`](lean/2026-12-14-01-Check8.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

591 more declarations are in [`2026-12-14-01-Check8.lean`](lean/2026-12-14-01-Check8.lean).

### [`2026-12-14-01-Check9.lean`](lean/2026-12-14-01-Check9.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

598 more declarations are in [`2026-12-14-01-Check9.lean`](lean/2026-12-14-01-Check9.lean).

### [`2026-12-14-01-Checked.lean`](lean/2026-12-14-01-Checked.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

130 more declarations are in [`2026-12-14-01-Checked.lean`](lean/2026-12-14-01-Checked.lean).

### [`2026-12-14-01-DA.lean`](lean/2026-12-14-01-DA.lean)

**verified (not standalone, imports `Extra.lean`).**

- `OMA.A274721.Tilt.angle` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.angle : ‖(1 - OMA.A274721.Rotation.A₀) / 2‖ ≤ 73322 / 10000000
```

- `OMA.A274721.Tilt.τ_pos` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.τ_pos : 0 < OMA.A274721.Tilt.τ
```

- `OMA.A274721.Tilt.τ_ge` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.τ_ge : 1 ≤ OMA.A274721.Tilt.τ
```

- `OMA.A274721.Tilt.ratio_ge` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.ratio_ge : 1 ≤ 91 / OMA.A274721.Tilt.τ
```

- `OMA.A274721.Tilt.τ_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.τ_ne : ↑OMA.A274721.Tilt.τ ≠ 0
```

- `OMA.A274721.Tilt.shear` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.shear {a b : ℂ} (hu : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hb : ‖b‖ ≤ 73322 / 10000000) :
  ‖a / ↑OMA.A274721.Tilt.τ‖ ^ 2 + ‖b / 91‖ ^ 2 < 1 ∧
    ‖91 * b‖ ^ 2 + ‖↑OMA.A274721.Tilt.τ * a‖ ^ 2 + (‖a / ↑OMA.A274721.Tilt.τ‖ ^ 2 + ‖b / 91‖ ^ 2) ≤ 5 / 2
```

- `OMA.A274721.Tilt.scaling` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.scaling (N i h : ℕ) (hi : i ≤ N) (a b : ℂ) :
  (91 / ↑OMA.A274721.Tilt.τ) ^ i * ↑OMA.A274721.Tilt.τ ^ N * (OMA.A274721.Rotation.T N i a b).coeff h =
    (OMA.A274721.Rotation.block N i (91 * b) (a / ↑OMA.A274721.Tilt.τ) (↑OMA.A274721.Tilt.τ * a) (b / 91)).coeff h *
      (91 * ↑OMA.A274721.Tilt.τ) ^ h
```

### [`2026-12-14-01-DB.lean`](lean/2026-12-14-01-DB.lean)

**verified (not standalone, imports `DA.lean`).**

- `OMA.A274721.Tilt.Factors.ub` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.Factors.ub {N d : ℕ} (self : OMA.A274721.Tilt.Factors N d) (i j : Fin (N + 1)) :
  OMA.A274721.Rotation.W N ↑i * ‖self.U i j‖ ≤
    OMA.A274721.Rotation.W N ↑j * OMA.A274721.Split.cap N d ↑j /
      ((91 / OMA.A274721.Tilt.τ) ^ ↑i * OMA.A274721.Tilt.τ ^ N)
```

- `OMA.A274721.Tilt.Factors.vb` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.Factors.vb {N d : ℕ} (self : OMA.A274721.Tilt.Factors N d) (j : Fin (N + 1)) (h : ℕ) :
  h ≤ N → OMA.A274721.Rotation.W N ↑j * ‖self.V j h‖ ≤ OMA.A274721.Rotation.W N h * (91 * OMA.A274721.Tilt.τ) ^ h
```

- `OMA.A274721.Tilt.Factors.identity` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.Factors.identity {N d : ℕ} (self : OMA.A274721.Tilt.Factors N d) (i : Fin (N + 1)) (h : ℕ) :
  (OMA.A274721.Rotation.T N (↑i) ((1 + OMA.A274721.Rotation.A₀) / 2) ((1 - OMA.A274721.Rotation.A₀) / 2)).coeff h =
    ∑ j, self.U i j * self.V j h
```

- `OMA.A274721.Tilt.exists_factors` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.exists_factors {N d : ℕ} (hd : 2 * d ≤ N) : Nonempty (OMA.A274721.Tilt.Factors N d)
```

- `OMA.A274721.Tilt.action` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.action {N d E : ℕ} (g : OMA.A274721.Tilt.Factors N d) (he : E ≤ N) (h : ℕ) :
  OMA.A274721.Rotation.A₀ ^ E * (OMA.A274721.Rotation.P N E).coeff h =
    ∑ j, (∑ i, (OMA.A274721.Rotation.P N E).coeff ↑i * g.U i j) * g.V j h
```

### [`2026-12-14-01-DC.lean`](lean/2026-12-14-01-DC.lean)

**verified (not standalone, imports `DB.lean`).**

- `OMA.A274721.Tilt.step1` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.step1 {N K d : ℕ} (g : OMA.A274721.Tilt.Factors N d) (E : OMA.A274721.Interpolation.Col K → ℕ)
  (err : OMA.A274721.Interpolation.Col K → ℂ) (hE : ∀ (r : OMA.A274721.Interpolation.Col K), E r ≤ N) :
  (OMA.A274721.Rotation.m1 N E fun r => OMA.A274721.Rotation.A₀ ^ E r + err r).det =
    ∑ s, (OMA.A274721.Tilt.first g E err s).det
```

- `OMA.A274721.Tilt.unique_j` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.unique_j {N K d : ℕ} {g : OMA.A274721.Tilt.Factors N d} {E : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {s : OMA.A274721.Rotation.Pick K N}
  (ne : (OMA.A274721.Tilt.first g E err s).det ≠ 0) :
  Set.InjOn (OMA.A274721.Rotation.pickVal s) ↑(OMA.A274721.Rotation.good s)
```

- `OMA.A274721.Tilt.step2` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.step2 {N K d : ℕ} (g : OMA.A274721.Tilt.Factors N d) (E : OMA.A274721.Interpolation.Col K → ℕ)
  (err : OMA.A274721.Interpolation.Col K → ℂ) (s : OMA.A274721.Rotation.Pick K N) :
  (OMA.A274721.Tilt.first g E err s).det = ∑ t, (OMA.A274721.Tilt.second g E err s t).det
```

- `OMA.A274721.Tilt.unique_i` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.unique_i {N K d : ℕ} {g : OMA.A274721.Tilt.Factors N d} {E : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {s : OMA.A274721.Rotation.Pick K N} {t : OMA.A274721.Split.Take K N}
  (ne : (OMA.A274721.Tilt.second g E err s t).det ≠ 0) :
  (∀ h ∈ OMA.A274721.Rotation.good s, K ≤ ↑(t h)) ∧ Set.InjOn (fun h => ↑(t h)) ↑(OMA.A274721.Rotation.good s)
```

- `OMA.A274721.Tilt.i_total` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.i_total {N K d : ℕ} {g : OMA.A274721.Tilt.Factors N d} {E : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {s : OMA.A274721.Rotation.Pick K N} {t : OMA.A274721.Split.Take K N}
  (ne : (OMA.A274721.Tilt.second g E err s t).det ≠ 0) :
  ∑ h ∈ OMA.A274721.Rotation.good s, (2 * d + ↑h) ≤ ∑ h ∈ OMA.A274721.Rotation.good s, ↑(t h) + d * d
```

- `OMA.A274721.Tilt.j_total` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.j_total {N K d : ℕ} {g : OMA.A274721.Tilt.Factors N d} {E : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {s : OMA.A274721.Rotation.Pick K N}
  (ne : (OMA.A274721.Tilt.first g E err s).det ≠ 0) (hd : 2 * d ≤ N) :
  ∑ h ∈ OMA.A274721.Rotation.good s, (N - 2 * min (OMA.A274721.Rotation.pickVal s h) d) ≤
    (OMA.A274721.Rotation.good s).card * (N - 2 * d) + d * (d + 1)
```

- `OMA.A274721.Tilt.h_total` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.h_total {N K : ℕ} (s : OMA.A274721.Rotation.Pick K N) (d : ℕ) :
  ∑ h ∈ OMA.A274721.Rotation.good s, (2 * d + 2 * ↑h) ≤ (OMA.A274721.Rotation.good s).card * (2 * K) + d * d
```

### [`2026-12-14-01-DD.lean`](lean/2026-12-14-01-DD.lean)

**verified (not standalone, imports `DC.lean`).**

- `OMA.A274721.Tilt.weight_pos` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.weight_pos {N K : ℕ} {D : ℝ} (hD : 0 < D) (d : ℕ) (s : OMA.A274721.Rotation.Pick K N)
  (t : OMA.A274721.Split.Take K N) (j : OMA.A274721.Interpolation.Col K) : 0 < OMA.A274721.Tilt.weight d D s t j
```

- `OMA.A274721.Tilt.weight_total` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.weight_total {N K d : ℕ} {D : ℝ} (hD : 0 < D) {g : OMA.A274721.Tilt.Factors N d}
  {E : OMA.A274721.Interpolation.Col K → ℕ} {err : OMA.A274721.Interpolation.Col K → ℂ}
  {s : OMA.A274721.Rotation.Pick K N} {t : OMA.A274721.Split.Take K N} (h1 : (OMA.A274721.Tilt.first g E err s).det ≠ 0)
  (h2 : (OMA.A274721.Tilt.second g E err s t).det ≠ 0) (hd : 2 * d ≤ N) :
  ∏ j, OMA.A274721.Tilt.weight d D s t j ≤ D ^ K * (91 ^ (d * d) * √2 ^ (d * (d + 1)))
```

- `OMA.A274721.Tilt.pair_cost` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.pair_cost {N K d : ℕ} {D : ℝ}
  (hD : √2 ^ (N - 2 * d) * OMA.A274721.Tilt.τ ^ (2 * K) ≤ D * 91 ^ (2 * d) * OMA.A274721.Tilt.τ ^ N)
  (s : OMA.A274721.Rotation.Pick K N) (t : OMA.A274721.Split.Take K N) (h : Fin K) (j : OMA.A274721.Split.Index N)
  (hs : s h = some j) :
  OMA.A274721.Split.cap N d ↑j / ((91 / OMA.A274721.Tilt.τ) ^ ↑(t h) * OMA.A274721.Tilt.τ ^ N) *
      (91 * OMA.A274721.Tilt.τ) ^ ↑h ≤
    D * OMA.A274721.Tilt.ratio d s t h
```

### [`2026-12-14-01-DE.lean`](lean/2026-12-14-01-DE.lean)

**verified (not standalone, imports `DD.lean`).**

- `OMA.A274721.Tilt.atom_bound` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.atom_bound {N K d e : ℕ} {D : ℝ}
  (hD : √2 ^ (N - 2 * d) * OMA.A274721.Tilt.τ ^ (2 * K) ≤ D * 91 ^ (2 * d) * OMA.A274721.Tilt.τ ^ N)
  (g : OMA.A274721.Tilt.Factors N d) (s : OMA.A274721.Rotation.Pick K N) (t : OMA.A274721.Split.Take K N) (h : Fin K)
  (j : OMA.A274721.Split.Index N) (hs : s h = some j) (he : e ≤ N) (hh : ↑h ≤ N) :
  OMA.A274721.Rotation.W N e * ‖(OMA.A274721.Rotation.P N e).coeff ↑(t h) * g.U (t h) j * g.V j ↑h‖ ≤
    OMA.A274721.Rotation.Z N * OMA.A274721.Rotation.W N ↑h * (D * OMA.A274721.Tilt.ratio d s t h)
```

- `OMA.A274721.Tilt.coefficient` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.coefficient {N K d : ℕ} {E : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} (g : OMA.A274721.Tilt.Factors N d) {D : ℝ} (hD : 0 < D)
  (hq : √2 ^ (N - 2 * d) * OMA.A274721.Tilt.τ ^ (2 * K) ≤ D * 91 ^ (2 * d) * OMA.A274721.Tilt.τ ^ N) (hk : K ≤ N)
  (hE : ∀ (r : OMA.A274721.Interpolation.Col K), E r ≤ N) (herr : ∀ (r : OMA.A274721.Interpolation.Col K), ‖err r‖ ≤ D)
  (s : OMA.A274721.Rotation.Pick K N) (t : OMA.A274721.Split.Take K N) (r j : OMA.A274721.Interpolation.Col K) :
  OMA.A274721.Rotation.W N (E r) * ‖OMA.A274721.Tilt.second g E err s t r j‖ ≤
    OMA.A274721.Rotation.Z N * OMA.A274721.Rotation.W N (OMA.A274721.Interpolation.idx j) *
      OMA.A274721.Tilt.weight d D s t j
```

- `OMA.A274721.Tilt.inner` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.inner {N K Q d : ℕ} {Y : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} (g : OMA.A274721.Tilt.Factors N d) {D : ℝ} (hD : 0 < D)
  (hq : √2 ^ (N - 2 * d) * OMA.A274721.Tilt.τ ^ (2 * K) ≤ D * 91 ^ (2 * d) * OMA.A274721.Tilt.τ ^ N) (hd : 2 * d ≤ N)
  (hn : N + 1 = 92 * Q) (hu : 0 < Q) (hk : K + 72 = 36 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (he : Y = OMA.A274721.Bands.E ∘ ⇑f)
  (hE : ∀ (r : OMA.A274721.Interpolation.Col K), Y r ≤ N) (herr : ∀ (r : OMA.A274721.Interpolation.Col K), ‖err r‖ ≤ D)
  (s : OMA.A274721.Rotation.Pick K N) (h1 : (OMA.A274721.Tilt.first g Y err s).det ≠ 0)
  (t : OMA.A274721.Split.Take K N) :
  ‖(OMA.A274721.Tilt.second g Y err s t).det‖ ≤
    ↑(2 * K).factorial *
      (OMA.A274721.Rotation.Z N ^ (2 * K + 144) / 2 ^ (300 * (Q * Q)) * (D ^ K * (91 ^ (d * d) * √2 ^ (d * (d + 1)))))
```

- `OMA.A274721.Tilt.det_bound` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.det_bound {N K Q d : ℕ} {Y : OMA.A274721.Interpolation.Col K → ℕ}
  {err : OMA.A274721.Interpolation.Col K → ℂ} {D : ℝ} (hD : 0 < D)
  (hq : √2 ^ (N - 2 * d) * OMA.A274721.Tilt.τ ^ (2 * K) ≤ D * 91 ^ (2 * d) * OMA.A274721.Tilt.τ ^ N) (hd : 2 * d ≤ N)
  (hn : N + 1 = 92 * Q) (hu : 0 < Q) (hk : K + 72 = 36 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (he : Y = OMA.A274721.Bands.E ∘ ⇑f)
  (hE : ∀ (r : OMA.A274721.Interpolation.Col K), Y r ≤ N)
  (herr : ∀ (r : OMA.A274721.Interpolation.Col K), ‖err r‖ ≤ D) :
  ‖(OMA.A274721.Rotation.m0 Y fun r => OMA.A274721.Rotation.A₀ ^ Y r + err r).det‖ ≤ OMA.A274721.Tilt.cost N K d Q D
```

### [`2026-12-14-01-DF.lean`](lean/2026-12-14-01-DF.lean)

**verified (not standalone, imports `DE.lean`).**

- `OMA.A274721.Tilt.spos` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.spos : 0 < OMA.A274721.Tilt.S
```

- `OMA.A274721.Tilt.bpos` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.bpos : 0 < OMA.A274721.Tilt.B
```

- `OMA.A274721.Tilt.scale_S` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.scale_S {N K Q : ℕ} (hn : N + 1 = 92 * Q) (hk : K + 72 = 36 * Q) :
  √2 ^ (N - 2 * (22 * Q)) * OMA.A274721.Tilt.τ ^ (2 * K) * OMA.A274721.Tilt.S ^ Q ≤
    91 ^ (2 * (22 * Q)) * OMA.A274721.Tilt.τ ^ N
```

- `OMA.A274721.Tilt.base_S` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.base_S {Q : ℕ} (hq : 800000 ≤ Q) :
  22 * OMA.A274721.Tilt.S ^ Q ≤ (4123 / 1000) ^ (128 * Q) * OMA.A274721.Tilt.B ^ (128 * Q)
```

- `OMA.A274721.Tilt.small_error` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.small_error {Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1) (hr : 800000 ≤ Q)
  {j : ℕ} (hj : j < 12) :
  ‖OMA.A274721.Interpolation.twist (128 * Q) c ^ j - 1‖ ≤
    OMA.A274721.Tilt.B ^ (128 * Q) / (OMA.A274721.Tilt.S ^ Q * OMA.A274721.mag c)
```

### [`2026-12-14-01-DG.lean`](lean/2026-12-14-01-DG.lean)

**verified (not standalone, imports `DF.lean`, `DG0.lean`).**

- `OMA.A274721.Tilt.upper_grid` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.upper_grid {N K Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1)
  (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q)
  (hc : OMA.A274721.mag c ≤ OMA.A274721.Tilt.B ^ (128 * Q)) :
  ‖((OMA.A274721.Bands.grid (128 * Q) Q K c).submatrix (⇑f) id).det‖ ≤
    OMA.A274721.Tilt.cost N K (22 * Q) Q (OMA.A274721.Tilt.B ^ (128 * Q) / (OMA.A274721.Tilt.S ^ Q * OMA.A274721.mag c))
```

- `OMA.A274721.Tilt.compare` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.compare {N K Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1) (hq : 800000 ≤ Q)
  (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) (hc : OMA.A274721.mag c ≤ OMA.A274721.Tilt.B ^ (128 * Q)) :
  2 ^ (17 * (Q * Q)) ≤ OMA.A274721.Tilt.raw N K Q
```

### [`2026-12-14-01-DG0.lean`](lean/2026-12-14-01-DG0.lean)

**verified (not standalone, imports `Extra.lean`).**

- `OMA.A274721.Gap.lower_extra` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.lower_extra {K Q n : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hq : 800000 ≤ Q)
  (hk : K + 72 = 36 * Q) (hn : n = 128 * Q) :
  ∃ f,
    2 ^ (17 * (Q * Q)) ≤
      17 ^ OMA.A274721.Bands.pay Q * OMA.A274721.mag c ^ (232 * Q - K) *
        ‖((OMA.A274721.Bands.grid n Q K c).submatrix (⇑f) id).det‖
```

### [`2026-12-14-01-DH.lean`](lean/2026-12-14-01-DH.lean)

**verified (not standalone, imports `DF.lean`).**

- `OMA.A274721.Tilt.power_comparison` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.power_comparison {x : ℝ} {a b u v : ℕ} (hx : 0 ≤ x) (ha : a ≠ 0) (hab : x ^ a ≤ 2 ^ b)
  (h : b * u ≤ v * a) : x ^ u ≤ 2 ^ v
```

- `OMA.A274721.Tilt.anchor` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.anchor {Q : ℕ} (hq : 800000 ≤ Q) : 17 ^ OMA.A274721.Bands.pay Q ≤ 2 ^ (3663 * (Q * Q))
```

- `OMA.A274721.Tilt.r_cost` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.r_cost (Q : ℕ) : 91 ^ (22 * Q * (22 * Q)) ≤ 2 ^ (3150 * (Q * Q))
```

- `OMA.A274721.Tilt.shift_cost` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.shift_cost {K Q : ℕ} (_hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) :
  (OMA.A274721.Tilt.B ^ (128 * Q)) ^ (232 * Q - K) ≤ 2 ^ (808 * (Q * Q) + 300 * Q)
```

- `OMA.A274721.Tilt.exp_grid` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.exp_grid {N K Q : ℕ} (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) :
  K * (N + 1 - K) + 72 * N ≤ 2016 * (Q * Q) + 10000 * Q
```

- `OMA.A274721.Tilt.sqrt_grid` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.sqrt_grid (Q : ℕ) : √2 ^ (22 * Q * (22 * Q + 1)) ≤ 2 ^ (242 * (Q * Q) + 11 * Q)
```

- `OMA.A274721.Tilt.margin` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.margin {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) :
  2 ^ (9881 * (Q * Q) + 10311 * Q) < 2 ^ (17 * (Q * Q)) * (2 ^ (300 * (Q * Q)) * (OMA.A274721.Tilt.S ^ Q) ^ K)
```

### [`2026-12-14-01-DI.lean`](lean/2026-12-14-01-DI.lean)

**verified (not standalone, imports `DG.lean`, `DH.lean`).**

- `OMA.A274721.Tilt.raw_lt` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.raw_lt {N K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (hn : N + 1 = 92 * Q) :
  OMA.A274721.Tilt.raw N K Q < 2 ^ (17 * (Q * Q))
```

- `OMA.A274721.Tilt.exponential` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.exponential {Q : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ (128 * Q) * c).im = -1)
  (hq : 800000 ≤ Q) : OMA.A274721.Tilt.B ^ (128 * Q) < OMA.A274721.mag c
```

### [`2026-12-14-01-DJ.lean`](lean/2026-12-14-01-DJ.lean)

**verified (not standalone, imports `DI.lean`).**

- `OMA.A274721.Tilt.absorb` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.absorb {n Q : ℕ} (hr : 800000 ≤ Q) (hn : n ≤ 128 * Q + 127) :
  5 ^ 127 * OMA.A274721.Tilt.G ^ n ≤ OMA.A274721.Tilt.B ^ (128 * Q)
```

- `OMA.A274721.Tilt.mag_floor` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.mag_floor {n : ℕ} {c : GaussianInt} (sc : (OMA.A274721.J ^ n * c).im = -1) (hn : 105000000 < n) :
  (102254 / 100000) ^ n < OMA.A274721.mag c
```

- `OMA.A274721.Tilt.large_root` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  (17 * (102254 / 100000) ^ 2) ^ n < ↑x ^ 2 + 1
```

- `OMA.A274721.Tilt.root_size` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) : (4216 / 1000) ^ n < ↑x
```

- `OMA.A274721.Tilt.window_iff` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.window_iff {n : ℕ} : OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃! x, OMA.A274721.Tilt.InWindow n x
```

- `OMA.A274721.Tilt.small_limit` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.small_limit {n : ℕ} (hn : 1 < n) (h : ↑(OMA.A274721.limit5 n) ≤ (4216 / 1000) ^ n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.Tilt.from_window` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Tilt.from_window (cover : ∀ (n x : ℕ), 105000000 < n → ¬OMA.A274721.Tilt.InWindow n x) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

### [`2026-12-14-01-Det.lean`](lean/2026-12-14-01-Det.lean)

**verified.**

- `OMA.A274721.Interpolation.theta_coeff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`2026-12-14-01-Expo.lean`](lean/2026-12-14-01-Expo.lean)

**verified (not standalone, imports `MatrixAux.lean`).**

- `OMA.A274721.Interpolation.cell_deg` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_deg {l k D n : ℕ} (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) :
  (OMA.A274721.Interpolation.model n l k D r i).natDegree ≤ if OMA.A274721.Interpolation.weighted r = true then 1 else 0
```

- `OMA.A274721.Interpolation.minor_deg` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_deg {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  (OMA.A274721.Interpolation.minorPoly n f).natDegree ≤ (OMA.A274721.Interpolation.selected f).card
```

- `OMA.A274721.Interpolation.jet_scale` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale {l n : ℕ} (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      (OMA.A274721.Interpolation.entry (n + ↑i) h * (1 + OMA.A274721.Interpolation.delta n c))
```

- `OMA.A274721.Interpolation.jet_scale_base` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale_base {l : ℕ} (i : Fin l) (h : ℕ) (c : GaussianInt) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      OMA.A274721.Interpolation.entry (↑i) h
```

- `OMA.A274721.Interpolation.cell_scale` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_scale {l k D n : ℕ} {c : GaussianInt} (hc : c ≠ 0)
  (r : OMA.A274721.Interpolation.Row k D) (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.mat n l k D c r i) =
    (if OMA.A274721.Interpolation.weighted r = true then
        OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c
      else 1) *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.model n l k D r i)
```

- `OMA.A274721.Interpolation.minor_scale` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_scale {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det =
    (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c) ^
        (OMA.A274721.Interpolation.selected f).card *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.minorPoly n f)
```

- `OMA.A274721.Interpolation.delta_identity` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.delta_identity (n : ℕ) {c : GaussianInt} (h : (OMA.A274721.J ^ n * c).im = -1) :
  OMA.A274721.Interpolation.delta n c * OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c) = 2 * Complex.I
```

- `OMA.A274721.Interpolation.length_bound` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_bound {n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c)‖ ≤ 5 ^ n
```

- `OMA.A274721.Interpolation.length_star` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_star :
  ‖OMA.A274721.Interpolation.ι (star OMA.A274721.J)‖ = ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖
```

- `OMA.A274721.Interpolation.length_eq` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_eq : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ = √17
```

- `OMA.A274721.Interpolation.weight_bound` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.weight_bound {n : ℕ} {P : Polynomial ℂ} {t : ℕ} (hd : P.natDegree ≤ t) {B : ℝ} {z : ℂ}
  (hb : 0 ≤ B) (hb' : B ≤ 5 ^ n) (hz : ‖z‖ * B = 2) :
  ‖Polynomial.eval z P‖ * B ^ t ≤ OMA.A274721.Interpolation.weight P t n
```

- `OMA.A274721.Interpolation.minor_upper` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_upper {l k D n : ℕ}
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt}
  (h : OMA.A274721.Short n c) (hn : 1 < n) :
  OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det *
      (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.necessary_minor` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.necessary_minor {l k D n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n)
  (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card *
        (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.no_exception` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_exception {l k D n : ℕ} (hn : 1 < n) (hg : OMA.A274721.Interpolation.Good n l k D) :
  ¬OMA.A274721.Exception n
```

- `OMA.A274721.Interpolation.from_interpolation` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.from_interpolation
  (cover : ∀ (n : ℕ), 105000000 < n → ∃ l k D, OMA.A274721.Interpolation.Good n l k D) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.Near.norm_pi` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.norm_pi : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ ^ 2 = 17
```

- `OMA.A274721.Near.norm_alpha` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.norm_alpha : ‖OMA.A274721.Interpolation.α‖ = 1
```

- `OMA.A274721.Near.unit_a` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.unit_a : ‖OMA.A274721.Near.A₀‖ = 1
```

- `OMA.A274721.Near.return_calc` · line 220 · verified · axioms `propext`

```lean
OMA.A274721.Near.return_calc :
  have z := OMA.A274721.J ^ 1821 - star OMA.A274721.J ^ 1821;
  17 ^ 1821 ≤ 65536 ^ 2 * Zsqrtd.norm z ∧ 44000 ^ 2 * Zsqrtd.norm z ≤ 17 ^ 1821
```

- `OMA.A274721.Near.return_est` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.return_est : 1 ≤ 65536 * ‖OMA.A274721.Near.d‖ ∧ 44000 * ‖OMA.A274721.Near.d‖ ≤ 1
```

- `OMA.A274721.Near.d_ne` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.d_ne : OMA.A274721.Near.d ≠ 0
```

- `OMA.A274721.Near.a_ne` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.a_ne : OMA.A274721.Near.A₀ ≠ 0
```

- `OMA.A274721.Near.a_one` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.a_one : OMA.A274721.Near.A₀ ≠ 1
```

- `OMA.A274721.Near.norm_short` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.norm_short {n : ℕ} {c : GaussianInt} (h : (OMA.A274721.J ^ n * c).im = -1) : c ≠ 0
```

- `OMA.A274721.Near.norm_w` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.norm_w {n : ℕ} {c : GaussianInt} (h : (OMA.A274721.J ^ n * c).im = -1) :
  ‖OMA.A274721.Interpolation.twist n c‖ = 1
```

- `OMA.A274721.Near.diff_w` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.diff_w {n : ℕ} {c : GaussianInt} (h : (OMA.A274721.J ^ n * c).im = -1) :
  ‖OMA.A274721.Interpolation.twist n c - 1‖ * 4 ^ n ≤ 2
```

- `OMA.A274721.Near.diff_pow` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.diff_pow (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) : ‖z ^ j - 1‖ ≤ ↑j * ‖z - 1‖
```

- `OMA.A274721.Near.tiny` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.tiny {K n : ℕ} {c : GaussianInt} (h : (OMA.A274721.J ^ n * c).im = -1) (hk : 7 ≤ K) (hn : 14 * K ≤ n)
  {j : ℕ} (hj : j < 1900) : ‖OMA.A274721.Interpolation.twist n c ^ j - 1‖ * 4 ^ (13 * K) ≤ 1
```

- `OMA.A274721.Near.shift_zero` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.shift_zero (K t : ℕ) : OMA.A274721.Near.shift K t 0 = 1
```

- `OMA.A274721.Near.shift_high` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.shift_high {K t : ℕ} (ht : K ≤ t) (h : ℕ) :
  OMA.A274721.Near.shift K t h = OMA.A274721.Near.bin (t - K) h
```

- `OMA.A274721.Near.shift_vand` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.shift_vand (K t h : ℕ) :
  ∑ a ∈ Finset.range (h + 1), OMA.A274721.Near.shift K 0 (h - a) * OMA.A274721.Near.bin t a =
    OMA.A274721.Near.shift K t h
```

- `OMA.A274721.Near.shift_bound` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.shift_bound {K a : ℕ} (hk : 0 < K) (ha : a ≤ K) : ‖OMA.A274721.Near.shift K 0 a‖ ≤ 4 ^ K
```

- `OMA.A274721.Near.M_pos` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.M_pos (K : ℕ) : 0 < OMA.A274721.Near.M K
```

- `OMA.A274721.Near.U_ge` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.U_ge (K : ℕ) : 1 ≤ OMA.A274721.Near.U K
```

- `OMA.A274721.Near.v_pos` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.v_pos : 0 < OMA.A274721.Near.v
```

- `OMA.A274721.Near.v_up` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.v_up : OMA.A274721.Near.v * 102 ≤ 1 / 2
```

- `OMA.A274721.Near.v_low` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.v_low : 1 ≤ 4 ^ 6 * OMA.A274721.Near.v
```

- `OMA.A274721.Near.bin_major` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.bin_major (e t : ℕ) {r : ℝ} (hr : 0 ≤ r) : ‖OMA.A274721.Near.bin e t‖ * r ^ t ≤ (r + 1) ^ e
```

- `OMA.A274721.Near.bin_bound` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.bin_bound {K e : ℕ} (he : e ≤ 15 * K) (t : ℕ) :
  ‖OMA.A274721.Near.bin e t‖ ≤ OMA.A274721.Near.M K * 16 ^ t
```

- `OMA.A274721.Near.high_bound` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.high_bound {K h : ℕ} (hh : h ≤ K) (u : ℕ) :
  ‖OMA.A274721.Near.bin (h + u) h‖ ≤ OMA.A274721.Near.U K * 102 ^ u
```

44 more declarations are in [`2026-12-14-01-Expo.lean`](lean/2026-12-14-01-Expo.lean).

### [`2026-12-14-01-Extra.lean`](lean/2026-12-14-01-Extra.lean)

**verified (not standalone, imports `SmallPolyB.lean`).**

- `OMA.A274721.Gap.pair_inj` · line 14 · verified · axioms `propext`

```lean
OMA.A274721.Gap.pair_inj {K : ℕ} {i j : OMA.A274721.Interpolation.Col K}
  (h : OMA.A274721.Gap.side i = OMA.A274721.Gap.side j) (ho : OMA.A274721.Gap.order i = OMA.A274721.Gap.order j) : i = j
```

- `OMA.A274721.Gap.order_lt` · line 17 · verified · axioms none

```lean
OMA.A274721.Gap.order_lt {K : ℕ} (j : OMA.A274721.Interpolation.Col K) : OMA.A274721.Gap.order j < K
```

- `OMA.A274721.Gap.few_high` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.few_high {K : ℕ} (p : ℕ) (s : Finset (OMA.A274721.Interpolation.Col K))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col K)) : {i ∈ s | ¬OMA.A274721.Gap.order (σ i) < p}.card ≤ 2 * (K - p)
```

- `OMA.A274721.Gap.residual_factor` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.residual_factor {K : ℕ}
  {M : Matrix (OMA.A274721.Interpolation.Col K) (OMA.A274721.Interpolation.Col K) GaussianInt} (p : ℕ)
  (s : Finset (OMA.A274721.Interpolation.Col K))
  (h : ∀ i ∈ s, ∀ (j : OMA.A274721.Interpolation.Col K), OMA.A274721.Gap.order j < p → ↑p ∣ M i j) :
  ↑p ^ (s.card - 2 * (K - p)) ∣ M.det
```

- `OMA.A274721.Gap.half_sub` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.half_sub {K p : ℕ} (hp : Nat.Prime p) (e : ℕ) (b : Bool) (j : OMA.A274721.Interpolation.Col K)
  (hj : OMA.A274721.Gap.order j < p) : ↑p ∣ OMA.A274721.Gap.half K e b j - OMA.A274721.Gap.half K (e % p) b j
```

- `OMA.A274721.Gap.split_rows` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.split_rows {K : ℕ}
  (M : Matrix (OMA.A274721.Interpolation.Col K) (OMA.A274721.Interpolation.Col K) GaussianInt)
  (u : OMA.A274721.Interpolation.Col K → Bool → OMA.A274721.Interpolation.Col K → GaussianInt)
  (z : OMA.A274721.Interpolation.Col K → Bool → GaussianInt)
  (he : ∀ (i : OMA.A274721.Interpolation.Col K), M i = ∑ b, z i b • u i b) :
  M.det = ∑ s, (∏ i, z i (s i)) * (Matrix.of fun i => u i (s i)).det
```

- `OMA.A274721.Gap.block_factor` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.block_factor {K p : ℕ} (hp : Nat.Prime p) (e : OMA.A274721.Interpolation.Col K → ℕ)
  (b : OMA.A274721.Interpolation.Col K → Bool) (s : Finset (OMA.A274721.Interpolation.Col K)) :
  ↑p ^ OMA.A274721.Gap.gain p e s ∣ (OMA.A274721.Gap.block e b).det
```

- `OMA.A274721.Gap.split_integral` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.split_integral {K Q : ℕ} (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  ((OMA.A274721.Bands.integral Q K c).submatrix (⇑f) id).det =
    ∑ b, (∏ i, OMA.A274721.Gap.scale c (f i) (b i)) * (OMA.A274721.Gap.block (OMA.A274721.Bands.E ∘ ⇑f) b).det
```

- `OMA.A274721.Gap.scalar_factor` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.scalar_factor {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (b : OMA.A274721.Interpolation.Col K → Bool)
  (hne : (OMA.A274721.Gap.block (OMA.A274721.Bands.E ∘ ⇑f) b).det ≠ 0) :
  OMA.A274721.Bands.common Q K c ∣ ∏ i, OMA.A274721.Gap.scale c (f i) (b i)
```

- `OMA.A274721.Gap.joint_factor` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.joint_factor {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (t : Finset ℕ) (w : ℕ → ℕ)
  (ht : ∀ p ∈ t, Nat.Prime p) (hs : ∀ p ∈ t, ∃ s, w p ≤ OMA.A274721.Gap.gain p (OMA.A274721.Bands.E ∘ ⇑f) s) :
  OMA.A274721.Bands.common Q K c * ↑(∏ p ∈ t, p ^ w p) ∣ ((OMA.A274721.Bands.integral Q K c).submatrix (⇑f) id).det
```

- `OMA.A274721.Gap.table_live` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.table_live (i : Fin 92) : OMA.A274721.Gap.live ↑i = true → ∃ u, OMA.A274721.Bands.index u = ↑i
```

- `OMA.A274721.Gap.obtain_cell` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.obtain_cell {i : ℕ} (h : OMA.A274721.Gap.live i = true) : ∃ u, OMA.A274721.Bands.index u = i
```

- `OMA.A274721.Gap.table_count` · line 218 · verified · axioms none

```lean
OMA.A274721.Gap.table_count (i : Fin 11) (j : Fin 2) (k : Fin 3) :
  ↑j ≤ ↑k →
    ↑k ≤ ↑j + 1 →
      (↑i = 10 → ↑k ≤ 1) →
        4 ≤ OMA.A274721.Gap.count (↑i + 31) ↑j ↑k ∧ 76 ≤ OMA.A274721.Gap.count (↑i + 31) ↑j ↑k + 2 * (↑i + 31) + ↑k
```

- `OMA.A274721.Gap.min_count` · line 224 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.min_count {a u w : ℕ} (ha : 31 ≤ a) (ha' : a ≤ 41) (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u + 1)
  (he : a = 41 → w ≤ 1) : 4 ≤ OMA.A274721.Gap.count a u w ∧ 76 ≤ OMA.A274721.Gap.count a u w + 2 * a + w
```

- `OMA.A274721.Gap.bases_card` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.bases_card (a u w : ℕ) : (OMA.A274721.Gap.bases a u w).card = OMA.A274721.Gap.count a u w
```

- `OMA.A274721.Gap.sum_div` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.sum_div {Q : ℕ} (hq : 0 < Q) (m : ℕ) : ∑ v ∈ Finset.range Q, (m + v) / Q = m
```

- `OMA.A274721.Gap.choice_eq` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.choice_eq {Q p v b : ℕ} (_hv : v < Q) :
  b ∈ OMA.A274721.Gap.choices Q p v ↔
    b < 30 ∧
      OMA.A274721.Gap.live b = true ∧
        OMA.A274721.Gap.live (b + (p + v) / Q) = true ∧ OMA.A274721.Gap.live (b + (2 * p + v) / Q) = true
```

- `OMA.A274721.Gap.count_choices` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.count_choices {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q) {v : ℕ} (hv : v < Q) :
  4 ≤ (OMA.A274721.Gap.choices Q p v).card ∧ 76 ≤ (OMA.A274721.Gap.choices Q p v).card + (2 * p + v) / Q
```

- `OMA.A274721.Gap.firsts_card` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_card (Q p : ℕ) :
  (OMA.A274721.Gap.firsts Q p).card = ∑ v ∈ Finset.range Q, (OMA.A274721.Gap.choices Q p v).card
```

- `OMA.A274721.Gap.firsts_many` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_many {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q) :
  4 * Q + 2 * (36 * Q - p) ≤ (OMA.A274721.Gap.firsts Q p).card
```

- `OMA.A274721.Gap.cell_in` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.cell_in {Q : ℕ} (hq : 0 < Q) (b v : ℕ) (h : OMA.A274721.Gap.live (b + v / Q) = true) :
  ∃ r, OMA.A274721.Bands.E r = v + Q * b
```

- `OMA.A274721.Gap.firsts_mem` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_mem {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) {x : ℕ} (hx : x ∈ OMA.A274721.Gap.firsts Q p) :
  x < p ∧
    (∃ r, OMA.A274721.Bands.E r = x) ∧ (∃ r, OMA.A274721.Bands.E r = x + p) ∧ ∃ r, OMA.A274721.Bands.E r = x + 2 * p
```

- `OMA.A274721.Gap.mem_active` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.mem_active {Q p : ℕ} {r : OMA.A274721.Bands.Rows Q} :
  r ∈ OMA.A274721.Gap.active Q p ↔ OMA.A274721.Bands.E r % p ∈ OMA.A274721.Gap.firsts Q p
```

- `OMA.A274721.Gap.many_active` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.many_active {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) :
  (OMA.A274721.Gap.firsts Q p).card * 3 ≤ (OMA.A274721.Gap.active Q p).card
```

- `OMA.A274721.Gap.band_gain` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.band_gain {K Q p : ℕ} (hq : 0 < Q) (hk : K + 72 = 36 * Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  ∃ s, 4 * Q - 144 ≤ OMA.A274721.Gap.gain p (OMA.A274721.Bands.E ∘ ⇑f) s
```

- `OMA.A274721.Gap.Primes.log_fact` · line 453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.log_fact {n m : ℕ} (hm : m ≤ n) :
  OMA.A274721.Gap.Primes.L m = ∑ i ∈ Finset.Ioc 0 n, ↑(m / i) * ArithmeticFunction.vonMangoldt i
```

- `OMA.A274721.Gap.Primes.flip_div` · line 479 · verified · axioms `propext`

```lean
OMA.A274721.Gap.Primes.flip_div (n i d : ℕ) : n / d / i = n / i / d
```

- `OMA.A274721.Gap.Primes.sum_T` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.sum_T (n : ℕ) :
  OMA.A274721.Gap.Primes.T n =
    ∑ i ∈ Finset.Ioc 0 n, OMA.A274721.Gap.Primes.step (n / i) * ArithmeticFunction.vonMangoldt i
```

- `OMA.A274721.Gap.Primes.step_bound` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.step_bound (x : ℕ) :
  0 ≤ OMA.A274721.Gap.Primes.step x ∧
    OMA.A274721.Gap.Primes.step x ≤ 1 ∧ (1 ≤ x → x < 6 → OMA.A274721.Gap.Primes.step x = 1)
```

- `OMA.A274721.Gap.Primes.psi_step` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.psi_step (n : ℕ) :
  OMA.A274721.Gap.Primes.T n ≤ Chebyshev.psi ↑n ∧ Chebyshev.psi ↑n ≤ OMA.A274721.Gap.Primes.T n + Chebyshev.psi ↑(n / 6)
```

- `OMA.A274721.Gap.Primes.tangent` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  OMA.A274721.Gap.Primes.primitive y - OMA.A274721.Gap.Primes.primitive x ≤ (y - x) * Real.log y
```

- `OMA.A274721.Gap.Primes.L_bound` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.L_bound {m : ℕ} (h : 1 ≤ m) :
  OMA.A274721.Gap.Primes.primitive ↑m ≤ OMA.A274721.Gap.Primes.L m ∧
    OMA.A274721.Gap.Primes.L m ≤ OMA.A274721.Gap.Primes.primitive (↑m + 1) + 1
```

- `OMA.A274721.Gap.Primes.L_approx` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.L_approx {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
  |OMA.A274721.Gap.Primes.L (n / d) - OMA.A274721.Gap.Primes.primitive (↑n / ↑d)| ≤ Real.log (↑n + 1) + 1
```

- `OMA.A274721.Gap.Primes.rate` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.rate :
  921 / 1000 ≤ OMA.A274721.Gap.Primes.constant ∧ OMA.A274721.Gap.Primes.constant ≤ 922 / 1000
```

- `OMA.A274721.Gap.Primes.log_linear` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.log_linear {x : ℝ} (h : 0 < x) : Real.log x ≤ x / 10000 + 10
```

- `OMA.A274721.Gap.Primes.main_term` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.main_term {x : ℝ} (hx : 0 < x) :
  OMA.A274721.Gap.Primes.primitive x + OMA.A274721.Gap.Primes.primitive (x / 30) -
          OMA.A274721.Gap.Primes.primitive (x / 2) -
        OMA.A274721.Gap.Primes.primitive (x / 3) -
      OMA.A274721.Gap.Primes.primitive (x / 5) =
    x * OMA.A274721.Gap.Primes.constant
```

- `OMA.A274721.Gap.Primes.T_bound` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.T_bound {n : ℕ} (hn : 30 ≤ n) :
  920 / 1000 * ↑n - 500 ≤ OMA.A274721.Gap.Primes.T n ∧ OMA.A274721.Gap.Primes.T n ≤ 923 / 1000 * ↑n + 500
```

- `OMA.A274721.Gap.Primes.psi_lower` · line 650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.psi_lower {n : ℕ} (hn : 30 ≤ n) : 920 / 1000 * ↑n - 500 ≤ Chebyshev.psi ↑n
```

- `OMA.A274721.Gap.Primes.psi_upper` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.psi_upper (n : ℕ) : Chebyshev.psi ↑n ≤ 111 / 100 * ↑n + 1000 * Real.log (↑n + 1) + 1000
```

- `OMA.A274721.Gap.Primes.big_log` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.Primes.big_log {x : ℝ} (hx : 32000000 ≤ x) : 2 * √x * Real.log x ≤ x / 100
```

8 more declarations are in [`2026-12-14-01-Extra.lean`](lean/2026-12-14-01-Extra.lean).

### [`2026-12-14-01-GapA.lean`](lean/2026-12-14-01-GapA.lean)

**verified (not standalone, imports `Check12.lean`).**

- `OMA.A274721.Gap.pair_inj` · line 13 · verified · axioms `propext`

```lean
OMA.A274721.Gap.pair_inj {K : ℕ} {i j : OMA.A274721.Interpolation.Col K}
  (h : OMA.A274721.Gap.side i = OMA.A274721.Gap.side j) (ho : OMA.A274721.Gap.order i = OMA.A274721.Gap.order j) : i = j
```

- `OMA.A274721.Gap.order_lt` · line 16 · verified · axioms none

```lean
OMA.A274721.Gap.order_lt {K : ℕ} (j : OMA.A274721.Interpolation.Col K) : OMA.A274721.Gap.order j < K
```

- `OMA.A274721.Gap.few_high` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.few_high {K : ℕ} (p : ℕ) (s : Finset (OMA.A274721.Interpolation.Col K))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col K)) : {i ∈ s | ¬OMA.A274721.Gap.order (σ i) < p}.card ≤ 2 * (K - p)
```

- `OMA.A274721.Gap.residual_factor` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.residual_factor {K : ℕ}
  {M : Matrix (OMA.A274721.Interpolation.Col K) (OMA.A274721.Interpolation.Col K) GaussianInt} (p : ℕ)
  (s : Finset (OMA.A274721.Interpolation.Col K))
  (h : ∀ i ∈ s, ∀ (j : OMA.A274721.Interpolation.Col K), OMA.A274721.Gap.order j < p → ↑p ∣ M i j) :
  ↑p ^ (s.card - 2 * (K - p)) ∣ M.det
```

- `OMA.A274721.Gap.half_sub` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.half_sub {K p : ℕ} (hp : Nat.Prime p) (e : ℕ) (b : Bool) (j : OMA.A274721.Interpolation.Col K)
  (hj : OMA.A274721.Gap.order j < p) : ↑p ∣ OMA.A274721.Gap.half K e b j - OMA.A274721.Gap.half K (e % p) b j
```

### [`2026-12-14-01-GapB.lean`](lean/2026-12-14-01-GapB.lean)

**verified (not standalone, imports `GapA.lean`).**

- `OMA.A274721.Gap.split_rows` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.split_rows {K : ℕ}
  (M : Matrix (OMA.A274721.Interpolation.Col K) (OMA.A274721.Interpolation.Col K) GaussianInt)
  (u : OMA.A274721.Interpolation.Col K → Bool → OMA.A274721.Interpolation.Col K → GaussianInt)
  (z : OMA.A274721.Interpolation.Col K → Bool → GaussianInt)
  (he : ∀ (i : OMA.A274721.Interpolation.Col K), M i = ∑ b, z i b • u i b) :
  M.det = ∑ s, (∏ i, z i (s i)) * (Matrix.of fun i => u i (s i)).det
```

- `OMA.A274721.Gap.block_factor` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.block_factor {K p : ℕ} (hp : Nat.Prime p) (e : OMA.A274721.Interpolation.Col K → ℕ)
  (b : OMA.A274721.Interpolation.Col K → Bool) (s : Finset (OMA.A274721.Interpolation.Col K)) :
  ↑p ^ OMA.A274721.Gap.gain p e s ∣ (OMA.A274721.Gap.block e b).det
```

### [`2026-12-14-01-GapC.lean`](lean/2026-12-14-01-GapC.lean)

**verified (not standalone, imports `GapB.lean`).**

- `OMA.A274721.Gap.split_integral` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.split_integral {K Q : ℕ} (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  ((OMA.A274721.Bands.integral Q K c).submatrix (⇑f) id).det =
    ∑ b, (∏ i, OMA.A274721.Gap.scale c (f i) (b i)) * (OMA.A274721.Gap.block (OMA.A274721.Bands.E ∘ ⇑f) b).det
```

- `OMA.A274721.Gap.scalar_factor` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.scalar_factor {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (b : OMA.A274721.Interpolation.Col K → Bool)
  (hne : (OMA.A274721.Gap.block (OMA.A274721.Bands.E ∘ ⇑f) b).det ≠ 0) :
  OMA.A274721.Bands.common Q K c ∣ ∏ i, OMA.A274721.Gap.scale c (f i) (b i)
```

- `OMA.A274721.Gap.joint_factor` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.joint_factor {K Q : ℕ} (hq : 800000 ≤ Q) (hk : K + 72 = 36 * Q) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) (t : Finset ℕ) (w : ℕ → ℕ)
  (ht : ∀ p ∈ t, Nat.Prime p) (hs : ∀ p ∈ t, ∃ s, w p ≤ OMA.A274721.Gap.gain p (OMA.A274721.Bands.E ∘ ⇑f) s) :
  OMA.A274721.Bands.common Q K c * ↑(∏ p ∈ t, p ^ w p) ∣ ((OMA.A274721.Bands.integral Q K c).submatrix (⇑f) id).det
```

### [`2026-12-14-01-GapChecks.lean`](lean/unverified/2026-12-14-01-GapChecks.lean)

**unverified (not standalone, imports `Check12.lean`) — fails.**

First error

> Unknown constant `Finset.card_sub_card_le_card_sdiff`

No named theorems or lemmas found.

### [`2026-12-14-01-GapChecks2.lean`](lean/unverified/2026-12-14-01-GapChecks2.lean)

**unverified (not standalone, imports `GapC.lean`) — fails.**

First error

> Unknown constant `Nat.add_div_le_add_div_add_one`

No named theorems or lemmas found.

### [`2026-12-14-01-GapD.lean`](lean/2026-12-14-01-GapD.lean)

**verified (not standalone, imports `GapC.lean`).**

- `OMA.A274721.Gap.table_live` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.table_live (i : Fin 92) : OMA.A274721.Gap.live ↑i = true → ∃ u, OMA.A274721.Bands.index u = ↑i
```

- `OMA.A274721.Gap.obtain_cell` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.obtain_cell {i : ℕ} (h : OMA.A274721.Gap.live i = true) : ∃ u, OMA.A274721.Bands.index u = i
```

- `OMA.A274721.Gap.table_count` · line 25 · verified · axioms none

```lean
OMA.A274721.Gap.table_count (i : Fin 11) (j : Fin 2) (k : Fin 3) :
  ↑j ≤ ↑k →
    ↑k ≤ ↑j + 1 →
      (↑i = 10 → ↑k ≤ 1) →
        4 ≤ OMA.A274721.Gap.count (↑i + 31) ↑j ↑k ∧ 76 ≤ OMA.A274721.Gap.count (↑i + 31) ↑j ↑k + 2 * (↑i + 31) + ↑k
```

- `OMA.A274721.Gap.min_count` · line 31 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.min_count {a u w : ℕ} (ha : 31 ≤ a) (ha' : a ≤ 41) (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u + 1)
  (he : a = 41 → w ≤ 1) : 4 ≤ OMA.A274721.Gap.count a u w ∧ 76 ≤ OMA.A274721.Gap.count a u w + 2 * a + w
```

- `OMA.A274721.Gap.bases_card` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.bases_card (a u w : ℕ) : (OMA.A274721.Gap.bases a u w).card = OMA.A274721.Gap.count a u w
```

### [`2026-12-14-01-GapE.lean`](lean/2026-12-14-01-GapE.lean)

**verified (not standalone, imports `GapD.lean`).**

- `OMA.A274721.Gap.sum_div` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.sum_div {Q : ℕ} (hq : 0 < Q) (m : ℕ) : ∑ v ∈ Finset.range Q, (m + v) / Q = m
```

- `OMA.A274721.Gap.choice_eq` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.choice_eq {Q p v b : ℕ} (_hv : v < Q) :
  b ∈ OMA.A274721.Gap.choices Q p v ↔
    b < 30 ∧
      OMA.A274721.Gap.live b = true ∧
        OMA.A274721.Gap.live (b + (p + v) / Q) = true ∧ OMA.A274721.Gap.live (b + (2 * p + v) / Q) = true
```

- `OMA.A274721.Gap.count_choices` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.count_choices {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q) {v : ℕ} (hv : v < Q) :
  4 ≤ (OMA.A274721.Gap.choices Q p v).card ∧ 76 ≤ (OMA.A274721.Gap.choices Q p v).card + (2 * p + v) / Q
```

### [`2026-12-14-01-GapF.lean`](lean/2026-12-14-01-GapF.lean)

**verified (not standalone, imports `GapE.lean`).**

- `OMA.A274721.Gap.firsts_card` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_card (Q p : ℕ) :
  (OMA.A274721.Gap.firsts Q p).card = ∑ v ∈ Finset.range Q, (OMA.A274721.Gap.choices Q p v).card
```

- `OMA.A274721.Gap.firsts_many` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_many {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q) :
  4 * Q + 2 * (36 * Q - p) ≤ (OMA.A274721.Gap.firsts Q p).card
```

- `OMA.A274721.Gap.cell_in` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.cell_in {Q : ℕ} (hq : 0 < Q) (b v : ℕ) (h : OMA.A274721.Gap.live (b + v / Q) = true) :
  ∃ r, OMA.A274721.Bands.E r = v + Q * b
```

- `OMA.A274721.Gap.firsts_mem` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.firsts_mem {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) {x : ℕ} (hx : x ∈ OMA.A274721.Gap.firsts Q p) :
  x < p ∧
    (∃ r, OMA.A274721.Bands.E r = x) ∧ (∃ r, OMA.A274721.Bands.E r = x + p) ∧ ∃ r, OMA.A274721.Bands.E r = x + 2 * p
```

### [`2026-12-14-01-GapG.lean`](lean/2026-12-14-01-GapG.lean)

**verified (not standalone, imports `GapF.lean`).**

- `OMA.A274721.Gap.mem_active` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.mem_active {Q p : ℕ} {r : OMA.A274721.Bands.Rows Q} :
  r ∈ OMA.A274721.Gap.active Q p ↔ OMA.A274721.Bands.E r % p ∈ OMA.A274721.Gap.firsts Q p
```

- `OMA.A274721.Gap.many_active` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.many_active {Q p : ℕ} (hq : 0 < Q) (hp : 31 * Q ≤ p) :
  (OMA.A274721.Gap.firsts Q p).card * 3 ≤ (OMA.A274721.Gap.active Q p).card
```

- `OMA.A274721.Gap.band_gain` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Gap.band_gain {K Q p : ℕ} (hq : 0 < Q) (hk : K + 72 = 36 * Q) (hp : 31 * Q ≤ p) (hp' : 2 * p ≤ 83 * Q)
  (f : OMA.A274721.Interpolation.Col K ↪ OMA.A274721.Bands.Rows Q) :
  ∃ s, 4 * Q - 144 ≤ OMA.A274721.Gap.gain p (OMA.A274721.Bands.E ∘ ⇑f) s
```

### [`2026-12-14-01-Grid.lean`](lean/2026-12-14-01-Grid.lean)

**verified (not standalone, imports `Near.lean`).**

- `OMA.A274721.Near.poly_deg` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.poly_deg {K : ℕ} (x : Fin K → ℂ) (hk : 0 < K) : (OMA.A274721.Near.poly x).natDegree < K
```

- `OMA.A274721.Near.poly_eval` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.poly_eval {K : ℕ} (x : Fin K → ℂ) (e : ℕ) :
  Polynomial.eval (↑e) (OMA.A274721.Near.poly x) = ∑ h, OMA.A274721.Near.bin e ↑h * x h
```

- `OMA.A274721.Near.poly_inj` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.poly_inj {K : ℕ} (x : Fin K → ℂ) (z : OMA.A274721.Near.poly x = 0) : x = 0
```

- `OMA.A274721.Near.arg_step` · line 51 · verified · axioms `propext`

```lean
OMA.A274721.Near.arg_step {K : ℕ} (s : OMA.A274721.Near.Steps K) (n : ℕ) :
  OMA.A274721.Near.arg n (OMA.A274721.Near.nextLine s) = OMA.A274721.Near.arg n (OMA.A274721.Near.base s) + 1
```

- `OMA.A274721.Near.arg_bounds` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.arg_bounds {K : ℕ} (n : ℕ) (r : OMA.A274721.Near.Lines K) (hk : 100000 ≤ K) :
  n * ↑r.1 ≤ 1821 * OMA.A274721.Near.arg n r ∧ 1821 * OMA.A274721.Near.arg n r ≤ n * ↑r.1 + 2 * K
```

- `OMA.A274721.Near.arg_upper` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.arg_upper {K n : ℕ} (r : OMA.A274721.Near.Lines K) (hk : 100000 ≤ K) (hn : n / 14 = K) :
  OMA.A274721.Near.arg n r ≤ 15 * K
```

- `OMA.A274721.Near.arg_mono` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.arg_mono {K n : ℕ} (hk : 100000 ≤ K) (hn : 14 * K ≤ n) {r s : OMA.A274721.Near.Lines K}
  (h : r.1 < s.1) : OMA.A274721.Near.arg n r < OMA.A274721.Near.arg n s
```

- `OMA.A274721.Near.arg_inj` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.arg_inj {K n : ℕ} (hk : 100000 ≤ K) (hn : 14 * K ≤ n) : Function.Injective (OMA.A274721.Near.arg n)
```

- `OMA.A274721.Near.nodes_inj` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.nodes_inj {K n : ℕ} (hk : 100000 ≤ K) (hn : 14 * K ≤ n) :
  Function.Injective fun s => ↑(OMA.A274721.Near.arg n (OMA.A274721.Near.base s))
```

- `OMA.A274721.Near.many_steps` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.many_steps {K : ℕ} (hk : 100000 ≤ K) : 2 * K < Fintype.card (OMA.A274721.Near.Steps K)
```

- `OMA.A274721.Near.osc_step` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.osc_step {K : ℕ} (n : ℕ) (c : GaussianInt) (s : OMA.A274721.Near.Steps K) :
  OMA.A274721.Near.osc n c (OMA.A274721.Near.nextLine s) =
    OMA.A274721.Near.A₀ * OMA.A274721.Near.osc n c (OMA.A274721.Near.base s)
```

- `OMA.A274721.Near.osc_ne` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.osc_ne {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (r : OMA.A274721.Near.Lines K) :
  OMA.A274721.Near.osc n c r ≠ 0
```

- `OMA.A274721.Near.cross_zero` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.cross_zero {F G : Polynomial ℂ} (eq : OMA.A274721.Near.cross F G = 0) : F = 0 ∨ G = 0
```

- `OMA.A274721.Near.cross_degree` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.cross_degree {K : ℕ} {F G : Polynomial ℂ} (hf : F.natDegree < K) (hg : G.natDegree < K) :
  (OMA.A274721.Near.cross F G).natDegree ≤ 2 * K
```

- `OMA.A274721.Near.no_relation` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.no_relation {K n : ℕ} {F G : Polynomial ℂ} {c : GaussianInt} (sc : OMA.A274721.Short n c)
  (hk : 100000 ≤ K) (hn : 14 * K ≤ n) (hf : F.natDegree < K) (hg : G.natDegree < K)
  (rel :
    ∀ (r : OMA.A274721.Near.Lines K),
      Polynomial.eval (↑(OMA.A274721.Near.arg n r)) F +
          OMA.A274721.Near.osc n c r * Polynomial.eval (↑(OMA.A274721.Near.arg n r)) G =
        0) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Near.num_id` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.num_id {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (hk : 100000 ≤ K)
  (r : OMA.A274721.Near.Lines K) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Near.numerator n c r) =
    OMA.A274721.Interpolation.ι (OMA.A274721.Near.den K c) * OMA.A274721.Near.osc n c r
```

- `OMA.A274721.Near.integral_scale` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.integral_scale {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (hk : 100000 ≤ K)
  (r : OMA.A274721.Near.Lines K) (i : OMA.A274721.Interpolation.Col K) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Near.integral n K c r i) =
    OMA.A274721.Near.scaleCol c i * OMA.A274721.Near.grid n K c r i
```

- `OMA.A274721.Near.grid_inj` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.grid_inj {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (hk : 100000 ≤ K) (hn : 14 * K ≤ n)
  (x : OMA.A274721.Interpolation.Col K → ℂ) (hx : (OMA.A274721.Near.grid n K c).mulVec x = 0) : x = 0
```

- `OMA.A274721.Near.scale_ne` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.scale_ne {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c)
  (i : OMA.A274721.Interpolation.Col K) : OMA.A274721.Near.scaleCol c i ≠ 0
```

- `OMA.A274721.Near.integral_inj` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.integral_inj {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (hk : 100000 ≤ K)
  (hn : 14 * K ≤ n) (x : OMA.A274721.Interpolation.Col K → ℂ)
  (hx : ((OMA.A274721.Near.integral n K c).map ⇑OMA.A274721.Interpolation.ι).mulVec x = 0) : x = 0
```

- `OMA.A274721.Near.den_abs` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.den_abs (K : ℕ) (c : GaussianInt) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.Near.den K c)‖ = 17 ^ K * OMA.A274721.mag c ^ 1900
```

- `OMA.A274721.Near.lower_grid` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Near.lower_grid {K n : ℕ} {c : GaussianInt} (sc : OMA.A274721.Short n c) (hk : 100000 ≤ K)
  (hn : 14 * K ≤ n) :
  ∃ f, 1 ≤ (17 ^ K * OMA.A274721.mag c ^ 1900) ^ K * ‖((OMA.A274721.Near.grid n K c).submatrix (⇑f) id).det‖
```

### [`2026-12-14-01-HomA.lean`](lean/2026-12-14-01-HomA.lean)

**verified (not standalone, imports `SmallPolyA.lean`).**

- `OMA.A274721.Interpolation.SmallPoly.eval_binary` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.eval_binary {d : ℕ} {Q u v : Polynomial ℂ} (hd : Q.natDegree ≤ d) {x : ℂ}
  (hx : Polynomial.eval x v ≠ 0) :
  Polynomial.eval x (OMA.A274721.Interpolation.SmallPoly.binary Q d u v) =
    Polynomial.eval (Polynomial.eval x u / Polynomial.eval x v) Q * Polynomial.eval x v ^ d
```

- `OMA.A274721.Interpolation.SmallPoly.binary_taylor` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.binary_taylor {d : ℕ} {Q : Polynomial ℂ} (hd : Q.natDegree ≤ d) (u v : Polynomial ℂ)
  (hv : v ≠ 0) (a : ℂ) :
  OMA.A274721.Interpolation.SmallPoly.binary Q d u v =
    OMA.A274721.Interpolation.SmallPoly.binary ((Polynomial.taylor a) Q) d (u - Polynomial.C a * v) v
```

- `OMA.A274721.Interpolation.SmallPoly.coeff_affine` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.coeff_affine.{u_1} {R : Type u_1} [CommRing R] (a b : R) (d h : ℕ) :
  ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ d).coeff h = a ^ (d - h) * ↑(d.choose h) * b ^ h
```

- `OMA.A274721.Interpolation.SmallPoly.coeff_binary_const` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.coeff_binary_const (Q : Polynomial ℂ) (a b z : ℂ) (d h : ℕ) :
  (OMA.A274721.Interpolation.SmallPoly.binary Q d (Polynomial.C z)
          (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff
      h =
    ∑ i ∈ Finset.range (d + 1), Q.coeff i * z ^ i * (a ^ (d - i - h) * ↑((d - i).choose h) * b ^ h)
```

- `OMA.A274721.Interpolation.SmallPoly.map_transformed` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.map_transformed (n d : ℕ) (c : GaussianInt) (P : Polynomial GaussianInt) :
  Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.SmallPoly.transformed n d c P) =
    OMA.A274721.Interpolation.SmallPoly.binary (Polynomial.map OMA.A274721.Interpolation.ι P) d
      (Polynomial.C (OMA.A274721.Interpolation.ι (star c)) +
        Polynomial.C (OMA.A274721.Interpolation.ι OMA.A274721.J ^ n) * Polynomial.X)
      (Polynomial.C (OMA.A274721.Interpolation.ι c) +
        Polynomial.C (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ n) * Polynomial.X)
```

### [`2026-12-14-01-HomB.lean`](lean/2026-12-14-01-HomB.lean)

**verified (not standalone, imports `HomA.lean`).**

- `OMA.A274721.Interpolation.SmallPoly.offset_length` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.offset_length {n : ℕ} {c : GaussianInt} (hc : OMA.A274721.Short n c) :
  ‖OMA.A274721.Interpolation.SmallPoly.offset n c‖ * √17 ^ n = 2
```

- `OMA.A274721.Interpolation.SmallPoly.shift_nonzero` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.shift_nonzero {n : ℕ} {c : GaussianInt} (hc : OMA.A274721.Short n c) :
  Polynomial.C (OMA.A274721.Interpolation.ι c) +
      Polynomial.C (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ n) * Polynomial.X ≠
    0
```

- `OMA.A274721.Interpolation.SmallPoly.shifted_expansion` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.shifted_expansion {n d : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hd : P.natDegree ≤ d) :
  Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.SmallPoly.transformed n d c P) =
    OMA.A274721.Interpolation.SmallPoly.binary
      ((Polynomial.taylor (OMA.A274721.Interpolation.α ^ n)) (Polynomial.map OMA.A274721.Interpolation.ι P)) d
      (Polynomial.C (OMA.A274721.Interpolation.SmallPoly.offset n c))
      (Polynomial.C (OMA.A274721.Interpolation.ι c) +
        Polynomial.C (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ n) * Polynomial.X)
```

- `OMA.A274721.Interpolation.SmallPoly.scaled` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.scaled {d h : ℕ} {L R x y u : ℝ} {i : ℕ} (hx : x * L = 2) (hy : L * y ≤ R)
  (hu : 0 ≤ u) (hy' : 0 ≤ y) (hl : 0 ≤ L) (hi : i ≤ d) :
  u * x ^ i * (y ^ (d - i - h) * ↑((d - i).choose h) * L ^ h) * L ^ d ≤
    u * 2 ^ i * R ^ (d - i - h) * ↑((d - i).choose h) * L ^ (2 * h)
```

### [`2026-12-14-01-HomC.lean`](lean/2026-12-14-01-HomC.lean)

**verified (not standalone, imports `HomB.lean`).**

- `OMA.A274721.Interpolation.SmallPoly.bound_transform` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.bound_transform {n d : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (h : ℕ) :
  ‖OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.SmallPoly.transformed n d c P).coeff h)‖ * (√17 ^ n) ^ d ≤
    OMA.A274721.Interpolation.SmallPoly.orderWeight n d h
      ((Polynomial.taylor (OMA.A274721.Interpolation.α ^ n)) (Polynomial.map OMA.A274721.Interpolation.ι P))
```

- `OMA.A274721.Interpolation.SmallPoly.Tight.zero` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.Tight.zero {n d h : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hw : OMA.A274721.Interpolation.SmallPoly.Tight n d P h) (hc : OMA.A274721.Short n c) (hn : 1 < n)
  (hd : P.natDegree ≤ d) : (OMA.A274721.Interpolation.SmallPoly.transformed n d c P).coeff h = 0
```

- `OMA.A274721.Interpolation.SmallPoly.Tight.basic` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.Tight.basic {n d : ℕ} {P : Polynomial GaussianInt}
  (hw : OMA.A274721.Interpolation.SmallPoly.Tight n d P 0) :
  OMA.A274721.Interpolation.SmallPoly.size n d P < (√17 ^ n) ^ d
```

- `OMA.A274721.Interpolation.SmallPoly.coeff_binary_initial` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.coeff_binary_initial {d h : ℕ} (Q : Polynomial ℂ) (a b z : ℂ) (hh : h ≤ d)
  (hv : ∀ j < h, Q.coeff j = 0) :
  (OMA.A274721.Interpolation.SmallPoly.binary Q d (Polynomial.C z * Polynomial.X)
          (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff
      h =
    Q.coeff h * z ^ h * a ^ (d - h)
```

### [`2026-12-14-01-HomChecks.lean`](lean/unverified/2026-12-14-01-HomChecks.lean)

**unverified (not standalone, imports `SmallPolyA.lean`) — fails.**

First error

> Unknown constant `Polynomial.eq_of_infinite_isRoot`

No named theorems or lemmas found.

### [`2026-12-14-01-HomD.lean`](lean/2026-12-14-01-HomD.lean)

**verified (not standalone, imports `HomC.lean`).**

- `OMA.A274721.Interpolation.SmallPoly.slope_ne` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.slope_ne {n : ℕ} {c : GaussianInt} (hc : OMA.A274721.Short n c) :
  OMA.A274721.Interpolation.SmallPoly.slope n c ≠ 0
```

- `OMA.A274721.Interpolation.SmallPoly.centered_expansion` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.centered_expansion {n d : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hd : P.natDegree ≤ d) :
  Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.SmallPoly.transformed n d c P) =
    OMA.A274721.Interpolation.SmallPoly.binary
      ((Polynomial.taylor (OMA.A274721.Interpolation.SmallPoly.beta c)) (Polynomial.map OMA.A274721.Interpolation.ι P))
      d (Polynomial.C (OMA.A274721.Interpolation.SmallPoly.slope n c) * Polynomial.X)
      (Polynomial.C (OMA.A274721.Interpolation.ι c) +
        Polynomial.C (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ n) * Polynomial.X)
```

- `OMA.A274721.Interpolation.SmallPoly.order_zero` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.order_zero {n d m : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (hm : m ≤ d + 1)
  (hw : ∀ i < m, OMA.A274721.Interpolation.SmallPoly.Tight n d P i) (h : ℕ) (hh : h < m) :
  ((Polynomial.taylor (OMA.A274721.Interpolation.SmallPoly.beta c))
          (Polynomial.map OMA.A274721.Interpolation.ι P)).coeff
      h =
    0
```

- `OMA.A274721.Interpolation.SmallPoly.order_dvd` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.order_dvd {n d m : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (hm : m ≤ d + 1)
  (hw : ∀ i < m, OMA.A274721.Interpolation.SmallPoly.Tight n d P i) :
  (Polynomial.X - Polynomial.C (OMA.A274721.Interpolation.SmallPoly.beta c)) ^ m ∣
    Polynomial.map OMA.A274721.Interpolation.ι P
```

- `OMA.A274721.Interpolation.SmallPoly.order_integral` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.order_integral {n d h m : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (hm : m ≤ d + 1)
  (hw : ∀ i < m, OMA.A274721.Interpolation.SmallPoly.Tight n d P i) (hh : h < m) :
  OMA.A274721.Interpolation.SmallPoly.integralEval ((Polynomial.hasseDeriv h) P) (d - h) c = 0
```

### [`2026-12-14-01-HomE.lean`](lean/2026-12-14-01-HomE.lean)

**verified (not standalone, imports `HomD.lean`).**

- `OMA.A274721.Interpolation.SmallPoly.order_dvd_mod` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.order_dvd_mod.{u_1} {n d m : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  {K : Type u_1} [Field K] (φ : GaussianInt →+* K) (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
  (hm : m ≤ d + 1) (hw : ∀ i < m, OMA.A274721.Interpolation.SmallPoly.Tight n d P i) (hz : φ c ≠ 0) :
  (Polynomial.X - Polynomial.C (φ (star c) / φ c)) ^ m ∣ Polynomial.map φ P
```

- `OMA.A274721.Interpolation.SmallPoly.tight_not_isolated` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.tight_not_isolated {n d : ℕ} {c : GaussianInt} {P : Polynomial GaussianInt}
  (hc : OMA.A274721.Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) {s r : ℕ} (hm : 17 ^ s ≤ d + 1)
  (hs : ∀ h < 17 ^ s, OMA.A274721.Interpolation.SmallPoly.Tight n d P h) :
  ¬OMA.A274721.Interpolation.SmallPoly.Isolated P s r
```

- `OMA.A274721.Interpolation.SmallPoly.from_tight` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.SmallPoly.from_tight
  (cover :
    ∀ (n : ℕ),
      105000000 < n →
        ∃ d P s r,
          P.natDegree ≤ d ∧
            17 ^ s ≤ d + 1 ∧
              (∀ h < 17 ^ s, OMA.A274721.Interpolation.SmallPoly.Tight n d P h) ∧
                OMA.A274721.Interpolation.SmallPoly.Isolated P s r)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

### [`2026-12-14-01-IDs.lean`](lean/unverified/2026-12-14-01-IDs.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.dvd_mul_iff`

No named theorems or lemmas found.

### [`2026-12-14-01-Inter.lean`](lean/2026-12-14-01-Inter.lean)

**verified (not standalone, imports `Checked.lean`).**

- `OMA.A274721.Interpolation.theta_coeff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`2026-12-14-01-MatrixAux.lean`](lean/2026-12-14-01-MatrixAux.lean)

**verified (not standalone, imports `Inter.lean`).**

- `OMA.A274721.Interpolation.q_monic` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_monic : OMA.A274721.Interpolation.q.Monic
```

- `OMA.A274721.Interpolation.q_deg` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_deg : OMA.A274721.Interpolation.q.natDegree = 2
```

- `OMA.A274721.Interpolation.pi_star` · line 22 · verified · axioms `propext`

```lean
OMA.A274721.Interpolation.pi_star : OMA.A274721.J * star OMA.A274721.J = 17
```

- `OMA.A274721.Interpolation.pi_ne` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pi_ne : OMA.A274721.Interpolation.ι OMA.A274721.J ≠ 0
```

- `OMA.A274721.Interpolation.pibar_ne` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pibar_ne : OMA.A274721.Interpolation.ι (star OMA.A274721.J) ≠ 0
```

- `OMA.A274721.Interpolation.alpha_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.alpha_ne : OMA.A274721.Interpolation.α ≠ 0
```

- `OMA.A274721.Interpolation.map_I` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_I : OMA.A274721.Interpolation.ι OMA.A274721.I = Complex.I
```

- `OMA.A274721.Interpolation.map_q` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_q :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q =
    Polynomial.X ^ 2 - (Polynomial.C Complex.I * Polynomial.X + 1)
```

- `OMA.A274721.Interpolation.roots_zeta` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.roots_zeta {u : ℂ} (h : u ^ 2 = 3) :
  Polynomial.X - Polynomial.C (OMA.A274721.Interpolation.zeta u) ∣
    Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q
```

- `OMA.A274721.Interpolation.q_alpha` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_alpha :
  OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ 2 *
      Polynomial.eval OMA.A274721.Interpolation.α
        (Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q) =
    -Complex.I
```

- `OMA.A274721.Interpolation.zeta_ne` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne {u : ℂ} (h : u ^ 2 = 3) : OMA.A274721.Interpolation.zeta u ≠ 0
```

- `OMA.A274721.Interpolation.zeta_ne_alpha` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne_alpha {u : ℂ} (h : u ^ 2 = 3) :
  OMA.A274721.Interpolation.zeta u ≠ OMA.A274721.Interpolation.α
```

- `OMA.A274721.Interpolation.inject_q` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.inject_q {n l K D : ℕ} {c : ℂ} {F G : Polynomial ℂ} (hc : c ≠ 0) (hl : l ≤ n)
  (hf : F.natDegree < l) (hg : G.natDegree < l) (hk : 0 < K) (hd : 0 < D) (hcount : 2 * l + 2 ≤ 2 * K + D)
  (hq : Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ K ∣ F + Polynomial.X ^ n * G)
  (ha : (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣ F + Polynomial.C c * Polynomial.X ^ n * G) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.block_deg` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_deg {l : ℕ} (v : Fin l → ℂ) (hl : 0 < l) :
  (OMA.A274721.Interpolation.block v).natDegree < l
```

- `OMA.A274721.Interpolation.block_coeff` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_coeff {l : ℕ} (v : Fin l → ℂ) (j : Fin l) :
  (OMA.A274721.Interpolation.block v).coeff ↑j = v j
```

- `OMA.A274721.Interpolation.minor_exists` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] (A : Matrix r m GaussianInt)
  (hi : ∀ (v : m → ℂ), (A.map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0 → v = 0) : ∃ f, (A.submatrix (⇑f) id).det ≠ 0
```

- `OMA.A274721.Interpolation.remq_deg` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) : (OMA.A274721.Interpolation.remq k e).natDegree < 2 * k
```

- `OMA.A274721.Interpolation.remq_sub` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_sub (k e : ℕ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ e - Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.remq k e)
```

- `OMA.A274721.Interpolation.remBlock_dvd` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_dvd {l : ℕ} (k b : ℕ) (v : Fin l → ℂ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ b * OMA.A274721.Interpolation.block v - OMA.A274721.Interpolation.remBlock k b v
```

- `OMA.A274721.Interpolation.remBlock_coeff` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_coeff {l : ℕ} (k b h : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h =
    ∑ i, OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.remq k (b + ↑i)).coeff h) * v i
```

- `OMA.A274721.Interpolation.remBlock_high` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_high {l k h : ℕ} (hk : 0 < k) (hh : 2 * k ≤ h) (b : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h = 0
```

- `OMA.A274721.Interpolation.blocks_dvd` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.blocks_dvd {l k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
  (h :
    ∀ (j : Fin (2 * k)),
      (OMA.A274721.Interpolation.remBlock k 0 f).coeff ↑j + (OMA.A274721.Interpolation.remBlock k n g).coeff ↑j = 0) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    OMA.A274721.Interpolation.block f + Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.jet_id` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_id {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ (b + ↑i))).coeff h
```

- `OMA.A274721.Interpolation.jet_sum` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_sum {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
  (∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * v i) *
      OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ b * OMA.A274721.Interpolation.block v)).coeff h
```

- `OMA.A274721.Interpolation.twist_ne` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : OMA.A274721.Interpolation.twist n c ≠ 0
```

- `OMA.A274721.Interpolation.jets_dvd` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jets_dvd {l n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
  (hj :
    ∀ (h : Fin D),
      ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c ↑h ↑i) * f i +
          ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) ↑h ↑i) * g i =
        0) :
  (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣
    OMA.A274721.Interpolation.block f +
      Polynomial.C (OMA.A274721.Interpolation.twist n c) * Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.mat_inj` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_inj {l n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k)
  (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) (v : OMA.A274721.Interpolation.Col l → ℂ)
  (hv : ((OMA.A274721.Interpolation.mat n l k D c).map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0) : v = 0
```

- `OMA.A274721.Interpolation.deficit_sum` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.deficit_sum (l d : ℕ) (hd : d ≤ l) : ∑ i, (d - OMA.A274721.Interpolation.idx i) = d * (d + 1)
```

- `OMA.A274721.Interpolation.exponent_bound` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.exponent_bound {l : ℕ} (s : Finset (OMA.A274721.Interpolation.Col l))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col l)) :
  OMA.A274721.Interpolation.fee s.card ≤ ∑ i ∈ s, OMA.A274721.Interpolation.idx (σ i)
```

- `OMA.A274721.Interpolation.idx_mirror` · line 338 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.idx_mirror {l : ℕ} (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) = l - 1 - OMA.A274721.Interpolation.idx i
```

- `OMA.A274721.Interpolation.mat_cell` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_cell {l n k D : ℕ} (c : GaussianInt) (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) (h : OMA.A274721.Interpolation.weighted r = true) :
  OMA.A274721.J ^ OMA.A274721.Interpolation.idx i *
      star OMA.A274721.J ^ OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) ∣
    OMA.A274721.Interpolation.mat n l k D c r i
```

- `OMA.A274721.Interpolation.det_factor` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_factor {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ∣
    ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.det_bound` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_bound {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D)
  (ne : ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det ≠ 0) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.large_minor` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.large_minor {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.no_short_from_minors` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_short_from_minors {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D)
  (small :
    ∀ (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D),
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det <
        17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card) :
  ¬OMA.A274721.Short n c
```

### [`2026-12-14-01-MoveA.lean`](lean/2026-12-14-01-MoveA.lean)

**verified (not standalone, imports `Check10.lean`).**

2 declarations are in [`2026-12-14-01-MoveA.lean`](lean/2026-12-14-01-MoveA.lean).

### [`2026-12-14-01-MoveB.lean`](lean/2026-12-14-01-MoveB.lean)

**verified (not standalone, imports `MoveA.lean`).**

3 declarations are in [`2026-12-14-01-MoveB.lean`](lean/2026-12-14-01-MoveB.lean).

### [`2026-12-14-01-MoveC.lean`](lean/2026-12-14-01-MoveC.lean)

**verified (not standalone, imports `Check10.lean`).**

1 declarations are in [`2026-12-14-01-MoveC.lean`](lean/2026-12-14-01-MoveC.lean).

### [`2026-12-14-01-MoveD.lean`](lean/2026-12-14-01-MoveD.lean)

**verified (not standalone, imports `MoveB.lean`, `MoveC.lean`).**

2 declarations are in [`2026-12-14-01-MoveD.lean`](lean/2026-12-14-01-MoveD.lean).

### [`2026-12-14-01-Near.lean`](lean/2026-12-14-01-Near.lean)

**verified (not standalone, imports `Check2.lean`).**

17 declarations are in [`2026-12-14-01-Near.lean`](lean/2026-12-14-01-Near.lean).

### [`2026-12-14-01-OrA.lean`](lean/2026-12-14-01-OrA.lean)

**verified (not standalone, imports `Check4.lean`).**

6 declarations are in [`2026-12-14-01-OrA.lean`](lean/2026-12-14-01-OrA.lean).

### [`2026-12-14-01-OrAPI.lean`](lean/unverified/2026-12-14-01-OrAPI.lean)

**unverified — fails.**

First error

> Unknown constant `Polynomial.coeff_sum_range_X_pow`

No named theorems or lemmas found.

### [`2026-12-14-01-OrAPI2.lean`](lean/2026-12-14-01-OrAPI2.lean)

**verified (not standalone, imports `OrF.lean`).**

No named theorems or lemmas found.

### [`2026-12-14-01-OrB.lean`](lean/2026-12-14-01-OrB.lean)

**verified (not standalone, imports `OrA.lean`).**

8 declarations are in [`2026-12-14-01-OrB.lean`](lean/2026-12-14-01-OrB.lean).

### [`2026-12-14-01-OrC.lean`](lean/2026-12-14-01-OrC.lean)

**verified (not standalone, imports `OrB.lean`).**

8 declarations are in [`2026-12-14-01-OrC.lean`](lean/2026-12-14-01-OrC.lean).

### [`2026-12-14-01-OrD.lean`](lean/2026-12-14-01-OrD.lean)

**verified (not standalone, imports `OrA.lean`).**

3 declarations are in [`2026-12-14-01-OrD.lean`](lean/2026-12-14-01-OrD.lean).

### [`2026-12-14-01-OrE.lean`](lean/2026-12-14-01-OrE.lean)

**verified (not standalone, imports `OrC.lean`, `OrD.lean`).**

3 declarations are in [`2026-12-14-01-OrE.lean`](lean/2026-12-14-01-OrE.lean).

### [`2026-12-14-01-OrF.lean`](lean/2026-12-14-01-OrF.lean)

**verified (not standalone, imports `OrE.lean`).**

2 declarations are in [`2026-12-14-01-OrF.lean`](lean/2026-12-14-01-OrF.lean).

### [`2026-12-14-01-OrG.lean`](lean/2026-12-14-01-OrG.lean)

**verified (not standalone, imports `OrF.lean`).**

3 declarations are in [`2026-12-14-01-OrG.lean`](lean/2026-12-14-01-OrG.lean).

### [`2026-12-14-01-OrH.lean`](lean/2026-12-14-01-OrH.lean)

**verified (not standalone, imports `OrF.lean`).**

4 declarations are in [`2026-12-14-01-OrH.lean`](lean/2026-12-14-01-OrH.lean).

### [`2026-12-14-01-OrI.lean`](lean/2026-12-14-01-OrI.lean)

**verified (not standalone, imports `OrG.lean`, `OrH.lean`).**

3 declarations are in [`2026-12-14-01-OrI.lean`](lean/2026-12-14-01-OrI.lean).

### [`2026-12-14-01-OrJ.lean`](lean/2026-12-14-01-OrJ.lean)

**verified (not standalone, imports `OrI.lean`).**

7 declarations are in [`2026-12-14-01-OrJ.lean`](lean/2026-12-14-01-OrJ.lean).

### [`2026-12-14-01-OrK.lean`](lean/2026-12-14-01-OrK.lean)

**verified (not standalone, imports `OrJ.lean`).**

18 declarations are in [`2026-12-14-01-OrK.lean`](lean/2026-12-14-01-OrK.lean).

### [`2026-12-14-01-OrL.lean`](lean/2026-12-14-01-OrL.lean)

**verified (not standalone, imports `OrK.lean`).**

6 declarations are in [`2026-12-14-01-OrL.lean`](lean/2026-12-14-01-OrL.lean).

### [`2026-12-14-01-OrM.lean`](lean/2026-12-14-01-OrM.lean)

**verified (not standalone, imports `OrL.lean`).**

5 declarations are in [`2026-12-14-01-OrM.lean`](lean/2026-12-14-01-OrM.lean).

### [`2026-12-14-01-OrN.lean`](lean/2026-12-14-01-OrN.lean)

**verified (not standalone, imports `OrM.lean`).**

5 declarations are in [`2026-12-14-01-OrN.lean`](lean/2026-12-14-01-OrN.lean).

### [`2026-12-14-01-OrO.lean`](lean/2026-12-14-01-OrO.lean)

**verified (not standalone, imports `OrN.lean`).**

4 declarations are in [`2026-12-14-01-OrO.lean`](lean/2026-12-14-01-OrO.lean).

### [`2026-12-14-01-OrP.lean`](lean/2026-12-14-01-OrP.lean)

**verified (not standalone, imports `OrO.lean`).**

6 declarations are in [`2026-12-14-01-OrP.lean`](lean/2026-12-14-01-OrP.lean).

### [`2026-12-14-01-OrthAPI.lean`](lean/unverified/2026-12-14-01-OrthAPI.lean)

**unverified — fails.**

First error

> Unknown constant `Polynomial.coeff_add_pow`

No named theorems or lemmas found.

### [`2026-12-14-01-PA.lean`](lean/2026-12-14-01-PA.lean)

**verified (not standalone, imports `Check12.lean`).**

4 declarations are in [`2026-12-14-01-PA.lean`](lean/2026-12-14-01-PA.lean).

### [`2026-12-14-01-PB.lean`](lean/2026-12-14-01-PB.lean)

**verified (not standalone, imports `PA.lean`).**

3 declarations are in [`2026-12-14-01-PB.lean`](lean/2026-12-14-01-PB.lean).

### [`2026-12-14-01-PC.lean`](lean/2026-12-14-01-PC.lean)

**verified (not standalone, imports `PB.lean`).**

3 declarations are in [`2026-12-14-01-PC.lean`](lean/2026-12-14-01-PC.lean).

### [`2026-12-14-01-PChecks.lean`](lean/unverified/2026-12-14-01-PChecks.lean)

**unverified (not standalone, imports `Check12.lean`) — fails.**

First error

> Unknown constant `Nat.div_div_comm`

No named theorems or lemmas found.

### [`2026-12-14-01-PD.lean`](lean/2026-12-14-01-PD.lean)

**verified (not standalone, imports `PC.lean`).**

4 declarations are in [`2026-12-14-01-PD.lean`](lean/2026-12-14-01-PD.lean).

### [`2026-12-14-01-PE.lean`](lean/2026-12-14-01-PE.lean)

**verified (not standalone, imports `PD.lean`).**

5 declarations are in [`2026-12-14-01-PE.lean`](lean/2026-12-14-01-PE.lean).

### [`2026-12-14-01-PF.lean`](lean/2026-12-14-01-PF.lean)

**verified (not standalone, imports `PE.lean`).**

4 declarations are in [`2026-12-14-01-PF.lean`](lean/2026-12-14-01-PF.lean).

### [`2026-12-14-01-PellAux.lean`](lean/2026-12-14-01-PellAux.lean)

**verified.**

49 declarations are in [`2026-12-14-01-PellAux.lean`](lean/2026-12-14-01-PellAux.lean).

### [`2026-12-14-01-PrA.lean`](lean/2026-12-14-01-PrA.lean)

**verified (not standalone, imports `Check7.lean`).**

1 declarations are in [`2026-12-14-01-PrA.lean`](lean/2026-12-14-01-PrA.lean).

### [`2026-12-14-01-PrB.lean`](lean/2026-12-14-01-PrB.lean)

**verified (not standalone, imports `PrA.lean`).**

1 declarations are in [`2026-12-14-01-PrB.lean`](lean/2026-12-14-01-PrB.lean).

### [`2026-12-14-01-PrC.lean`](lean/2026-12-14-01-PrC.lean)

**verified (not standalone, imports `Check7.lean`).**

2 declarations are in [`2026-12-14-01-PrC.lean`](lean/2026-12-14-01-PrC.lean).

### [`2026-12-14-01-PrD.lean`](lean/2026-12-14-01-PrD.lean)

**verified (not standalone, imports `PrC.lean`).**

2 declarations are in [`2026-12-14-01-PrD.lean`](lean/2026-12-14-01-PrD.lean).

### [`2026-12-14-01-PrE.lean`](lean/2026-12-14-01-PrE.lean)

**verified (not standalone, imports `PrC.lean`).**

2 declarations are in [`2026-12-14-01-PrE.lean`](lean/2026-12-14-01-PrE.lean).

### [`2026-12-14-01-PrF.lean`](lean/2026-12-14-01-PrF.lean)

**verified (not standalone, imports `PrB.lean`, `PrD.lean`, `PrE.lean`).**

3 declarations are in [`2026-12-14-01-PrF.lean`](lean/2026-12-14-01-PrF.lean).

### [`2026-12-14-01-PrF2.lean`](lean/2026-12-14-01-PrF2.lean)

**verified (not standalone, imports `PrD.lean`, `PrE.lean`, `PrGen.lean`).**

3 declarations are in [`2026-12-14-01-PrF2.lean`](lean/2026-12-14-01-PrF2.lean).

### [`2026-12-14-01-PrG.lean`](lean/2026-12-14-01-PrG.lean)

**verified (not standalone, imports `PrF.lean`).**

2 declarations are in [`2026-12-14-01-PrG.lean`](lean/2026-12-14-01-PrG.lean).

### [`2026-12-14-01-PrG2.lean`](lean/2026-12-14-01-PrG2.lean)

**verified (not standalone, imports `PrF2.lean`).**

2 declarations are in [`2026-12-14-01-PrG2.lean`](lean/2026-12-14-01-PrG2.lean).

### [`2026-12-14-01-PrGen.lean`](lean/2026-12-14-01-PrGen.lean)

**verified (not standalone, imports `Check7.lean`).**

2 declarations are in [`2026-12-14-01-PrGen.lean`](lean/2026-12-14-01-PrGen.lean).

### [`2026-12-14-01-PrH.lean`](lean/2026-12-14-01-PrH.lean)

**verified (not standalone, imports `PrG.lean`).**

3 declarations are in [`2026-12-14-01-PrH.lean`](lean/2026-12-14-01-PrH.lean).

### [`2026-12-14-01-PrH2.lean`](lean/2026-12-14-01-PrH2.lean)

**verified (not standalone, imports `PrM.lean`).**

3 declarations are in [`2026-12-14-01-PrH2.lean`](lean/2026-12-14-01-PrH2.lean).

### [`2026-12-14-01-PrI.lean`](lean/2026-12-14-01-PrI.lean)

**verified (not standalone, imports `PrH.lean`).**

2 declarations are in [`2026-12-14-01-PrI.lean`](lean/2026-12-14-01-PrI.lean).

### [`2026-12-14-01-PrI2.lean`](lean/2026-12-14-01-PrI2.lean)

**verified (not standalone, imports `PrH2.lean`).**

2 declarations are in [`2026-12-14-01-PrI2.lean`](lean/2026-12-14-01-PrI2.lean).

### [`2026-12-14-01-PrJ.lean`](lean/2026-12-14-01-PrJ.lean)

**verified (not standalone, imports `PrC.lean`).**

2 declarations are in [`2026-12-14-01-PrJ.lean`](lean/2026-12-14-01-PrJ.lean).

### [`2026-12-14-01-PrK.lean`](lean/2026-12-14-01-PrK.lean)

**verified (not standalone, imports `PrJ.lean`).**

1 declarations are in [`2026-12-14-01-PrK.lean`](lean/2026-12-14-01-PrK.lean).

### [`2026-12-14-01-PrL.lean`](lean/2026-12-14-01-PrL.lean)

**verified (not standalone, imports `PrG2.lean`, `PrK.lean`).**

2 declarations are in [`2026-12-14-01-PrL.lean`](lean/2026-12-14-01-PrL.lean).

### [`2026-12-14-01-PrM.lean`](lean/2026-12-14-01-PrM.lean)

**verified (not standalone, imports `PrL.lean`).**

2 declarations are in [`2026-12-14-01-PrM.lean`](lean/2026-12-14-01-PrM.lean).

### [`2026-12-14-01-PrN.lean`](lean/unverified/2026-12-14-01-PrN.lean)

**unverified (not standalone, imports `Check9.lean`) — fails.**

First error

> module name 'PrN' is not portable: 'PrN' is a reserved file name on some operating systems

3 declarations are in [`2026-12-14-01-PrN.lean`](lean/unverified/2026-12-14-01-PrN.lean).

### [`2026-12-14-01-PrO.lean`](lean/2026-12-14-01-PrO.lean)

**verified (not standalone, imports `Check9.lean`).**

2 declarations are in [`2026-12-14-01-PrO.lean`](lean/2026-12-14-01-PrO.lean).

### [`2026-12-14-01-PrP.lean`](lean/2026-12-14-01-PrP.lean)

**verified (not standalone, imports `PrO.lean`, `Quad.lean`).**

2 declarations are in [`2026-12-14-01-PrP.lean`](lean/2026-12-14-01-PrP.lean).

### [`2026-12-14-01-PrQ.lean`](lean/2026-12-14-01-PrQ.lean)

**verified (not standalone, imports `PrP.lean`).**

3 declarations are in [`2026-12-14-01-PrQ.lean`](lean/2026-12-14-01-PrQ.lean).

### [`2026-12-14-01-PrTest2.lean`](lean/unverified/2026-12-14-01-PrTest2.lean)

**unverified (not standalone, imports `Check7.lean`) — fails.**

First error

> Unknown constant `Nat.coprime_iff_isCoprime`

No named theorems or lemmas found.

### [`2026-12-14-01-PrTests.lean`](lean/unverified/2026-12-14-01-PrTests.lean)

**unverified (not standalone, imports `Check7.lean`) — fails.**

First error

> Unknown constant `Polynomial.modByMonic_add`

No named theorems or lemmas found.

### [`2026-12-14-01-Prefix.lean`](lean/2026-12-14-01-Prefix.lean)

**verified.**

59 declarations are in [`2026-12-14-01-Prefix.lean`](lean/2026-12-14-01-Prefix.lean).

### [`2026-12-14-01-Q.lean`](lean/unverified/2026-12-14-01-Q.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.exists_eq_pow_of_dvd_prime_pow`

No named theorems or lemmas found.

### [`2026-12-14-01-QA.lean`](lean/2026-12-14-01-QA.lean)

**verified (not standalone, imports `Check13.lean`).**

3 declarations are in [`2026-12-14-01-QA.lean`](lean/2026-12-14-01-QA.lean).

### [`2026-12-14-01-QB.lean`](lean/2026-12-14-01-QB.lean)

**verified (not standalone, imports `Check13.lean`).**

2 declarations are in [`2026-12-14-01-QB.lean`](lean/2026-12-14-01-QB.lean).

### [`2026-12-14-01-QC.lean`](lean/2026-12-14-01-QC.lean)

**verified (not standalone, imports `QA.lean`, `QB.lean`).**

2 declarations are in [`2026-12-14-01-QC.lean`](lean/2026-12-14-01-QC.lean).

### [`2026-12-14-01-QD.lean`](lean/2026-12-14-01-QD.lean)

**verified (not standalone, imports `QC.lean`).**

10 declarations are in [`2026-12-14-01-QD.lean`](lean/2026-12-14-01-QD.lean).

### [`2026-12-14-01-QE.lean`](lean/2026-12-14-01-QE.lean)

**verified (not standalone, imports `QD.lean`).**

3 declarations are in [`2026-12-14-01-QE.lean`](lean/2026-12-14-01-QE.lean).

### [`2026-12-14-01-QF.lean`](lean/2026-12-14-01-QF.lean)

**verified (not standalone, imports `QE.lean`).**

4 declarations are in [`2026-12-14-01-QF.lean`](lean/2026-12-14-01-QF.lean).

### [`2026-12-14-01-QQ.lean`](lean/2026-12-14-01-QQ.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-14-01-Qcheck.lean`](lean/unverified/2026-12-14-01-Qcheck.lean)

**unverified (not standalone, imports `Check13.lean`) — fails.**

First error

> Unknown identifier `leadingCoeff_C_mul`

No named theorems or lemmas found.

### [`2026-12-14-01-Qdiag.lean`](lean/unverified/2026-12-14-01-Qdiag.lean)

**unverified (not standalone, imports `SG.lean`) — fails.**

First error

> Unknown constant `Matrix.det_permute_rows`

No named theorems or lemmas found.

### [`2026-12-14-01-Qtest.lean`](lean/unverified/2026-12-14-01-Qtest.lean)

**unverified (not standalone, imports `Check13.lean`) — fails.**

First error

> failed to synthesize
>   NormalizedGCDMonoid GaussianInt
> 
> Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

No named theorems or lemmas found.

### [`2026-12-14-01-Quad.lean`](lean/2026-12-14-01-Quad.lean)

**verified (not standalone, imports `Check9.lean`).**

3 declarations are in [`2026-12-14-01-Quad.lean`](lean/2026-12-14-01-Quad.lean).

### [`2026-12-14-01-Quality.lean`](lean/2026-12-14-01-Quality.lean)

**verified.**

4 declarations are in [`2026-12-14-01-Quality.lean`](lean/2026-12-14-01-Quality.lean).

### [`2026-12-14-01-R2Tests.lean`](lean/unverified/2026-12-14-01-R2Tests.lean)

**unverified (not standalone, imports `Check11.lean`) — fails.**

First error

> Unknown constant `Polynomial.homogenize_eval`

No named theorems or lemmas found.

### [`2026-12-14-01-R2TestsB.lean`](lean/unverified/2026-12-14-01-R2TestsB.lean)

**unverified (not standalone, imports `TestA.lean`) — fails.**

First error

> Unknown constant `Finset.sum_le_sum_of_inj`

No named theorems or lemmas found.

### [`2026-12-14-01-R2TestsE.lean`](lean/unverified/2026-12-14-01-R2TestsE.lean)

**unverified (not standalone, imports `TestD.lean`) — fails.**

First error

> Unknown constant `Zsqrtd.norm_eq_mul_conj'`

No named theorems or lemmas found.

### [`2026-12-14-01-R2TestsG.lean`](lean/unverified/2026-12-14-01-R2TestsG.lean)

**unverified (not standalone, imports `TestD.lean`) — fails.**

First error

> Unknown constant `AddMonoidAlgebra.single_apply`

No named theorems or lemmas found.

### [`2026-12-14-01-RA.lean`](lean/2026-12-14-01-RA.lean)

**verified (not standalone, imports `QF.lean`).**

1 declarations are in [`2026-12-14-01-RA.lean`](lean/2026-12-14-01-RA.lean).

### [`2026-12-14-01-RB.lean`](lean/2026-12-14-01-RB.lean)

**verified (not standalone, imports `RA.lean`).**

1 declarations are in [`2026-12-14-01-RB.lean`](lean/2026-12-14-01-RB.lean).

### [`2026-12-14-01-RC.lean`](lean/2026-12-14-01-RC.lean)

**verified (not standalone, imports `RB.lean`).**

4 declarations are in [`2026-12-14-01-RC.lean`](lean/2026-12-14-01-RC.lean).

### [`2026-12-14-01-RD.lean`](lean/2026-12-14-01-RD.lean)

**verified (not standalone, imports `RC.lean`).**

3 declarations are in [`2026-12-14-01-RD.lean`](lean/2026-12-14-01-RD.lean).

### [`2026-12-14-01-RE.lean`](lean/2026-12-14-01-RE.lean)

**verified (not standalone, imports `RC.lean`).**

2 declarations are in [`2026-12-14-01-RE.lean`](lean/2026-12-14-01-RE.lean).

### [`2026-12-14-01-RF.lean`](lean/2026-12-14-01-RF.lean)

**verified (not standalone, imports `RD.lean`, `RE.lean`).**

2 declarations are in [`2026-12-14-01-RF.lean`](lean/2026-12-14-01-RF.lean).

### [`2026-12-14-01-RG.lean`](lean/2026-12-14-01-RG.lean)

**verified (not standalone, imports `RF.lean`).**

2 declarations are in [`2026-12-14-01-RG.lean`](lean/2026-12-14-01-RG.lean).

### [`2026-12-14-01-RH.lean`](lean/2026-12-14-01-RH.lean)

**verified (not standalone, imports `RG.lean`).**

5 declarations are in [`2026-12-14-01-RH.lean`](lean/2026-12-14-01-RH.lean).

### [`2026-12-14-01-RI.lean`](lean/2026-12-14-01-RI.lean)

**verified (not standalone, imports `RH.lean`).**

5 declarations are in [`2026-12-14-01-RI.lean`](lean/2026-12-14-01-RI.lean).

### [`2026-12-14-01-RJ.lean`](lean/2026-12-14-01-RJ.lean)

**verified (not standalone, imports `RI.lean`).**

2 declarations are in [`2026-12-14-01-RJ.lean`](lean/2026-12-14-01-RJ.lean).

### [`2026-12-14-01-RootBound.lean`](lean/2026-12-14-01-RootBound.lean)

**verified (not standalone, imports `Expo.lean`).**

5 declarations are in [`2026-12-14-01-RootBound.lean`](lean/2026-12-14-01-RootBound.lean).

### [`2026-12-14-01-Run.lean`](lean/2026-12-14-01-Run.lean)

**verified.**

178 declarations are in [`2026-12-14-01-Run.lean`](lean/2026-12-14-01-Run.lean).

### [`2026-12-14-01-SA.lean`](lean/2026-12-14-01-SA.lean)

**verified (not standalone, imports `RJ.lean`).**

3 declarations are in [`2026-12-14-01-SA.lean`](lean/2026-12-14-01-SA.lean).

### [`2026-12-14-01-SB.lean`](lean/2026-12-14-01-SB.lean)

**verified (not standalone, imports `SA.lean`).**

4 declarations are in [`2026-12-14-01-SB.lean`](lean/2026-12-14-01-SB.lean).

### [`2026-12-14-01-SC.lean`](lean/2026-12-14-01-SC.lean)

**verified (not standalone, imports `SB.lean`).**

1 declarations are in [`2026-12-14-01-SC.lean`](lean/2026-12-14-01-SC.lean).

### [`2026-12-14-01-SD.lean`](lean/2026-12-14-01-SD.lean)

**verified (not standalone, imports `SC.lean`).**

2 declarations are in [`2026-12-14-01-SD.lean`](lean/2026-12-14-01-SD.lean).

### [`2026-12-14-01-SE.lean`](lean/2026-12-14-01-SE.lean)

**verified (not standalone, imports `SD.lean`).**

1 declarations are in [`2026-12-14-01-SE.lean`](lean/2026-12-14-01-SE.lean).

### [`2026-12-14-01-SF.lean`](lean/2026-12-14-01-SF.lean)

**verified (not standalone, imports `SE.lean`).**

1 declarations are in [`2026-12-14-01-SF.lean`](lean/2026-12-14-01-SF.lean).

### [`2026-12-14-01-SG.lean`](lean/2026-12-14-01-SG.lean)

**verified (not standalone, imports `SF.lean`).**

1 declarations are in [`2026-12-14-01-SG.lean`](lean/2026-12-14-01-SG.lean).

### [`2026-12-14-01-SH.lean`](lean/2026-12-14-01-SH.lean)

**verified (not standalone, imports `SG.lean`).**

1 declarations are in [`2026-12-14-01-SH.lean`](lean/2026-12-14-01-SH.lean).

### [`2026-12-14-01-SI.lean`](lean/2026-12-14-01-SI.lean)

**verified (not standalone, imports `SH.lean`).**

3 declarations are in [`2026-12-14-01-SI.lean`](lean/2026-12-14-01-SI.lean).

### [`2026-12-14-01-SJ.lean`](lean/2026-12-14-01-SJ.lean)

**verified (not standalone, imports `SI.lean`).**

2 declarations are in [`2026-12-14-01-SJ.lean`](lean/2026-12-14-01-SJ.lean).

### [`2026-12-14-01-SK.lean`](lean/2026-12-14-01-SK.lean)

**verified (not standalone, imports `SJ.lean`).**

3 declarations are in [`2026-12-14-01-SK.lean`](lean/2026-12-14-01-SK.lean).

### [`2026-12-14-01-Scheck.lean`](lean/unverified/2026-12-14-01-Scheck.lean)

**unverified (not standalone, imports `RJ.lean`) — fails.**

First error

> Unknown constant `LinearIndependent.linearIndepOn_range`

No named theorems or lemmas found.

### [`2026-12-14-01-SharpA.lean`](lean/2026-12-14-01-SharpA.lean)

**verified (not standalone, imports `Check3.lean`).**

22 declarations are in [`2026-12-14-01-SharpA.lean`](lean/2026-12-14-01-SharpA.lean).

### [`2026-12-14-01-SharpB.lean`](lean/2026-12-14-01-SharpB.lean)

**verified (not standalone, imports `SharpA.lean`).**

16 declarations are in [`2026-12-14-01-SharpB.lean`](lean/2026-12-14-01-SharpB.lean).

### [`2026-12-14-01-SharpC.lean`](lean/2026-12-14-01-SharpC.lean)

**verified (not standalone, imports `SharpB.lean`).**

9 declarations are in [`2026-12-14-01-SharpC.lean`](lean/2026-12-14-01-SharpC.lean).

### [`2026-12-14-01-SharpD.lean`](lean/2026-12-14-01-SharpD.lean)

**verified (not standalone, imports `SharpC.lean`).**

5 declarations are in [`2026-12-14-01-SharpD.lean`](lean/2026-12-14-01-SharpD.lean).

### [`2026-12-14-01-SharpE.lean`](lean/2026-12-14-01-SharpE.lean)

**verified (not standalone, imports `SharpB.lean`, `SharpC.lean`).**

9 declarations are in [`2026-12-14-01-SharpE.lean`](lean/2026-12-14-01-SharpE.lean).

### [`2026-12-14-01-SharpF.lean`](lean/2026-12-14-01-SharpF.lean)

**verified (not standalone, imports `SharpD.lean`, `SharpE.lean`).**

9 declarations are in [`2026-12-14-01-SharpF.lean`](lean/2026-12-14-01-SharpF.lean).

### [`2026-12-14-01-SharpF2.lean`](lean/2026-12-14-01-SharpF2.lean)

**verified (not standalone, imports `SharpD.lean`, `SharpE.lean`).**

9 declarations are in [`2026-12-14-01-SharpF2.lean`](lean/2026-12-14-01-SharpF2.lean).

### [`2026-12-14-01-SmallPolyA.lean`](lean/2026-12-14-01-SmallPolyA.lean)

**verified (not standalone, imports `Check11.lean`).**

28 declarations are in [`2026-12-14-01-SmallPolyA.lean`](lean/2026-12-14-01-SmallPolyA.lean).

### [`2026-12-14-01-SmallPolyB.lean`](lean/2026-12-14-01-SmallPolyB.lean)

**verified (not standalone, imports `Check11.lean`).**

49 declarations are in [`2026-12-14-01-SmallPolyB.lean`](lean/2026-12-14-01-SmallPolyB.lean).

### [`2026-12-14-01-SmallPolyC.lean`](lean/2026-12-14-01-SmallPolyC.lean)

**verified (not standalone, imports `Check11.lean`).**

95 declarations are in [`2026-12-14-01-SmallPolyC.lean`](lean/2026-12-14-01-SmallPolyC.lean).

### [`2026-12-14-01-Square.lean`](lean/2026-12-14-01-Square.lean)

**verified (not standalone, imports `Weight.lean`).**

14 declarations are in [`2026-12-14-01-Square.lean`](lean/2026-12-14-01-Square.lean).

### [`2026-12-14-01-SvA.lean`](lean/2026-12-14-01-SvA.lean)

**verified (not standalone, imports `Check5.lean`).**

4 declarations are in [`2026-12-14-01-SvA.lean`](lean/2026-12-14-01-SvA.lean).

### [`2026-12-14-01-SvB.lean`](lean/2026-12-14-01-SvB.lean)

**verified (not standalone, imports `SvA.lean`).**

3 declarations are in [`2026-12-14-01-SvB.lean`](lean/2026-12-14-01-SvB.lean).

### [`2026-12-14-01-SvC.lean`](lean/2026-12-14-01-SvC.lean)

**verified (not standalone, imports `SvB.lean`).**

5 declarations are in [`2026-12-14-01-SvC.lean`](lean/2026-12-14-01-SvC.lean).

### [`2026-12-14-01-SvD.lean`](lean/2026-12-14-01-SvD.lean)

**verified (not standalone, imports `SvC.lean`).**

5 declarations are in [`2026-12-14-01-SvD.lean`](lean/2026-12-14-01-SvD.lean).

### [`2026-12-14-01-SvE.lean`](lean/2026-12-14-01-SvE.lean)

**verified (not standalone, imports `SvD.lean`).**

5 declarations are in [`2026-12-14-01-SvE.lean`](lean/2026-12-14-01-SvE.lean).

### [`2026-12-14-01-SvF.lean`](lean/2026-12-14-01-SvF.lean)

**verified (not standalone, imports `SvE.lean`).**

4 declarations are in [`2026-12-14-01-SvF.lean`](lean/2026-12-14-01-SvF.lean).

### [`2026-12-14-01-SvG.lean`](lean/2026-12-14-01-SvG.lean)

**verified (not standalone, imports `SvF.lean`).**

3 declarations are in [`2026-12-14-01-SvG.lean`](lean/2026-12-14-01-SvG.lean).

### [`2026-12-14-01-SvH.lean`](lean/2026-12-14-01-SvH.lean)

**verified (not standalone, imports `SvG.lean`).**

4 declarations are in [`2026-12-14-01-SvH.lean`](lean/2026-12-14-01-SvH.lean).

### [`2026-12-14-01-SvI.lean`](lean/2026-12-14-01-SvI.lean)

**verified (not standalone, imports `SvH.lean`).**

3 declarations are in [`2026-12-14-01-SvI.lean`](lean/2026-12-14-01-SvI.lean).

### [`2026-12-14-01-SvJ.lean`](lean/2026-12-14-01-SvJ.lean)

**verified (not standalone, imports `SvI.lean`).**

6 declarations are in [`2026-12-14-01-SvJ.lean`](lean/2026-12-14-01-SvJ.lean).

### [`2026-12-14-01-SvK.lean`](lean/2026-12-14-01-SvK.lean)

**verified (not standalone, imports `SvJ.lean`).**

4 declarations are in [`2026-12-14-01-SvK.lean`](lean/2026-12-14-01-SvK.lean).

### [`2026-12-14-01-SvL.lean`](lean/2026-12-14-01-SvL.lean)

**verified (not standalone, imports `SvK.lean`).**

2 declarations are in [`2026-12-14-01-SvL.lean`](lean/2026-12-14-01-SvL.lean).

### [`2026-12-14-01-SvM.lean`](lean/2026-12-14-01-SvM.lean)

**verified (not standalone, imports `SvL.lean`).**

4 declarations are in [`2026-12-14-01-SvM.lean`](lean/2026-12-14-01-SvM.lean).

### [`2026-12-14-01-SvN.lean`](lean/2026-12-14-01-SvN.lean)

**verified (not standalone, imports `SvM.lean`).**

2 declarations are in [`2026-12-14-01-SvN.lean`](lean/2026-12-14-01-SvN.lean).

### [`2026-12-14-01-SvO.lean`](lean/2026-12-14-01-SvO.lean)

**verified (not standalone, imports `SvN.lean`).**

4 declarations are in [`2026-12-14-01-SvO.lean`](lean/2026-12-14-01-SvO.lean).

### [`2026-12-14-01-T.lean`](lean/unverified/2026-12-14-01-T.lean)

**unverified — fails.**

First error

> Unknown constant `Int.Prime.pow_dvd_of_dvd_mul_right`

No named theorems or lemmas found.

### [`2026-12-14-01-T2.lean`](lean/2026-12-14-01-T2.lean)

**verified (not standalone, imports `Expo.lean`).**

5 declarations are in [`2026-12-14-01-T2.lean`](lean/2026-12-14-01-T2.lean).

### [`2026-12-14-01-TA.lean`](lean/2026-12-14-01-TA.lean)

**verified (not standalone, imports `Check14.lean`).**

8 declarations are in [`2026-12-14-01-TA.lean`](lean/2026-12-14-01-TA.lean).

### [`2026-12-14-01-TB.lean`](lean/2026-12-14-01-TB.lean)

**verified (not standalone, imports `TA.lean`).**

4 declarations are in [`2026-12-14-01-TB.lean`](lean/2026-12-14-01-TB.lean).

### [`2026-12-14-01-TC.lean`](lean/2026-12-14-01-TC.lean)

**verified (not standalone, imports `TB.lean`).**

5 declarations are in [`2026-12-14-01-TC.lean`](lean/2026-12-14-01-TC.lean).

### [`2026-12-14-01-TD.lean`](lean/2026-12-14-01-TD.lean)

**verified (not standalone, imports `TC.lean`).**

3 declarations are in [`2026-12-14-01-TD.lean`](lean/2026-12-14-01-TD.lean).

### [`2026-12-14-01-TailBound.lean`](lean/2026-12-14-01-TailBound.lean)

**verified (not standalone, imports `Near.lean`).**

18 declarations are in [`2026-12-14-01-TailBound.lean`](lean/2026-12-14-01-TailBound.lean).

### [`2026-12-14-01-TaylorAux.lean`](lean/2026-12-14-01-TaylorAux.lean)

**verified (not standalone, imports `MatrixAux.lean`).**

15 declarations are in [`2026-12-14-01-TaylorAux.lean`](lean/2026-12-14-01-TaylorAux.lean).

### [`2026-12-14-01-Test.lean`](lean/unverified/2026-12-14-01-Test.lean)

**unverified — fails.**

First error

> Unknown constant `Polynomial.smeval_ascPochhammer_succ`

No named theorems or lemmas found.

### [`2026-12-14-01-TestA.lean`](lean/2026-12-14-01-TestA.lean)

**verified (not standalone, imports `Check11.lean`).**

3 declarations are in [`2026-12-14-01-TestA.lean`](lean/2026-12-14-01-TestA.lean).

### [`2026-12-14-01-TestB.lean`](lean/2026-12-14-01-TestB.lean)

**verified (not standalone, imports `TestA.lean`).**

5 declarations are in [`2026-12-14-01-TestB.lean`](lean/2026-12-14-01-TestB.lean).

### [`2026-12-14-01-TestC.lean`](lean/2026-12-14-01-TestC.lean)

**verified (not standalone, imports `TestB.lean`).**

3 declarations are in [`2026-12-14-01-TestC.lean`](lean/2026-12-14-01-TestC.lean).

### [`2026-12-14-01-TestD.lean`](lean/2026-12-14-01-TestD.lean)

**verified (not standalone, imports `TestC.lean`).**

4 declarations are in [`2026-12-14-01-TestD.lean`](lean/2026-12-14-01-TestD.lean).

### [`2026-12-14-01-TestE.lean`](lean/2026-12-14-01-TestE.lean)

**verified (not standalone, imports `TestD.lean`).**

5 declarations are in [`2026-12-14-01-TestE.lean`](lean/2026-12-14-01-TestE.lean).

### [`2026-12-14-01-TestF.lean`](lean/2026-12-14-01-TestF.lean)

**verified (not standalone, imports `TestE.lean`).**

4 declarations are in [`2026-12-14-01-TestF.lean`](lean/2026-12-14-01-TestF.lean).

### [`2026-12-14-01-TestG.lean`](lean/2026-12-14-01-TestG.lean)

**verified (not standalone, imports `TestF.lean`).**

1 declarations are in [`2026-12-14-01-TestG.lean`](lean/2026-12-14-01-TestG.lean).

### [`2026-12-14-01-TestH.lean`](lean/2026-12-14-01-TestH.lean)

**verified (not standalone, imports `TestG.lean`).**

3 declarations are in [`2026-12-14-01-TestH.lean`](lean/2026-12-14-01-TestH.lean).

### [`2026-12-14-01-Threshold.lean`](lean/2026-12-14-01-Threshold.lean)

**verified (not standalone, imports `Check3.lean`).**

1 declarations are in [`2026-12-14-01-Threshold.lean`](lean/2026-12-14-01-Threshold.lean).

### [`2026-12-14-01-Threshold2.lean`](lean/2026-12-14-01-Threshold2.lean)

**verified (not standalone, imports `Check3.lean`).**

1 declarations are in [`2026-12-14-01-Threshold2.lean`](lean/2026-12-14-01-Threshold2.lean).

### [`2026-12-14-01-TiltA.lean`](lean/2026-12-14-01-TiltA.lean)

**verified (not standalone, imports `SmallPolyB.lean`).**

6 declarations are in [`2026-12-14-01-TiltA.lean`](lean/2026-12-14-01-TiltA.lean).

### [`2026-12-14-01-TiltB.lean`](lean/2026-12-14-01-TiltB.lean)

**verified (not standalone, imports `TiltA.lean`).**

5 declarations are in [`2026-12-14-01-TiltB.lean`](lean/2026-12-14-01-TiltB.lean).

### [`2026-12-14-01-TiltC.lean`](lean/2026-12-14-01-TiltC.lean)

**verified (not standalone, imports `TiltB.lean`).**

7 declarations are in [`2026-12-14-01-TiltC.lean`](lean/2026-12-14-01-TiltC.lean).

### [`2026-12-14-01-TiltD.lean`](lean/2026-12-14-01-TiltD.lean)

**verified (not standalone, imports `TiltC.lean`).**

3 declarations are in [`2026-12-14-01-TiltD.lean`](lean/2026-12-14-01-TiltD.lean).

### [`2026-12-14-01-TiltE.lean`](lean/2026-12-14-01-TiltE.lean)

**verified (not standalone, imports `TiltD.lean`).**

4 declarations are in [`2026-12-14-01-TiltE.lean`](lean/2026-12-14-01-TiltE.lean).

### [`2026-12-14-01-TiltF.lean`](lean/2026-12-14-01-TiltF.lean)

**verified (not standalone, imports `TiltE.lean`).**

5 declarations are in [`2026-12-14-01-TiltF.lean`](lean/2026-12-14-01-TiltF.lean).

### [`2026-12-14-01-TiltG.lean`](lean/2026-12-14-01-TiltG.lean)

**verified (not standalone, imports `TiltF.lean`).**

2 declarations are in [`2026-12-14-01-TiltG.lean`](lean/2026-12-14-01-TiltG.lean).

### [`2026-12-14-01-TiltH.lean`](lean/2026-12-14-01-TiltH.lean)

**verified (not standalone, imports `TiltF.lean`).**

5 declarations are in [`2026-12-14-01-TiltH.lean`](lean/2026-12-14-01-TiltH.lean).

### [`2026-12-14-01-TiltI.lean`](lean/2026-12-14-01-TiltI.lean)

**verified (not standalone, imports `TiltG.lean`, `TiltH.lean`).**

2 declarations are in [`2026-12-14-01-TiltI.lean`](lean/2026-12-14-01-TiltI.lean).

### [`2026-12-14-01-TiltJ.lean`](lean/2026-12-14-01-TiltJ.lean)

**verified (not standalone, imports `TiltI.lean`).**

7 declarations are in [`2026-12-14-01-TiltJ.lean`](lean/2026-12-14-01-TiltJ.lean).

### [`2026-12-14-01-Trial.lean`](lean/unverified/2026-12-14-01-Trial.lean)

**unverified — fails.**

First error

> (kernel) the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it

No named theorems or lemmas found.

### [`2026-12-14-01-Upper.lean`](lean/2026-12-14-01-Upper.lean)

**verified (not standalone, imports `Grid.lean`, `TailBound.lean`).**

12 declarations are in [`2026-12-14-01-Upper.lean`](lean/2026-12-14-01-Upper.lean).

### [`2026-12-14-01-WCheck.lean`](lean/unverified/2026-12-14-01-WCheck.lean)

**unverified — fails.**

First error

> Unknown constant `Polynomial.natDegree_derivative_le_sub_one`

No named theorems or lemmas found.

### [`2026-12-14-01-WTest.lean`](lean/2026-12-14-01-WTest.lean)

**verified.**

11 declarations are in [`2026-12-14-01-WTest.lean`](lean/2026-12-14-01-WTest.lean).

### [`2026-12-14-01-Weight.lean`](lean/2026-12-14-01-Weight.lean)

**verified (not standalone, imports `PellAux.lean`).**

26 declarations are in [`2026-12-14-01-Weight.lean`](lean/2026-12-14-01-Weight.lean).

### [`2026-12-14-01-Window.lean`](lean/2026-12-14-01-Window.lean)

**verified (not standalone, imports `Check7.lean`).**

3 declarations are in [`2026-12-14-01-Window.lean`](lean/2026-12-14-01-Window.lean).

### [`2026-12-14-01-base.lean`](lean/2026-12-14-01-base.lean)

**verified.**

43 declarations are in [`2026-12-14-01-base.lean`](lean/2026-12-14-01-base.lean).

### [`2026-12-14-01-columns.lean`](lean/2026-12-14-01-columns.lean)

**verified (not standalone, imports `Anchor.lean`).**

1 declarations are in [`2026-12-14-01-columns.lean`](lean/2026-12-14-01-columns.lean).

### [`2026-12-14-01-faster.lean`](lean/2026-12-14-01-faster.lean)

**verified (not standalone, imports `Anchor.lean`).**

1 declarations are in [`2026-12-14-01-faster.lean`](lean/2026-12-14-01-faster.lean).

### [`2026-12-14-01-inflight-1214.lean`](lean/2026-12-14-01-inflight-1214.lean)

**verified.**

313 declarations are in [`2026-12-14-01-inflight-1214.lean`](lean/2026-12-14-01-inflight-1214.lean).

### [`2026-12-14-01-intervals.lean`](lean/2026-12-14-01-intervals.lean)

**verified (not standalone, imports `Anchor.lean`).**

1 declarations are in [`2026-12-14-01-intervals.lean`](lean/2026-12-14-01-intervals.lean).

### [`2026-12-14-01-partA.lean`](lean/2026-12-14-01-partA.lean)

**verified.**

684 declarations are in [`2026-12-14-01-partA.lean`](lean/2026-12-14-01-partA.lean).

### [`2026-12-14-01-partB.lean`](lean/2026-12-14-01-partB.lean)

**verified.**

705 declarations are in [`2026-12-14-01-partB.lean`](lean/2026-12-14-01-partB.lean).

### [`2026-12-14-01-partC.lean`](lean/2026-12-14-01-partC.lean)

**verified.**

751 declarations are in [`2026-12-14-01-partC.lean`](lean/2026-12-14-01-partC.lean).

### [`2026-12-14-01-partD.lean`](lean/2026-12-14-01-partD.lean)

**verified.**

803 declarations are in [`2026-12-14-01-partD.lean`](lean/2026-12-14-01-partD.lean).

### [`2026-12-14-01-partE.lean`](lean/2026-12-14-01-partE.lean)

**verified.**

827 declarations are in [`2026-12-14-01-partE.lean`](lean/2026-12-14-01-partE.lean).

### [`2026-12-14-01-partF.lean`](lean/2026-12-14-01-partF.lean)

**verified.**

876 declarations are in [`2026-12-14-01-partF.lean`](lean/2026-12-14-01-partF.lean).

### [`2026-12-14-01-Salvage.lean`](lean/2026-12-14-01-Salvage.lean)

**verified.**

656 declarations are in [`2026-12-14-01-Salvage.lean`](lean/2026-12-14-01-Salvage.lean).

### [`2026-12-14-01-salvage.r1.lean`](lean/2026-12-14-01-salvage.r1.lean)

**verified.**

189 declarations are in [`2026-12-14-01-salvage.r1.lean`](lean/2026-12-14-01-salvage.r1.lean).

### [`2026-12-14-01-sharpAPI.lean`](lean/unverified/2026-12-14-01-sharpAPI.lean)

**unverified (not standalone, imports `Check3.lean`) — fails.**

First error

> Unknown constant `Finset.sum_le_univ_sum_of_injective`

No named theorems or lemmas found.

### [`2026-12-14-01-stage10.lean`](lean/2026-12-14-01-stage10.lean)

**verified.**

648 declarations are in [`2026-12-14-01-stage10.lean`](lean/2026-12-14-01-stage10.lean).

### [`2026-12-14-01-stage2.lean`](lean/2026-12-14-01-stage2.lean)

**verified.**

239 declarations are in [`2026-12-14-01-stage2.lean`](lean/2026-12-14-01-stage2.lean).

### [`2026-12-14-01-stage3.lean`](lean/2026-12-14-01-stage3.lean)

**verified.**

313 declarations are in [`2026-12-14-01-stage3.lean`](lean/2026-12-14-01-stage3.lean).

### [`2026-12-14-01-stage4.lean`](lean/2026-12-14-01-stage4.lean)

**verified.**

383 declarations are in [`2026-12-14-01-stage4.lean`](lean/2026-12-14-01-stage4.lean).

### [`2026-12-14-01-stage5.lean`](lean/2026-12-14-01-stage5.lean)

**verified.**

474 declarations are in [`2026-12-14-01-stage5.lean`](lean/2026-12-14-01-stage5.lean).

### [`2026-12-14-01-stage6.lean`](lean/2026-12-14-01-stage6.lean)

**verified.**

532 declarations are in [`2026-12-14-01-stage6.lean`](lean/2026-12-14-01-stage6.lean).

### [`2026-12-14-01-stage7.lean`](lean/2026-12-14-01-stage7.lean)

**verified.**

610 declarations are in [`2026-12-14-01-stage7.lean`](lean/2026-12-14-01-stage7.lean).

### [`2026-12-14-01-stage8.lean`](lean/2026-12-14-01-stage8.lean)

**verified.**

631 declarations are in [`2026-12-14-01-stage8.lean`](lean/2026-12-14-01-stage8.lean).

### [`2026-12-14-01-stage9.lean`](lean/2026-12-14-01-stage9.lean)

**verified.**

638 declarations are in [`2026-12-14-01-stage9.lean`](lean/2026-12-14-01-stage9.lean).

### [`2026-12-14-01-startR2.lean`](lean/2026-12-14-01-startR2.lean)

**verified.**

656 declarations are in [`2026-12-14-01-startR2.lean`](lean/2026-12-14-01-startR2.lean).

## Beaten and unfiled work

- [`oeis-a274721.lean`](unfiled/oeis-a274721.lean) · unfiled · Partial work on A274721: a(n) is the least k such that A051903(k^2+1) = n. · `from_window`, `from_all` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
- [`e0aa992a94b8-oeis-a274721.lean`](unfiled/e0aa992a94b8-oeis-a274721.lean) · unfiled · Proof attempt for A274721: a(n) is the least k such that A051903(k^2+1) = n. · `type_of% @OMA.S_oeis_a274721.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
