# oeis-a239428

A239428: Number of ordered ways to write n = k + m with 0 < k <= m such that pi(2*k) - pi(k) and pi(2*m) - pi(m) are both prime, where pi(x

[Left to Solve](https://lefttosolve.com/p/oeis-a239428) · [OEIS A239428](https://oeis.org/A239428)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T05:33:10Z
- Time spent · 468 min
- Outcome · checkpoint → checkpoint → checkpoint → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 32/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T05:33:10Z · checkpoint · round 1 · closeness 18 · new-lemmas 342 · continue 1 · stall 0 · 119m
- 2026-12-14T07:32:43Z · checkpoint · round 2 · closeness 25 · new-lemmas 375 · continue 1 · stall 0 · 239m
- 2026-12-14T09:31:45Z · checkpoint · round 3 · closeness 32 · new-lemmas 578 · continue 1 · stall 0 · 358m
- 2026-12-14T11:22:11Z · released · 468m

**Lean files.** [`All2.lean`](lean/All2.lean), [`All3.lean`](lean/All3.lean), [`AvgCore.lean`](lean/AvgCore.lean), [`BigCert.lean`](lean/BigCert.lean), [`Bundle2.lean`](lean/unverified/Bundle2.lean), [`Bundle3.lean`](lean/Bundle3.lean), [`Core3.lean`](lean/Core3.lean), [`D1.lean`](lean/D1.lean), [`D10.lean`](lean/D10.lean), [`D100.lean`](lean/D100.lean), [`D101.lean`](lean/D101.lean), [`D102.lean`](lean/D102.lean), [`D103.lean`](lean/D103.lean), [`D104.lean`](lean/D104.lean), [`D105.lean`](lean/D105.lean), [`D106.lean`](lean/D106.lean), [`D107.lean`](lean/D107.lean), [`D108.lean`](lean/D108.lean), [`D109.lean`](lean/D109.lean), [`D11.lean`](lean/D11.lean), [`D110.lean`](lean/D110.lean), [`D111.lean`](lean/D111.lean), [`D112.lean`](lean/D112.lean), [`D113.lean`](lean/D113.lean), [`D114.lean`](lean/D114.lean), [`D115.lean`](lean/D115.lean), [`D116.lean`](lean/D116.lean), [`D117.lean`](lean/D117.lean), [`D118.lean`](lean/D118.lean), [`D119.lean`](lean/D119.lean), [`D12.lean`](lean/D12.lean), [`D120.lean`](lean/D120.lean), [`D121.lean`](lean/D121.lean), [`D122.lean`](lean/D122.lean), [`D123.lean`](lean/D123.lean), [`D124.lean`](lean/D124.lean), [`D125.lean`](lean/D125.lean), [`D126.lean`](lean/D126.lean), [`D127.lean`](lean/D127.lean), [`D128.lean`](lean/D128.lean), [`D129.lean`](lean/D129.lean), [`D13.lean`](lean/D13.lean), [`D130.lean`](lean/D130.lean), [`D131.lean`](lean/D131.lean), [`D14.lean`](lean/D14.lean), [`D15.lean`](lean/D15.lean), [`D16.lean`](lean/D16.lean), [`D17.lean`](lean/D17.lean), [`D18.lean`](lean/D18.lean), [`D19.lean`](lean/D19.lean), [`D2.lean`](lean/D2.lean), [`D20.lean`](lean/D20.lean), [`D21.lean`](lean/D21.lean), [`D22.lean`](lean/D22.lean), [`D23.lean`](lean/D23.lean), [`D24.lean`](lean/D24.lean), [`D25.lean`](lean/D25.lean), [`D26.lean`](lean/D26.lean), [`D27.lean`](lean/D27.lean), [`D28.lean`](lean/D28.lean), [`D29.lean`](lean/D29.lean), [`D3.lean`](lean/D3.lean), [`D30.lean`](lean/D30.lean), [`D31.lean`](lean/D31.lean), [`D32.lean`](lean/D32.lean), [`D33.lean`](lean/D33.lean), [`D34.lean`](lean/D34.lean), [`D35.lean`](lean/D35.lean), [`D36.lean`](lean/D36.lean), [`D37.lean`](lean/D37.lean), [`D38.lean`](lean/D38.lean), [`D39.lean`](lean/D39.lean), [`D4.lean`](lean/D4.lean), [`D40.lean`](lean/D40.lean), [`D41.lean`](lean/D41.lean), [`D42.lean`](lean/D42.lean), [`D43.lean`](lean/D43.lean), [`D44.lean`](lean/D44.lean), [`D45.lean`](lean/D45.lean), [`D46.lean`](lean/D46.lean), [`D47.lean`](lean/D47.lean), [`D48.lean`](lean/D48.lean), [`D49.lean`](lean/D49.lean), [`D5.lean`](lean/D5.lean), [`D50.lean`](lean/D50.lean), [`D51.lean`](lean/D51.lean), [`D52.lean`](lean/D52.lean), [`D53.lean`](lean/D53.lean), [`D54.lean`](lean/D54.lean), [`D55.lean`](lean/D55.lean), [`D56.lean`](lean/D56.lean), [`D57.lean`](lean/D57.lean), [`D58.lean`](lean/D58.lean), [`D59.lean`](lean/D59.lean), [`D6.lean`](lean/D6.lean), [`D60.lean`](lean/D60.lean), [`D61.lean`](lean/D61.lean), [`D62.lean`](lean/D62.lean), [`D63.lean`](lean/D63.lean), [`D64.lean`](lean/D64.lean), [`D65.lean`](lean/D65.lean), [`D66.lean`](lean/D66.lean), [`D67.lean`](lean/D67.lean), [`D68.lean`](lean/D68.lean), [`D69.lean`](lean/D69.lean), [`D7.lean`](lean/D7.lean), [`D70.lean`](lean/D70.lean), [`D71.lean`](lean/D71.lean), [`D72.lean`](lean/D72.lean), [`D73.lean`](lean/D73.lean), [`D74.lean`](lean/D74.lean), [`D75.lean`](lean/D75.lean), [`D76.lean`](lean/D76.lean), [`D77.lean`](lean/D77.lean), [`D78.lean`](lean/D78.lean), [`D79.lean`](lean/D79.lean), [`D8.lean`](lean/D8.lean), [`D80.lean`](lean/D80.lean), [`D81.lean`](lean/D81.lean), [`D82.lean`](lean/D82.lean), [`D83.lean`](lean/unverified/D83.lean), [`D84.lean`](lean/D84.lean), [`D85.lean`](lean/D85.lean), [`D86.lean`](lean/D86.lean), [`D87.lean`](lean/D87.lean), [`D88.lean`](lean/D88.lean), [`D89.lean`](lean/D89.lean), [`D9.lean`](lean/D9.lean), [`D90.lean`](lean/D90.lean), [`D91.lean`](lean/D91.lean), [`D92.lean`](lean/D92.lean), [`D93.lean`](lean/D93.lean), [`D94.lean`](lean/D94.lean), [`D95.lean`](lean/D95.lean), [`D96.lean`](lean/D96.lean), [`D97.lean`](lean/D97.lean), [`D98.lean`](lean/D98.lean), [`D99.lean`](lean/D99.lean), [`Edges2.lean`](lean/unverified/Edges2.lean), [`Everything.lean`](lean/unverified/Everything.lean), [`Final3.lean`](lean/Final3.lean), [`Finish2.lean`](lean/Finish2.lean), [`FiniteCore.lean`](lean/FiniteCore.lean), [`General.lean`](lean/General.lean), [`J1.lean`](lean/J1.lean), [`J10.lean`](lean/J10.lean), [`J100.lean`](lean/J100.lean), [`J101.lean`](lean/J101.lean), [`J102.lean`](lean/J102.lean), [`J103.lean`](lean/J103.lean), [`J104.lean`](lean/J104.lean), [`J105.lean`](lean/J105.lean), [`J106.lean`](lean/J106.lean), [`J107.lean`](lean/J107.lean), [`J108.lean`](lean/J108.lean), [`J109.lean`](lean/J109.lean), [`J11.lean`](lean/J11.lean), [`J110.lean`](lean/J110.lean), [`J111.lean`](lean/J111.lean), [`J112.lean`](lean/J112.lean), [`J113.lean`](lean/J113.lean), [`J114.lean`](lean/J114.lean), [`J115.lean`](lean/J115.lean), [`J116.lean`](lean/J116.lean), [`J117.lean`](lean/J117.lean), [`J118.lean`](lean/J118.lean), [`J119.lean`](lean/J119.lean), [`J12.lean`](lean/J12.lean), [`J120.lean`](lean/J120.lean), [`J121.lean`](lean/J121.lean), [`J122.lean`](lean/J122.lean), [`J123.lean`](lean/J123.lean), [`J124.lean`](lean/J124.lean), [`J125.lean`](lean/J125.lean), [`J126.lean`](lean/J126.lean), [`J127.lean`](lean/J127.lean), [`J128.lean`](lean/J128.lean), [`J129.lean`](lean/J129.lean), [`J13.lean`](lean/J13.lean), [`J130.lean`](lean/J130.lean), [`J131.lean`](lean/J131.lean), [`J132.lean`](lean/J132.lean), [`J133.lean`](lean/J133.lean), [`J134.lean`](lean/J134.lean), [`J135.lean`](lean/J135.lean), [`J14.lean`](lean/J14.lean), [`J15.lean`](lean/J15.lean), [`J16.lean`](lean/J16.lean), [`J17.lean`](lean/J17.lean), [`J18.lean`](lean/J18.lean), [`J19.lean`](lean/J19.lean), [`J2.lean`](lean/J2.lean), [`J20.lean`](lean/J20.lean), [`J21.lean`](lean/J21.lean), [`J22.lean`](lean/J22.lean), [`J23.lean`](lean/J23.lean), [`J24.lean`](lean/J24.lean), [`J25.lean`](lean/J25.lean), [`J26.lean`](lean/J26.lean), [`J27.lean`](lean/J27.lean), [`J28.lean`](lean/J28.lean), [`J29.lean`](lean/J29.lean), [`J3.lean`](lean/J3.lean), [`J30.lean`](lean/J30.lean), [`J31.lean`](lean/J31.lean), [`J32.lean`](lean/J32.lean), [`J33.lean`](lean/J33.lean), [`J34.lean`](lean/J34.lean), [`J35.lean`](lean/J35.lean), [`J36.lean`](lean/J36.lean), [`J37.lean`](lean/J37.lean), [`J38.lean`](lean/J38.lean), [`J39.lean`](lean/J39.lean), [`J4.lean`](lean/J4.lean), [`J40.lean`](lean/J40.lean), [`J41.lean`](lean/J41.lean), [`J42.lean`](lean/J42.lean), [`J43.lean`](lean/J43.lean), [`J44.lean`](lean/J44.lean), [`J45.lean`](lean/J45.lean), [`J46.lean`](lean/J46.lean), [`J47.lean`](lean/J47.lean), [`J48.lean`](lean/J48.lean), [`J49.lean`](lean/J49.lean), [`J5.lean`](lean/J5.lean), [`J50.lean`](lean/J50.lean), [`J51.lean`](lean/J51.lean), [`J52.lean`](lean/J52.lean), [`J53.lean`](lean/J53.lean), [`J54.lean`](lean/J54.lean), [`J55.lean`](lean/J55.lean), [`J56.lean`](lean/J56.lean), [`J57.lean`](lean/J57.lean), [`J58.lean`](lean/J58.lean), [`J59.lean`](lean/J59.lean), [`J6.lean`](lean/J6.lean), [`J60.lean`](lean/J60.lean), [`J61.lean`](lean/J61.lean), [`J62.lean`](lean/J62.lean), [`J63.lean`](lean/J63.lean), [`J64.lean`](lean/J64.lean), [`J65.lean`](lean/J65.lean), [`J66.lean`](lean/J66.lean), [`J67.lean`](lean/J67.lean), [`J68.lean`](lean/J68.lean), [`J69.lean`](lean/J69.lean), [`J7.lean`](lean/J7.lean), [`J70.lean`](lean/J70.lean), [`J71.lean`](lean/J71.lean), [`J72.lean`](lean/J72.lean), [`J73.lean`](lean/J73.lean), [`J74.lean`](lean/J74.lean), [`J75.lean`](lean/J75.lean), [`J76.lean`](lean/J76.lean), [`J77.lean`](lean/J77.lean), [`J78.lean`](lean/J78.lean), [`J79.lean`](lean/J79.lean), [`J8.lean`](lean/J8.lean), [`J80.lean`](lean/J80.lean), [`J81.lean`](lean/J81.lean), [`J82.lean`](lean/J82.lean), [`J83.lean`](lean/J83.lean), [`J84.lean`](lean/J84.lean), [`J85.lean`](lean/J85.lean), [`J86.lean`](lean/J86.lean), [`J87.lean`](lean/J87.lean), [`J88.lean`](lean/J88.lean), [`J89.lean`](lean/J89.lean), [`J9.lean`](lean/J9.lean), [`J90.lean`](lean/J90.lean), [`J91.lean`](lean/J91.lean), [`J92.lean`](lean/J92.lean), [`J93.lean`](lean/J93.lean), [`J94.lean`](lean/J94.lean), [`J95.lean`](lean/J95.lean), [`J96.lean`](lean/J96.lean), [`J97.lean`](lean/J97.lean), [`J98.lean`](lean/J98.lean), [`J99.lean`](lean/J99.lean), [`K1.lean`](lean/K1.lean), [`K2.lean`](lean/K2.lean), [`K3.lean`](lean/K3.lean), [`K4.lean`](lean/K4.lean), [`K5.lean`](lean/K5.lean), [`K6.lean`](lean/K6.lean), [`K7.lean`](lean/K7.lean), [`K8.lean`](lean/K8.lean), [`Kend.lean`](lean/Kend.lean), [`Lag.lean`](lean/unverified/Lag.lean), [`Local1.lean`](lean/Local1.lean), [`Local10.lean`](lean/Local10.lean), [`Local11.lean`](lean/Local11.lean), [`Local12.lean`](lean/Local12.lean), [`Local13.lean`](lean/Local13.lean), [`Local14.lean`](lean/Local14.lean), [`Local15.lean`](lean/Local15.lean), [`Local16.lean`](lean/Local16.lean), [`Local17.lean`](lean/Local17.lean), [`Local18.lean`](lean/Local18.lean), [`Local19.lean`](lean/Local19.lean), [`Local2.lean`](lean/Local2.lean), [`Local20.lean`](lean/unverified/Local20.lean), [`Local21.lean`](lean/unverified/Local21.lean), [`Local22.lean`](lean/unverified/Local22.lean), [`Local23.lean`](lean/unverified/Local23.lean), [`Local3.lean`](lean/Local3.lean), [`Local4.lean`](lean/Local4.lean), [`Local5.lean`](lean/Local5.lean), [`Local6.lean`](lean/Local6.lean), [`Local7.lean`](lean/Local7.lean), [`Local8.lean`](lean/Local8.lean), [`Local9.lean`](lean/Local9.lean), [`LocalCore.lean`](lean/LocalCore.lean), [`Mid4.lean`](lean/unverified/Mid4.lean), [`Million.lean`](lean/Million.lean), [`Pnt.lean`](lean/Pnt.lean), [`Pointwise.lean`](lean/unverified/Pointwise.lean), [`Pop.lean`](lean/Pop.lean), [`Pre109.lean`](lean/Pre109.lean), [`Prefix3.lean`](lean/Prefix3.lean), [`Prefix4.lean`](lean/unverified/Prefix4.lean), [`R1.lean`](lean/unverified/R1.lean), [`R10.lean`](lean/unverified/R10.lean), [`R100.lean`](lean/unverified/R100.lean), [`R101.lean`](lean/unverified/R101.lean), [`R102.lean`](lean/unverified/R102.lean), [`R103.lean`](lean/unverified/R103.lean), [`R104.lean`](lean/unverified/R104.lean), [`R105.lean`](lean/unverified/R105.lean), [`R106.lean`](lean/unverified/R106.lean), [`R107.lean`](lean/unverified/R107.lean), [`R108.lean`](lean/unverified/R108.lean), [`R109.lean`](lean/R109.lean), [`R11.lean`](lean/unverified/R11.lean), [`R110.lean`](lean/R110.lean), [`R111.lean`](lean/R111.lean), [`R112.lean`](lean/R112.lean), [`R113.lean`](lean/unverified/R113.lean), [`R114.lean`](lean/unverified/R114.lean), [`R12.lean`](lean/unverified/R12.lean), [`R13.lean`](lean/unverified/R13.lean), [`R14.lean`](lean/unverified/R14.lean), [`R15.lean`](lean/unverified/R15.lean), [`R16.lean`](lean/unverified/R16.lean), [`R17.lean`](lean/unverified/R17.lean), [`R18.lean`](lean/unverified/R18.lean), [`R19.lean`](lean/unverified/R19.lean), [`R2.lean`](lean/unverified/R2.lean), [`R20.lean`](lean/unverified/R20.lean), [`R21.lean`](lean/unverified/R21.lean), [`R22.lean`](lean/unverified/R22.lean), [`R23.lean`](lean/unverified/R23.lean), [`R24.lean`](lean/unverified/R24.lean), [`R25.lean`](lean/unverified/R25.lean), [`R26.lean`](lean/unverified/R26.lean), [`R27.lean`](lean/unverified/R27.lean), [`R28.lean`](lean/unverified/R28.lean), [`R29.lean`](lean/unverified/R29.lean), [`R3.lean`](lean/unverified/R3.lean), [`R30.lean`](lean/unverified/R30.lean), [`R31.lean`](lean/unverified/R31.lean), [`R32.lean`](lean/unverified/R32.lean), [`R33.lean`](lean/unverified/R33.lean), [`R34.lean`](lean/unverified/R34.lean), [`R35.lean`](lean/unverified/R35.lean), [`R36.lean`](lean/unverified/R36.lean), [`R37.lean`](lean/unverified/R37.lean), [`R38.lean`](lean/unverified/R38.lean), [`R39.lean`](lean/unverified/R39.lean), [`R4.lean`](lean/unverified/R4.lean), [`R40.lean`](lean/unverified/R40.lean), [`R41.lean`](lean/unverified/R41.lean), [`R42.lean`](lean/unverified/R42.lean), [`R43.lean`](lean/unverified/R43.lean), [`R44.lean`](lean/unverified/R44.lean), [`R45.lean`](lean/unverified/R45.lean), [`R46.lean`](lean/unverified/R46.lean), [`R47.lean`](lean/unverified/R47.lean), [`R48.lean`](lean/unverified/R48.lean), [`R49.lean`](lean/unverified/R49.lean), [`R5.lean`](lean/unverified/R5.lean), [`R50.lean`](lean/unverified/R50.lean), [`R51.lean`](lean/unverified/R51.lean), [`R52.lean`](lean/unverified/R52.lean), [`R53.lean`](lean/unverified/R53.lean), [`R54.lean`](lean/unverified/R54.lean), [`R55.lean`](lean/unverified/R55.lean), [`R56.lean`](lean/unverified/R56.lean), [`R57.lean`](lean/unverified/R57.lean), [`R58.lean`](lean/unverified/R58.lean), [`R59.lean`](lean/unverified/R59.lean), [`R6.lean`](lean/unverified/R6.lean), [`R60.lean`](lean/unverified/R60.lean), [`R61.lean`](lean/unverified/R61.lean), [`R62.lean`](lean/unverified/R62.lean), [`R63.lean`](lean/unverified/R63.lean), [`R64.lean`](lean/unverified/R64.lean), [`R65.lean`](lean/unverified/R65.lean), [`R66.lean`](lean/unverified/R66.lean), [`R67.lean`](lean/unverified/R67.lean), [`R68.lean`](lean/unverified/R68.lean), [`R69.lean`](lean/unverified/R69.lean), [`R7.lean`](lean/unverified/R7.lean), [`R70.lean`](lean/unverified/R70.lean), [`R71.lean`](lean/unverified/R71.lean), [`R72.lean`](lean/unverified/R72.lean), [`R73.lean`](lean/unverified/R73.lean), [`R74.lean`](lean/unverified/R74.lean), [`R75.lean`](lean/unverified/R75.lean), [`R76.lean`](lean/unverified/R76.lean), [`R77.lean`](lean/unverified/R77.lean), [`R78.lean`](lean/unverified/R78.lean), [`R79.lean`](lean/unverified/R79.lean), [`R8.lean`](lean/unverified/R8.lean), [`R80.lean`](lean/unverified/R80.lean), [`R81.lean`](lean/unverified/R81.lean), [`R82.lean`](lean/unverified/R82.lean), [`R83.lean`](lean/unverified/R83.lean), [`R84.lean`](lean/unverified/R84.lean), [`R85.lean`](lean/unverified/R85.lean), [`R86.lean`](lean/unverified/R86.lean), [`R87.lean`](lean/unverified/R87.lean), [`R88.lean`](lean/unverified/R88.lean), [`R89.lean`](lean/unverified/R89.lean), [`R9.lean`](lean/unverified/R9.lean), [`R90.lean`](lean/unverified/R90.lean), [`R91.lean`](lean/unverified/R91.lean), [`R92.lean`](lean/unverified/R92.lean), [`R93.lean`](lean/unverified/R93.lean), [`R94.lean`](lean/unverified/R94.lean), [`R95.lean`](lean/unverified/R95.lean), [`R96.lean`](lean/unverified/R96.lean), [`R97.lean`](lean/unverified/R97.lean), [`R98.lean`](lean/unverified/R98.lean), [`R99.lean`](lean/unverified/R99.lean), [`Resume3.lean`](lean/Resume3.lean), [`Round2part.lean`](lean/unverified/Round2part.lean), [`Round3part.lean`](lean/unverified/Round3part.lean), [`Scanning.lean`](lean/Scanning.lean), [`ShortCore.lean`](lean/ShortCore.lean), [`T87.lean`](lean/T87.lean), [`Tail.lean`](lean/unverified/Tail.lean), [`Tail3.lean`](lean/unverified/Tail3.lean), [`Tent.lean`](lean/unverified/Tent.lean), [`Trial4.lean`](lean/Trial4.lean), [`Try87.lean`](lean/unverified/Try87.lean), [`Try872.lean`](lean/unverified/Try872.lean), [`Try873.lean`](lean/Try873.lean), [`Verified3.lean`](lean/unverified/Verified3.lean), [`Verify2.lean`](lean/Verify2.lean), [`X1.lean`](lean/X1.lean), [`X2.lean`](lean/X2.lean), [`X3.lean`](lean/X3.lean), [`X4.lean`](lean/X4.lean), [`avg.lean`](lean/unverified/avg.lean), [`avgtotal.lean`](lean/unverified/avgtotal.lean), [`avgtotalcheck.lean`](lean/avgtotalcheck.lean), [`base.lean`](lean/base.lean), [`basisAll.lean`](lean/unverified/basisAll.lean), [`bench.lean`](lean/unverified/bench.lean), [`bench2.lean`](lean/unverified/bench2.lean), [`bench2check.lean`](lean/bench2check.lean), [`bench3.lean`](lean/unverified/bench3.lean), [`bench3check.lean`](lean/bench3check.lean), [`bench4.lean`](lean/unverified/bench4.lean), [`bench4check.lean`](lean/bench4check.lean), [`benchbits.lean`](lean/unverified/benchbits.lean), [`benchbitscheck.lean`](lean/benchbitscheck.lean), [`benchcheck.lean`](lean/benchcheck.lean), [`bitcount.lean`](lean/unverified/bitcount.lean), [`bits.lean`](lean/unverified/bits.lean), [`bitscheck.lean`](lean/bitscheck.lean), [`ch.lean`](lean/unverified/ch.lean), [`ch3.lean`](lean/ch3.lean), [`core.lean`](lean/unverified/core.lean), [`countlem.lean`](lean/unverified/countlem.lean), [`edge.lean`](lean/unverified/edge.lean), [`edgeall.lean`](lean/unverified/edgeall.lean), [`edgeallcheck.lean`](lean/edgeallcheck.lean), [`finalhelp.lean`](lean/unverified/finalhelp.lean), [`finite.lean`](lean/unverified/finite.lean), [`gap.lean`](lean/unverified/gap.lean), [`gapcheck.lean`](lean/gapcheck.lean), [`hue.lean`](lean/unverified/hue.lean), [`huecheck.lean`](lean/huecheck.lean), [`lagAll.lean`](lean/unverified/lagAll.lean), [`leading.lean`](lean/leading.lean), [`levelbench.lean`](lean/levelbench.lean), [`local1.lean`](lean/unverified/local1.lean), [`local10.lean`](lean/unverified/local10.lean), [`local11.lean`](lean/unverified/local11.lean), [`local12.lean`](lean/unverified/local12.lean), [`local13.lean`](lean/unverified/local13.lean), [`local14.lean`](lean/unverified/local14.lean), [`local15.lean`](lean/unverified/local15.lean), [`local16.lean`](lean/unverified/local16.lean), [`local17.lean`](lean/unverified/local17.lean), [`local18.lean`](lean/unverified/local18.lean), [`local2.lean`](lean/unverified/local2.lean), [`local3.lean`](lean/unverified/local3.lean), [`local4.lean`](lean/unverified/local4.lean), [`local5.lean`](lean/unverified/local5.lean), [`local6.lean`](lean/unverified/local6.lean), [`local7.lean`](lean/unverified/local7.lean), [`local8.lean`](lean/unverified/local8.lean), [`local9.lean`](lean/unverified/local9.lean), [`loghelp.lean`](lean/unverified/loghelp.lean), [`mass.lean`](lean/unverified/mass.lean), [`mod2help.lean`](lean/unverified/mod2help.lean), [`modcheck.lean`](lean/modcheck.lean), [`modhelp.lean`](lean/unverified/modhelp.lean), [`moduli.lean`](lean/unverified/moduli.lean), [`morehelp.lean`](lean/unverified/morehelp.lean), [`original.lean`](lean/unverified/original.lean), [`parity.lean`](lean/unverified/parity.lean), [`parityall.lean`](lean/unverified/parityall.lean), [`parityallcheck.lean`](lean/parityallcheck.lean), [`pointwise.lean`](lean/unverified/pointwise.lean), [`popbench.lean`](lean/popbench.lean), [`popcert.lean`](lean/unverified/popcert.lean), [`proof.r1.lean`](lean/unverified/proof.r1.lean), [`proof.r2.lean`](lean/unverified/proof.r2.lean), [`proof.r3.lean`](lean/unverified/proof.r3.lean), [`proofpart.lean`](lean/proofpart.lean), [`query.lean`](lean/unverified/query.lean), [`querycheck.lean`](lean/unverified/querycheck.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`salvage.r1.lean`](lean/salvage.r1.lean), [`salvage.r2.lean`](lean/salvage.r2.lean), [`salvage.r3.lean`](lean/unverified/salvage.r3.lean), [`sb.lean`](lean/unverified/sb.lean), [`scale.lean`](lean/unverified/scale.lean), [`scalecheck.lean`](lean/scalecheck.lean), [`segbench.lean`](lean/segbench.lean), [`segcert.lean`](lean/unverified/segcert.lean), [`segdef.lean`](lean/unverified/segdef.lean), [`segend.lean`](lean/unverified/segend.lean), [`segment.lean`](lean/segment.lean), [`segproof.lean`](lean/unverified/segproof.lean), [`sharp.lean`](lean/unverified/sharp.lean), [`sharpcheck.lean`](lean/sharpcheck.lean), [`sharptotal.lean`](lean/unverified/sharptotal.lean), [`sharptotalcheck.lean`](lean/sharptotalcheck.lean), [`short.lean`](lean/unverified/short.lean), [`shortcheck.lean`](lean/shortcheck.lean), [`sizes.lean`](lean/unverified/sizes.lean), [`sizescheck.lean`](lean/sizescheck.lean), [`tailseg.lean`](lean/unverified/tailseg.lean), [`telesc.lean`](lean/telesc.lean), [`tentAll.lean`](lean/unverified/tentAll.lean), [`test.lean`](lean/unverified/test.lean), [`testcheck.lean`](lean/testcheck.lean), [`timepack.lean`](lean/timepack.lean), [`whole.lean`](lean/unverified/whole.lean), [`wholecheck.lean`](lean/wholecheck.lean)

## Lemma index

### [`All2.lean`](lean/All2.lean)

**verified (not standalone, imports `Finish2.lean`).**

No named theorems or lemmas found.

### [`All3.lean`](lean/All3.lean)

**verified (not standalone, imports `Final3.lean`).**

No named theorems or lemmas found.

### [`AvgCore.lean`](lean/AvgCore.lean)

**verified.**

- `A239428.initial` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.initial (i : Fin 53) : (9 < ↑i → 0 < OMA.S_oeis_a239428.a ↑i) ∧ (a ↑i = 1 ↔ ↑i ∈ [8, 10, 11, 26, 33, 50, 52])
```

- `A239428.reduction` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.reduction :
  ((∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
      ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])) ↔
    ∀ (n : ℕ), 53 ≤ n → 1 < OMA.S_oeis_a239428.a n
```

- `A239428.step` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.step (k : ℕ) : intervalCount (k + 1) ≤ intervalCount k + 1
```

- `A239428.cross` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.cross {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p) (ht : p ≤ intervalCount t) :
  ∃ k ∈ Finset.Ioc b t, intervalCount k = p
```

- `A239428.levels` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.levels {b t u : ℕ} (hbt : b ≤ t) (htu : t ≤ u) :
  (intervalCount t).primeCounting ≤ (intervalCount b).primeCounting + (A239428.good b u).card
```

- `A239428.pi_lower` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pi_lower {x m : ℕ} (hx : x ≤ 2 ^ m) : x ≤ m * x.primeCounting + m + 1
```

- `A239428.pi_upper` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pi_upper (x j : ℕ) : 2 * j * x.primeCounting ≤ 2 * j * 2 ^ j + 4 * x
```

- `A239428.dyadic_step` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_step (x : ℕ) : (2 * x).primeCounting = x.primeCounting + intervalCount x
```

- `A239428.four_steps` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.four_steps (x : ℕ) : ∃ t ∈ Finset.Icc x (8 * x), (16 * x).primeCounting ≤ x.primeCounting + 4 * intervalCount t
```

- `A239428.error_small` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.error_small {j : ℕ} (hj : 16 ≤ j) : 32 * (2 * j) ^ 2 ≤ 2 ^ j
```

- `A239428.error_bound` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.error_bound {m T : ℕ} (hm : 32 ≤ m) (hT : 32 * m ^ 2 ≤ T) :
  (4 * m ^ 2 + 17 * m) * T + 4 * m ^ 2 + 5 * m + 1 ≤ 8 * m ^ 2 * T
```

- `A239428.dyadic_mass` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_mass {j b : ℕ} (hj : 16 ≤ j) (hb : 512 * b = 2 ^ (2 * j)) :
  512 * b ≤ 16 * (2 * j) ^ 2 * (A239428.good b (256 * b)).card
```

- `A239428.mem_reps_of_sum` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_reps_of_sum {b u n x y : ℕ} (hx : x ∈ A239428.good b u) (hy : y ∈ A239428.good b u) (hn : x + y = n)
  (hxy : x ≤ y) : x ∈ A239428.reps n
```

- `A239428.fiber_le` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.fiber_le (b u n : ℕ) : {z ∈ A239428.good b u ×ˢ A239428.good b u | z.1 + z.2 = n}.card ≤ 2 * a n
```

- `A239428.sum_lower` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.sum_lower (b u : ℕ) : (A239428.good b u).card ^ 2 ≤ ∑ n ∈ Finset.Ioc (2 * b) (2 * u), 2 * a n
```

- `A239428.fiber_size` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.fiber_size (b u n : ℕ) : (A239428.pairs b u n).card ≤ (A239428.good b u).card
```

- `A239428.many_sums` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.many_sums {b u C : ℕ} (hc : 0 < C) (hu : 0 < u) (hs : 2 * u ≤ C * (A239428.good b u).card) :
  2 * u ≤ 2 * C * {n ∈ Finset.Ioc (2 * b) (2 * u) | 2 * u ≤ 4 * C ^ 2 * a n}.card
```

- `A239428.dyadic_many` · line 324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_many {j : ℕ} (hj : 16 ≤ j) :
  2 ^ (2 * j) ≤
    32 * (2 * j) ^ 2 * {n ∈ Finset.Ioc (2 ^ (2 * j - 8)) (2 ^ (2 * j)) | 2 ^ (2 * j) ≤ 1024 * (2 * j) ^ 4 * a n}.card
```

- `A239428.exp_growth` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.exp_growth {j : ℕ} (hj : 17 ≤ j) : 32 * (2 * j) ^ 2 * (j - 15) ≤ 2 ^ j
```

- `A239428.frequent_large` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.frequent_large {j : ℕ} (hj : 17 ≤ j) :
  2 ^ (2 * j) ≤ 32 * (2 * j) ^ 2 * {n ∈ Finset.Ioc (2 ^ (2 * j - 8)) (2 ^ (2 * j)) | (j - 15) ^ 2 ≤ a n}.card
```

- `A239428.unbounded` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.unbounded (B M : ℕ) : ∃ n, B < n ∧ M < a n
```

- `A239428.pos_of_good` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pos_of_good {k : ℕ} (hk : Nat.Prime (intervalCount k)) : 0 < k
```

- `A239428.mem_ordered` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_ordered {n k : ℕ} : k ∈ A239428.ordered n ↔ Nat.Prime (intervalCount k) ∧ Nat.Prime (intervalCount (n - k))
```

- `A239428.swap` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.swap {n k : ℕ} (hk : k ∈ A239428.ordered n) : n - k ∈ A239428.ordered n
```

- `A239428.small_mem` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.small_mem {n k : ℕ} (hk : k ∈ A239428.ordered n) : min k (n - k) ∈ A239428.reps n
```

- `A239428.collapse` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.collapse {n x z : ℕ} (ha : a n ≤ 1) (hx : x ∈ A239428.ordered n) (hz : z ∈ A239428.ordered n) :
  x = z ∨ x + z = n
```

- `A239428.ordered_small` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.ordered_small {n : ℕ} (ha : a n ≤ 1) : (A239428.ordered n).card ≤ 2
```

- `A239428.ordered_large` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.ordered_large {n : ℕ} (ha : 1 < a n) : 2 < (A239428.ordered n).card
```

- `A239428.balance` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.balance (n : ℕ) :
  (A239428.ordered (n + 1)).card + (A239428.lost n).card = (A239428.ordered n).card + (A239428.gained n).card
```

- `A239428.last_bad` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.last_bad {k : ℕ} (ha : a k ≤ 1) :
  ∃ n ≥ k,
    a n ≤ 1 ∧
      1 < a (n + 1) ∧
        (A239428.lost n).card < (A239428.gained n).card ∧
          (A239428.lost n).card ≤ 2 ∧ ∀ x ∈ A239428.lost n, ∀ z ∈ A239428.lost n, x ≠ z → x + z = n
```

- `A239428.of_boundary` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.of_boundary
  (h :
    ∀ n ≥ 53,
      (A239428.lost n).card < (A239428.gained n).card → ∃ x ∈ A239428.lost n, ∃ z ∈ A239428.lost n, x ≠ z ∧ x + z ≠ n) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

- `A239428.mem_lost` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_lost {n x : ℕ} :
  x ∈ A239428.lost n ↔
    x < n ∧ Nat.Prime (intervalCount x) ∧ Nat.Prime (intervalCount (n - x)) ∧ ¬Nat.Prime (intervalCount (n - x + 1))
```

- `A239428.mem_gained` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_gained {n x : ℕ} :
  x ∈ A239428.gained n ↔
    x < n ∧ Nat.Prime (intervalCount x) ∧ ¬Nat.Prime (intervalCount (n - x)) ∧ Nat.Prime (intervalCount (n - x + 1))
```

- `A239428.step_eq` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.step_eq (y : ℕ) (hy : 0 < y) :
  (intervalCount (y + 1) + if Nat.Prime (y + 1) then 1 else 0) =
    intervalCount y + if Nat.Prime (2 * y + 1) then 1 else 0
```

- `A239428.boundary_primes` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.boundary_primes {n x : ℕ} (hx : x ∈ A239428.lost n ∪ A239428.gained n) :
  x < n ∧ Nat.Prime (intervalCount x) ∧ (Nat.Prime (n - x + 1) ↔ ¬Nat.Prime (2 * (n - x) + 1)) ∧ (n - x) % 6 ≠ 1
```

- `A239428.interval_unbounded` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.interval_unbounded (p : ℕ) : ∃ t, p ≤ intervalCount t
```

- `A239428.interval_le_add` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.interval_le_add (i k : ℕ) : intervalCount (i + k) ≤ intervalCount i + k
```

- `A239428.first_hit` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.first_hit (p : ℕ) : ∃ t ≥ p, intervalCount t = p ∧ ∀ i < t, intervalCount i < p
```

- `A239428.long_gaps` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.long_gaps (K : ℕ) : ∃ t > K, ∀ i ≤ K, ¬Nat.Prime (intervalCount (t - i))
```

- `A239428.Sharp.L_expand` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sharp.L_expand {n x : ℕ} (hx : x ≤ n) :
  A239428.Sharp.L x = ∑ d ∈ Finset.Ioc 0 n, ↑(x / d) * ArithmeticFunction.vonMangoldt d
```

48 more declarations are in [`AvgCore.lean`](lean/AvgCore.lean).

### [`BigCert.lean`](lean/BigCert.lean)

**verified (not standalone, imports `Scanning.lean`).**

- `A239428.Seg.cert50001` · line 33 · verified · axioms `propext`

```lean
A239428.Seg.cert50001 : A239428.Seg.correct 50001 4459 8013 = true
```

- `A239428.Seg.cert95001` · line 34 · verified · axioms `propext`

```lean
A239428.Seg.cert95001 : A239428.Seg.correct 95001 8013 11423 = true
```

- `A239428.Seg.cert140001` · line 35 · verified · axioms `propext`

```lean
A239428.Seg.cert140001 : A239428.Seg.correct 140001 11423 14777 = true
```

- `A239428.Seg.cert185001` · line 36 · verified · axioms `propext`

```lean
A239428.Seg.cert185001 : A239428.Seg.correct 185001 14777 18021 = true
```

- `A239428.Seg.cert230001` · line 37 · verified · axioms `propext`

```lean
A239428.Seg.cert230001 : A239428.Seg.correct 230001 18021 21284 = true
```

- `A239428.Seg.cert275001` · line 38 · verified · axioms `propext`

```lean
A239428.Seg.cert275001 : A239428.Seg.correct 275001 21284 24466 = true
```

- `A239428.Seg.cert320001` · line 39 · verified · axioms `propext`

```lean
A239428.Seg.cert320001 : A239428.Seg.correct 320001 24466 27648 = true
```

- `A239428.Seg.cert365001` · line 40 · verified · axioms `propext`

```lean
A239428.Seg.cert365001 : A239428.Seg.correct 365001 27648 30802 = true
```

- `A239428.Seg.cert410001` · line 41 · verified · axioms `propext`

```lean
A239428.Seg.cert410001 : A239428.Seg.correct 410001 30802 33943 = true
```

- `A239428.Seg.cert455001` · line 42 · verified · axioms `propext`

```lean
A239428.Seg.cert455001 : A239428.Seg.correct 455001 33943 36960 = true
```

- `A239428.Seg.cert500001` · line 43 · verified · axioms `propext`

```lean
A239428.Seg.cert500001 : A239428.Seg.correct 500001 36960 40027 = true
```

- `A239428.Seg.cert545001` · line 44 · verified · axioms `propext`

```lean
A239428.Seg.cert545001 : A239428.Seg.correct 545001 40027 43139 = true
```

- `A239428.Seg.cert590001` · line 45 · verified · axioms `propext`

```lean
A239428.Seg.cert590001 : A239428.Seg.correct 590001 43139 46183 = true
```

- `A239428.Seg.cert635001` · line 46 · verified · axioms `propext`

```lean
A239428.Seg.cert635001 : A239428.Seg.correct 635001 46183 49195 = true
```

- `A239428.Seg.cert680001` · line 47 · verified · axioms `propext`

```lean
A239428.Seg.cert680001 : A239428.Seg.correct 680001 49195 52212 = true
```

- `A239428.Seg.cert725001` · line 48 · verified · axioms `propext`

```lean
A239428.Seg.cert725001 : A239428.Seg.correct 725001 52212 55232 = true
```

- `A239428.Seg.cert770001` · line 49 · verified · axioms `propext`

```lean
A239428.Seg.cert770001 : A239428.Seg.correct 770001 55232 58198 = true
```

- `A239428.Seg.cert815001` · line 50 · verified · axioms `propext`

```lean
A239428.Seg.cert815001 : A239428.Seg.correct 815001 58198 61180 = true
```

- `A239428.Seg.cert860001` · line 51 · verified · axioms `propext`

```lean
A239428.Seg.cert860001 : A239428.Seg.correct 860001 61180 64142 = true
```

- `A239428.Seg.cert905001` · line 52 · verified · axioms `propext`

```lean
A239428.Seg.cert905001 : A239428.Seg.correct 905001 64142 67122 = true
```

- `A239428.Seg.cert950001` · line 53 · verified · axioms `propext`

```lean
A239428.Seg.cert950001 : A239428.Seg.correct 950001 67122 70081 = true
```

### [`Bundle2.lean`](lean/unverified/Bundle2.lean)

**unverified (not standalone, imports `Tent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tent'

- `unit_pos` · line 12 · unverified · axioms unavailable

```lean
theorem unit_pos {p : ℕ} (hp : p.Prime) : 0 < unitFactor p
```

- `base_pos` · line 15 · unverified · axioms unavailable

```lean
theorem base_pos (K : ℕ) : 0 < base K
```

- `base_sq` · line 17 · unverified · axioms unavailable

```lean
theorem base_sq (K : ℕ) : base K ^ 2 = factor K
```

- `base_lower` · line 20 · unverified · axioms unavailable

```lean
theorem base_lower {K : ℕ} (hk : 8 ≤ K) :
    base 8 ≤ 4 * (1+10*log K) * base K
```

- `v3_bounds` · line 31 · unverified · axioms unavailable

```lean
theorem v3_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v3 p ∧ v3 p ≤ 1
```

- `euler3` · line 38 · unverified · axioms unavailable

```lean
theorem euler3 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v3 p) * unitFactor p ^ 3
```

- `removed_from_weight` · line 45 · unverified · axioms unavailable

```lean
theorem removed_from_weight {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime)
    (hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2) :
    1/2 ≤ ∏ p ∈ D, unitFactor p
```

- `removed` · line 59 · unverified · axioms unavailable

```lean
theorem removed {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K)
    (hc : 8*(primes K Y \ P).card ≤ K) :
    1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p
```

- `base_log` · line 85 · unverified · axioms unavailable

```lean
theorem base_log (Y : ℕ) (hy : 1 ≤ Y) :
    base Y * log Y ≤ 1
```

- `euler_retained` · line 92 · unverified · axioms unavailable

```lean
theorem euler_retained {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hc : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 8 * ∏ p ∈ P, (1+v3 p)
```

- `retained3` · line 122 · unverified · axioms unavailable

```lean
theorem retained3 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 16 * total v3 P (Y^2)
```

- `sieve3` · line 173 · unverified · axioms unavailable

```lean
theorem sieve3 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * ((base K * log Y)^3) ≤ 32*X
```

- `sieve_three` · line 194 · unverified · axioms unavailable

```lean
theorem sieve_three {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * (base 8 * log Y)^3 ≤ 2048 * X * (1+10*log K)^3
```

- `support_three` · line 213 · unverified · axioms unavailable

```lean
theorem support_three {A : Finset ℕ} {p a b c : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c) :
    (support A p).card + 3 ≤ p
```

- `moduli_sub` · line 236 · unverified · axioms unavailable

```lean
theorem moduli_sub (K Y t j : ℕ) : moduli K Y t j ⊆ primes K Y
```

- `few_removed` · line 239 · unverified · axioms unavailable

```lean
theorem few_removed {K Y t j : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    (primes K Y \ moduli K Y t j).card ≤
      Nat.log 2 (discriminant t) + Nat.log 2 (discriminant (t+j))
```

- `roots` · line 257 · unverified · axioms unavailable

```lean
theorem roots {K Y t j p : ℕ} (hk : 8 ≤ K) (hj : 0 < j)
    (hK : 2*j+1 ≤ K) (hp : p ∈ moduli K Y t j) (a b c : Bool) :
    (support (candidates Y t j a b c) p).card + 3 ≤ p
```

- `disc_mono` · line 317 · unverified · axioms unavailable

```lean
theorem disc_mono {u v : ℕ} (huv : u ≤ v) : discriminant u ≤ discriminant v
```

- `error_nonneg` · line 331 · unverified · axioms unavailable

```lean
theorem error_nonneg (K Y X : ℕ) : 0 ≤ error K Y X
```

- `candidate_bound` · line 338 · unverified · axioms unavailable

```lean
theorem candidate_bound {K Y X h t j : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hz : t+j ≤ 2*X) (a b c : Bool) :
    ((candidates Y t j a b c).card:ℝ) ≤ error K Y X
```

- `index_card` · line 365 · unverified · axioms unavailable

```lean
theorem index_card (d : ℕ) : (indices d).card = 8*d^3
```

- `count_exceptions` · line 369 · unverified · axioms unavailable

```lean
theorem count_exceptions {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    ((exceptions Y m d).card:ℝ) ≤ 8*(d:ℝ)^3 * error K Y X
```

- `transition` · line 394 · unverified · axioms unavailable

```lean
theorem transition {b t : ℕ} (h : b ≤ t)
    (h' : ¬ ((intervalCount b).Prime ↔ (intervalCount t).Prime)) :
    ∃ u, b < u ∧ u ≤ t ∧ ∃ a : Bool, gateAt 0 a u
```

- `exception_of_mixed` · line 411 · unverified · axioms unavailable

```lean
theorem exception_of_mixed {m d x Y : ℕ} (hx : x ∈ opposite m d)
    (hl : Y+d < x) (hu : Y < m-x) (he : m-x ∉ ordered (m+d)) :
    x ∈ exceptions Y m d
```

- `mixed_card` · line 443 · unverified · axioms unavailable

```lean
theorem mixed_card (Y m d : ℕ) :
    (opposite m d).card ≤ (ordered (m+d)).card + (Y+d+1) + (Y+1) + (exceptions Y m d).card
```

- `growth` · line 471 · unverified · axioms unavailable

```lean
theorem growth {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    2*((ordered m).card:ℝ) ≤ (ordered (m-d)).card + 3*((ordered (m+d)).card:ℝ) +
      4*Y + 2*d + 4 + 16*(d:ℝ)^3 * error K Y X
```

- `skin_bound` · line 496 · unverified · axioms unavailable

```lean
theorem skin_bound {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : h ≤ m) (hx : m+h < X) :
    ((skin Y m h).card:ℝ) ≤ budget K Y X h
```

- `short_run` · line 515 · unverified · axioms unavailable

```lean
theorem short_run {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n)
    (h₂ : ¬ ((intervalCount (x-e)).Prime ∧ (intervalCount (n-d-x)).Prime)) :
    x ∈ carried n d ∪ skin Y (n-d) h
```

- `spill_card` · line 572 · unverified · axioms unavailable

```lean
theorem spill_card (n d Y h : ℕ) :
    (spill n d Y h).card ≤ (ordered n).card + (skin Y (n-d) h).card
```

- `one_side` · line 576 · unverified · axioms unavailable

```lean
theorem one_side {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n) (h₂ : x ∉ oppositeEnd n d e) :
    x ∈ spill n d Y h
```

- `reflected_card` · line 586 · unverified · axioms unavailable

```lean
theorem reflected_card {n e : ℕ} :
    (reflectAt n (ordered (n-e))).card = (ordered (n-e)).card
```

- `meet` · line 595 · unverified · axioms unavailable

```lean
theorem meet (n d e : ℕ) :
    ordered (n-d) ∩ reflectAt n (ordered (n-e)) ⊆ ordered n
```

- `cover` · line 604 · unverified · axioms unavailable

```lean
theorem cover {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    ordered (n-d) ∪ reflectAt n (ordered (n-e)) ⊆
      ordered n ∪ oppositeEnd n d e ∪ spill n d Y h ∪ reflectAt n (spill n e Y h)
```

- `adjacent_nat` · line 625 · unverified · axioms unavailable

```lean
theorem adjacent_nat {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    (ordered (n-d)).card + (ordered (n-e)).card ≤
      (ordered (n-d-e)).card + 4*(ordered n).card +
        (skin Y (n-d) h).card + (skin Y (n-e) h).card
```

- `adjacent` · line 650 · unverified · axioms unavailable

```lean
theorem adjacent {K Y X h n d e : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (hd : d ≤ h) (he : e ≤ h) :
    count (n-d) + count (n-e) ≤ count (n-(d+e)) + 4*count n + 2*budget K Y X h
```

- `window_even_odd` · line 668 · unverified · axioms unavailable

```lean
theorem window_even_odd (n h : ℕ) :
    window n (2*h) = ∑ i ∈ range h, (count (n-(i+i))+count (n-(i+(i+1))))
```

- `near_sum` · line 677 · unverified · axioms unavailable

```lean
theorem near_sum (n h : ℕ) :
    (∑ i ∈ range h, (count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))))) =
      4 * window n h - count n + count (n-h)
```

- `window_growth` · line 686 · unverified · axioms unavailable

```lean
theorem window_growth {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) :
    4 * window n h + count (n-h) ≤ window n (2*h) + (8*h+1) * count n +
      4*h*budget K Y X h
```

- `missing_window` · line 699 · unverified · axioms unavailable

```lean
theorem missing_window {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (ha : a n ≤ 1) :
    4 * window n h ≤ window n (2*h) + 16*h + 2 + 4*h*budget K Y X h
```

- `window_suffices` · line 707 · unverified · axioms unavailable

```lean
theorem window_suffices {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X)
    (hl : 16*h + 2 + 4*h*budget K Y X h < window n h)
    (hu : window n (2*h) ≤ 3 * window n h) : 1 < a n
```

335 more declarations are in [`Bundle2.lean`](lean/unverified/Bundle2.lean).

### [`Bundle3.lean`](lean/Bundle3.lean)

**verified (not standalone, imports `Finish2.lean`).**

- `A239428.Triangle.delayed` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.delayed {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
  A239428.Edge.conv (A239428.Lag.delay d f) g n = A239428.Edge.conv f g (n - d)
```

- `A239428.Triangle.table` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.table (h n : ℕ) :
  A239428.Triangle.T h n = ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, ↑(A239428.ordered (n - i - j)).card
```

- `A239428.Triangle.nonneg` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.nonneg (h n : ℕ) : 0 ≤ A239428.Triangle.T h n
```

- `A239428.Triangle.one` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.one (n : ℕ) : A239428.Triangle.T 1 n = ↑(A239428.ordered n).card
```

- `A239428.Triangle.double` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.double (h n : ℕ) :
  A239428.Triangle.T (2 * h) n =
    A239428.Triangle.T h n + 2 * A239428.Triangle.T h (n - h) + A239428.Triangle.T h (n - 2 * h)
```

- `A239428.Triangle.U_mono` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.U_mono (h : ℕ) {m n : ℕ} (hm : m ≤ n) : A239428.Triangle.U h m ≤ A239428.Triangle.U h n
```

- `A239428.Triangle.upper` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.upper (h n : ℕ) : A239428.Triangle.T h n ≤ A239428.Triangle.U h n
```

- `A239428.Triangle.bound` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.bound (h n : ℕ) : A239428.Triangle.T (2 * h) n ≤ A239428.Triangle.T h n + 3 * A239428.Triangle.U h n
```

- `A239428.Triangle.lower` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.lower (h n : ℕ) :
  2 * A239428.Triangle.S h n ^ 2 ≤ (↑n + 1) * (A239428.Triangle.U h n + A239428.Triangle.T h n)
```

- `A239428.Triangle.variance` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.variance {a b : ℤ} (hb : 0 < b) (ha : b ≤ a) {h n : ℕ}
  (hj : a * A239428.Triangle.T h n < b * A239428.Triangle.T (2 * h) n) :
  2 * (a - b) * A239428.Triangle.S h n ^ 2 < (a + 2 * b) * (↑n + 1) * A239428.Triangle.U h n
```

- `A239428.Triangle.tame` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.tame {h n : ℕ} (hv : 10 * (↑n + 1) * A239428.Triangle.U h n ≤ 11 * A239428.Triangle.S h n ^ 2) :
  3 * A239428.Triangle.T (2 * h) n ≤ 14 * A239428.Triangle.T h n
```

- `A239428.Triangle.row` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.row {n h i : ℕ} (hn : n < h) (hi : i ≤ n / 2) :
  ∑ k ∈ Finset.range (n / 2 + 1), ↑(A239428.ordered k).card ≤ ∑ j ∈ Finset.range h, ↑(A239428.ordered (n - i - j)).card
```

- `A239428.Triangle.top` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.top {n h : ℕ} (hn : n < h) : ↑(n / 2 + 1) * ↑(A239428.good 0 (n / 4)).card ^ 2 ≤ A239428.Triangle.T h n
```

- `A239428.Triangle.mass` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.mass {m n : ℕ} (hm : 33 ≤ m) (hn : 2 ^ m ≤ n) (hn' : n < 2 ^ (m + 1)) :
  8 ^ (m + 1) < 65536 * (↑m + 1) ^ 4 * A239428.Triangle.T (2 ^ (m + 1)) n
```

- `A239428.Triangle.six` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.six (J : ℕ) (hJ : 128 ≤ J) : 262144 * ↑J ^ 4 * 6 ^ J ≤ 8 ^ J
```

- `A239428.Triangle.iterate` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.iterate {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) {J : ℕ}
  (h : ∀ i < J, ¬A239428.Triangle.surge n (2 ^ i)) : A239428.Triangle.T (2 ^ J) n + 2 * (2 ^ J) ^ 2 ≤ 4 * 6 ^ J
```

- `A239428.Triangle.jump` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.jump {n : ℕ} (hn : 127 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n, A239428.Triangle.surge n (2 ^ i)
```

- `A239428.Triangle.surge_variance` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.surge_variance {h n : ℕ} (hj : A239428.Triangle.surge n h) :
  5 * A239428.Triangle.S h n ^ 2 + 2 * (↑n + 1) * ↑h ^ 2 < 4 * (↑n + 1) * A239428.Triangle.U h n
```

- `A239428.Triangle.surge_offset` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.surge_offset {h n : ℕ} (hj : A239428.Triangle.surge n h) :
  ∃ d ∈ {h, 2 * h}, 5 * A239428.Triangle.T h n + 4 * ↑h ^ 2 < 3 * A239428.Triangle.T h (n - d)
```

- `A239428.Triangle.wide_jump` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.wide_jump {n : ℕ} (hn : 127 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ h ≤ n,
    0 < h ∧
      A239428.Triangle.surge n h ∧
        5 * A239428.Triangle.S h n ^ 2 + 2 * (↑n + 1) * ↑h ^ 2 < 4 * (↑n + 1) * A239428.Triangle.U h n ∧
          ∃ d ∈ {h, 2 * h}, 5 * A239428.Triangle.T h n + 4 * ↑h ^ 2 < 3 * A239428.Triangle.T h (n - d)
```

- `A239428.Runs.mem_sites` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_sites {n i x : ℕ} :
  x ∈ A239428.Runs.sites n i ↔
    x ∈ A239428.ordered (n - i) ∧ (i = 0 ∨ A239428.Ramp.endsAt x ∧ A239428.Ramp.endsAt (n - i - x))
```

- `A239428.Runs.mem_choices` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_choices {m t x a : ℕ} :
  a ∈ A239428.Runs.choices m t x ↔
    a ≤ t ∧ A239428.Ramp.deep a x ∧ A239428.Ramp.deep (t - a) (m - x) ∧ (a = t ∨ A239428.Ramp.endsAt x)
```

- `A239428.Runs.mem_records` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_records {n d i x a : ℕ} :
  ⟨i, ⟨x, a⟩⟩ ∈ A239428.Runs.records n d ↔
    i ≤ d ∧ x ∈ A239428.Runs.sites n i ∧ a ∈ A239428.Runs.choices (n - i) (d - i) x
```

- `A239428.Runs.deep_of_forward` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.deep_of_forward {x a : ℕ} (h : ∀ j ≤ a, Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + j))) :
  A239428.Ramp.deep a (x + a)
```

- `A239428.Runs.unique_advance` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.unique_advance {x y a b t : ℕ} (hx : A239428.Ramp.deep a x) (hy : A239428.Ramp.deep b y)
  (he : x - a = y - b) (ha : a ≤ t) (hb : b ≤ t) (hx' : a = t ∨ A239428.Ramp.endsAt x)
  (hy' : b = t ∨ A239428.Ramp.endsAt y) : x = y ∧ a = b
```

- `A239428.Runs.record_info` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.record_info {n d i x a : ℕ} (h : ⟨i, ⟨x, a⟩⟩ ∈ A239428.Runs.records n d) :
  i ≤ d ∧
    a ≤ d - i ∧
      A239428.Ramp.deep a x ∧
        A239428.Ramp.deep (d - i - a) (n - i - x) ∧
          (a = d ∨ A239428.Ramp.endsAt x) ∧ (d - i - a = d - a ∨ A239428.Ramp.endsAt (n - i - x))
```

- `A239428.Runs.valid` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.valid {n d : ℕ} (e : A239428.Runs.Entry) (h : e ∈ A239428.Runs.records n d) :
  A239428.Runs.start e ∈ A239428.ordered (n - d)
```

- `A239428.Runs.injective` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.injective (n d : ℕ) : Set.InjOn A239428.Runs.start ↑(A239428.Runs.records n d)
```

- `A239428.Runs.onto` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.onto (n d : ℕ) : Finset.image A239428.Runs.start (A239428.Runs.records n d) = A239428.ordered (n - d)
```

- `A239428.Runs.partition` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.partition (n d : ℕ) : (A239428.ordered (n - d)).card = A239428.Runs.alive n d + A239428.Runs.past n d
```

- `A239428.Runs.previous_gap` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.previous_gap (x : ℕ) : ∃ i, ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount (x - i))
```

- `A239428.Runs.depth` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.depth {x a : ℕ} : A239428.Ramp.deep a x ↔ a < A239428.Runs.back x
```

- `A239428.Runs.back_pos` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.back_pos {x : ℕ} (h : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) : 0 < A239428.Runs.back x
```

- `A239428.Runs.back_le` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.back_le (x : ℕ) : A239428.Runs.back x ≤ x
```

- `A239428.Runs.choices_end` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_end {m t x : ℕ} (hx : A239428.Ramp.endsAt x) :
  (A239428.Runs.choices m t x).card = A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back (m - x)) t
```

- `A239428.Runs.choices_inner` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_inner {m t x : ℕ} (hx : ¬A239428.Ramp.endsAt x)
  (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount (m - x))) :
  (A239428.Runs.choices m t x).card = if t < A239428.Runs.back x then 1 else 0
```

- `A239428.Runs.past_formula` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.past_formula (n d : ℕ) :
  A239428.Runs.past n d =
    ∑ i ∈ Finset.Icc 1 d,
      ∑ x ∈ A239428.Ramp.ends (n - i), A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back (n - i - x)) (d - i)
```

- `A239428.Runs.past_le` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.past_le (n d : ℕ) : A239428.Runs.past n d ≤ A239428.Fan.profile n d
```

- `A239428.Runs.choices_step` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_step {m x : ℕ} (hx : x ∈ A239428.ordered m) (t : ℕ) :
  (A239428.Runs.choices m (t + 1) x).card ≤ (A239428.Runs.choices m t x).card + 1 ∧
    (A239428.Runs.choices m t x).card ≤ (A239428.Runs.choices m (t + 1) x).card + 1
```

- `A239428.Runs.alive_step` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.alive_step (n d : ℕ) :
  A239428.Runs.alive n (d + 1) ≤ A239428.Runs.alive n d + (A239428.ordered n).card ∧
    A239428.Runs.alive n d ≤ A239428.Runs.alive n (d + 1) + (A239428.ordered n).card
```

196 more declarations are in [`Bundle3.lean`](lean/Bundle3.lean).

### [`Core3.lean`](lean/Core3.lean)

**verified.**

- `A239428.initial` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.initial (i : Fin 53) : (9 < ↑i → 0 < OMA.S_oeis_a239428.a ↑i) ∧ (a ↑i = 1 ↔ ↑i ∈ [8, 10, 11, 26, 33, 50, 52])
```

- `A239428.reduction` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.reduction :
  ((∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
      ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])) ↔
    ∀ (n : ℕ), 53 ≤ n → 1 < OMA.S_oeis_a239428.a n
```

- `A239428.step` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.step (k : ℕ) : intervalCount (k + 1) ≤ intervalCount k + 1
```

- `A239428.cross` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.cross {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p) (ht : p ≤ intervalCount t) :
  ∃ k ∈ Finset.Ioc b t, intervalCount k = p
```

- `A239428.levels` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.levels {b t u : ℕ} (hbt : b ≤ t) (htu : t ≤ u) :
  (intervalCount t).primeCounting ≤ (intervalCount b).primeCounting + (A239428.good b u).card
```

- `A239428.pi_lower` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pi_lower {x m : ℕ} (hx : x ≤ 2 ^ m) : x ≤ m * x.primeCounting + m + 1
```

- `A239428.pi_upper` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pi_upper (x j : ℕ) : 2 * j * x.primeCounting ≤ 2 * j * 2 ^ j + 4 * x
```

- `A239428.dyadic_step` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_step (x : ℕ) : (2 * x).primeCounting = x.primeCounting + intervalCount x
```

- `A239428.four_steps` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.four_steps (x : ℕ) : ∃ t ∈ Finset.Icc x (8 * x), (16 * x).primeCounting ≤ x.primeCounting + 4 * intervalCount t
```

- `A239428.error_small` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.error_small {j : ℕ} (hj : 16 ≤ j) : 32 * (2 * j) ^ 2 ≤ 2 ^ j
```

- `A239428.error_bound` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.error_bound {m T : ℕ} (hm : 32 ≤ m) (hT : 32 * m ^ 2 ≤ T) :
  (4 * m ^ 2 + 17 * m) * T + 4 * m ^ 2 + 5 * m + 1 ≤ 8 * m ^ 2 * T
```

- `A239428.dyadic_mass` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_mass {j b : ℕ} (hj : 16 ≤ j) (hb : 512 * b = 2 ^ (2 * j)) :
  512 * b ≤ 16 * (2 * j) ^ 2 * (A239428.good b (256 * b)).card
```

- `A239428.mem_reps_of_sum` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_reps_of_sum {b u n x y : ℕ} (hx : x ∈ A239428.good b u) (hy : y ∈ A239428.good b u) (hn : x + y = n)
  (hxy : x ≤ y) : x ∈ A239428.reps n
```

- `A239428.fiber_le` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.fiber_le (b u n : ℕ) : {z ∈ A239428.good b u ×ˢ A239428.good b u | z.1 + z.2 = n}.card ≤ 2 * a n
```

- `A239428.sum_lower` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.sum_lower (b u : ℕ) : (A239428.good b u).card ^ 2 ≤ ∑ n ∈ Finset.Ioc (2 * b) (2 * u), 2 * a n
```

- `A239428.fiber_size` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.fiber_size (b u n : ℕ) : (A239428.pairs b u n).card ≤ (A239428.good b u).card
```

- `A239428.many_sums` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.many_sums {b u C : ℕ} (hc : 0 < C) (hu : 0 < u) (hs : 2 * u ≤ C * (A239428.good b u).card) :
  2 * u ≤ 2 * C * {n ∈ Finset.Ioc (2 * b) (2 * u) | 2 * u ≤ 4 * C ^ 2 * a n}.card
```

- `A239428.dyadic_many` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.dyadic_many {j : ℕ} (hj : 16 ≤ j) :
  2 ^ (2 * j) ≤
    32 * (2 * j) ^ 2 * {n ∈ Finset.Ioc (2 ^ (2 * j - 8)) (2 ^ (2 * j)) | 2 ^ (2 * j) ≤ 1024 * (2 * j) ^ 4 * a n}.card
```

- `A239428.exp_growth` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.exp_growth {j : ℕ} (hj : 17 ≤ j) : 32 * (2 * j) ^ 2 * (j - 15) ≤ 2 ^ j
```

- `A239428.frequent_large` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.frequent_large {j : ℕ} (hj : 17 ≤ j) :
  2 ^ (2 * j) ≤ 32 * (2 * j) ^ 2 * {n ∈ Finset.Ioc (2 ^ (2 * j - 8)) (2 ^ (2 * j)) | (j - 15) ^ 2 ≤ a n}.card
```

- `A239428.unbounded` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.unbounded (B M : ℕ) : ∃ n, B < n ∧ M < a n
```

- `A239428.pos_of_good` · line 377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.pos_of_good {k : ℕ} (hk : Nat.Prime (intervalCount k)) : 0 < k
```

- `A239428.mem_ordered` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_ordered {n k : ℕ} : k ∈ A239428.ordered n ↔ Nat.Prime (intervalCount k) ∧ Nat.Prime (intervalCount (n - k))
```

- `A239428.swap` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.swap {n k : ℕ} (hk : k ∈ A239428.ordered n) : n - k ∈ A239428.ordered n
```

- `A239428.small_mem` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.small_mem {n k : ℕ} (hk : k ∈ A239428.ordered n) : min k (n - k) ∈ A239428.reps n
```

- `A239428.collapse` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.collapse {n x z : ℕ} (ha : a n ≤ 1) (hx : x ∈ A239428.ordered n) (hz : z ∈ A239428.ordered n) :
  x = z ∨ x + z = n
```

- `A239428.ordered_small` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.ordered_small {n : ℕ} (ha : a n ≤ 1) : (A239428.ordered n).card ≤ 2
```

- `A239428.ordered_large` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.ordered_large {n : ℕ} (ha : 1 < a n) : 2 < (A239428.ordered n).card
```

- `A239428.balance` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.balance (n : ℕ) :
  (A239428.ordered (n + 1)).card + (A239428.lost n).card = (A239428.ordered n).card + (A239428.gained n).card
```

- `A239428.last_bad` · line 453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.last_bad {k : ℕ} (ha : a k ≤ 1) :
  ∃ n ≥ k,
    a n ≤ 1 ∧
      1 < a (n + 1) ∧
        (A239428.lost n).card < (A239428.gained n).card ∧
          (A239428.lost n).card ≤ 2 ∧ ∀ x ∈ A239428.lost n, ∀ z ∈ A239428.lost n, x ≠ z → x + z = n
```

- `A239428.of_boundary` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.of_boundary
  (h :
    ∀ n ≥ 53,
      (A239428.lost n).card < (A239428.gained n).card → ∃ x ∈ A239428.lost n, ∃ z ∈ A239428.lost n, x ≠ z ∧ x + z ≠ n) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

- `A239428.mem_lost` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_lost {n x : ℕ} :
  x ∈ A239428.lost n ↔
    x < n ∧ Nat.Prime (intervalCount x) ∧ Nat.Prime (intervalCount (n - x)) ∧ ¬Nat.Prime (intervalCount (n - x + 1))
```

- `A239428.mem_gained` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.mem_gained {n x : ℕ} :
  x ∈ A239428.gained n ↔
    x < n ∧ Nat.Prime (intervalCount x) ∧ ¬Nat.Prime (intervalCount (n - x)) ∧ Nat.Prime (intervalCount (n - x + 1))
```

- `A239428.step_eq` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.step_eq (y : ℕ) (hy : 0 < y) :
  (intervalCount (y + 1) + if Nat.Prime (y + 1) then 1 else 0) =
    intervalCount y + if Nat.Prime (2 * y + 1) then 1 else 0
```

- `A239428.boundary_primes` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.boundary_primes {n x : ℕ} (hx : x ∈ A239428.lost n ∪ A239428.gained n) :
  x < n ∧ Nat.Prime (intervalCount x) ∧ (Nat.Prime (n - x + 1) ↔ ¬Nat.Prime (2 * (n - x) + 1)) ∧ (n - x) % 6 ≠ 1
```

- `A239428.interval_unbounded` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.interval_unbounded (p : ℕ) : ∃ t, p ≤ intervalCount t
```

- `A239428.interval_le_add` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.interval_le_add (i k : ℕ) : intervalCount (i + k) ≤ intervalCount i + k
```

- `A239428.first_hit` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.first_hit (p : ℕ) : ∃ t ≥ p, intervalCount t = p ∧ ∀ i < t, intervalCount i < p
```

- `A239428.long_gaps` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.long_gaps (K : ℕ) : ∃ t > K, ∀ i ≤ K, ¬Nat.Prime (intervalCount (t - i))
```

- `A239428.multiples_spec` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.multiples_spec {d L i : ℕ} (hi : i < L) (e : ℕ) :
  (A239428.multiples d L e).testBit i = true ↔ ∃ q < 2 ^ e, d * q = i
```

1,360 more declarations are in [`Core3.lean`](lean/Core3.lean).

### [`D1.lean`](lean/D1.lean)

**verified (not standalone, imports `Finish2.lean`).**

- `A239428.Triangle.delayed` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.delayed {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
  A239428.Edge.conv (A239428.Lag.delay d f) g n = A239428.Edge.conv f g (n - d)
```

- `A239428.Triangle.table` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.table (h n : ℕ) :
  A239428.Triangle.T h n = ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, ↑(A239428.ordered (n - i - j)).card
```

- `A239428.Triangle.nonneg` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.nonneg (h n : ℕ) : 0 ≤ A239428.Triangle.T h n
```

- `A239428.Triangle.one` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.one (n : ℕ) : A239428.Triangle.T 1 n = ↑(A239428.ordered n).card
```

- `A239428.Triangle.double` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.double (h n : ℕ) :
  A239428.Triangle.T (2 * h) n =
    A239428.Triangle.T h n + 2 * A239428.Triangle.T h (n - h) + A239428.Triangle.T h (n - 2 * h)
```

### [`D10.lean`](lean/D10.lean)

**verified (not standalone, imports `D9.lean`).**

- `A239428.Runs.previous_gap` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.previous_gap (x : ℕ) : ∃ i, ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount (x - i))
```

- `A239428.Runs.depth` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.depth {x a : ℕ} : A239428.Ramp.deep a x ↔ a < A239428.Runs.back x
```

- `A239428.Runs.back_pos` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.back_pos {x : ℕ} (h : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) : 0 < A239428.Runs.back x
```

- `A239428.Runs.back_le` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.back_le (x : ℕ) : A239428.Runs.back x ≤ x
```

- `A239428.Runs.choices_end` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_end {m t x : ℕ} (hx : A239428.Ramp.endsAt x) :
  (A239428.Runs.choices m t x).card = A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back (m - x)) t
```

- `A239428.Runs.choices_inner` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_inner {m t x : ℕ} (hx : ¬A239428.Ramp.endsAt x)
  (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount (m - x))) :
  (A239428.Runs.choices m t x).card = if t < A239428.Runs.back x then 1 else 0
```

### [`D100.lean`](lean/D100.lean)

**verified (not standalone, imports `D99.lean`).**

- `A239428.Explicit.growth` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.growth {n j B : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1)
  (h : ∀ i < j, 4 * A239428.Scale.F n (i + 1) ≤ 9 * A239428.Scale.F n i + B * 2 ^ i) :
  (A239428.Scale.F n j + B * 2 ^ j) * 4 ^ j ≤ (B + 2) * 9 ^ j
```

- `A239428.Explicit.sharp` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.sharp {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n,
    9 * A239428.Scale.F n i + A239428.Explicit.bonus (A239428.Triple.order n) * 2 ^ i < 4 * A239428.Scale.F n (i + 1)
```

- `A239428.Explicit.sharp_drop` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.sharp_drop {n i : ℕ}
  (hj :
    9 * A239428.Scale.F n i + A239428.Explicit.bonus (A239428.Triple.order n) * 2 ^ i < 4 * A239428.Scale.F n (i + 1)) :
  ∃ z ∈ A239428.Scale.shell n i,
    5 * (A239428.ordered (z + 2 ^ i)).card + A239428.Explicit.bonus (A239428.Triple.order n) <
      4 * (A239428.ordered z).card
```

### [`D101.lean`](lean/D101.lean)

**verified (not standalone, imports `D100.lean`).**

- `A239428.Explicit.cubic` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.cubic {m : ℕ} (hm : 23 ≤ m) : 530 * (m + 2) ^ 3 ≤ 2 ^ m
```

- `A239428.Explicit.Band.big` · line 22 · verified · axioms `propext`

```lean
A239428.Explicit.Band.big {n G : ℕ} (self : A239428.Explicit.Band n G) : 25 ≤ G
```

- `A239428.Explicit.Band.lo` · line 23 · verified · axioms `propext`

```lean
A239428.Explicit.Band.lo {n G : ℕ} (self : A239428.Explicit.Band n G) : 2 ^ (G - 2) ≤ n
```

- `A239428.Explicit.Band.hi` · line 24 · verified · axioms `propext`

```lean
A239428.Explicit.Band.hi {n G : ℕ} (self : A239428.Explicit.Band n G) : n < 2 ^ (G - 1)
```

- `A239428.Explicit.Band.cube` · line 25 · verified · axioms `propext`

```lean
A239428.Explicit.Band.cube {n G : ℕ} (self : A239428.Explicit.Band n G) : 530 * G ^ 3 ≤ n
```

- `A239428.Explicit.Band.square` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.square {n G : ℕ} (h : A239428.Explicit.Band n G) : 13250 * G ^ 2 ≤ n
```

- `A239428.Explicit.Band.linear` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.linear {n G : ℕ} (h : A239428.Explicit.Band n G) : 330000 * G ≤ n
```

- `A239428.Explicit.Band.large` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.large {n G : ℕ} (h : A239428.Explicit.Band n G) : 8250000 ≤ n
```

- `A239428.Explicit.Band.ends` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.ends {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n < 4 * A239428.Explicit.startAt n ∧
    4 * A239428.Explicit.startAt n ≤ n + 25920 ∧
      A239428.Explicit.startAt n ≤ A239428.Explicit.endpoint n ∧
        n ≤ A239428.Explicit.endpoint n + 6480 ∧
          2 * A239428.Explicit.endpoint n ≤ 2 ^ G ∧ 2 ^ (G - 4) ≤ A239428.Explicit.startAt n
```

### [`D102.lean`](lean/D102.lean)

**verified (not standalone, imports `D101.lean`).**

- `A239428.Explicit.Band.divisor` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.divisor {n G : ℕ} (h : A239428.Explicit.Band n G) {a : ℕ} (ha : 0 < a) (ha' : a ≤ 160) :
  ∃ r, n ≤ (a + 1) * r * G ∧ a * r * G ≤ n
```

- `A239428.Explicit.Band.reach` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.reach {n G : ℕ} (h : A239428.Explicit.Band n G) :
  94 * n ≤ 100 * (G * OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint n))
```

- `A239428.Explicit.Band.lower_properties` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.lower_properties {n G : ℕ} (h : A239428.Explicit.Band n G) :
  90 * n < 100 * G * A239428.Explicit.lowerCut n G ∧
    A239428.Explicit.lowerCut n G ≤ OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint n) ∧
      400 * G ^ 2 ≤ A239428.Explicit.lowerCut n G
```

### [`D103.lean`](lean/D103.lean)

**verified (not standalone, imports `D102.lean`).**

- `A239428.Explicit.theta_lower` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_lower {t : ℕ} (ht : 0 < t) :
  ↑(OMA.S_oeis_a239428.intervalCount t) * Real.log ↑t ≤ Chebyshev.theta ↑(2 * t) - Chebyshev.theta ↑t
```

- `A239428.Explicit.interval_upper` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.interval_upper {t r G : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) (hl : 2 ^ (G - 4) ≤ t) (hu : 2 * t ≤ 2 ^ G)
  (hr : t ≤ r ^ 2) : 100 * ((G - 4) * OMA.S_oeis_a239428.intervalCount t) ≤ 192 * t + 100 * (2 + 11 * G + 2 * r * G)
```

### [`D104.lean`](lean/D104.lean)

**verified (not standalone, imports `D103.lean`).**

- `A239428.Explicit.Band.start_value` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.start_value {n G : ℕ} (h : A239428.Explicit.Band n G) :
  (G - 4) * OMA.S_oeis_a239428.intervalCount (A239428.Explicit.startAt n) ≤ 2 * A239428.Explicit.startAt n
```

- `A239428.Explicit.Band.upper_properties` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.upper_properties {n G : ℕ} (h : A239428.Explicit.Band n G) :
  OMA.S_oeis_a239428.intervalCount (A239428.Explicit.startAt n) ≤ A239428.Explicit.upperCut n G ∧
    8 * G * A239428.Explicit.upperCut n G ≤ 5 * n ∧ 800 * G ≤ A239428.Explicit.upperCut n G
```

### [`D105.lean`](lean/D105.lean)

**verified (not standalone, imports `D104.lean`).**

- `A239428.Explicit.theta_low` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_low {t G : ℕ} (hg : 25 ≤ G) (hd : 30 ∣ t) (hu : t ≤ 2 ^ G) (hs : 400 * G ^ 2 ≤ t) :
  118 / 100 * ↑t * Real.log 2 ≤ Chebyshev.theta ↑t
```

- `A239428.Explicit.theta_high` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_high {t G : ℕ} (hg : 25 ≤ G) (hd : 6480 ∣ t) (hu : t ≤ 2 ^ G) (hs : 800 * G ≤ t) :
  Chebyshev.theta ↑t ≤ 162 / 100 * ↑t * Real.log 2
```

### [`D106.lean`](lean/D106.lean)

**verified (not standalone, imports `D105.lean`).**

- `A239428.Explicit.theta_span` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_span {G z y : ℕ} (hzy : z ≤ y) (hy : y ≤ 2 ^ G) :
  Chebyshev.theta ↑y - Chebyshev.theta ↑z ≤ ↑(y.primeCounting - z.primeCounting) * (↑G * Real.log 2)
```

- `A239428.Explicit.Band.prime_gap` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.prime_gap {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n ≤ 25 * G ^ 2 * ((A239428.Explicit.lowerCut n G).primeCounting - (A239428.Explicit.upperCut n G).primeCounting)
```

### [`D107.lean`](lean/D107.lean)

**verified (not standalone, imports `D106.lean`).**

- `A239428.Explicit.Band.good_mass` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.good_mass {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n ≤ 25 * G ^ 2 * (A239428.good (n / 4) n).card
```

- `A239428.Explicit.make_band` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.make_band {n : ℕ} (hn : 2 ^ 23 ≤ n) : A239428.Explicit.Band n (A239428.Triple.order n + 2)
```

- `A239428.Explicit.quarter` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.quarter {n : ℕ} (hn : 2 ^ 23 ≤ n) :
  n ≤ 25 * (A239428.Triple.order n + 2) ^ 2 * (A239428.good (n / 4) n).card
```

- `A239428.Explicit.abundant` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.abundant {n : ℕ} (hn : 2 ^ 23 ≤ n) : 21 * (A239428.Triple.order n + 2) < (A239428.good (n / 4) n).card
```

- `A239428.Explicit.summand` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.summand {n : ℕ} (hn : 2 ^ 23 ≤ n) :
  ∃ x, n < 4 * x ∧ x ≤ n ∧ Nat.Prime (OMA.S_oeis_a239428.intervalCount x)
```

### [`D108.lean`](lean/D108.lean)

**verified (not standalone, imports `D107.lean`).**

- `A239428.Explicit.remove_one` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.remove_one {n x : ℕ} (hx : x ∈ A239428.good ((n - 53) / 4) (n - 53)) :
  53 ≤ n - x ∧ 4 * (n - x - 53) < 3 * (n - 53) ∧ A239428.Basis.defect n ≤ A239428.Basis.defect (n - x) + 1
```

- `A239428.Explicit.defect_cap` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.defect_cap {n k : ℕ} (hn : 53 ≤ n) (hk : 3 ^ k * (n - 53) ≤ 4 ^ k * 8389916) :
  A239428.Basis.defect n ≤ k
```

- `A239428.Explicit.third_choices` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.third_choices {n : ℕ} (hn : 8389969 < n) (hu : n ≤ 11186607) :
  ∃ T,
    21 * (A239428.Triple.order (n - 53) + 2) < T.card ∧
      ∀ x ∈ T,
        n - 53 < 4 * x ∧ Nat.Prime (OMA.S_oeis_a239428.intervalCount x) ∧ 53 ≤ n - x ∧ 1 < OMA.S_oeis_a239428.a (n - x)
```

### [`D109.lean`](lean/D109.lean)

**verified (not standalone, imports `D108.lean`).**

- `A239428.Runs.tent_symm` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Runs.tent_symm (l r d : ℕ) : A239428.Runs.tent l r d = A239428.Runs.tent r l d
```

- `A239428.Runs.last_profile` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.last_profile {n x : ℕ} (hx : x ∈ A239428.ordered n) (hl : x + 1 ∉ A239428.ordered n) (d : ℕ) :
  A239428.Runs.profile n x d = ↑(A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back (n - x)) d)
```

- `A239428.Runs.pair_set` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.pair_set {n x y : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (he : x + y = n)
  (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount y)) :
  A239428.ordered n = {x, y}
```

- `A239428.Runs.at_diagonal` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.at_diagonal {n x : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (he : x + x = n)
  (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (d : ℕ) :
  A239428.Runs.residual n d = ↑(A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back x) d)
```

- `A239428.Runs.apart` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.apart {n x y : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (he : x + y = n)
  (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount y))
  (hl : x + 1 < y) (d : ℕ) :
  A239428.Runs.residual n d = 2 * ↑(A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back y) d)
```

### [`D11.lean`](lean/D11.lean)

**verified (not standalone, imports `D10.lean`).**

- `A239428.Runs.past_formula` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.past_formula (n d : ℕ) :
  A239428.Runs.past n d =
    ∑ i ∈ Finset.Icc 1 d,
      ∑ x ∈ A239428.Ramp.ends (n - i), A239428.Runs.tent (A239428.Runs.back x) (A239428.Runs.back (n - i - x)) (d - i)
```

- `A239428.Runs.past_le` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.past_le (n d : ℕ) : A239428.Runs.past n d ≤ A239428.Fan.profile n d
```

- `A239428.Runs.choices_step` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.choices_step {m x : ℕ} (hx : x ∈ A239428.ordered m) (t : ℕ) :
  (A239428.Runs.choices m (t + 1) x).card ≤ (A239428.Runs.choices m t x).card + 1 ∧
    (A239428.Runs.choices m t x).card ≤ (A239428.Runs.choices m (t + 1) x).card + 1
```

- `A239428.Runs.alive_step` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.alive_step (n d : ℕ) :
  A239428.Runs.alive n (d + 1) ≤ A239428.Runs.alive n d + (A239428.ordered n).card ∧
    A239428.Runs.alive n d ≤ A239428.Runs.alive n (d + 1) + (A239428.ordered n).card
```

- `A239428.Runs.slopes` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.slopes (n d : ℕ) :
  (A239428.ordered (n - (d + 1))).card + A239428.Runs.past n d ≤
      (A239428.ordered (n - d)).card + A239428.Runs.past n (d + 1) + (A239428.ordered n).card ∧
    (A239428.ordered (n - d)).card + A239428.Runs.past n (d + 1) ≤
      (A239428.ordered (n - (d + 1))).card + A239428.Runs.past n d + (A239428.ordered n).card
```

### [`D110.lean`](lean/D110.lean)

**verified (not standalone, imports `D109.lean`).**

- `A239428.Runs.adjacent` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.adjacent {n x : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (he : x + (x + 1) = n)
  (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + 1)))
  (d : ℕ) : A239428.Runs.residual n d = ↑(A239428.Runs.tent (A239428.Runs.back x + 1) (A239428.Runs.back x + 1) (d + 1))
```

- `A239428.Runs.shape` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.shape {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) : A239428.Runs.Shape n (A239428.Runs.residual n)
```

### [`D111.lean`](lean/D111.lean)

**verified (not standalone, imports `D110.lean`).**

- `A239428.Frequent.grade_step` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.grade_step {i c d k C v g b : ℕ} (hi : 5000 ≤ i) (hu : i + 131072 ≤ 8400000) (hk : k ≤ 988)
  (hc : A239428.Batch.Verified i c) (ht : A239428.Batch.recordAt i c d k C v = true)
  (h : b ≤ i ∧ g ≤ (A239428.good b i).card) : b ≤ i + 128 * k ∧ g + v ≤ (A239428.good b (i + 128 * k)).card
```

- `A239428.Frequent.order_le` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.order_le {n m : ℕ} (h : m ≤ n) : A239428.Triple.order m ≤ A239428.Triple.order n
```

- `A239428.Frequent.group_le` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.group_le {n m : ℕ} (hm : 2 ^ 23 ≤ m) (h : m ≤ n) :
  m ≤ 25 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.group m).card
```

### [`D112.lean`](lean/D112.lean)

**verified (not standalone, imports `D111.lean`).**

- `A239428.Frequent.tail_part` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.tail_part : 488667 ≤ (A239428.Frequent.group 8385361).card
```

### [`D113.lean`](lean/D113.lean)

**verified (not standalone, imports `D112.lean`).**

- `A239428.Frequent.Enough.total` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.Enough.total {n u v : ℕ} (self : A239428.Frequent.Enough n u v) : u + v = n
```

- `A239428.Frequent.Enough.first` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.Enough.first {n u v : ℕ} (self : A239428.Frequent.Enough n u v) :
  n ≤ 51 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.group u).card
```

- `A239428.Frequent.Enough.second` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.Enough.second {n u v : ℕ} (self : A239428.Frequent.Enough n u v) :
  n ≤ 200 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.group v).card
```

- `A239428.Frequent.Enough.product` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.Enough.product {n u v : ℕ} (self : A239428.Frequent.Enough n u v) :
  8 * n ≤ (A239428.Frequent.group u).card * (A239428.Frequent.group v).card
```

- `A239428.Frequent.large_scale` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.large_scale {m : ℕ} (hm : 36 ≤ m) : 8 * 51 ^ 2 * (m + 2) ^ 4 ≤ 2 ^ m
```

- `A239428.Frequent.balanced` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.balanced {n : ℕ} (hn : 2 ^ 36 ≤ n) : A239428.Frequent.Enough n (n / 2) (n - n / 2)
```

- `A239428.Frequent.intermediate` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.intermediate {n : ℕ} (hn : 2 ^ 25 ≤ n) (hu : n < 2 ^ 36) :
  A239428.Frequent.Enough n (n - 8385361) 8385361
```

### [`D114.lean`](lean/D114.lean)

**verified (not standalone, imports `D113.lean`).**

- `A239428.Frequent.cell_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.cell_bound (u v t : ℕ) : (A239428.Frequent.cell u v t).card ≤ (A239428.Frequent.group v).card
```

- `A239428.Frequent.cell_le` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.cell_le {n u v : ℕ} (h : u + v = n) (t : ℕ) :
  (A239428.Frequent.cell u v t).card ≤ 2 * OMA.S_oeis_a239428.a t
```

- `A239428.Frequent.cell_total` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.cell_total {n u v : ℕ} (h : u + v = n) :
  (A239428.Frequent.group u).card * (A239428.Frequent.group v).card =
    ∑ t ∈ Finset.Ioc (n / 4) n, (A239428.Frequent.cell u v t).card
```

- `A239428.Frequent.loss` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.loss {n u v : ℕ} (h : A239428.Frequent.Enough n u v) {t : ℕ} (ht : t ∈ Finset.Ioc (n / 4) n)
  (hh : t ∉ A239428.Frequent.high n) :
  2 * n * (A239428.Frequent.cell u v t).card ≤ (A239428.Frequent.group u).card * (A239428.Frequent.group v).card
```

### [`D115.lean`](lean/D115.lean)

**verified (not standalone, imports `D114.lean`).**

- `A239428.Frequent.density` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.density {n u v : ℕ} (hn : 0 < n) (h : A239428.Frequent.Enough n u v) :
  n ≤ 102 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.high n).card
```

- `A239428.Frequent.density_large` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.density_large {n : ℕ} (hn : 2 ^ 25 ≤ n) :
  n ≤ 102 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.high n).card
```

### [`D116.lean`](lean/D116.lean)

**verified (not standalone, imports `D115.lean`).**

- `A239428.Frequent.density_small` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.density_small {n : ℕ} (hn : 53 ≤ n) (hu : n < 2 ^ 25) :
  n ≤ 102 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.high n).card
```

- `A239428.Frequent.global_density` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.global_density {n : ℕ} (hn : 53 ≤ n) :
  n ≤ 102 * (A239428.Triple.order n + 2) ^ 2 * (A239428.Frequent.high n).card
```

- `A239428.Frequent.in_quarter` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Frequent.in_quarter {n : ℕ} (hn : 53 ≤ n) :
  ∃ t,
    n / 4 < t ∧
      t ≤ n ∧ 1 < OMA.S_oeis_a239428.a t ∧ n ≤ 40800 * (A239428.Triple.order n + 2) ^ 4 * OMA.S_oeis_a239428.a t
```

### [`D117.lean`](lean/D117.lean)

**verified (not standalone, imports `D116.lean`).**

- `A239428.Point.Tests.ratio` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.ratio {n : ℕ} (self : A239428.Point.Tests n) :
  ∃ i ≤ A239428.Triple.order n,
    A239428.Explicit.jump n i ∧
      ∃ z ∈ A239428.Scale.shell n i,
        3 * (A239428.ordered (z + 2 ^ i)).card ≤ 2 * (A239428.ordered z).card ∧ 0 < (A239428.ordered z).card
```

- `A239428.Point.Tests.margin` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.margin {n : ℕ} (self : A239428.Point.Tests n) :
  ∃ i ≤ A239428.Triple.order n,
    9 * A239428.Scale.F n i + A239428.Explicit.bonus (A239428.Triple.order n) * 2 ^ i < 4 * A239428.Scale.F n (i + 1) ∧
      ∃ z ∈ A239428.Scale.shell n i,
        5 * (A239428.ordered (z + 2 ^ i)).card + A239428.Explicit.bonus (A239428.Triple.order n) <
          4 * (A239428.ordered z).card
```

- `A239428.Point.Tests.scale` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.scale {n : ℕ} (self : A239428.Point.Tests n) : A239428.Scale.abrupt n
```

- `A239428.Point.Tests.triangle` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.triangle {n : ℕ} (self : A239428.Point.Tests n) :
  127 ≤ A239428.Triple.order n →
    ∃ h ≤ n,
      0 < h ∧
        A239428.Triangle.surge n h ∧
          5 * A239428.Triangle.S h n ^ 2 + 2 * (↑n + 1) * ↑h ^ 2 < 4 * (↑n + 1) * A239428.Triangle.U h n ∧
            ∃ d ∈ {h, 2 * h}, 5 * A239428.Triangle.T h n + 4 * ↑h ^ 2 < 3 * A239428.Triangle.T h (n - d)
```

- `A239428.Point.Tests.past` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.past {n : ℕ} (self : A239428.Point.Tests n) : A239428.Runs.Shape n (A239428.Runs.residual n)
```

- `A239428.Point.Tests.bends` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.bends {n : ℕ} (self : A239428.Point.Tests n) (D : Finset ℕ) :
  (∀ d ∈ D, 0 < d) → ∑ t ∈ D, |A239428.Runs.bend (A239428.Runs.residual n) t| ≤ 6
```

- `A239428.Point.Tests.size` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.size {n : ℕ} (self : A239428.Point.Tests n) (D : Finset ℕ) : (A239428.Lag.pool n D).card ≤ 2
```

- `A239428.Point.Tests.aligned` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Tests.aligned {n : ℕ} (self : A239428.Point.Tests n) (d : ℕ) :
  1 ≤ d →
    d + 53 ≤ n →
      2 * (A239428.Lag.opposite n d).card ≤ (A239428.Lag.same n d).card + 1 ∧
        (4 < (A239428.ordered (n - d)).card + (A239428.ordered (n + d)).card →
          2 * (A239428.Lag.opposite n d).card < (A239428.Lag.same n d).card)
```

- `A239428.Point.constraints` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.constraints {n : ℕ} (hn : 8389969 < n) (hp : A239428.Point.Previous n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  A239428.Point.Tests n
```

- `A239428.Point.one_extra` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.one_extra {n : ℕ} (hn : 8389969 < n) (hp : A239428.Point.Previous n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  A239428.Basis.defect n = 1
```

### [`D118.lean`](lean/D118.lean)

**verified (not standalone, imports `D117.lean`).**

- `A239428.Point.free_of_avoids` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.free_of_avoids {n x y : ℕ} (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (hu : x ≤ n)
  (hy : y ∈ A239428.ordered (n - x)) (h₁ : x ∉ A239428.ordered n) (h₂ : y ∉ A239428.ordered n)
  (h₃ : n - x - y ∉ A239428.ordered n) : A239428.Point.Free n x
```

- `A239428.Point.avoid_one` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.avoid_one {n x : ℕ} (hp : A239428.Point.Previous n) (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x))
  (hb : 53 ≤ n - x) (h₁ : x ∉ A239428.ordered n) (hf : ¬A239428.Point.Free n x) (u : ℕ) :
  ∃ y ∈ A239428.ordered (n - x), y ∈ A239428.ordered n ∧ y ≠ u
```

### [`D119.lean`](lean/D119.lean)

**verified (not standalone, imports `D118.lean`).**

- `A239428.Point.forced` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.forced {n x u v : ℕ} (hp : A239428.Point.Previous n) (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x))
  (hb : 53 ≤ n - x) (h₁ : x ∉ A239428.ordered n) (hf : ¬A239428.Point.Free n x) (he : A239428.ordered n = {u, v}) :
  v ∈ A239428.ordered (n - x)
```

- `A239428.Point.exchange` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.exchange {n x u v : ℕ} (hp : A239428.Point.Previous n) (he : A239428.ordered n = {u, v}) (hu : u + v = n)
  (hl : u < v) (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) (hb : 53 ≤ n - x) (h₁ : x ∉ A239428.ordered n)
  (h₂ : 53 ≤ u + x) (hd : x ≠ v - u) (h₃ : ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount (x - (v - u)))) :
  A239428.Point.Free n x ∨ A239428.Point.Free n (v - x)
```

- `A239428.Point.four_min` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.four_min {x : ℕ} (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) : 4 ≤ x
```

- `A239428.Point.tiny` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.tiny {n u v : ℕ} (hp : A239428.Point.Previous n) (he : A239428.ordered n = {u, v}) (hu : u + v = n)
  (hl : u < v) (hb : 53 ≤ u) : ∃ x ∈ {4, 6}, A239428.Point.Free n x ∨ A239428.Point.Free n (v - x)
```

### [`D12.lean`](lean/D12.lean)

**verified (not standalone, imports `D11.lean`).**

- `A239428.Runs.tent_eq` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Runs.tent_eq (l r t : ℕ) :
  ↑(A239428.Runs.tent l r t) = ↑t + 1 - A239428.Runs.hinge l t - A239428.Runs.hinge r t + A239428.Runs.hinge (l + r) t
```

- `A239428.Runs.hinge_bend` · line 17 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Runs.hinge_bend (c t : ℕ) : A239428.Runs.bend (A239428.Runs.hinge c) t = A239428.Runs.spike c 2 t
```

- `A239428.Runs.tent_bend` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.tent_bend (l r t : ℕ) :
  A239428.Runs.bend (fun i => ↑(A239428.Runs.tent l r i)) t =
    A239428.Runs.spike (l + r) 2 t - A239428.Runs.spike l 2 t - A239428.Runs.spike r 2 t
```

- `A239428.Runs.step_bend` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Runs.step_bend (l t : ℕ) :
  A239428.Runs.bend (fun i => if i < l then 1 else 0) t = A239428.Runs.spike l 1 t - A239428.Runs.spike l 2 t
```

- `A239428.Runs.spike_nonneg` · line 34 · verified · axioms none

```lean
A239428.Runs.spike_nonneg (c j t : ℕ) : 0 ≤ A239428.Runs.spike c j t
```

- `A239428.Runs.spike_sum` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.spike_sum (c j : ℕ) (D : Finset ℕ) : ∑ t ∈ D, A239428.Runs.spike c j t ≤ 1
```

### [`D120.lean`](lean/D120.lean)

**verified (not standalone, imports `D119.lean`).**

- `A239428.Point.fork` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.fork {n : ℕ} (hn : 8389969 < n) (hp : A239428.Point.Previous n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  A239428.Point.Fork n
```

- `A239428.Point.criterion` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.criterion
  (h :
    ∀ n > 8389969,
      A239428.Point.Previous n → A239428.Point.Tests n → A239428.Point.Fork n → 1 < OMA.S_oeis_a239428.a n) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

### [`D121.lean`](lean/D121.lean)

**verified (not standalone, imports `D120.lean`).**

- `A239428.Point.additive` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.additive {n j D : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (ht : (2 + j * D) * 2 ^ j < A239428.Scale.F n j) :
  ∃ i < j, 2 * A239428.Scale.F n i + 2 * D * 2 ^ i < A239428.Scale.F n (i + 1)
```

- `A239428.Point.loss_sum` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.loss_sum (n i D : ℕ) :
  A239428.Scale.F n (i + 1) ≤ 2 * A239428.Scale.F n i + D * 2 ^ i + n * (A239428.Point.losses n i D).card
```

### [`D122.lean`](lean/D122.lean)

**verified (not standalone, imports `D121.lean`).**

- `A239428.Point.numerous` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.numerous {n D : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1)
  (ht :
    (2 + (A239428.Triple.order n + 1) * D) * 2 ^ (A239428.Triple.order n + 1) <
      A239428.Scale.F n (A239428.Triple.order n + 1)) :
  A239428.Point.Numerous n D
```

- `A239428.Point.twelve` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.twelve {m : ℕ} (hm : 23 ≤ m) : (2 + (m + 1) * 12) * 2 ^ (m + 1) * 2 ^ (m - 1) ≤ 9 * 5 ^ (m - 1)
```

- `A239428.Point.allow_twelve` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.allow_twelve {n : ℕ} (hn : 8389969 < n) : A239428.Point.allowed n 12
```

- `A239428.Point.losses_twelve` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.losses_twelve {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) : A239428.Point.Numerous n 12
```

### [`D123.lean`](lean/D123.lean)

**verified (not standalone, imports `D122.lean`).**

- `A239428.Point.additive_large` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.additive_large {n : ℕ} (hm : 32 ≤ A239428.Triple.order n) :
  (2 ^ (A239428.Triple.order n + 1)) ^ 2 <
    4096 * (A239428.Triple.order n + 1) ^ 4 * A239428.Scale.F n (A239428.Triple.order n + 1)
```

- `A239428.Point.absorb` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.absorb {n j D : ℕ} (hj : 1 ≤ j) (hd : 2 ≤ D) (hu : D * (8192 * j ^ 5) ≤ n) :
  4096 * j ^ 4 * (2 + j * D) ≤ n
```

- `A239428.Point.allow_quota` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.allow_quota {n : ℕ} (hn : 8389969 < n) : A239428.Point.allowed n (A239428.Point.quota n)
```

- `A239428.Point.many` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.many {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  A239428.Point.Numerous n (A239428.Point.quota n)
```

### [`D124.lean`](lean/D124.lean)

**verified (not standalone, imports `D123.lean`).**

- `A239428.Point.windows` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.windows (h x : ℕ) :
  A239428.Scale.moving (2 * h) x = A239428.Scale.moving h x + A239428.Scale.moving h (x - h)
```

- `A239428.Point.pad` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.pad (n h : ℕ) :
  A239428.Edge.conv (A239428.Scale.moving h) A239428.Edge.Q n =
    ∑ z ∈ Finset.Icc (n + 1 - h) n, ↑(A239428.ordered z).card
```

- `A239428.Point.haar_conv` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.haar_conv (n i : ℕ) :
  A239428.Edge.conv (A239428.Point.H (2 ^ i)) A239428.Edge.Q n =
    ↑(A239428.Scale.F n (i + 1)) - 2 * ↑(A239428.Scale.F n i)
```

### [`D125.lean`](lean/D125.lean)

**verified (not standalone, imports `D124.lean`).**

- `A239428.Point.reflected` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.reflected (n h : ℕ) :
  ∑ x ∈ Finset.range (n + 1), A239428.Scale.moving h (x - h) ^ 2 ≤ A239428.Triangle.U h n
```

- `A239428.Point.budget` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.budget (n h : ℕ) : A239428.Triangle.U (2 * h) n + A239428.Point.energy h n ≤ 4 * A239428.Triangle.U h n
```

- `A239428.Point.cauchy` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.cauchy (n i : ℕ) :
  (↑(A239428.Scale.F n (i + 1)) - 2 * ↑(A239428.Scale.F n i)) ^ 2 ≤
    A239428.Point.energy (2 ^ i) n * A239428.Triangle.U 1 n
```

### [`D126.lean`](lean/D126.lean)

**verified (not standalone, imports `D125.lean`).**

- `A239428.Point.consume` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.consume (n i : ℕ) :
  A239428.Point.excess n i ^ 2 + A239428.Triangle.U (2 ^ (i + 1)) n * A239428.Triangle.U 1 n ≤
    4 * (A239428.Triangle.U (2 ^ i) n * A239428.Triangle.U 1 n)
```

- `A239428.Point.Surge.jump` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Surge.jump {n i D : ℕ} (self : A239428.Point.Surge n i D) :
  2 * A239428.Scale.F n i + 2 * D * 2 ^ i < A239428.Scale.F n (i + 1)
```

- `A239428.Point.Surge.count` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Surge.count {n i D : ℕ} (self : A239428.Point.Surge n i D) :
  D * 2 ^ i < n * (A239428.Point.losses n i D).card
```

- `A239428.Point.Surge.loss` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Surge.loss {n i D : ℕ} (self : A239428.Point.Surge n i D) :
  (2 * ↑D * 2 ^ i) ^ 2 < A239428.Point.energy (2 ^ i) n * A239428.Triangle.U 1 n
```

- `A239428.Point.Surge.cost` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Surge.cost {n i D : ℕ} (self : A239428.Point.Surge n i D) :
  (2 * ↑D * 2 ^ i) ^ 2 + A239428.Triangle.U (2 ^ (i + 1)) n * A239428.Triangle.U 1 n <
    4 * (A239428.Triangle.U (2 ^ i) n * A239428.Triangle.U 1 n)
```

- `A239428.Point.of_jump` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.of_jump {n i D : ℕ} (hh : 2 * A239428.Scale.F n i + 2 * D * 2 ^ i < A239428.Scale.F n (i + 1)) :
  A239428.Point.Surge n i D
```

- `A239428.Point.spike` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.spike {n D : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hd : A239428.Point.allowed n D) :
  ∃ i ≤ A239428.Triple.order n, A239428.Point.Surge n i D
```

### [`D127.lean`](lean/D127.lean)

**verified (not standalone, imports `D126.lean`).**

- `A239428.Point.decrease` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.decrease (n i : ℕ) :
  A239428.Point.changeAt n i ^ 2 + A239428.Point.stock n (i + 1) ≤ A239428.Point.stock n i
```

- `A239428.Point.square_sum` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.square_sum (n j : ℕ) :
  ∑ i ∈ Finset.range j, A239428.Point.changeAt n i ^ 2 + A239428.Point.stock n j ≤ ↑(A239428.Triangle.U 1 n) ^ 2
```

- `A239428.Point.total_change` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.total_change (n j : ℕ) :
  ∑ i ∈ Finset.range j, A239428.Point.changeAt n i + ↑(A239428.ordered n).card = ↑(A239428.Scale.F n j) / 2 ^ j
```

### [`D128.lean`](lean/D128.lean)

**verified (not standalone, imports `D127.lean`).**

- `A239428.Point.active_iff` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.active_iff {n i D j : ℕ} :
  i ∈ A239428.Point.active n j D ↔ i < j ∧ 2 * A239428.Scale.F n i + 2 * D * 2 ^ i < A239428.Scale.F n (i + 1)
```

- `A239428.Point.collect` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.collect {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (j D : ℕ) :
  A239428.Point.required n j D ≤ ∑ i ∈ A239428.Point.active n j D, A239428.Point.changeAt n i
```

### [`D129.lean`](lean/D129.lean)

**verified (not standalone, imports `D128.lean`).**

- `A239428.Point.requisite` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.requisite {n D : ℕ} (hd : A239428.Point.allowed n D) :
  0 < A239428.Point.required n (A239428.Triple.order n + 1) D
```

- `A239428.Point.total_cost` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.total_cost {n D : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hd : A239428.Point.allowed n D) :
  A239428.Point.required n (A239428.Triple.order n + 1) D ^ 2 ≤
    ↑(A239428.Point.active n (A239428.Triple.order n + 1) D).card *
      ∑ i ∈ A239428.Point.active n (A239428.Triple.order n + 1) D, A239428.Point.costAt n i
```

- `A239428.Point.charging` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.charging {n D : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hd : A239428.Point.allowed n D) :
  (A239428.Point.active n (A239428.Triple.order n + 1) D).Nonempty ∧
    (∀ i ∈ A239428.Point.active n (A239428.Triple.order n + 1) D, A239428.Point.Surge n i D) ∧
      A239428.Point.required n (A239428.Triple.order n + 1) D ^ 2 ≤
        ↑(A239428.Point.active n (A239428.Triple.order n + 1) D).card *
          ∑ i ∈ A239428.Point.active n (A239428.Triple.order n + 1) D, A239428.Point.costAt n i
```

### [`D13.lean`](lean/D13.lean)

**verified (not standalone, imports `D12.lean`).**

- `A239428.Runs.residual_sum` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.residual_sum (n d : ℕ) : A239428.Runs.residual n d = ∑ x ∈ A239428.ordered n, A239428.Runs.profile n x d
```

- `A239428.Runs.bend_sum` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.bend_sum (n t : ℕ) :
  A239428.Runs.bend (A239428.Runs.residual n) t =
    ∑ x ∈ A239428.ordered n, A239428.Runs.bend (A239428.Runs.profile n x) t
```

- `A239428.Runs.end_bend` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.end_bend {n x : ℕ} (he : A239428.Ramp.endsAt x) (t : ℕ) :
  A239428.Runs.bend (A239428.Runs.profile n x) t =
    A239428.Runs.spike (A239428.Runs.back x + A239428.Runs.back (n - x)) 2 t -
        A239428.Runs.spike (A239428.Runs.back x) 2 t -
      A239428.Runs.spike (A239428.Runs.back (n - x)) 2 t
```

- `A239428.Runs.inner_bend` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.inner_bend {n x : ℕ} (hx : x ∈ A239428.ordered n) (he : ¬A239428.Ramp.endsAt x) (t : ℕ) :
  A239428.Runs.bend (A239428.Runs.profile n x) t =
    A239428.Runs.spike (A239428.Runs.back x) 1 t - A239428.Runs.spike (A239428.Runs.back x) 2 t
```

- `A239428.Runs.profile_total` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.profile_total {n x : ℕ} (hx : x ∈ A239428.ordered n) (D : Finset ℕ) :
  -2 ≤ ∑ t ∈ D, A239428.Runs.bend (A239428.Runs.profile n x) t ∧
    ∑ t ∈ D, A239428.Runs.bend (A239428.Runs.profile n x) t ≤ 1
```

### [`D130.lean`](lean/D130.lean)

**verified (not standalone, imports `D129.lean`).**

- `A239428.Point.Charges.quota_drop` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Charges.quota_drop {n : ℕ} (self : A239428.Point.Charges n) :
  A239428.Point.Numerous n (A239428.Point.quota n)
```

- `A239428.Point.Charges.simultaneous` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.Charges.simultaneous {n : ℕ} (self : A239428.Point.Charges n) (D : ℕ) :
  A239428.Point.allowed n D →
    (A239428.Point.active n (A239428.Triple.order n + 1) D).Nonempty ∧
      (∀ i ∈ A239428.Point.active n (A239428.Triple.order n + 1) D, A239428.Point.Surge n i D) ∧
        A239428.Point.required n (A239428.Triple.order n + 1) D ^ 2 ≤
          ↑(A239428.Point.active n (A239428.Triple.order n + 1) D).card *
            ∑ i ∈ A239428.Point.active n (A239428.Triple.order n + 1) D, A239428.Point.costAt n i
```

- `A239428.Point.charges` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.charges {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) : A239428.Point.Charges n
```

- `A239428.Point.remaining` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.remaining
  (h :
    ∀ n > 8389969,
      A239428.Point.Previous n →
        A239428.Point.Tests n → A239428.Point.Fork n → A239428.Point.Charges n → 1 < OMA.S_oeis_a239428.a n) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

### [`D131.lean`](lean/D131.lean)

**verified (not standalone, imports `D130.lean`).**

- `A239428.Point.must_vary` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.must_vary {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (j : ℕ) :
  ↑(A239428.Scale.F n j) / 2 ^ j ≤ 2 + A239428.Point.variation n j
```

- `A239428.Point.near_total` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.near_total {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  99 * (↑(A239428.Scale.F n (A239428.Triple.order n + 1)) / 2 ^ (A239428.Triple.order n + 1)) <
    100 * A239428.Point.variation n (A239428.Triple.order n + 1)
```

- `A239428.Point.via_variation` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Point.via_variation
  (h :
    ∀ n > 8389969,
      A239428.Point.Previous n →
        A239428.Point.Tests n →
          A239428.Point.Fork n →
            A239428.Point.Charges n →
              100 * A239428.Point.variation n (A239428.Triple.order n + 1) ≤
                99 * (↑(A239428.Scale.F n (A239428.Triple.order n + 1)) / 2 ^ (A239428.Triple.order n + 1))) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

### [`D14.lean`](lean/D14.lean)

**verified (not standalone, imports `D13.lean`).**

- `A239428.Runs.total` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.total (n : ℕ) (D : Finset ℕ) :
  -2 * ↑(A239428.ordered n).card ≤ ∑ t ∈ D, A239428.Runs.bend (A239428.Runs.residual n) t ∧
    ∑ t ∈ D, A239428.Runs.bend (A239428.Runs.residual n) t ≤ ↑(A239428.ordered n).card
```

- `A239428.Runs.curvature` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.curvature (n : ℕ) (D : Finset ℕ) :
  ∑ t ∈ D, |A239428.Runs.bend (A239428.Runs.residual n) t| ≤ 3 * ↑(A239428.ordered n).card
```

- `A239428.Runs.rare_bends` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.rare_bends {n : ℕ} (hn : OMA.S_oeis_a239428.a n ≤ 1) (D : Finset ℕ) :
  ∑ t ∈ D, |A239428.Runs.bend (A239428.Runs.residual n) t| ≤ 6
```

### [`D15.lean`](lean/D15.lean)

**verified (not standalone, imports `D14.lean`).**

- `A239428.Runs.back_succ` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.back_succ {x : ℕ} (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + 1))) :
  A239428.Runs.back (x + 1) = A239428.Runs.back x + 1
```

- `A239428.Runs.before_iff` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.before_iff {x : ℕ} (hx : Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) :
  Nat.Prime (OMA.S_oeis_a239428.intervalCount (x - 1)) ↔ 1 < A239428.Runs.back x
```

- `A239428.Runs.next_iff` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.next_iff {n x : ℕ} (hx : x ∈ A239428.ordered n) :
  x + 1 ∈ A239428.ordered n ↔ ¬A239428.Ramp.endsAt x ∧ 1 < A239428.Runs.back (n - x)
```

- `A239428.Runs.prior_iff` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.prior_iff {n x : ℕ} (hx : x ∈ A239428.ordered n) :
  x - 1 ∈ A239428.ordered n ↔ ¬A239428.Ramp.endsAt (n - x) ∧ 1 < A239428.Runs.back x
```

- `A239428.Runs.pred_eq` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.pred_eq (n : ℕ) : A239428.Runs.predSet n = Finset.image (fun x => x + 1) (A239428.Runs.succSet n)
```

### [`D16.lean`](lean/D16.lean)

**verified (not standalone, imports `D15.lean`).**

- `A239428.Runs.cancel` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.cancel (n t : ℕ) :
  ∑ x ∈ A239428.Runs.predSet n, A239428.Runs.spike (A239428.Runs.back x) 2 t =
    ∑ x ∈ A239428.Runs.succSet n, A239428.Runs.spike (A239428.Runs.back x) 1 t
```

- `A239428.Runs.reflect` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.reflect (n t : ℕ) :
  ∑ x ∈ A239428.ordered n, A239428.Runs.edgeHit n t (n - x) = ∑ x ∈ A239428.ordered n, A239428.Runs.edgeHit n t x
```

- `A239428.Runs.pieces` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.pieces {n x : ℕ} (hx : x ∈ A239428.ordered n) (t : ℕ) :
  A239428.Runs.bend (A239428.Runs.profile n x) t =
    (((if x + 1 ∉ A239428.ordered n then A239428.Runs.spike (A239428.Runs.back x + A239428.Runs.back (n - x)) 2 t
            else 0) +
            if x + 1 ∈ A239428.ordered n then A239428.Runs.spike (A239428.Runs.back x) 1 t else 0) -
          if x - 1 ∈ A239428.ordered n then A239428.Runs.spike (A239428.Runs.back x) 2 t else 0) -
        A239428.Runs.edgeHit n t x -
      A239428.Runs.edgeHit n t (n - x)
```

### [`D17.lean`](lean/D17.lean)

**verified (not standalone, imports `D16.lean`).**

- `A239428.Runs.decomposition` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.decomposition (n t : ℕ) :
  A239428.Runs.bend (A239428.Runs.residual n) t = A239428.Runs.corners n t - 2 * A239428.Runs.turns n t
```

- `A239428.Runs.turns_nonneg` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.turns_nonneg (n t : ℕ) : 0 ≤ A239428.Runs.turns n t
```

- `A239428.Runs.positive` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.positive {n t : ℕ} (h : 0 < A239428.Runs.bend (A239428.Runs.residual n) t) :
  ∃ x ∈ A239428.Runs.tails n, A239428.Runs.back x + A239428.Runs.back (n - x) = t + 2
```

- `A239428.Runs.unique_positive` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.unique_positive {n r s : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1)
  (hr : 0 < A239428.Runs.bend (A239428.Runs.residual n) r) (hs : 0 < A239428.Runs.bend (A239428.Runs.residual n) s) :
  r = s
```

### [`D18.lean`](lean/D18.lean)

**verified (not standalone, imports `D17.lean`).**

- `A239428.Runs.residual_nonneg` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.residual_nonneg (n d : ℕ) : 0 ≤ A239428.Runs.residual n d
```

- `A239428.Runs.reached` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.reached {n d : ℕ} (h : 0 < A239428.Runs.residual n d) :
  ∃ x ∈ A239428.ordered n, d + 2 ≤ A239428.Runs.back x + A239428.Runs.back (n - x)
```

- `A239428.Runs.terminal_bend` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.terminal_bend {n d t : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hd : t < d)
  (hp : 0 < A239428.Runs.residual n d) : A239428.Runs.bend (A239428.Runs.residual n) t ≤ 0
```

- `A239428.Runs.concave` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.concave {n d i j : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hi : i ≤ j) (hj : j ≤ d)
  (hp : 0 < A239428.Runs.residual n d) :
  A239428.Runs.residual n (j + 1) - A239428.Runs.residual n j ≤
    A239428.Runs.residual n (i + 1) - A239428.Runs.residual n i
```

- `A239428.Runs.criterion` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.criterion
  (h :
    ∀ n > 1000001,
      (∃ d, ∃ t < d, 0 < A239428.Runs.residual n d ∧ 0 < A239428.Runs.bend (A239428.Runs.residual n) t) ∨
        ∃ D, 6 < ∑ t ∈ D, |A239428.Runs.bend (A239428.Runs.residual n) t|) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

### [`D19.lean`](lean/D19.lean)

**verified (not standalone, imports `D18.lean`).**

- `A239428.Classes.buckets_total` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.buckets_total (A : Finset ℕ) {p : ℕ} (hp : 0 < p) :
  ∑ r ∈ Finset.range p, (A239428.Residues.bucket A p r).card = A.card
```

- `A239428.Classes.cheapest` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.cheapest {f : ℕ → ℕ} {p : ℕ} (hp : 2 ≤ p) :
  ∃ a < p, ∃ b < p, a ≠ b ∧ p * (f a + f b) ≤ 2 * ∑ i ∈ Finset.range p, f i
```

- `A239428.Classes.remove_two` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.remove_two (A : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
  ∃ B ⊆ A, (A239428.Sift.support B p).card + 2 ≤ p ∧ ↑A.card ≤ ↑B.card + 2 / ↑p * ↑A.card
```

### [`D2.lean`](lean/D2.lean)

**verified (not standalone, imports `D1.lean`).**

- `A239428.Triangle.U_mono` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.U_mono (h : ℕ) {m n : ℕ} (hm : m ≤ n) : A239428.Triangle.U h m ≤ A239428.Triangle.U h n
```

- `A239428.Triangle.upper` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.upper (h n : ℕ) : A239428.Triangle.T h n ≤ A239428.Triangle.U h n
```

- `A239428.Triangle.bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.bound (h n : ℕ) : A239428.Triangle.T (2 * h) n ≤ A239428.Triangle.T h n + 3 * A239428.Triangle.U h n
```

- `A239428.Triangle.lower` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.lower (h n : ℕ) :
  2 * A239428.Triangle.S h n ^ 2 ≤ (↑n + 1) * (A239428.Triangle.U h n + A239428.Triangle.T h n)
```

- `A239428.Triangle.variance` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.variance {a b : ℤ} (hb : 0 < b) (ha : b ≤ a) {h n : ℕ}
  (hj : a * A239428.Triangle.T h n < b * A239428.Triangle.T (2 * h) n) :
  2 * (a - b) * A239428.Triangle.S h n ^ 2 < (a + 2 * b) * (↑n + 1) * A239428.Triangle.U h n
```

- `A239428.Triangle.tame` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.tame {h n : ℕ} (hv : 10 * (↑n + 1) * A239428.Triangle.U h n ≤ 11 * A239428.Triangle.S h n ^ 2) :
  3 * A239428.Triangle.T (2 * h) n ≤ 14 * A239428.Triangle.T h n
```

### [`D20.lean`](lean/D20.lean)

**verified (not standalone, imports `D19.lean`).**

- `A239428.Classes.thin_primes` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.thin_primes (A P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
  ∃ B ⊆ A, (∀ p ∈ P, (A239428.Sift.support B p).card + 2 ≤ p) ∧ ↑A.card ≤ ↑B.card + (∑ p ∈ P, 2 / ↑p) * ↑A.card
```

- `A239428.Classes.thin_single` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.thin_single (A : Finset ℕ) (q : ℕ) :
  ∃ B ⊆ A,
    (∀ p ∈ q.primeFactors, (A239428.Sift.support B p).card + 2 ≤ p) ∧ (1 - A239428.Classes.tax q) * ↑A.card ≤ ↑B.card
```

- `A239428.Classes.thin_family` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.thin_family (A T : Finset ℕ) (he : ∀ q ∈ T, A239428.Classes.tax q ≤ 1 / 8) :
  ∃ B ⊆ A,
    (∀ q ∈ T, ∀ p ∈ q.primeFactors, (A239428.Sift.support B p).card + 2 ≤ p) ∧ (7 / 8) ^ T.card * ↑A.card ≤ ↑B.card
```

### [`D21.lean`](lean/D21.lean)

**verified (not standalone, imports `D20.lean`).**

- `A239428.Classes.quotient_info` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.quotient_info {A : Finset ℕ} {m N : ℕ} (ha : A ⊆ Finset.range (3 * N)) (r : ℕ) :
  A239428.Classes.quotient A m r ⊆ Finset.range (3 * N / m + 1) ∧
    (A239428.Classes.quotient A m r).card = (A239428.Residues.bucket A m r).card ∧
      ∀ x ∈ A239428.Classes.quotient A m r, r + m * x ∈ A
```

- `A239428.Classes.Setup.hk` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Setup.hk {A : Finset ℕ} {N K Y : ℕ} (self : A239428.Classes.Setup A N K Y) : 8 ≤ K
```

- `A239428.Classes.Setup.hy` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Setup.hy {A : Finset ℕ} {N K Y : ℕ} (self : A239428.Classes.Setup A N K Y) : K ≤ Y
```

- `A239428.Classes.Setup.hn` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Setup.hn {A : Finset ℕ} {N K Y : ℕ} (self : A239428.Classes.Setup A N K Y) : Y ^ 80 ≤ N
```

- `A239428.Classes.Setup.ha` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Setup.ha {A : Finset ℕ} {N K Y : ℕ} (self : A239428.Classes.Setup A N K Y) : A ⊆ Finset.range (3 * N)
```

- `A239428.Classes.Setup.hs` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Setup.hs {A : Finset ℕ} {N K Y : ℕ} (self : A239428.Classes.Setup A N K Y) (p : ℕ) :
  p ∈ A239428.Sift.primes K Y → (A239428.Sift.support A p).card + 2 ≤ p
```

- `A239428.Classes.quotient_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.quotient_bound {A : Finset ℕ} {N K Y m r : ℕ} (s : A239428.Classes.Setup A N K Y) (hm : 0 < m)
  (hv : Y ^ 40 * m ≤ N) {D : Finset ℕ} (hd : D ⊆ A239428.Classes.quotient A m r)
  (he : ∀ p ∈ m.primeFactors, (A239428.Sift.support D p).card + 2 ≤ p) :
  ↑D.card * ↑m * (A239428.Sift.factor K * Real.log ↑Y ^ 2) ≤ 16 * ↑N
```

### [`D22.lean`](lean/D22.lean)

**verified (not standalone, imports `D21.lean`).**

- `A239428.Classes.family_bound` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.family_bound {A : Finset ℕ} {N K Y m : ℕ} (s : A239428.Classes.Setup A N K Y) (T : Finset ℕ)
  (ht : ∀ q ∈ T, 0 < q ∧ A239428.Classes.tax q ≤ 1 / 8) (hM : m = ∏ q ∈ T, q) (hv : Y ^ 40 * m ≤ N) (r : ℕ) :
  (7 / 8) ^ T.card * ↑(A239428.Residues.bucket A m r).card * ↑m * (A239428.Sift.factor K * Real.log ↑Y ^ 2) ≤ 16 * ↑N
```

- `A239428.Classes.spread_one` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.spread_one {A : Finset ℕ} {N K Y m : ℕ} (s : A239428.Classes.Setup A N K Y) (hm : 0 < m)
  (hv : Y ^ 40 * m ≤ N) (he : A239428.Classes.tax m ≤ 1 / 2) (r : ℕ) :
  ↑(A239428.Residues.bucket A m r).card * ↑m * (A239428.Sift.factor K * Real.log ↑Y ^ 2) ≤ 32 * ↑N
```

### [`D23.lean`](lean/D23.lean)

**verified (not standalone, imports `D22.lean`).**

- `A239428.Classes.waste_bound` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.waste_bound (A : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) :
  2 * k * (A239428.Classes.waste A k q).card ≤ A.card
```

- `A239428.Classes.core_mass` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.core_mass {A T : Finset ℕ} (hk : 0 < T.card) (ht : ∀ q ∈ T, 0 < q) :
  A.card ≤ 2 * (A239428.Classes.core A T).card
```

### [`D24.lean`](lean/D24.lean)

**verified (not standalone, imports `D23.lean`).**

- `A239428.Classes.components` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.components (A : Finset ℕ) {m n : ℕ} (hm : m.Coprime n) :
  (A239428.Sift.support A (m * n)).card ≤ (A239428.Sift.support A m).card * (A239428.Sift.support A n).card
```

- `A239428.Classes.product_support` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.product_support (A : Finset ℕ) {T : Finset ℕ} (ht : (↑T).Pairwise Nat.Coprime) :
  (A239428.Sift.support A (∏ q ∈ T, q)).card ≤ ∏ q ∈ T, (A239428.Sift.support A q).card
```

- `A239428.Classes.core_support` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.core_support (A : Finset ℕ) {T : Finset ℕ} (ht : (↑T).Pairwise Nat.Coprime)
  (hb : ∀ q ∈ T, 4 * (A239428.Classes.fat A T.card q).card ≤ 3 * q) :
  4 ^ T.card * (A239428.Sift.support (A239428.Classes.core A T) (∏ q ∈ T, q)).card ≤ 3 ^ T.card * ∏ q ∈ T, q
```

### [`D25.lean`](lean/D25.lean)

**verified (not standalone, imports `D24.lean`).**

- `A239428.Classes.core_upper` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.core_upper {A T : Finset ℕ} {N K Y m : ℕ} (s : A239428.Classes.Setup A N K Y)
  (ht : ∀ q ∈ T, 0 < q ∧ A239428.Classes.tax q ≤ 1 / 8) (hM : m = ∏ q ∈ T, q) (hv : Y ^ 40 * m ≤ N) :
  (7 / 8) ^ T.card * ↑(A239428.Classes.core A T).card * ↑m * (A239428.Sift.factor K * Real.log ↑Y ^ 2) ≤
    ↑(A239428.Sift.support (A239428.Classes.core A T) m).card * (16 * ↑N)
```

- `A239428.Classes.core_fraction` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.core_fraction {A T : Finset ℕ} (ht : (↑T).Pairwise Nat.Coprime)
  (hb : ∀ q ∈ T, 4 * (A239428.Classes.fat A T.card q).card ≤ 3 * q) :
  ↑(A239428.Sift.support (A239428.Classes.core A T) (∏ q ∈ T, q)).card ≤ (3 / 4) ^ T.card * ↑(∏ q ∈ T, q)
```

- `A239428.Classes.cap` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.cap {A T : Finset ℕ} {N K Y : ℕ} (s : A239428.Classes.Setup A N K Y) {c : ℝ}
  (hc : c * ↑N ≤ ↑A.card * Real.log ↑Y ^ 2) (ht : ∀ q ∈ T, 0 < q ∧ A239428.Classes.tax q ≤ 1 / 8) (hk : 0 < T.card)
  (hv : Y ^ 40 * ∏ q ∈ T, q ≤ N) (hp : (↑T).Pairwise Nat.Coprime)
  (hb : ∀ q ∈ T, 4 * (A239428.Classes.fat A T.card q).card ≤ 3 * q) : c * A239428.Sift.factor K ≤ 32 * (6 / 7) ^ T.card
```

### [`D26.lean`](lean/D26.lean)

**verified (not standalone, imports `D25.lean`).**

- `A239428.Classes.admissible_prime` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.admissible_prime {B q : ℕ} (hq : Nat.Prime q) (hb : B < q) (hl : 16 ≤ q) :
  A239428.Classes.admissible B q
```

- `A239428.Classes.separate` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.separate {P : ℕ → Prop} (h : ∀ (B : ℕ), ∃ q, A239428.Classes.admissible B q ∧ P q) (k : ℕ) :
  ∃ T, T.card = k ∧ (↑T).Pairwise Nat.Coprime ∧ ∀ q ∈ T, 1 < q ∧ A239428.Classes.tax q ≤ 1 / 8 ∧ P q
```

- `A239428.Classes.choose_count` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.choose_count {c : ℝ} (hc : 0 < c) (K : ℕ) : ∃ k, 0 < k ∧ 32 * (6 / 7) ^ k < c * A239428.Sift.factor K
```

### [`D27.lean`](lean/D27.lean)

**verified (not standalone, imports `D26.lean`).**

- `A239428.Classes.scales_ne` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.scales_ne : A239428.Classes.scales.NeBot
```

- `A239428.Classes.scales_le` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.scales_le : A239428.Classes.scales ≤ Filter.atTop
```

- `A239428.Classes.scales_neg` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.scales_neg {P : ℕ → Prop} (h : ¬∀ᶠ (Y : ℕ) in A239428.Classes.scales, P Y) :
  ∀ᶠ (Y : ℕ) in A239428.Classes.scales, ¬P Y
```

- `A239428.Classes.rich_scales` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.rich_scales {A : ℕ → Finset ℕ} {K : ℕ} {c : ℝ} (hc : 0 < c)
  (hs :
    ∀ᶠ (Y : ℕ) in A239428.Classes.scales,
      A239428.Classes.Setup (A Y) (Y ^ 100) K Y ∧ c * ↑(Y ^ 100) ≤ ↑(A Y).card * Real.log ↑Y ^ 2) :
  ∃ k B,
    0 < k ∧
      ∀ (q : ℕ),
        A239428.Classes.admissible B q →
          ∀ᶠ (Y : ℕ) in A239428.Classes.scales, 3 * q < 4 * (A239428.Classes.fat (A Y) k q).card
```

### [`D28.lean`](lean/D28.lean)

**verified (not standalone, imports `D27.lean`).**

- `A239428.Classes.tax_more` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.tax_more {q p : ℕ} (hq : 0 < q) (he : A239428.Classes.tax q ≤ 1 / 8) (hp : Nat.Prime p) (hl : 8 ≤ p) :
  A239428.Classes.tax (q * p) ≤ 1 / 2
```

- `A239428.Classes.two_classes` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.two_classes {q p : ℕ} (A : Finset ℕ) (a b : ℕ) (hc : q.Coprime p) :
  A239428.Residues.bucket (A239428.Residues.bucket A q a) p b ⊆
    A239428.Residues.bucket A (q * p) (↑(Nat.chineseRemainder hc a b) % (q * p))
```

- `A239428.Classes.double_bucket` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.double_bucket {A : Finset ℕ} {N K Y q p : ℕ} (s : A239428.Classes.Setup A N K Y) (hq : 0 < q)
  (he : A239428.Classes.tax q ≤ 1 / 8) (hv : q ≤ Y) (hp : p ∈ A239428.Sift.primes K Y) (hu : ¬p ∣ q) (a b : ℕ) :
  ↑(A239428.Residues.bucket (A239428.Residues.bucket A q a) p b).card *
      (↑q * (A239428.Sift.factor K * Real.log ↑Y ^ 2)) ≤
    32 * ↑N / ↑p
```

### [`D29.lean`](lean/D29.lean)

**verified (not standalone, imports `D28.lean`).**

- `A239428.Classes.class_collisions` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.class_collisions {A : Finset ℕ} {N K Y q p : ℕ} {R : ℕ → Finset ℕ} (s : A239428.Classes.Setup A N K Y)
  (hq : 0 < q) (he : A239428.Classes.tax q ≤ 1 / 8) (hv : q ≤ Y) (hp : p ∈ A239428.Sift.primes K Y) (hu : ¬p ∣ q)
  (hr : A239428.Sift.Avoid A R p) (a x : ℕ) :
  ↑{y ∈ A239428.Residues.bucket A q a | (x + y) % p ∈ A239428.Sift.collide R p}.card *
      (↑q * (A239428.Sift.factor K * Real.log ↑Y ^ 2)) ≤
    128 * ↑N / ↑p
```

- `A239428.Classes.cost_nonneg` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.cost_nonneg (R : ℕ → Finset ℕ) (q L Y n : ℕ) : 0 ≤ A239428.Classes.cost R q L Y n
```

- `A239428.Classes.cost_cover` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.cost_cover (R : ℕ → Finset ℕ) (q L Y n : ℕ) :
  A239428.Sift.loss R L Y n ≤ A239428.Classes.cost R q L Y n + 2 * A239428.Classes.tax q
```

### [`D3.lean`](lean/D3.lean)

**verified (not standalone, imports `D2.lean`).**

- `A239428.Triangle.row` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.row {n h i : ℕ} (hn : n < h) (hi : i ≤ n / 2) :
  ∑ k ∈ Finset.range (n / 2 + 1), ↑(A239428.ordered k).card ≤ ∑ j ∈ Finset.range h, ↑(A239428.ordered (n - i - j)).card
```

- `A239428.Triangle.top` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.top {n h : ℕ} (hn : n < h) : ↑(n / 2 + 1) * ↑(A239428.good 0 (n / 4)).card ^ 2 ≤ A239428.Triangle.T h n
```

### [`D30.lean`](lean/D30.lean)

**verified (not standalone, imports `D29.lean`).**

- `A239428.Classes.Block.toSetup` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.toSetup {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : A239428.Classes.Setup A N K Y
```

- `A239428.Classes.Block.hl` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hl {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : K ≤ L
```

- `A239428.Classes.Block.hly` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hly {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : L ≤ Y
```

- `A239428.Classes.Block.hq` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hq {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : 0 < q
```

- `A239428.Classes.Block.he` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.he {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : A239428.Classes.tax q ≤ 1 / 8
```

- `A239428.Classes.Block.hv` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hv {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : q ≤ Y
```

- `A239428.Classes.Block.hr` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hr {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) (p : ℕ) : p ∈ A239428.Sift.primes K Y → A239428.Sift.Avoid A R p
```

- `A239428.Classes.Block.hc` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hc {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : c * ↑N ≤ ↑A.card * Real.log ↑Y ^ 2
```

- `A239428.Classes.Block.hL` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hL {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : 8192 * ↑k ≤ ↑L * (c * A239428.Sift.factor K)
```

- `A239428.Classes.Block.hk'` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.Block.hk' {A : Finset ℕ} {N K L Y k q : ℕ} {c : ℝ} {R : ℕ → Finset ℕ}
  (self : A239428.Classes.Block A N K L Y k q c R) : 0 < k
```

- `A239428.Classes.average` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.average {A : Finset ℕ} {N K L Y q k : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
  (s : A239428.Classes.Block A N K L Y k q c R) (a x : ℕ) :
  (∑ y ∈ A239428.Residues.bucket A q a, A239428.Classes.cost R q L Y (x + y)) *
      (↑q * (A239428.Sift.factor K * Real.log ↑Y ^ 2)) ≤
    512 * ↑N / ↑L
```

- `A239428.Classes.few_excess` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.few_excess {A : Finset ℕ} {N K L Y q k : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
  (s : A239428.Classes.Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ A239428.Classes.fat A k q) (x : ℕ) :
  ∑ y ∈ A239428.Residues.bucket A q a, A239428.Classes.cost R q L Y (x + y) ≤ ↑(A239428.Residues.bucket A q a).card / 8
```

### [`D31.lean`](lean/D31.lean)

**verified (not standalone, imports `D30.lean`).**

- `A239428.Classes.half_clean` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.half_clean {A : Finset ℕ} {N K L Y q k : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
  (s : A239428.Classes.Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ A239428.Classes.fat A k q) (x : ℕ) :
  (A239428.Residues.bucket A q a).card ≤
    2 * {y ∈ A239428.Residues.bucket A q a | A239428.Sift.loss R L Y (x + y) ≤ 1 / 2}.card
```

- `A239428.Classes.matched` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.matched {A : Finset ℕ} {q k r : ℕ} (hr : r < q) (hm : 3 * q < 4 * (A239428.Classes.fat A k q).card) :
  q ≤ 2 * (A239428.Classes.compatible A k q r).card
```

### [`D32.lean`](lean/D32.lean)

**verified (not standalone, imports `D31.lean`).**

- `A239428.Classes.active_large` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.active_large {A : Finset ℕ} {q k r : ℕ} (hr : r < q)
  (hm : 3 * q < 4 * (A239428.Classes.fat A k q).card) : A.card ≤ 4 * k * (A239428.Classes.active A k q r).card
```

- `A239428.Classes.pair_many` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.pair_many {A : Finset ℕ} {N K L Y q k : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
  (s : A239428.Classes.Block A N K L Y k q c R) {r : ℕ} (hr : r < q)
  (hm : 3 * q < 4 * (A239428.Classes.fat A k q).card) :
  A.card ^ 2 ≤ 16 * k ^ 2 * q * {z ∈ A ×ˢ A | (z.1 + z.2) % q = r ∧ A239428.Sift.loss R L Y (z.1 + z.2) ≤ 1 / 2}.card
```

### [`D33.lean`](lean/D33.lean)

**verified (not standalone, imports `D32.lean`).**

- `A239428.Classes.segment_card` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.segment_card {N q : ℕ} (h : q ≤ N) (r : ℕ) : (A239428.Classes.segment N q r).card * q ≤ 5 * N
```

- `A239428.Classes.segment_high` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.segment_high (N M q r : ℕ) :
  {n ∈ A239428.Classes.segment N q r | M < OMA.S_oeis_a239428.a n} = A239428.Residues.bucket (A239428.Sift.high N M) q r
```

- `A239428.Classes.upper_pairs` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.upper_pairs {q r : ℕ} {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W) (ha : A ⊆ A239428.good N (2 * N))
  {P : ℕ → Prop} [DecidablePred P] (hp : ∀ (n : ℕ), P n → n % q = r)
  (h : ∀ (n : ℕ), P n → ↑(A239428.Sift.lefts A n).card * W ≤ 24 * ↑N) :
  ↑{z ∈ A ×ˢ A | P (z.1 + z.2)}.card * W ≤
    ↑(A239428.Residues.bucket (A239428.Sift.high N M) q r).card * (24 * ↑N) +
      ↑(A239428.Classes.segment N q r).card * (2 * ↑M * W)
```

### [`D34.lean`](lean/D34.lean)

**verified (not standalone, imports `D33.lean`).**

- `A239428.Classes.class_mass` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.class_mass {A : Finset ℕ} {N K L Y q k : ℕ} {R : ℕ → Finset ℕ} {c : ℝ} {r M : ℕ}
  (s : A239428.Classes.Block A N K L Y k q c R) (hc : 0 < c) (ha : A ⊆ A239428.good N (2 * N)) (hr : r < q)
  (hm : 3 * q < 4 * (A239428.Classes.fat A k q).card) (hs : 320 * ↑k ^ 2 * ↑M * Real.log ↑Y ^ 4 ≤ c ^ 2 * ↑N) :
  c ^ 2 * A239428.Sift.factor L ^ 2 * ↑N ≤
    768 * ↑k ^ 2 * ↑q * ↑(A239428.Residues.bucket (A239428.Sift.high N M) q r).card
```

### [`D35.lean`](lean/D35.lean)

**verified (not standalone, imports `D34.lean`).**

- `A239428.Classes.gates` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.gates (h : ¬A239428.Sift.Runs) :
  ∃ K c A,
    0 < c ∧
      ∀ᶠ (Y : ℕ) in A239428.Classes.scales,
        A239428.Classes.Setup (A Y) (Y ^ 100) K Y ∧
          c * ↑(Y ^ 100) ≤ ↑(A Y).card * Real.log ↑Y ^ 2 ∧ A Y ⊆ A239428.good (Y ^ 100) (2 * Y ^ 100)
```

- `A239428.Classes.threshold` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.threshold {K k : ℕ} {c : ℝ} (hc : 0 < c) : ∃ L, K ≤ L ∧ 8192 * ↑k ≤ ↑L * (c * A239428.Sift.factor K)
```

### [`D36.lean`](lean/D36.lean)

**verified (not standalone, imports `D35.lean`).**

- `A239428.Classes.class_density` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.class_density (h : ¬A239428.Sift.Runs) :
  ∃ B δ η,
    0 < δ ∧
      0 < η ∧
        ∀ (q : ℕ),
          A239428.Classes.admissible B q →
            ∀ᶠ (Y : ℕ) in A239428.Classes.scales,
              ∀ (M : ℕ),
                ↑M * Real.log ↑Y ^ 4 ≤ η * ↑(Y ^ 100) →
                  ∀ r < q, δ * ↑(Y ^ 100) ≤ ↑q * ↑(A239428.Residues.bucket (A239428.Sift.high (Y ^ 100) M) q r).card
```

- `A239428.Classes.fixed_level` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.fixed_level {η : ℝ} (he : 0 < η) (M : ℕ) :
  ∀ᶠ (Y : ℕ) in A239428.Classes.scales, ↑M * Real.log ↑Y ^ 4 ≤ η * ↑(Y ^ 100)
```

### [`D37.lean`](lean/D37.lean)

**verified (not standalone, imports `D36.lean`).**

- `A239428.Classes.full_interval` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.full_interval {q r b D M : ℕ} (h : ∀ n ∈ Finset.Ioc b (b + D), M < OMA.S_oeis_a239428.a n) (hr : r < q)
  (hd : q ∣ D) : D ≤ q * (A239428.Residues.bucket (A239428.Sift.hits b D M) q r).card
```

- `A239428.Classes.simultaneous` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Classes.simultaneous :
  ∃ B δ,
    0 < δ ∧
      ∀ (T : Finset ℕ),
        (∀ q ∈ T, A239428.Classes.admissible B q) →
          ∀ (M D : ℕ),
            ∃ b > D,
              ∃ L > D, ∀ q ∈ T, ∀ r < q, δ * ↑L ≤ ↑q * ↑(A239428.Residues.bucket (A239428.Sift.hits b L M) q r).card
```

### [`D38.lean`](lean/D38.lean)

**verified (not standalone, imports `D37.lean`).**

- `A239428.Moment.rest_pos` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.rest_pos (K Y : ℕ) (P : Finset ℕ) : 0 < A239428.Moment.rest K Y P
```

- `A239428.Moment.product` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.product {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (hs : P ⊆ A239428.Sift.primes K Y) :
  (A239428.Triple.base K * Real.log ↑Y * A239428.Moment.rest K Y P) ^ 4 ≤ ∏ p ∈ P, (1 + A239428.Translates.v 4 p)
```

### [`D39.lean`](lean/D39.lean)

**verified (not standalone, imports `D38.lean`).**

- `A239428.Moment.sieve` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.sieve {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (hs : P ⊆ A239428.Sift.primes K Y)
  (hx : Y ^ 160 ≤ X) (hA : A ⊆ Finset.range X) (ha : ∀ p ∈ P, (A239428.Sift.support A p).card + 4 ≤ p) :
  ↑A.card * (A239428.Triple.base K * Real.log ↑Y * A239428.Moment.rest K Y P) ^ 4 ≤ 4 * ↑X
```

- `A239428.Moment.Gate.small` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.Gate.small {A : Finset ℕ} {N Y v : ℕ} (self : A239428.Moment.Gate A N Y v) : A ⊆ A239428.good N (2 * N)
```

- `A239428.Moment.Gate.hy` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.Gate.hy {A : Finset ℕ} {N Y v : ℕ} (self : A239428.Moment.Gate A N Y v) : Y ≤ N
```

- `A239428.Moment.Gate.hv` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.Gate.hv {A : Finset ℕ} {N Y v : ℕ} (self : A239428.Moment.Gate A N Y v) : 0 < v
```

- `A239428.Moment.Gate.prime` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.Gate.prime {A : Finset ℕ} {N Y v : ℕ} (self : A239428.Moment.Gate A N Y v) (x : ℕ) :
  x ∈ A → Nat.Prime (2 * x - 1) ∧ (Nat.Prime (2 * x + v - 1) ∨ ∃ t, Y < t ∧ Nat.Prime t ∧ 2 * t = 2 * x + v - 1)
```

- `A239428.Moment.affine` · line 39 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Moment.affine {j x Y : ℕ} {b : Bool} (hx : Y < x) (hg : A239428.Sift.gateAt j b x) :
  Nat.Prime (2 * x + A239428.Moment.offset j b - 1) ∨
    ∃ t, Y < t ∧ Nat.Prime t ∧ 2 * t = 2 * x + A239428.Moment.offset j b - 1
```

### [`D4.lean`](lean/D4.lean)

**verified (not standalone, imports `D3.lean`).**

- `A239428.Triangle.mass` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.mass {m n : ℕ} (hm : 33 ≤ m) (hn : 2 ^ m ≤ n) (hn' : n < 2 ^ (m + 1)) :
  8 ^ (m + 1) < 65536 * (↑m + 1) ^ 4 * A239428.Triangle.T (2 ^ (m + 1)) n
```

### [`D40.lean`](lean/D40.lean)

**verified (not standalone, imports `D39.lean`).**

- `A239428.Moment.avoid` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.avoid {A : Finset ℕ} {N Y v p : ℕ} (g : A239428.Moment.Gate A N Y v) (hp : Nat.Prime p) (hl : 2 < p)
  (hu : p ≤ Y) {x : ℕ} (hx : x ∈ A) : A239428.Moment.line p v x ≠ 0 ∧ A239428.Moment.line p v x ≠ v
```

- `A239428.Moment.line_count` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.line_count {p : ℕ} (A : Finset ℕ) (v : ℕ) (hp : Nat.Prime p) (hl : 2 < p) :
  (A239428.Sift.support A p).card ≤ (Finset.image (A239428.Moment.line p v) A).card
```

### [`D41.lean`](lean/D41.lean)

**verified (not standalone, imports `D40.lean`).**

- `A239428.Moment.slots` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.slots {A : Finset ℕ} {N Y v p d : ℕ} (g : A239428.Moment.Gate A N Y v) (hp : Nat.Prime p) (hl : 2 < p)
  (hu : p ≤ Y) (hv : v < p) (hd : v < d) (h₁ : ¬p ∣ 2 * d) (h₂ : ¬p ∣ 2 * d + v) (h₃ : ¬p ∣ 2 * d - v) :
  (A239428.Sift.support (A239428.Moment.rows A d) p).card + 4 ≤ p
```

### [`D42.lean`](lean/D42.lean)

**verified (not standalone, imports `D41.lean`).**

- `A239428.Moment.rows_le` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.rows_le {A : Finset ℕ} {N Y v d K : ℕ} (g : A239428.Moment.Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y)
  (hn : Y ^ 160 ≤ N) (hv : v ≤ K) (hd : v < d) :
  ↑(A239428.Moment.rows A d).card *
      (A239428.Triple.base K * Real.log ↑Y * A239428.Moment.rest K Y (A239428.Moment.allowed K Y d v)) ^ 4 ≤
    12 * ↑N
```

- `A239428.Moment.penalty` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.penalty {p K r : ℕ} (hp : Nat.Prime p) (hk : 24 * r ≤ K) (hl : K < p) :
  1 ≤ A239428.Triple.unitFactor p ^ (12 * r) * (1 + ↑K / ↑p)
```

### [`D43.lean`](lean/D43.lean)

**verified (not standalone, imports `D42.lean`).**

- `A239428.Moment.extra_nonneg` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.extra_nonneg (K : ℕ) (B : Finset ℕ) : 0 ≤ A239428.Moment.extra K B
```

- `A239428.Moment.extra_union` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.extra_union (K : ℕ) (B C : Finset ℕ) :
  A239428.Moment.extra K (B ∪ C) ≤ A239428.Moment.extra K B * A239428.Moment.extra K C
```

- `A239428.Moment.excluded_sub` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.excluded_sub (K Y d v : ℕ) : A239428.Moment.excluded K Y d v ⊆ A239428.Sift.primes K Y
```

- `A239428.Moment.paid` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.paid {K r : ℕ} (hk : 24 * r ≤ K) (Y d v : ℕ) :
  1 ≤ A239428.Moment.rest K Y (A239428.Moment.allowed K Y d v) ^ (4 * r) * A239428.Moment.burden K Y d v
```

### [`D44.lean`](lean/D44.lean)

**verified (not standalone, imports `D43.lean`).**

- `A239428.Moment.row_power` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.row_power {A : Finset ℕ} {N Y v d K r : ℕ} (g : A239428.Moment.Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y)
  (hn : Y ^ 160 ≤ N) (hv : v ≤ K) (hd : v < d) (hr : 24 * r ≤ K) :
  (↑(A239428.Moment.rows A d).card * (A239428.Triple.base K * Real.log ↑Y) ^ 4) ^ r ≤
    (12 * ↑N) ^ r * A239428.Moment.burden K Y d v
```

- `A239428.Moment.weight_sum` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.weight_sum {Y K : ℕ} {I : Finset ℕ} {f : ℕ → ℕ} {X : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (hi : Set.InjOn f ↑I)
  (hx : ∀ d ∈ I, 0 < f d ∧ f d ≤ X) : ∑ d ∈ I, A239428.Collision.weight K Y (f d) ≤ ↑X * 3
```

- `A239428.Moment.burden_sum` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.burden_sum {Y K : ℕ} (N v : ℕ) (hk : 1 ≤ K) (hy : K ≤ Y) :
  ∑ d ∈ Finset.Ioc v (5 * N), A239428.Moment.burden K Y d v ≤ 135 * ↑N
```

### [`D45.lean`](lean/D45.lean)

**verified (not standalone, imports `D44.lean`).**

- `A239428.Moment.small_rows` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.small_rows {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v) (d K : ℕ) :
  ↑(A239428.Moment.rows A d).card * (A239428.Triple.base K * Real.log ↑Y) ^ 4 ≤ 12 * ↑N * Real.log ↑Y ^ 4
```

- `A239428.Moment.sum_rows` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.sum_rows {A : Finset ℕ} {N Y v K r : ℕ} (g : A239428.Moment.Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y)
  (hn : Y ^ 160 ≤ N) (hv : v ≤ K) (hr : 24 * r ≤ K) (hs : (↑v + 1) * Real.log ↑Y ^ (4 * r) ≤ ↑N) :
  ∑ d ∈ Finset.Icc 0 (5 * N), (↑(A239428.Moment.rows A d).card * (A239428.Triple.base K * Real.log ↑Y) ^ 4) ^ r ≤
    136 * ↑N * (12 * ↑N) ^ r
```

- `A239428.Moment.negligible` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Moment.negligible (K r : ℕ) : ∀ᶠ (Y : ℕ) in Filter.atTop, (↑K + 1) * Real.log ↑Y ^ (4 * r) ≤ ↑(Y ^ 200)
```

### [`D46.lean`](lean/D46.lean)

**verified (not standalone, imports `D45.lean`).**

- `A239428.Spectrum.pairs_small` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.pairs_small {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v) {x : ℕ} (hx : x ∈ A) :
  N < x ∧ x ≤ 2 * N
```

- `A239428.Spectrum.forward` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.forward {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) {t : ZMod P} (ht : t.val ≤ 2 * N) {x y : ℕ} (h : (x, y) ∈ A239428.Spectrum.differences A t) :
  x = y + t.val ∧ y ∈ A239428.Moment.rows A t.val
```

- `A239428.Spectrum.small_side` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.small_side {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) {t : ZMod P} (ht : t.val ≤ 2 * N) :
  (A239428.Spectrum.differences A t).card ≤ (A239428.Moment.rows A t.val).card
```

### [`D47.lean`](lean/D47.lean)

**verified (not standalone, imports `D46.lean`).**

- `A239428.Spectrum.orientation` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.orientation {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) (t : ZMod P) :
  (A239428.Spectrum.differences A t).card ≤ (A239428.Moment.rows A t.val).card ∨
    (A239428.Spectrum.differences A t).card ≤ (A239428.Moment.rows A (-t).val).card
```

- `A239428.Spectrum.transport` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.transport {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) (f : ℕ → ℝ) (hf : Monotone f) (h₀ : ∀ (x : ℕ), 0 ≤ f x) :
  ∑ t, f (A239428.Spectrum.differences A t).card ≤ 2 * ∑ d ∈ Finset.Icc 0 (5 * N), f (A239428.Moment.rows A d).card
```

### [`D48.lean`](lean/D48.lean)

**verified (not standalone, imports `D47.lean`).**

- `A239428.Spectrum.scale_pos` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.scale_pos (K : ℕ) : 0 < A239428.Spectrum.scale K
```

- `A239428.Spectrum.moment` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.moment {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y ^ 160 ≤ N) (hv : v ≤ K) (hr : 24 * r ≤ K)
  (hs : (↑v + 1) * Real.log ↑Y ^ (4 * r) ≤ ↑N) :
  ∑ t, A239428.Spectrum.corr A Y t ^ r ≤ 60 * ↑P * A239428.Spectrum.scale K ^ r
```

### [`D49.lean`](lean/D49.lean)

**verified (not standalone, imports `D48.lean`).**

- `A239428.Spectrum.orth` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.orth {P : ℕ} [NeZero P] (a : ZMod P) : ∑ t, ZMod.stdAddChar (a * t) = if a = 0 then ↑P else 0
```

- `A239428.Spectrum.ortho` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.ortho {P : ℕ} [NeZero P] (a b : ZMod P) :
  ∑ t, ZMod.stdAddChar (a * t) * (starRingEnd ℂ) (ZMod.stdAddChar (b * t)) = if a = b then ↑P else 0
```

- `A239428.Spectrum.energy` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.energy.{u_1} {P : ℕ} [NeZero P] {ι : Type u_1} [Fintype ι] (a : ι → ZMod P) (w : ι → ℂ) :
  ↑(∑ t, ‖∑ i, w i * ZMod.stdAddChar (a i * t)‖ ^ 2) =
    ↑P * ∑ i, ∑ j, if a j = a i then w j * (starRingEnd ℂ) (w i) else 0
```

- `A239428.Spectrum.parseval` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.parseval {P : ℕ} [NeZero P] (w : ZMod P → ℂ) :
  ∑ t, ‖A239428.Spectrum.synth w t‖ ^ 2 = ↑P * ∑ i, ‖w i‖ ^ 2
```

### [`D5.lean`](lean/D5.lean)

**verified (not standalone, imports `D4.lean`).**

- `A239428.Triangle.six` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.six (J : ℕ) (hJ : 128 ≤ J) : 262144 * ↑J ^ 4 * 6 ^ J ≤ 8 ^ J
```

- `A239428.Triangle.iterate` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.iterate {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) {J : ℕ}
  (h : ∀ i < J, ¬A239428.Triangle.surge n (2 ^ i)) : A239428.Triangle.T (2 ^ J) n + 2 * (2 ^ J) ^ 2 ≤ 4 * 6 ^ J
```

- `A239428.Triangle.jump` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.jump {n : ℕ} (hn : 127 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n, A239428.Triangle.surge n (2 ^ i)
```

### [`D50.lean`](lean/D50.lean)

**verified (not standalone, imports `D49.lean`).**

- `A239428.Spectrum.expansion` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.expansion.{u_1} {P : ℕ} [NeZero P] {ι : Type u_1} (I : Finset ι) (F : ι → ZMod P) (Y : ℕ)
  (t : ZMod P) :
  A239428.Spectrum.synth (fun z => (↑(Real.log ↑Y) ^ 2 / ↑P) ^ 2 * ∑ x ∈ I, ZMod.stdAddChar (z * -F x)) t =
    ↑(Real.log ↑Y ^ 4 / ↑P * ↑{x ∈ I | F x = t}.card)
```

- `A239428.Spectrum.sum_series` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.sum_series {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
  A239428.Spectrum.synth (fun z => A239428.Spectrum.coeff A Y z ^ 2) t = ↑(A239428.Spectrum.counts A Y t)
```

- `A239428.Spectrum.corr_series` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.corr_series {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
  A239428.Spectrum.synth (fun z => ↑(A239428.Spectrum.power A Y z)) t = ↑(A239428.Spectrum.corr A Y t)
```

### [`D51.lean`](lean/D51.lean)

**verified (not standalone, imports `D50.lean`).**

- `A239428.Spectrum.char_prod` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.char_prod.{u_1} {P : ℕ} [NeZero P] {ι : Type u_1} (s : Finset ι) (f : ι → ZMod P) :
  ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i)
```

- `A239428.Spectrum.raised` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.raised {P : ℕ} [NeZero P] (w : ZMod P → ℝ) (r : ℕ) (t : ZMod P) :
  A239428.Spectrum.synth (fun z => ↑(w z)) t ^ r =
    ∑ f, ↑(A239428.Spectrum.multi w f) * ZMod.stdAddChar (A239428.Spectrum.freq f * t)
```

- `A239428.Spectrum.moment_identity` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.moment_identity {P : ℕ} [NeZero P] (w : ZMod P → ℝ) (r : ℕ) :
  ∑ t, ‖A239428.Spectrum.synth (fun z => ↑(w z)) t‖ ^ (2 * r) = ↑P * ∑ f, ∑ g, A239428.Spectrum.mass w f g
```

### [`D52.lean`](lean/D52.lean)

**verified (not standalone, imports `D51.lean`).**

- `A239428.Spectrum.extend_sum` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.extend_sum {P : ℕ} [NeZero P] (u : ZMod P → ℝ) (r : ℕ) :
  ∑ f, A239428.Spectrum.fresh u f =
    ∑ f, A239428.Spectrum.fresh u f * ∑ z ∈ Finset.univ \ Finset.image f Finset.univ, u z
```

- `A239428.Spectrum.distinct_mass` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.distinct_mass {P : ℕ} [NeZero P] {r : ℕ} {u : ZMod P → ℝ} (hu : ∀ (z : ZMod P), 0 ≤ u z) {ε : ℝ}
  (he : 0 < ε) (hw : 2 * ε ≤ ∑ z, u z) (hs : ∀ (z : ZMod P), ↑r * u z ≤ ε) : ε ^ r ≤ ∑ f, A239428.Spectrum.fresh u f
```

### [`D53.lean`](lean/D53.lean)

**verified (not standalone, imports `D52.lean`).**

- `A239428.Spectrum.permuted` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.permuted {P r : ℕ} (w : ZMod P → ℝ) (f : Fin r → ZMod P) (σ : Equiv.Perm (Fin r)) :
  A239428.Spectrum.mass w f (f ∘ ⇑σ) = A239428.Spectrum.multi w f ^ 2
```

- `A239428.Spectrum.orbit` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.orbit {P : ℕ} [NeZero P] {r : ℕ} {u w : ZMod P → ℝ} (hw : ∀ (z : ZMod P), 0 ≤ w z)
  (hu : ∀ (z : ZMod P), 0 ≤ u z) (hle : ∀ (z : ZMod P), u z ≤ w z ^ 2) (f : Fin r → ZMod P) :
  ↑r.factorial * A239428.Spectrum.fresh u f ≤ ∑ g, A239428.Spectrum.mass w f g
```

- `A239428.Spectrum.lower_moment` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.lower_moment {P : ℕ} [NeZero P] {r : ℕ} {w u : ZMod P → ℝ} (hw : ∀ (z : ZMod P), 0 ≤ w z)
  (hu : ∀ (z : ZMod P), 0 ≤ u z) (hle : ∀ (z : ZMod P), u z ≤ w z ^ 2) {ε : ℝ} (he : 0 < ε) (hm : 2 * ε ≤ ∑ z, u z)
  (hs : ∀ (z : ZMod P), ↑r * u z ≤ ε) :
  ↑P * (↑r.factorial * ε ^ r) ≤ ∑ t, ‖A239428.Spectrum.synth (fun z => ↑(w z)) t‖ ^ (2 * r)
```

### [`D54.lean`](lean/D54.lean)

**verified (not standalone, imports `D53.lean`).**

- `A239428.Spectrum.constant_pos` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.constant_pos : 0 < A239428.Spectrum.constant
```

- `A239428.Spectrum.scale_cap` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.scale_cap {K : ℕ} (hk : 8 ≤ K) (hl : 1 ≤ Real.log ↑K) :
  60 * A239428.Spectrum.scale K ^ 4 ≤ A239428.Spectrum.constant * Real.log ↑K ^ 16
```

- `A239428.Spectrum.large_index` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.large_index {ε : ℝ} (he : 0 < ε) (H : ℕ) :
  ∃ d, H + 1 ≤ d ∧ 60 * A239428.Spectrum.scale (96 * d) ^ 4 < ↑d * ε ^ 2
```

- `A239428.Spectrum.beats_factorial` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.beats_factorial {ε : ℝ} (he : 0 < ε) (H : ℕ) :
  ∃ s K, 0 < s ∧ H + 8 ≤ K ∧ 24 * (2 * s) ≤ K ∧ 60 * A239428.Spectrum.scale K ^ (2 * s) < ↑s.factorial * ε ^ s
```

### [`D55.lean`](lean/D55.lean)

**verified (not standalone, imports `D54.lean`).**

- `A239428.Spectrum.budget_pos` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.budget_pos (H : ℕ) : 0 < A239428.Spectrum.budget H
```

- `A239428.Spectrum.power_nonneg` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.power_nonneg {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : 0 ≤ A239428.Spectrum.power A Y z
```

- `A239428.Spectrum.corr_norm` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.corr_norm {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
  ‖A239428.Spectrum.synth (fun z => ↑(A239428.Spectrum.power A Y z)) t‖ = A239428.Spectrum.corr A Y t
```

- `A239428.Spectrum.norm_sum` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.norm_sum {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
  ‖A239428.Spectrum.synth (fun z => A239428.Spectrum.coeff A Y z ^ 2) t‖ = A239428.Spectrum.counts A Y t
```

- `A239428.Spectrum.power_mass` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.power_mass {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v H : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) (hv : v ≤ H) (hy : H + 48 ≤ Y) (hn : Y ^ 160 ≤ N) (hs : (↑H + 1) * Real.log ↑Y ^ (4 * 2) ≤ ↑N) :
  ∑ z, A239428.Spectrum.power A Y z ^ 2 ≤ A239428.Spectrum.budget H
```

- `A239428.Spectrum.counts_sq` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.counts_sq {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) :
  ∑ t, A239428.Spectrum.counts A Y t ^ 2 = ↑P * ∑ z, A239428.Spectrum.power A Y z ^ 2
```

- `A239428.Spectrum.small_mass` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.small_mass {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v s : ℕ} {ε : ℝ} (he : 0 < ε)
  (hg : 60 * A239428.Spectrum.scale K ^ (2 * s) < ↑s.factorial * ε ^ s) (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y ^ 160 ≤ N) (hv : v ≤ K) (hr : 24 * (2 * s) ≤ K)
  (hs : (↑v + 1) * Real.log ↑Y ^ (4 * (2 * s)) ≤ ↑N) :
  ∑ z with ↑s * A239428.Spectrum.power A Y z ^ 2 ≤ ε, A239428.Spectrum.power A Y z ^ 2 < 2 * ε
```

### [`D56.lean`](lean/D56.lean)

**verified (not standalone, imports `D55.lean`).**

- `A239428.Spectrum.heavy_size` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.heavy_size {P : ℕ} [NeZero P] {A : Finset ℕ} {Y H s : ℕ} {ε : ℝ} (he : 0 < ε)
  (hb : ∑ z, A239428.Spectrum.power A Y z ^ 2 ≤ A239428.Spectrum.budget H) :
  ↑(A239428.Spectrum.heavy A Y s ε P).card ≤ ↑s * A239428.Spectrum.budget H / ε
```

- `A239428.Spectrum.difference_energy` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.difference_energy {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :
  A239428.Spectrum.err A Y u = ↑P * ∑ z, A239428.Spectrum.power A Y z ^ 2 * ‖ZMod.stdAddChar (z * u) - 1‖ ^ 2
```

- `A239428.Spectrum.phase_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.phase_bound {P : ℕ} [NeZero P] (z u : ZMod P) : ‖ZMod.stdAddChar (z * u) - 1‖ ≤ 2
```

- `A239428.Spectrum.repeated` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.repeated {P : ℕ} [NeZero P] (z u : ZMod P) (j : ℕ) :
  ‖ZMod.stdAddChar (z * (↑j * u)) - 1‖ ≤ ↑j * ‖ZMod.stdAddChar (z * u) - 1‖
```

### [`D57.lean`](lean/D57.lean)

**verified (not standalone, imports `D56.lean`).**

- `A239428.Spectrum.phase_difference` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.phase_difference {P : ℕ} [NeZero P] (z x y : ZMod P) :
  ‖ZMod.stdAddChar (z * (y - x)) - 1‖ = dist (ZMod.stdAddChar (z * y)) (ZMod.stdAddChar (z * x))
```

- `A239428.Spectrum.period_bound` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.period_bound {P : ℕ} [NeZero P] {A : Finset ℕ} {Y D s H : ℕ} {ρ ε : ℝ}
  (hb : ∑ z, A239428.Spectrum.power A Y z ^ 2 ≤ A239428.Spectrum.budget H)
  (hs : ∑ z with ↑s * A239428.Spectrum.power A Y z ^ 2 ≤ ε, A239428.Spectrum.power A Y z ^ 2 < 2 * ε) {x y : ZMod P}
  (hxy : ∀ z ∈ A239428.Spectrum.heavy A Y s ε P, dist (ZMod.stdAddChar (z * y)) (ZMod.stdAddChar (z * x)) ≤ ρ) {j : ℕ}
  (hj : j ≤ D) : A239428.Spectrum.err A Y (↑j * (y - x)) ≤ ↑P * (A239428.Spectrum.budget H * (↑D * ρ) ^ 2 + 8 * ε)
```

### [`D58.lean`](lean/D58.lean)

**verified (not standalone, imports `D57.lean`).**

- `A239428.Spectrum.phase_coloring` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.phase_coloring {ρ : ℝ} (hr : 0 < ρ) (R : ℕ) :
  ∃ J,
    ∀ (P : ℕ) [inst : NeZero P] (T : Finset (ZMod P)),
      T.card ≤ R → ∃ f, ∀ (x y : ℕ), f x = f y → ∀ z ∈ T, dist (ZMod.stdAddChar (z * ↑y)) (ZMod.stdAddChar (z * ↑x)) ≤ ρ
```

### [`D59.lean`](lean/D59.lean)

**verified (not standalone, imports `D58.lean`).**

- `A239428.Spectrum.tolerance` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.tolerance {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
  ∃ ρ ε, 0 < ρ ∧ 0 < ε ∧ A239428.Spectrum.budget H * (↑D * ρ) ^ 2 + 8 * ε ≤ γ
```

- `A239428.Spectrum.coloring` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.coloring {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
  ∃ J,
    ∀ᶠ (Y : ℕ) in Filter.atTop,
      ∀ (P : ℕ) [inst : NeZero P],
        P = 5 * Y ^ 200 →
          ∀ (A : Finset ℕ) (v : ℕ),
            A239428.Moment.Gate A (Y ^ 200) Y v →
              v ≤ H → ∃ f, ∀ (x y : ℕ), f x = f y → A239428.Spectrum.Calm A Y P D γ x y
```

### [`D6.lean`](lean/D6.lean)

**verified (not standalone, imports `D5.lean`).**

- `A239428.Triangle.surge_variance` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.surge_variance {h n : ℕ} (hj : A239428.Triangle.surge n h) :
  5 * A239428.Triangle.S h n ^ 2 + 2 * (↑n + 1) * ↑h ^ 2 < 4 * (↑n + 1) * A239428.Triangle.U h n
```

- `A239428.Triangle.surge_offset` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.surge_offset {h n : ℕ} (hj : A239428.Triangle.surge n h) :
  ∃ d ∈ {h, 2 * h}, 5 * A239428.Triangle.T h n + 4 * ↑h ^ 2 < 3 * A239428.Triangle.T h (n - d)
```

- `A239428.Triangle.wide_jump` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Triangle.wide_jump {n : ℕ} (hn : 127 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ h ≤ n,
    0 < h ∧
      A239428.Triangle.surge n h ∧
        5 * A239428.Triangle.S h n ^ 2 + 2 * (↑n + 1) * ↑h ^ 2 < 4 * (↑n + 1) * A239428.Triangle.U h n ∧
          ∃ d ∈ {h, 2 * h}, 5 * A239428.Triangle.T h n + 4 * ↑h ^ 2 < 3 * A239428.Triangle.T h (n - d)
```

### [`D60.lean`](lean/D60.lean)

**verified (not standalone, imports `D59.lean`).**

- `A239428.Spectrum.large_gate` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.large_gate {H Y N : ℕ} (hh : ∀ (x : ℕ), ∃ i ≤ H, ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + i)))
  (hH : 0 < H) (hy : 2 * H + 8 ≤ Y) (hn : N = Y ^ 200) (hm : ↑N / 2 ≤ ↑(A239428.Sift.enters N).card * Real.log ↑N ^ 2) :
  ∃ A, ∃ v ≤ 2 * H + 1, A239428.Moment.Gate A N Y v ∧ 1 / (160000 * ↑H) * ↑N ≤ ↑A.card * Real.log ↑Y ^ 2
```

- `A239428.Spectrum.eventual_gate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.eventual_gate (hh : ¬A239428.Sift.Runs) :
  ∃ H c,
    0 < c ∧
      ∀ᶠ (Y : ℕ) in Filter.atTop,
        ∃ A, ∃ v ≤ H, A239428.Moment.Gate A (Y ^ 200) Y v ∧ c * ↑(Y ^ 200) ≤ ↑A.card * Real.log ↑Y ^ 2
```

### [`D61.lean`](lean/D61.lean)

**verified (not standalone, imports `D60.lean`).**

- `A239428.Spectrum.total_counts` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.total_counts {P : ℕ} [NeZero P] (A : Finset ℕ) (Y : ℕ) :
  (∑ t, A239428.Spectrum.counts A Y t) * ↑P = (↑A.card * Real.log ↑Y ^ 2) ^ 2
```

- `A239428.Spectrum.first_moment` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.first_moment {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y : ℕ} {c : ℝ} (hc : 0 < c) (hp : P = 5 * N)
  (ha : c * ↑N ≤ ↑A.card * Real.log ↑Y ^ 2) : 4 * (c ^ 2 / 100) * ↑P ≤ ∑ t, A239428.Spectrum.counts A Y t
```

- `A239428.Spectrum.local_cost` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.local_cost {P : ℕ} [NeZero P] {A : Finset ℕ} {Y : ℕ} {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}
  (ht : 0 < τ) (t : ZMod P) :
  τ * A239428.Spectrum.counts A Y t ≤
    (2 * τ ^ 2 + τ * if t ∈ A239428.Spectrum.origins A Y τ I u then A239428.Spectrum.counts A Y t else 0) +
      ∑ i ∈ I, (A239428.Spectrum.counts A Y (t + u i) - A239428.Spectrum.counts A Y t) ^ 2
```

### [`D62.lean`](lean/D62.lean)

**verified (not standalone, imports `D61.lean`).**

- `A239428.Spectrum.origin_mass` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.origin_mass {P : ℕ} [NeZero P] {A : Finset ℕ} {Y : ℕ} {ι : Type} {I : Finset ι} {τ : ℝ}
  {u : ι → ZMod P} (ht : 0 < τ) (hm : 4 * τ * ↑P ≤ ∑ t, A239428.Spectrum.counts A Y t)
  (he : ∑ i ∈ I, A239428.Spectrum.err A Y (u i) ≤ ↑P * τ ^ 2) :
  τ * ↑P ≤ ∑ t ∈ A239428.Spectrum.origins A Y τ I u, A239428.Spectrum.counts A Y t
```

- `A239428.Spectrum.many_origins` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.many_origins {P : ℕ} [NeZero P] {A : Finset ℕ} {Y : ℕ} {ι : Type} {I : Finset ι} {τ : ℝ}
  {u : ι → ZMod P} {H : ℕ} (ht : 0 < τ) (hm : 4 * τ * ↑P ≤ ∑ t, A239428.Spectrum.counts A Y t)
  (hb : ∑ z, A239428.Spectrum.power A Y z ^ 2 ≤ A239428.Spectrum.budget H)
  (he : ∑ i ∈ I, A239428.Spectrum.err A Y (u i) ≤ ↑P * τ ^ 2) :
  τ ^ 2 / A239428.Spectrum.budget H * ↑P ≤ ↑(A239428.Spectrum.origins A Y τ I u).card
```

### [`D63.lean`](lean/D63.lean)

**verified (not standalone, imports `D62.lean`).**

- `A239428.Spectrum.sum_val` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.sum_val {P : ℕ} {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v) (hp : P = 5 * N)
  {t : ZMod P} {z : ℕ × ℕ} (hz : z ∈ A239428.Spectrum.sums A t) : z.1 + z.2 = t.val
```

- `A239428.Spectrum.location` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.location {P : ℕ} {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v) (hp : P = 5 * N)
  {t : ZMod P} (ht : 0 < A239428.Spectrum.counts A Y t) : 2 * N < t.val ∧ t.val ≤ 4 * N
```

- `A239428.Spectrum.lower_a` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.lower_a {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} (g : A239428.Moment.Gate A N Y v)
  (hp : P = 5 * N) {t : ZMod P} {τ : ℝ} (ht : τ < A239428.Spectrum.counts A Y t) :
  τ * ↑P < 2 * ↑(OMA.S_oeis_a239428.a t.val) * Real.log ↑Y ^ 4
```

### [`D64.lean`](lean/D64.lean)

**verified (not standalone, imports `D63.lean`).**

- `A239428.Spectrum.transfer` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.transfer {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y v : ℕ} {ι : Type} {I : Finset ι} {τ : ℝ} {w : ι → ℕ}
  {s M : ℕ} (g : A239428.Moment.Gate A N Y v) (hp : P = 5 * N) (ht : 0 < τ) (hm : 2 * ↑M * Real.log ↑Y ^ 4 ≤ τ * ↑P)
  (hw : ∀ i ∈ I, w i < N) (hs : ∃ i ∈ I, w i = s) :
  (A239428.Spectrum.origins A Y τ I (A239428.Spectrum.shifts P w s)).card ≤
    (A239428.Spectrum.active N (3 * N) M I w).card
```

### [`D65.lean`](lean/D65.lean)

**verified (not standalone, imports `D64.lean`).**

- `A239428.Spectrum.width_ne` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Spectrum.width_ne (Y : ℕ) : NeZero (A239428.Spectrum.width Y)
```

- `A239428.Spectrum.width_eq` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.width_eq : ∀ᶠ (Y : ℕ) in A239428.Classes.scales, A239428.Spectrum.width Y = 5 * Y ^ 200
```

- `A239428.Spectrum.select` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.select {α : Type} {Q : ℕ → α → Prop} (h : ∀ᶠ (Y : ℕ) in A239428.Classes.scales, ∃ x, Q Y x) :
  ∃ f, ∀ᶠ (Y : ℕ) in A239428.Classes.scales, Q Y (f Y)
```

- `A239428.Spectrum.freeze` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.freeze {J : ℕ} (f : ℕ → ℕ → Fin J) : ∃ c, ∀ (x : ℕ), ∀ᶠ (Y : ℕ) in A239428.Classes.scales, f Y x = c x
```

- `A239428.Spectrum.fixed_colors` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.fixed_colors {A : ℕ → Finset ℕ} {H : ℕ} {c γ : ℝ} (h : A239428.Spectrum.Supply A H c) (hg : 0 < γ)
  (D : ℕ) :
  ∃ J f,
    ∀ (x y : ℕ),
      f x = f y → ∀ᶠ (Y : ℕ) in A239428.Classes.scales, A239428.Spectrum.Calm (A Y) Y (A239428.Spectrum.width Y) D γ x y
```

### [`D66.lean`](lean/D66.lean)

**verified (not standalone, imports `D65.lean`).**

- `A239428.Spectrum.rate_pos` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.rate_pos (k : ℕ) : 0 < A239428.Spectrum.rate k
```

- `A239428.Spectrum.Pattern.anchor` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Pattern.anchor {ι : Type} {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {I : Finset ι} {w k : ι → ℕ}
  {s : ℕ} (self : A239428.Spectrum.Pattern f I w k s) : ∃ i ∈ I, w i = s
```

- `A239428.Spectrum.Pattern.cost` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Pattern.cost {ι : Type} {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {I : Finset ι} {w k : ι → ℕ} {s : ℕ}
  (self : A239428.Spectrum.Pattern f I w k s) : ∑ i ∈ I, A239428.Spectrum.rate (k i) ≤ 1
```

- `A239428.Spectrum.Pattern.periods` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Pattern.periods {ι : Type} {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {I : Finset ι} {w k : ι → ℕ}
  {s : ℕ} (self : A239428.Spectrum.Pattern f I w k s) (i : ι) :
  i ∈ I → ∃ x y, ∃ j ≤ k i + 1, f (k i) x = f (k i) y ∧ s + j * y = w i + j * x
```

- `A239428.Spectrum.stable_supply` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.stable_supply {τ : ℝ} {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (h : A239428.Spectrum.Supply A H c)
  (ht : 0 < τ) : ∃ J f, A239428.Spectrum.Stable f A τ
```

- `A239428.Spectrum.pattern_error` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.pattern_error {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ} {J : ℕ → ℕ}
  {f : (k : ℕ) → ℕ → Fin (J k)} {A : ℕ → Finset ℕ} (hf : A239428.Spectrum.Stable f A τ)
  (h : A239428.Spectrum.Pattern f I w k s) :
  ∀ᶠ (Y : ℕ) in A239428.Classes.scales,
    ∑ i ∈ I, A239428.Spectrum.err (A Y) Y (A239428.Spectrum.shifts (A239428.Spectrum.width Y) w s i) ≤
      ↑(A239428.Spectrum.width Y) * τ ^ 2
```

### [`D67.lean`](lean/D67.lean)

**verified (not standalone, imports `D66.lean`).**

- `A239428.Spectrum.scale_level` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.scale_level {τ : ℝ} (ht : 0 < τ) (M : ℕ) :
  ∀ᶠ (Y : ℕ) in A239428.Classes.scales, 2 * ↑M * Real.log ↑Y ^ 4 ≤ τ * ↑(A239428.Spectrum.width Y)
```

- `A239428.Spectrum.pattern_mass` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.pattern_mass {ι : Type} {I : Finset ι} {w k : ι → ℕ} {s : ℕ} {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)}
  {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (ha : A239428.Spectrum.Supply A H c) (hc : 0 < c)
  (hf : A239428.Spectrum.Stable f A (c ^ 2 / 100)) (h : A239428.Spectrum.Pattern f I w k s) (M : ℕ) :
  ∀ᶠ (Y : ℕ) in A239428.Classes.scales,
    (c ^ 2 / 100) ^ 2 / A239428.Spectrum.budget H * ↑(3 * Y ^ 200) ≤
      ↑(A239428.Spectrum.active (Y ^ 200) (3 * Y ^ 200) M I w).card
```

- `A239428.Spectrum.Law.pos` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Law.pos {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {δ : ℝ} {b L : ℕ → ℕ}
  (self : A239428.Spectrum.Law f δ b L) : 0 < δ
```

- `A239428.Spectrum.Law.start` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Law.start {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {δ : ℝ} {b L : ℕ → ℕ}
  (self : A239428.Spectrum.Law f δ b L) : Filter.Tendsto b A239428.Classes.scales Filter.atTop
```

- `A239428.Spectrum.Law.length` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Law.length {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {δ : ℝ} {b L : ℕ → ℕ}
  (self : A239428.Spectrum.Law f δ b L) : Filter.Tendsto L A239428.Classes.scales Filter.atTop
```

- `A239428.Spectrum.Law.high` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.Law.high {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {δ : ℝ} {b L : ℕ → ℕ}
  (self : A239428.Spectrum.Law f δ b L) (I : Finset ℕ) (w k : ℕ → ℕ) (s : ℕ) :
  A239428.Spectrum.Pattern f I w k s →
    ∀ (M : ℕ), ∀ᶠ (Y : ℕ) in A239428.Classes.scales, δ * ↑(L Y) ≤ ↑(A239428.Spectrum.active (b Y) (L Y) M I w).card
```

### [`D68.lean`](lean/D68.lean)

**verified (not standalone, imports `D67.lean`).**

- `A239428.Spectrum.law` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.law : ∃ δ J f b L, A239428.Spectrum.Law f δ b L
```

### [`D69.lean`](lean/D69.lean)

**verified (not standalone, imports `D68.lean`).**

- `A239428.Spectrum.finite_window` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.finite_window {δ : ℝ} {b L J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} (h : A239428.Spectrum.Law f δ b L)
  {I : Finset ℕ} {w k : ℕ → ℕ} {s : ℕ} (hp : A239428.Spectrum.Pattern f I w k s) (M B : ℕ) :
  ∃ a > B, ∃ l > B, δ * ↑l ≤ ↑(A239428.Spectrum.active a l M I w).card
```

- `A239428.Spectrum.progression` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.progression {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {D x y : ℕ} (hxy : x < y) (he : f D x = f D y) :
  A239428.Spectrum.Pattern f (Finset.range (D + 1)) (fun j => j * (y - x)) (fun x => D) 0
```

- `A239428.Spectrum.collision` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.collision {J : ℕ} (f : ℕ → Fin J) {X : Finset ℕ} (h : J < X.card) : ∃ x ∈ X, ∃ y ∈ X, x < y ∧ f x = f y
```

- `A239428.Spectrum.common_progressions` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.common_progressions :
  ∃ δ,
    0 < δ ∧
      ∀ (D : ℕ),
        ∃ J,
          ∀ (X : Finset ℕ),
            J < X.card →
              ∃ x ∈ X,
                ∃ y ∈ X,
                  x < y ∧
                    ∀ (M B : ℕ),
                      ∃ a > B,
                        ∃ l > B,
                          δ * ↑l ≤ ↑(A239428.Spectrum.active a l M (Finset.range (D + 1)) fun j => j * (y - x)).card
```

### [`D7.lean`](lean/D7.lean)

**verified (not standalone, imports `D6.lean`).**

- `A239428.Runs.mem_sites` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_sites {n i x : ℕ} :
  x ∈ A239428.Runs.sites n i ↔
    x ∈ A239428.ordered (n - i) ∧ (i = 0 ∨ A239428.Ramp.endsAt x ∧ A239428.Ramp.endsAt (n - i - x))
```

- `A239428.Runs.mem_choices` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_choices {m t x a : ℕ} :
  a ∈ A239428.Runs.choices m t x ↔
    a ≤ t ∧ A239428.Ramp.deep a x ∧ A239428.Ramp.deep (t - a) (m - x) ∧ (a = t ∨ A239428.Ramp.endsAt x)
```

- `A239428.Runs.mem_records` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.mem_records {n d i x a : ℕ} :
  ⟨i, ⟨x, a⟩⟩ ∈ A239428.Runs.records n d ↔
    i ≤ d ∧ x ∈ A239428.Runs.sites n i ∧ a ∈ A239428.Runs.choices (n - i) (d - i) x
```

- `A239428.Runs.deep_of_forward` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.deep_of_forward {x a : ℕ} (h : ∀ j ≤ a, Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + j))) :
  A239428.Ramp.deep a (x + a)
```

- `A239428.Runs.unique_advance` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.unique_advance {x y a b t : ℕ} (hx : A239428.Ramp.deep a x) (hy : A239428.Ramp.deep b y)
  (he : x - a = y - b) (ha : a ≤ t) (hb : b ≤ t) (hx' : a = t ∨ A239428.Ramp.endsAt x)
  (hy' : b = t ∨ A239428.Ramp.endsAt y) : x = y ∧ a = b
```

### [`D70.lean`](lean/D70.lean)

**verified (not standalone, imports `D69.lean`).**

- `A239428.Spectrum.thinning` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.thinning {J : ℕ → ℕ} (f : (k : ℕ) → ℕ → Fin (J k)) {X : Set ℕ} (hx : X.Infinite) :
  ∃ u, StrictMono u ∧ (∀ (n : ℕ), u n ∈ X) ∧ ∀ (i j : ℕ), i ≤ j → f (i + 1) (u i) = f (i + 1) (u j)
```

- `A239428.Spectrum.cost_bound` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.cost_bound (n : ℕ) : ∑ i ∈ Finset.range n, A239428.Spectrum.rate (i + 1) ≤ 1
```

- `A239428.Spectrum.chain` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.chain {J : ℕ → ℕ} {f : (k : ℕ) → ℕ → Fin (J k)} {u : ℕ → ℕ}
  (hu : ∀ (i j : ℕ), i ≤ j → f (i + 1) (u i) = f (i + 1) (u j)) (r : ℕ) :
  A239428.Spectrum.Pattern f (Finset.range (r + 1)) u (fun i => i + 1) (u r)
```

- `A239428.Spectrum.infinite_patterns` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Spectrum.infinite_patterns :
  ∃ δ,
    0 < δ ∧
      ∀ (X : Set ℕ),
        X.Infinite →
          ∃ u,
            StrictMono u ∧
              (∀ (n : ℕ), u n ∈ X) ∧
                ∀ (r M B : ℕ), ∃ a > B, ∃ l > B, δ * ↑l ≤ ↑(A239428.Spectrum.active a l M (Finset.range (r + 1)) u).card
```

### [`D71.lean`](lean/D71.lean)

**verified (not standalone, imports `D70.lean`).**

- `A239428.Batch.pack_end` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.pack_end {i : ℕ} (w : ℕ) (f : ℕ → ℕ) (m : ℕ) (hi : w * m ≤ i) :
  (A239428.Batch.pack w f m).testBit i = false
```

- `A239428.Batch.read_pack` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.read_pack {w m j k : ℕ} (f : ℕ → ℕ) (hj : j < m) (hk : k < w) :
  (A239428.Batch.pack w f m).testBit (w * j + k) = (f j).testBit k
```

- `A239428.Batch.pack_add` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.pack_add (w : ℕ) (f : ℕ → ℕ) (j : ℕ) :
  A239428.Batch.pack w f (j + 1) = A239428.Batch.pack w f j + (f j &&& 2 ^ w - 1) * 2 ^ (w * j)
```

### [`D72.lean`](lean/D72.lean)

**verified (not standalone, imports `D71.lean`).**

- `A239428.Batch.units_at` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.units_at {w m j : ℕ} (hw : 0 < w) (hj : j < m) : (A239428.Batch.units w m).testBit (w * j) = true
```

- `A239428.Batch.units_only` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.units_only {w m i : ℕ} (hw : 0 < w) (h : (A239428.Batch.units w m).testBit i = true) : ∃ j < m, i = w * j
```

- `A239428.Batch.pins_eq` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.pins_eq {w m s : ℕ} (hw : 0 < w) (hs : A239428.Batch.Pins w m s) :
  s = A239428.Batch.pack w (fun j => (s.testBit (w * j)).toNat) m
```

### [`D73.lean`](lean/D73.lean)

**verified (not standalone, imports `D72.lean`).**

- `A239428.Batch.expand_pack` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.expand_pack {w m : ℕ} (hw : 0 < w) (f : ℕ → Bool) :
  A239428.Batch.expand w (A239428.Batch.pack w (fun j => (f j).toNat) m) =
    A239428.Batch.pack w (fun j => if f j = true then 2 ^ w - 1 else 0) m
```

- `A239428.Batch.expand_bit` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.expand_bit {w m j k s : ℕ} (hj : j < m) (hk : k < w) (hs : A239428.Batch.Pins w m s) :
  (A239428.Batch.expand w s).testBit (w * j + k) = s.testBit (w * j)
```

- `A239428.Batch.pins_mask` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Batch.pins_mask (w m x : ℕ) : A239428.Batch.Pins w m (x &&& A239428.Batch.units w m)
```

- `A239428.Batch.pins_xor` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Batch.pins_xor {w m x y : ℕ} (hx : A239428.Batch.Pins w m x) (hy : A239428.Batch.Pins w m y) :
  A239428.Batch.Pins w m (x ^^^ y)
```

- `A239428.Batch.pins_and` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Batch.pins_and {w m x : ℕ} (y : ℕ) (hx : A239428.Batch.Pins w m x) : A239428.Batch.Pins w m (x &&& y)
```

### [`D74.lean`](lean/D74.lean)

**verified (not standalone, imports `D73.lean`).**

- `A239428.Batch.shift_tape` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.shift_tape {B m j t v v' q x y : ℕ} {P : ℕ → Prop} (hj : j < m) (ht : A239428.Batch.Tape B j t v q P)
  (hx : A239428.Batch.Pins (2 * B + 1) m x) (hy : A239428.Batch.Pins (2 * B + 1) m y)
  (hv : v' + (x.testBit ((2 * B + 1) * j)).toNat = v + (y.testBit ((2 * B + 1) * j)).toNat) :
  A239428.Batch.Tape B j (t + 1) v' (A239428.Batch.shift B (A239428.Batch.units (2 * B + 1) m) x y q) P
```

- `A239428.Batch.tape_center` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.tape_center {B j t v q : ℕ} {P : ℕ → Prop} (ht : A239428.Batch.Tape B j t v q P) (hb : t ≤ B)
  (hq : q.testBit ((2 * B + 1) * j + B) = true) : P v
```

### [`D75.lean`](lean/D75.lean)

**verified (not standalone, imports `D74.lean`).**

- `A239428.Batch.read_bit` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.read_bit {w m j : ℕ} (a d : ℕ) (hw : 0 < w) (hj : j < m) :
  (A239428.Batch.read w m a d).testBit (w * j) = a.testBit (w * j + d)
```

- `A239428.Batch.mark_at` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.mark_at {B m j k t q : ℕ} (hk : k < B) (ht : t < B)
  (h : (A239428.Batch.mark B m q t).testBit ((2 * B + 1) * j + k) = true) :
  k = t ∧ q.testBit ((2 * B + 1) * j + B) = true
```

- `A239428.Batch.advance` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.advance {B m j i a b t : ℕ} (hi : 0 < i) (hj : j < m) (he : A239428.Batch.Events B j i a b) (ht : t < B) :
  OMA.S_oeis_a239428.intervalCount (i + t + 1) +
      ((A239428.Batch.read (2 * B + 1) m a (t + 1)).testBit ((2 * B + 1) * j)).toNat =
    OMA.S_oeis_a239428.intervalCount (i + t) +
      ((A239428.Batch.read (2 * B + 1) m b (2 * t + 1)).testBit ((2 * B + 1) * j)).toNat
```

### [`D76.lean`](lean/D76.lean)

**verified (not standalone, imports `D75.lean`).**

- `A239428.Batch.sweep_spec` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.sweep_spec {B m j i a b d t q r v : ℕ} (hi : 0 < i) (hj : j < m) (he : A239428.Batch.Events B j i a b)
  (hd : t + d = B) (hq : A239428.Batch.Tape B j t (OMA.S_oeis_a239428.intervalCount (i + t)) q Nat.Prime)
  (hr : A239428.Batch.Tape B j t (OMA.S_oeis_a239428.intervalCount (i + t)) r fun z => z = v) :
  ((A239428.Batch.sweep B m a b d q r).1.testBit ((2 * B + 1) * j + B) = true →
      OMA.S_oeis_a239428.intervalCount (i + B) = v) ∧
    ∀ k < B,
      (A239428.Batch.sweep B m a b d q r).2.testBit ((2 * B + 1) * j + k) = true →
        Nat.Prime (OMA.S_oeis_a239428.intervalCount (i + k + 1))
```

- `A239428.Batch.seed_ge` · line 44 · verified · axioms `propext`

```lean
A239428.Batch.seed_ge (B C j : ℕ) : B ≤ A239428.Batch.seed B C j
```

- `A239428.Batch.label_spec` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Batch.label_spec {B C j d : ℕ} (h : (A239428.Batch.label B C j).testBit d = true) :
  A239428.Batch.seed B C j + d - B = A239428.Batch.seed B C (j + 1)
```

### [`D77.lean`](lean/D77.lean)

**verified (not standalone, imports `D76.lean`).**

- `A239428.Batch.lane` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.lane {B C m j i p a b : ℕ} (hi : 0 < i) (hj : j < m) (he : A239428.Batch.Events B j i a b)
  (hp : A239428.Batch.SoundPrime p) (hc : OMA.S_oeis_a239428.intervalCount i = A239428.Batch.seed B C j)
  (ht : (A239428.Batch.test B m C p a b).1 = true) :
  OMA.S_oeis_a239428.intervalCount (i + B) = A239428.Batch.seed B C (j + 1) ∧
    ∀ k < B,
      (A239428.Batch.test B m C p a b).2.testBit (B * j + k) = true →
        Nat.Prime (OMA.S_oeis_a239428.intervalCount (i + k + 1))
```

### [`D78.lean`](lean/D78.lean)

**verified (not standalone, imports `D77.lean`).**

- `A239428.Batch.test_spec` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.test_spec {B C m i p a b : ℕ} (hi : 0 < i) (hb : 0 < B)
  (he : ∀ j < m, A239428.Batch.Events B j (i + B * j) a b) (hp : A239428.Batch.SoundPrime p)
  (hc : OMA.S_oeis_a239428.intervalCount i = A239428.Batch.seed B C 0)
  (ht : (A239428.Batch.test B m C p a b).1 = true) :
  OMA.S_oeis_a239428.intervalCount (i + B * m) = A239428.Batch.seed B C m ∧
    A239428.Batch.Valid i (A239428.Batch.test B m C p a b).2
```

- `A239428.Batch.p0_spec` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.p0_spec {d : ℕ} (hd : d < 5000) : A239428.Batch.p0.testBit d = true ↔ Nat.Prime d
```

- `A239428.Batch.multiples_mod` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.multiples_mod {k A L d : ℕ} (hd : 0 < d) (hl : L + d ≤ 2 ^ 21) (hk : k < L) :
  (A239428.multiples d (L + d) 21 >>> (A % d)).testBit k = true ↔ d ∣ A + k
```

### [`D79.lean`](lean/D79.lean)

**verified (not standalone, imports `D78.lean`).**

- `A239428.Batch.cross_spec` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.cross_spec {k A L r : ℕ} (hr : r ≤ 4100) (hl : L + 4101 ≤ 2 ^ 21) (hk : k < L) :
  (A239428.Batch.cross A L r).testBit k = true ↔ ∃ d ≤ r + 1, Nat.Prime d ∧ d ∣ A + k
```

- `A239428.Batch.chunk_spec` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.chunk_spec {k A L : ℕ} (ha : 5000 ≤ A) (hl : L + 4101 ≤ 2 ^ 21) (hu : A + L ≤ 4102 ^ 2) (hk : k < L) :
  (A239428.Batch.chunk A L).testBit k = true ↔ Nat.Prime (A + k)
```

- `A239428.Batch.outside` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.outside {k L : ℕ} (hk : ¬k < L) (v : ℕ) : ¬(2 ^ L - 1 ^^^ v &&& 2 ^ L - 1).testBit k = true
```

- `A239428.Batch.p1_sound` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.p1_sound : A239428.Batch.SoundPrime A239428.Batch.p1
```

### [`D8.lean`](lean/D8.lean)

**verified (not standalone, imports `D7.lean`).**

- `A239428.Runs.record_info` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.record_info {n d i x a : ℕ} (h : ⟨i, ⟨x, a⟩⟩ ∈ A239428.Runs.records n d) :
  i ≤ d ∧
    a ≤ d - i ∧
      A239428.Ramp.deep a x ∧
        A239428.Ramp.deep (d - i - a) (n - i - x) ∧
          (a = d ∨ A239428.Ramp.endsAt x) ∧ (d - i - a = d - a ∨ A239428.Ramp.endsAt (n - i - x))
```

- `A239428.Runs.valid` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.valid {n d : ℕ} (e : A239428.Runs.Entry) (h : e ∈ A239428.Runs.records n d) :
  A239428.Runs.start e ∈ A239428.ordered (n - d)
```

- `A239428.Runs.injective` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.injective (n d : ℕ) : Set.InjOn A239428.Runs.start ↑(A239428.Runs.records n d)
```

### [`D80.lean`](lean/D80.lean)

**verified (not standalone, imports `D79.lean`).**

- `A239428.Batch.sm_scan` · line 11 · verified · axioms `propext`

```lean
A239428.Batch.sm_scan : A239428.Batch.sm = A239428.scan (A239428.sieve 9003 14 93) 4499 1 1 0
```

- `A239428.Batch.sm_sound` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.sm_sound : A239428.SoundMask A239428.Batch.sm
```

- `A239428.Batch.row_at` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.row_at {k i s : ℕ} (hs : A239428.Batch.Valid i s) (hi : k ≤ i) (hk : A239428.Batch.sm.testBit k = true)
  {t : ℕ} (ht : (s <<< k).testBit t = true) : k ∈ A239428.reps (i + t + 1)
```

### [`D81.lean`](lean/D81.lean)

**verified (not standalone, imports `D80.lean`).**

- `A239428.Batch.rows_spec` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.rows_spec {k i s : ℕ} (hs : A239428.Batch.Valid i s) (hi : k ≤ i) (t : ℕ) :
  ((A239428.Batch.rows s k).1.testBit t = true → ∃ r ≤ k, r ∈ A239428.reps (i + t + 1)) ∧
    ((A239428.Batch.rows s k).2.testBit t = true → 1 < OMA.S_oeis_a239428.a (i + t + 1))
```

- `A239428.Batch.events_at` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.events_at {B m j i : ℕ} (hi : 5000 ≤ i) (hl : B * m ≤ 1000000) (hu : i + B * m ≤ 8400000) (hj : j < m) :
  A239428.Batch.Events B j (i + B * j) (A239428.Batch.lower i B m) (A239428.Batch.upper i B m)
```

### [`D82.lean`](lean/D82.lean)

**verified (not standalone, imports `D81.lean`).**

- `A239428.Batch.start` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.start : A239428.Batch.Verified 50001 4459
```

- `A239428.Batch.advance_many` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.advance_many {B C m k i c d : ℕ} (hi : 5000 ≤ i) (hb : 0 < B) (hl : B * m ≤ 1000000)
  (hu : i + B * m ≤ 8400000) (hk : B * k + 4608 ≤ B * m) (hc : A239428.Batch.Verified i c)
  (ht : A239428.Batch.certify i B m C k c d = true) : A239428.Batch.Verified (i + B * k) d
```

- `A239428.Batch.next` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.next {C k i c d : ℕ} (hi : 5000 ≤ i) (hu : i + 131072 ≤ 8400000) (hk : k ≤ 988)
  (hc : A239428.Batch.Verified i c) (ht : A239428.Batch.block i c d k C = true) : A239428.Batch.Verified (i + 128 * k) d
```

### [`D83.lean`](lean/unverified/D83.lean)

**unverified (not standalone, imports `D82.lean`) — fails.**

First error

> maximum recursion depth has been reached
> use `set_option maxRecDepth <num>` to increase limit
> use `set_option diagnostics true` to get diagnostic information

- `packet50001` · line 8 · unverified · axioms unavailable · statement of 2,849 characters, see the file

- `packet176465` · line 11 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet302929` · line 14 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet429393` · line 17 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet555857` · line 20 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet682321` · line 23 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet808785` · line 26 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet935249` · line 29 · unverified · axioms unavailable · statement of 2,852 characters, see the file

- `packet1061713` · line 32 · unverified · axioms unavailable · statement of 2,854 characters, see the file

- `packet1188177` · line 35 · unverified · axioms unavailable · statement of 2,854 characters, see the file

- `packet1314641` · line 38 · unverified · axioms unavailable · statement of 2,854 characters, see the file

- `packet1441105` · line 41 · unverified · axioms unavailable · statement of 2,855 characters, see the file

- `packet1567569` · line 44 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet1694033` · line 47 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet1820497` · line 50 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet1946961` · line 53 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2073425` · line 56 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2199889` · line 59 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2326353` · line 62 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2452817` · line 65 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2579281` · line 68 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2705745` · line 71 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2832209` · line 74 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet2958673` · line 77 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3085137` · line 80 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3211601` · line 83 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3338065` · line 86 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3464529` · line 89 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3590993` · line 92 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3717457` · line 95 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3843921` · line 98 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet3970385` · line 101 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4096849` · line 104 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4223313` · line 107 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4349777` · line 110 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4476241` · line 113 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4602705` · line 116 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4729169` · line 119 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4855633` · line 122 · unverified · axioms unavailable · statement of 2,856 characters, see the file

- `packet4982097` · line 125 · unverified · axioms unavailable · statement of 2,856 characters, see the file

28 more declarations are in [`D83.lean`](lean/unverified/D83.lean).

### [`D84.lean`](lean/D84.lean)

**verified (not standalone, imports `D82.lean`).**

- `A239428.Batch.units_formula` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.units_formula {w m : ℕ} (hw : 0 < w) : A239428.Batch.units w m = (2 ^ (w * m) - 1) / (2 ^ w - 1)
```

- `A239428.Batch.pack_count` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.pack_count {w m : ℕ} (hw : 0 < w) (f : ℕ → Bool) :
  A239428.Batch.pack w (fun j => (f j).toNat) m ≡ {j ∈ Finset.range m | f j = true}.card [MOD 2 ^ w - 1]
```

- `A239428.Batch.strip_le` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.strip_le (m s r : ℕ) :
  A239428.Batch.strip m s r ≤ {j ∈ Finset.range m | s.testBit (32 * j + r) = true}.card
```

### [`D85.lean`](lean/D85.lean)

**verified (not standalone, imports `D84.lean`).**

- `A239428.Batch.tally_bound` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.tally_bound (m s r : ℕ) :
  A239428.Batch.tally m s r ≤ ∑ u ∈ Finset.range r, {j ∈ Finset.range m | s.testBit (32 * j + u) = true}.card
```

- `A239428.Batch.tally_spec` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.tally_spec {i s : ℕ} (hs : A239428.Batch.Valid i s) (m : ℕ) :
  A239428.Batch.tally m s 32 ≤ (A239428.good i (i + 32 * m)).card
```

- `A239428.Batch.good_split` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.good_split {b u : ℕ} (hb : b ≤ u) :
  (A239428.good 0 u).card = (A239428.good 0 b).card + (A239428.good b u).card
```

### [`D86.lean`](lean/D86.lean)

**verified (not standalone, imports `D85.lean`).**

- `A239428.Batch.first` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.first : A239428.Batch.Prefix 50001 4459 0
```

- `A239428.Batch.count_next` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.count_next {C k i c d g v : ℕ} (hi : 5000 ≤ i) (hu : i + 131072 ≤ 8400000) (hk : k ≤ 988)
  (hc : A239428.Batch.Prefix i c g) (ht : A239428.Batch.recordAt i c d k C v = true) :
  A239428.Batch.Prefix (i + 128 * k) d (g + v)
```

### [`D87.lean`](lean/D87.lean)

**verified (not standalone, imports `D86.lean`).**

- `A239428.Batch.passed` · line 8 · verified · axioms `propext`

```lean
A239428.Batch.passed {i c d k C v : ℕ} (h : A239428.Batch.recordAt i c d k C v = true) :
  A239428.Batch.block i c d k C = true
```

- `A239428.Batch.joint50001` · line 16 · verified · axioms `propext`

```lean
A239428.Batch.joint50001 : A239428.Batch.recordAt 50001 4459 14171 988 A239428.Batch.data50001 13492 = true
```

- `A239428.Batch.packet50001` · line 18 · verified · axioms `propext`

```lean
A239428.Batch.packet50001 : A239428.Batch.block 50001 4459 14171 988 A239428.Batch.data50001 = true
```

- `A239428.Batch.stage176465` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage176465 : A239428.Batch.Prefix 176465 14171 13492
```

- `A239428.Batch.joint176465` · line 28 · verified · axioms `propext`

```lean
A239428.Batch.joint176465 : A239428.Batch.recordAt 176465 14171 23310 988 A239428.Batch.data176465 12637 = true
```

- `A239428.Batch.packet176465` · line 30 · verified · axioms `propext`

```lean
A239428.Batch.packet176465 : A239428.Batch.block 176465 14171 23310 988 A239428.Batch.data176465 = true
```

- `A239428.Batch.stage302929` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage302929 : A239428.Batch.Prefix 302929 23310 26129
```

- `A239428.Batch.joint302929` · line 40 · verified · axioms `propext`

```lean
A239428.Batch.joint302929 : A239428.Batch.recordAt 302929 23310 32152 988 A239428.Batch.data302929 11865 = true
```

- `A239428.Batch.packet302929` · line 42 · verified · axioms `propext`

```lean
A239428.Batch.packet302929 : A239428.Batch.block 302929 23310 32152 988 A239428.Batch.data302929 = true
```

- `A239428.Batch.stage429393` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage429393 : A239428.Batch.Prefix 429393 32152 37994
```

- `A239428.Batch.joint429393` · line 52 · verified · axioms `propext`

```lean
A239428.Batch.joint429393 : A239428.Batch.recordAt 429393 32152 40822 988 A239428.Batch.data429393 12532 = true
```

- `A239428.Batch.packet429393` · line 54 · verified · axioms `propext`

```lean
A239428.Batch.packet429393 : A239428.Batch.block 429393 32152 40822 988 A239428.Batch.data429393 = true
```

- `A239428.Batch.stage555857` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage555857 : A239428.Batch.Prefix 555857 40822 50526
```

- `A239428.Batch.joint555857` · line 64 · verified · axioms `propext`

```lean
A239428.Batch.joint555857 : A239428.Batch.recordAt 555857 40822 49353 988 A239428.Batch.data555857 12056 = true
```

- `A239428.Batch.packet555857` · line 66 · verified · axioms `propext`

```lean
A239428.Batch.packet555857 : A239428.Batch.block 555857 40822 49353 988 A239428.Batch.data555857 = true
```

- `A239428.Batch.stage682321` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage682321 : A239428.Batch.Prefix 682321 49353 62582
```

- `A239428.Batch.joint682321` · line 76 · verified · axioms `propext`

```lean
A239428.Batch.joint682321 : A239428.Batch.recordAt 682321 49353 57773 988 A239428.Batch.data682321 12501 = true
```

- `A239428.Batch.packet682321` · line 78 · verified · axioms `propext`

```lean
A239428.Batch.packet682321 : A239428.Batch.block 682321 49353 57773 988 A239428.Batch.data682321 = true
```

- `A239428.Batch.stage808785` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage808785 : A239428.Batch.Prefix 808785 57773 75083
```

- `A239428.Batch.joint808785` · line 88 · verified · axioms `propext`

```lean
A239428.Batch.joint808785 : A239428.Batch.recordAt 808785 57773 66132 988 A239428.Batch.data808785 11242 = true
```

- `A239428.Batch.packet808785` · line 90 · verified · axioms `propext`

```lean
A239428.Batch.packet808785 : A239428.Batch.block 808785 57773 66132 988 A239428.Batch.data808785 = true
```

- `A239428.Batch.stage935249` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage935249 : A239428.Batch.Prefix 935249 66132 86325
```

- `A239428.Batch.joint935249` · line 100 · verified · axioms `propext`

```lean
A239428.Batch.joint935249 : A239428.Batch.recordAt 935249 66132 74469 988 A239428.Batch.data935249 11047 = true
```

- `A239428.Batch.packet935249` · line 102 · verified · axioms `propext`

```lean
A239428.Batch.packet935249 : A239428.Batch.block 935249 66132 74469 988 A239428.Batch.data935249 = true
```

- `A239428.Batch.stage1061713` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1061713 : A239428.Batch.Prefix 1061713 74469 97372
```

- `A239428.Batch.joint1061713` · line 112 · verified · axioms `propext`

```lean
A239428.Batch.joint1061713 : A239428.Batch.recordAt 1061713 74469 82580 988 A239428.Batch.data1061713 10842 = true
```

- `A239428.Batch.packet1061713` · line 114 · verified · axioms `propext`

```lean
A239428.Batch.packet1061713 : A239428.Batch.block 1061713 74469 82580 988 A239428.Batch.data1061713 = true
```

- `A239428.Batch.stage1188177` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1188177 : A239428.Batch.Prefix 1188177 82580 108214
```

- `A239428.Batch.joint1188177` · line 124 · verified · axioms `propext`

```lean
A239428.Batch.joint1188177 : A239428.Batch.recordAt 1188177 82580 90772 988 A239428.Batch.data1188177 11111 = true
```

- `A239428.Batch.packet1188177` · line 126 · verified · axioms `propext`

```lean
A239428.Batch.packet1188177 : A239428.Batch.block 1188177 82580 90772 988 A239428.Batch.data1188177 = true
```

- `A239428.Batch.stage1314641` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1314641 : A239428.Batch.Prefix 1314641 90772 119325
```

- `A239428.Batch.joint1314641` · line 136 · verified · axioms `propext`

```lean
A239428.Batch.joint1314641 : A239428.Batch.recordAt 1314641 90772 98917 988 A239428.Batch.data1314641 11020 = true
```

- `A239428.Batch.packet1314641` · line 138 · verified · axioms `propext`

```lean
A239428.Batch.packet1314641 : A239428.Batch.block 1314641 90772 98917 988 A239428.Batch.data1314641 = true
```

- `A239428.Batch.stage1441105` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1441105 : A239428.Batch.Prefix 1441105 98917 130345
```

- `A239428.Batch.joint1441105` · line 148 · verified · axioms `propext`

```lean
A239428.Batch.joint1441105 : A239428.Batch.recordAt 1441105 98917 106955 988 A239428.Batch.data1441105 11129 = true
```

- `A239428.Batch.packet1441105` · line 150 · verified · axioms `propext`

```lean
A239428.Batch.packet1441105 : A239428.Batch.block 1441105 98917 106955 988 A239428.Batch.data1441105 = true
```

- `A239428.Batch.stage1567569` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1567569 : A239428.Batch.Prefix 1567569 106955 141474
```

- `A239428.Batch.joint1567569` · line 160 · verified · axioms `propext`

```lean
A239428.Batch.joint1567569 : A239428.Batch.recordAt 1567569 106955 115044 988 A239428.Batch.data1567569 10518 = true
```

- `A239428.Batch.packet1567569` · line 162 · verified · axioms `propext`

```lean
A239428.Batch.packet1567569 : A239428.Batch.block 1567569 106955 115044 988 A239428.Batch.data1567569 = true
```

- `A239428.Batch.stage1694033` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Batch.stage1694033 : A239428.Batch.Prefix 1694033 115044 151992
```

161 more declarations are in [`D87.lean`](lean/D87.lean).

### [`D88.lean`](lean/D88.lean)

**verified (not standalone, imports `D86.lean`).**

- `A239428.Explicit.log_increment` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.log_increment {x : ℝ} (hx : 0 < x) :
  x * (Real.log (x + 1) - Real.log x) ≤ 1 ∧ 1 ≤ (x + 1) * (Real.log (x + 1) - Real.log x)
```

- `A239428.Explicit.factorial_bounds` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.factorial_bounds {n : ℕ} (hn : 0 < n) :
  ↑n * Real.log ↑n - ↑n + 1 ≤ A239428.Sharp.L n ∧ A239428.Sharp.L n ≤ ↑n * Real.log ↑n - ↑n + 1 + Real.log ↑n
```

- `A239428.Explicit.fixed_constant` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.fixed_constant :
  39 * Real.log 2 ≤ 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 ∧
    30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6 ≤ 40 * Real.log 2
```

### [`D89.lean`](lean/D89.lean)

**verified (not standalone, imports `D88.lean`).**

- `A239428.Explicit.scaled_bounds` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.scaled_bounds {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 30) :
  have F := ↑k * ↑n * (Real.log ↑k + Real.log ↑n) - ↑k * ↑n + 1;
  F ≤ A239428.Sharp.L (k * n) ∧ A239428.Sharp.L (k * n) ≤ F + Real.log ↑(30 * n)
```

- `A239428.Explicit.A_bounds` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.A_bounds {t : ℕ} (ht : 0 < t) (hd : 30 ∣ t) :
  13 / 10 * ↑t * Real.log 2 - 1 - 3 * Real.log ↑t ≤ A239428.Sharp.A t ∧
    A239428.Sharp.A t ≤ 4 / 3 * ↑t * Real.log 2 + 2 * Real.log ↑t
```

- `A239428.Explicit.psi_short` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.psi_short (n : ℕ) : Chebyshev.psi ↑n ≤ A239428.Sharp.A n + Chebyshev.psi ↑(n / 6)
```

### [`D9.lean`](lean/D9.lean)

**verified (not standalone, imports `D8.lean`).**

- `A239428.Runs.onto` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.onto (n d : ℕ) : Finset.image A239428.Runs.start (A239428.Runs.records n d) = A239428.ordered (n - d)
```

- `A239428.Runs.partition` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Runs.partition (n d : ℕ) : (A239428.ordered (n - d)).card = A239428.Runs.alive n d + A239428.Runs.past n d
```

### [`D90.lean`](lean/D90.lean)

**verified (not standalone, imports `D89.lean`).**

- `A239428.Explicit.psi_stage` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.psi_stage {t : ℕ} (ht : 0 < t) {d : ℕ} (hd : 0 < d) (h : d * 30 ∣ t) :
  Chebyshev.psi ↑(t / d) ≤ 4 / 3 * (↑t / ↑d) * Real.log 2 + 2 * Real.log ↑t + Chebyshev.psi ↑(t / (d * 6))
```

- `A239428.Explicit.psi_four` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.psi_four {t : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) :
  Chebyshev.psi ↑t ≤ 161 / 100 * ↑t * Real.log 2 + 8 * Real.log ↑t
```

- `A239428.Explicit.theta_gap` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_gap {t : ℕ} (ht : 0 < t) :
  Chebyshev.theta ↑(2 * t) - Chebyshev.theta ↑t ≤ ↑(OMA.S_oeis_a239428.intervalCount t) * Real.log ↑(2 * t)
```

### [`D91.lean`](lean/D91.lean)

**verified (not standalone, imports `D90.lean`).**

- `A239428.Explicit.log_limit` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.log_limit {m t : ℕ} (ht : 0 < t) (hu : t ≤ 2 ^ m) : Real.log ↑t ≤ ↑m * Real.log 2
```

- `A239428.Explicit.level_gap` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.level_gap {m t : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) (hu : 2 * t ≤ 2 ^ m) {r : ℕ} (hr : 2 * t ≤ r ^ 2) :
  99 * t ≤ 100 * (m * OMA.S_oeis_a239428.intervalCount t + 2 + 11 * m + 2 * r * m)
```

- `A239428.Explicit.many_levels` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.many_levels {m t : ℕ} (hd : 30 ∣ t) (hu : t ≤ 2 ^ m) : 13 * t ≤ 10 * (m * t.primeCounting + 2 + 3 * m)
```

### [`D92.lean`](lean/D92.lean)

**verified (not standalone, imports `D91.lean`).**

- `A239428.Explicit.endpoint_le` · line 17 · verified · axioms `propext`

```lean
A239428.Explicit.endpoint_le (x : ℕ) : A239428.Explicit.endpoint x ≤ x
```

- `A239428.Explicit.endpoint_ge` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Explicit.endpoint_ge {x : ℕ} (hx : 2 ^ 24 ≤ x) : 8385361 ≤ A239428.Explicit.endpoint x
```

- `A239428.Explicit.reach_le` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.reach_le {m x : ℕ} (hx : 2 ^ 24 ≤ x) (hu : x ≤ 2 ^ m) :
  A239428.Explicit.reach m x ≤ OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint x)
```

- `A239428.Explicit.mass_le` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.mass_le {m x : ℕ} (hx : 2 ^ 24 ≤ x) (hu : x ≤ 2 ^ m) :
  A239428.Explicit.mass m x ≤ 596000 + (OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint x)).primeCounting
```

### [`D93.lean`](lean/D93.lean)

**verified (not standalone, imports `D92.lean`).**

- `A239428.Explicit.rectangles` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.rectangles {r : ℕ → ℕ} {b k : ℕ} (hz : r 0 = 0) (hs : ∀ j < 7, r j ≤ r (j + 1))
  (hr : ∀ j ≤ 7, r j ≤ (A239428.good 0 (j * b)).card) (hk : k ≤ 7) : A239428.Explicit.Region b k r
```

### [`D94.lean`](lean/D94.lean)

**verified (not standalone, imports `D93.lean`).**

- `A239428.Explicit.region_bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.region_bound {n b k j : ℕ} {r : ℕ → ℕ} (h : A239428.Explicit.Region b k r) (hb : 8 * b ≤ n)
  (hn : n < 2 ^ j) : A239428.Explicit.area r k ≤ A239428.Scale.F n j
```

- `A239428.Explicit.check_table` · line 37 · verified · axioms `propext`

```lean
A239428.Explicit.check_table (i : Fin 25) :
  have m := ↑i + 27;
  (∀ (j : Fin 7), A239428.Explicit.table m ↑j ≤ A239428.Explicit.table m (↑j + 1)) ∧
    9 * 5 ^ (m - 1) < A239428.Explicit.area (A239428.Explicit.table m) 7 * 2 ^ (m - 1)
```

### [`D95.lean`](lean/D95.lean)

**verified (not standalone, imports `D87.lean`, `D94.lean`).**

- `A239428.Explicit.count_good` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.count_good {m x : ℕ} (hx : 2 ^ 24 ≤ x) (hu : x ≤ 2 ^ m) :
  A239428.Explicit.mass m x ≤ (A239428.good 0 x).card
```

- `A239428.Explicit.table_bound` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.table_bound {m : ℕ} (hm : 27 ≤ m) {j : ℕ} (hj : j ≤ 7) :
  A239428.Explicit.table m j ≤ (A239428.good 0 (j * 2 ^ (m - 3))).card
```

- `A239428.Explicit.middle` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.middle {n m : ℕ} (hm : 27 ≤ m) (hm' : m < 52) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.low` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.low {n m : ℕ} (hn : 8389969 < n) (hm : m < 27) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

### [`D96.lean`](lean/D96.lean)

**verified (not standalone, imports `D95.lean`).**

- `A239428.Explicit.compare_pow` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.compare_pow (j : ℕ) (h : 53 ≤ j) : 8192 * j ^ 4 * 5 ^ j ≤ 8 ^ j
```

- `A239428.Explicit.high` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.high {n m : ℕ} (hm : 52 ≤ m) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.strong_top` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.strong_top {n m : ℕ} (hn : 8389969 < n) (hl : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

### [`D97.lean`](lean/D97.lean)

**verified (not standalone, imports `D96.lean`).**

- `A239428.Explicit.iterate` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.iterate {n m : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (h : ∀ i ≤ m, ¬A239428.Explicit.jump n i)
  (hm : 1 ≤ m) : A239428.Scale.F n (m + 1) * 2 ^ (m - 1) ≤ 9 * 5 ^ (m - 1)
```

- `A239428.Explicit.necessary` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.necessary {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n, A239428.Explicit.jump n i
```

- `A239428.Explicit.strict_drop` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.strict_drop {n i : ℕ} (h : A239428.Explicit.jump n i) :
  ∃ z ∈ A239428.Scale.shell n i,
    3 * (A239428.ordered (z + 2 ^ i)).card ≤ 2 * (A239428.ordered z).card ∧ 0 < (A239428.ordered z).card
```

### [`D98.lean`](lean/D98.lean)

**verified (not standalone, imports `D97.lean`).**

- `A239428.Explicit.check_bonus` · line 16 · verified · axioms `propext`

```lean
A239428.Explicit.check_bonus (i : Fin 173) :
  have m := ↑i + 27;
  (∀ (j : Fin 7), A239428.Explicit.table m ↑j ≤ A239428.Explicit.table m (↑j + 1)) ∧
    (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Explicit.area (A239428.Explicit.table m) 7 * 4 ^ (m + 1)
```

- `A239428.Explicit.bonus_mid` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_mid {n m : ℕ} (hn : 8389969 < n) (hl : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) (hm' : m < 200) :
  (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Scale.F n (m + 1) * 4 ^ (m + 1)
```

- `A239428.Explicit.bonus_compare` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_compare (j : ℕ) (h : 200 ≤ j) : 4096 * j ^ 4 * 27 ^ j ≤ 32 ^ j
```

### [`D99.lean`](lean/D99.lean)

**verified (not standalone, imports `D98.lean`).**

- `A239428.Explicit.bonus_size` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_size {m : ℕ} (hm : 200 ≤ m) : (A239428.Explicit.bonus m + 2) * 2 ^ (m + 1) ≤ 3 ^ (m + 1)
```

- `A239428.Explicit.bonus_high` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_high {n m : ℕ} (hm : 200 ≤ m) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Scale.F n (m + 1) * 4 ^ (m + 1)
```

### [`Edges2.lean`](lean/unverified/Edges2.lean)

**unverified (not standalone, imports `Tail.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tail'

- `euler_subset` · line 10 · unverified · axioms unavailable

```lean
theorem euler_subset {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ ∏ p ∈ P, (1+v ∅ p)
```

- `retained_sub` · line 35 · unverified · axioms unavailable

```lean
theorem retained_sub {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ 2 * total (v ∅) P Y
```

- `sieve_subset` · line 91 · unverified · axioms unavailable

```lean
theorem sieve_subset {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 2 ≤ p) :
    A.card * (dropFactor K Y P * (factor K * log Y ^ 2)) ≤ 4*X
```

- `rootAt_lt` · line 120 · unverified · axioms unavailable

```lean
theorem rootAt_lt {p : ℕ} (hp : 2 < p) (b : Bool) : rootAt p b < p
```

- `rootAt_avoid` · line 124 · unverified · axioms unavailable

```lean
theorem rootAt_avoid {p x : ℕ} {b : Bool} (hp : p.Prime) (hl : 2 < p) (hx : p < x)
    (h : gateAt 0 b x) : x%p ≠ rootAt p b
```

- `pair_roots` · line 131 · unverified · axioms unavailable

```lean
theorem pair_roots {K Y t p : ℕ} (hk : 8 ≤ K) (hp : p ∈ pairPrimes K Y t) (b c : Bool) :
    (support (pairs Y t b c) p).card + 2 ≤ p
```

- `pair_bound` · line 156 · unverified · axioms unavailable

```lean
theorem pair_bound {K Y t : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ t+1) (b c : Bool) :
    (pairs Y t b c).card * (dropFactor K Y (pairPrimes K Y t) * (factor K * log Y ^ 2)) ≤
      4*((t+1:ℕ):ℝ)
```

- `event_choice` · line 168 · unverified · axioms unavailable

```lean
theorem event_choice {x : ℕ} (h : event x) : gateAt 0 false x ∨ gateAt 0 true x
```

- `split_pairs` · line 173 · unverified · axioms unavailable

```lean
theorem split_pairs (Y n : ℕ) :
    (like n).card + 2 * (mixed n).card ≤
      2*(Y+1) + (pairs Y (n+2) false false).card + (pairs Y (n+2) false true).card +
        (pairs Y (n+2) true false).card + (pairs Y (n+2) true true).card
```

- `pointwise_edges` · line 215 · unverified · axioms unavailable

```lean
theorem pointwise_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2)) ≤ 16*(n+3)
```

### [`Everything.lean`](lean/unverified/Everything.lean)

**unverified (not standalone, imports `Tent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tent'

No named theorems or lemmas found.

### [`Final3.lean`](lean/Final3.lean)

**verified (not standalone, imports `Prefix3.lean`).**

- `A239428.Explicit.count_good` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.count_good {m x : ℕ} (hx : 2 ^ 24 ≤ x) (hu : x ≤ 2 ^ m) :
  A239428.Explicit.mass m x ≤ (A239428.good 0 x).card
```

- `A239428.Explicit.table_bound` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.table_bound {m : ℕ} (hm : 27 ≤ m) {j : ℕ} (hj : j ≤ 7) :
  A239428.Explicit.table m j ≤ (A239428.good 0 (j * 2 ^ (m - 3))).card
```

- `A239428.Explicit.middle` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.middle {n m : ℕ} (hm : 27 ≤ m) (hm' : m < 52) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.low` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.low {n m : ℕ} (hn : 8389969 < n) (hm : m < 27) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.compare_pow` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.compare_pow (j : ℕ) (h : 53 ≤ j) : 8192 * j ^ 4 * 5 ^ j ≤ 8 ^ j
```

- `A239428.Explicit.high` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.high {n m : ℕ} (hm : 52 ≤ m) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.strong_top` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.strong_top {n m : ℕ} (hn : 8389969 < n) (hl : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  9 * 5 ^ (m - 1) < A239428.Scale.F n (m + 1) * 2 ^ (m - 1)
```

- `A239428.Explicit.iterate` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.iterate {n m : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (h : ∀ i ≤ m, ¬A239428.Explicit.jump n i)
  (hm : 1 ≤ m) : A239428.Scale.F n (m + 1) * 2 ^ (m - 1) ≤ 9 * 5 ^ (m - 1)
```

- `A239428.Explicit.necessary` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.necessary {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n, A239428.Explicit.jump n i
```

- `A239428.Explicit.strict_drop` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.strict_drop {n i : ℕ} (h : A239428.Explicit.jump n i) :
  ∃ z ∈ A239428.Scale.shell n i,
    3 * (A239428.ordered (z + 2 ^ i)).card ≤ 2 * (A239428.ordered z).card ∧ 0 < (A239428.ordered z).card
```

- `A239428.Explicit.check_bonus` · line 211 · verified · axioms `propext`

```lean
A239428.Explicit.check_bonus (i : Fin 173) :
  have m := ↑i + 27;
  (∀ (j : Fin 7), A239428.Explicit.table m ↑j ≤ A239428.Explicit.table m (↑j + 1)) ∧
    (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Explicit.area (A239428.Explicit.table m) 7 * 4 ^ (m + 1)
```

- `A239428.Explicit.bonus_mid` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_mid {n m : ℕ} (hn : 8389969 < n) (hl : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) (hm' : m < 200) :
  (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Scale.F n (m + 1) * 4 ^ (m + 1)
```

- `A239428.Explicit.bonus_compare` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_compare (j : ℕ) (h : 200 ≤ j) : 4096 * j ^ 4 * 27 ^ j ≤ 32 ^ j
```

- `A239428.Explicit.bonus_size` · line 265 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_size {m : ℕ} (hm : 200 ≤ m) : (A239428.Explicit.bonus m + 2) * 2 ^ (m + 1) ≤ 3 ^ (m + 1)
```

- `A239428.Explicit.bonus_high` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.bonus_high {n m : ℕ} (hm : 200 ≤ m) (hn : 2 ^ m ≤ n) (hu : n < 2 ^ (m + 1)) :
  (A239428.Explicit.bonus m + 2) * 9 ^ (m + 1) < A239428.Scale.F n (m + 1) * 4 ^ (m + 1)
```

- `A239428.Explicit.growth` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.growth {n j B : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1)
  (h : ∀ i < j, 4 * A239428.Scale.F n (i + 1) ≤ 9 * A239428.Scale.F n i + B * 2 ^ i) :
  (A239428.Scale.F n j + B * 2 ^ j) * 4 ^ j ≤ (B + 2) * 9 ^ j
```

- `A239428.Explicit.sharp` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.sharp {n : ℕ} (hn : 8389969 < n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n,
    9 * A239428.Scale.F n i + A239428.Explicit.bonus (A239428.Triple.order n) * 2 ^ i < 4 * A239428.Scale.F n (i + 1)
```

- `A239428.Explicit.sharp_drop` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.sharp_drop {n i : ℕ}
  (hj :
    9 * A239428.Scale.F n i + A239428.Explicit.bonus (A239428.Triple.order n) * 2 ^ i < 4 * A239428.Scale.F n (i + 1)) :
  ∃ z ∈ A239428.Scale.shell n i,
    5 * (A239428.ordered (z + 2 ^ i)).card + A239428.Explicit.bonus (A239428.Triple.order n) <
      4 * (A239428.ordered z).card
```

- `A239428.Explicit.cubic` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.cubic {m : ℕ} (hm : 23 ≤ m) : 530 * (m + 2) ^ 3 ≤ 2 ^ m
```

- `A239428.Explicit.Band.big` · line 378 · verified · axioms `propext`

```lean
A239428.Explicit.Band.big {n G : ℕ} (self : A239428.Explicit.Band n G) : 25 ≤ G
```

- `A239428.Explicit.Band.lo` · line 379 · verified · axioms `propext`

```lean
A239428.Explicit.Band.lo {n G : ℕ} (self : A239428.Explicit.Band n G) : 2 ^ (G - 2) ≤ n
```

- `A239428.Explicit.Band.hi` · line 380 · verified · axioms `propext`

```lean
A239428.Explicit.Band.hi {n G : ℕ} (self : A239428.Explicit.Band n G) : n < 2 ^ (G - 1)
```

- `A239428.Explicit.Band.cube` · line 381 · verified · axioms `propext`

```lean
A239428.Explicit.Band.cube {n G : ℕ} (self : A239428.Explicit.Band n G) : 530 * G ^ 3 ≤ n
```

- `A239428.Explicit.Band.square` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.square {n G : ℕ} (h : A239428.Explicit.Band n G) : 13250 * G ^ 2 ≤ n
```

- `A239428.Explicit.Band.linear` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.linear {n G : ℕ} (h : A239428.Explicit.Band n G) : 330000 * G ≤ n
```

- `A239428.Explicit.Band.large` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.large {n G : ℕ} (h : A239428.Explicit.Band n G) : 8250000 ≤ n
```

- `A239428.Explicit.Band.ends` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.ends {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n < 4 * A239428.Explicit.startAt n ∧
    4 * A239428.Explicit.startAt n ≤ n + 25920 ∧
      A239428.Explicit.startAt n ≤ A239428.Explicit.endpoint n ∧
        n ≤ A239428.Explicit.endpoint n + 6480 ∧
          2 * A239428.Explicit.endpoint n ≤ 2 ^ G ∧ 2 ^ (G - 4) ≤ A239428.Explicit.startAt n
```

- `A239428.Explicit.Band.divisor` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.divisor {n G : ℕ} (h : A239428.Explicit.Band n G) {a : ℕ} (ha : 0 < a) (ha' : a ≤ 160) :
  ∃ r, n ≤ (a + 1) * r * G ∧ a * r * G ≤ n
```

- `A239428.Explicit.Band.reach` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.reach {n G : ℕ} (h : A239428.Explicit.Band n G) :
  94 * n ≤ 100 * (G * OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint n))
```

- `A239428.Explicit.Band.lower_properties` · line 453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.lower_properties {n G : ℕ} (h : A239428.Explicit.Band n G) :
  90 * n < 100 * G * A239428.Explicit.lowerCut n G ∧
    A239428.Explicit.lowerCut n G ≤ OMA.S_oeis_a239428.intervalCount (A239428.Explicit.endpoint n) ∧
      400 * G ^ 2 ≤ A239428.Explicit.lowerCut n G
```

- `A239428.Explicit.theta_lower` · line 483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_lower {t : ℕ} (ht : 0 < t) :
  ↑(OMA.S_oeis_a239428.intervalCount t) * Real.log ↑t ≤ Chebyshev.theta ↑(2 * t) - Chebyshev.theta ↑t
```

- `A239428.Explicit.interval_upper` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.interval_upper {t r G : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) (hl : 2 ^ (G - 4) ≤ t) (hu : 2 * t ≤ 2 ^ G)
  (hr : t ≤ r ^ 2) : 100 * ((G - 4) * OMA.S_oeis_a239428.intervalCount t) ≤ 192 * t + 100 * (2 + 11 * G + 2 * r * G)
```

- `A239428.Explicit.Band.start_value` · line 534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.start_value {n G : ℕ} (h : A239428.Explicit.Band n G) :
  (G - 4) * OMA.S_oeis_a239428.intervalCount (A239428.Explicit.startAt n) ≤ 2 * A239428.Explicit.startAt n
```

- `A239428.Explicit.Band.upper_properties` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.upper_properties {n G : ℕ} (h : A239428.Explicit.Band n G) :
  OMA.S_oeis_a239428.intervalCount (A239428.Explicit.startAt n) ≤ A239428.Explicit.upperCut n G ∧
    8 * G * A239428.Explicit.upperCut n G ≤ 5 * n ∧ 800 * G ≤ A239428.Explicit.upperCut n G
```

- `A239428.Explicit.theta_low` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_low {t G : ℕ} (hg : 25 ≤ G) (hd : 30 ∣ t) (hu : t ≤ 2 ^ G) (hs : 400 * G ^ 2 ≤ t) :
  118 / 100 * ↑t * Real.log 2 ≤ Chebyshev.theta ↑t
```

- `A239428.Explicit.theta_high` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_high {t G : ℕ} (hg : 25 ≤ G) (hd : 6480 ∣ t) (hu : t ≤ 2 ^ G) (hs : 800 * G ≤ t) :
  Chebyshev.theta ↑t ≤ 162 / 100 * ↑t * Real.log 2
```

- `A239428.Explicit.theta_span` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.theta_span {G z y : ℕ} (hzy : z ≤ y) (hy : y ≤ 2 ^ G) :
  Chebyshev.theta ↑y - Chebyshev.theta ↑z ≤ ↑(y.primeCounting - z.primeCounting) * (↑G * Real.log 2)
```

- `A239428.Explicit.Band.prime_gap` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.prime_gap {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n ≤ 25 * G ^ 2 * ((A239428.Explicit.lowerCut n G).primeCounting - (A239428.Explicit.upperCut n G).primeCounting)
```

- `A239428.Explicit.Band.good_mass` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.Band.good_mass {n G : ℕ} (h : A239428.Explicit.Band n G) :
  n ≤ 25 * G ^ 2 * (A239428.good (n / 4) n).card
```

- `A239428.Explicit.make_band` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Explicit.make_band {n : ℕ} (hn : 2 ^ 23 ≤ n) : A239428.Explicit.Band n (A239428.Triple.order n + 2)
```

89 more declarations are in [`Final3.lean`](lean/Final3.lean).

### [`Finish2.lean`](lean/Finish2.lean)

**verified (not standalone, imports `Verify2.lean`).**

- `A239428.Valley.square_exp` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.square_exp {r : ℕ} (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r
```

- `A239428.Valley.power_saving` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.power_saving (p : ℕ) :
  ∀ᶠ (k : ℕ) in Filter.atTop, 2 * A239428.Valley.len k * k ^ (p + 2) ≤ A239428.Grid.saving k
```

- `A239428.Valley.fast_decay` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.fast_decay {A : ℝ} (ha : 0 < A) (p : ℕ) :
  ∀ᶠ (k : ℕ) in Filter.atTop, (A239428.Valley.irregular A (2 ^ k)).card * k ^ (p + 2) ≤ 2 ^ k
```

- `A239428.Valley.blocks` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.blocks {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable (A239428.Valley.blockSum A p)
```

- `A239428.Valley.sites` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.sites {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable fun z => ↑z.fst ^ p / ↑↑z.snd
```

- `A239428.Valley.weighted_summable` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.weighted_summable {A : ℝ} (ha : 0 < A) (p : ℕ) :
  Summable ((A239428.Valley.rareSet A).indicator fun n => ↑(A239428.Valley.level n) ^ p / ↑n)
```

- `A239428.Valley.summable` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.summable {A : ℝ} (ha : 0 < A) : Summable ((A239428.Valley.rareSet A).indicator fun n => 1 / ↑n)
```

- `A239428.Valley.outside` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.outside {A : ℝ} {n : ℕ} (hn : 1 < n) (hc : OMA.S_oeis_a239428.a n ≤ 1)
  (hr : n ∉ A239428.Valley.rareSet A) (d : ℕ) :
  d ∈ Finset.Icc 1 (A239428.Valley.len (A239428.Valley.level n)) →
    A * ↑(A239428.Valley.level n) ^ 2 * ↑(A239428.Valley.len (A239428.Valley.level n)) *
        ↑(A239428.ordered (n - d)).card ≤
      ↑n
```

- `A239428.Valley.reciprocal_alternative` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.reciprocal_alternative {A : ℝ} (ha : 0 < A) :
  ∃ D,
    (∀ (p : ℕ), Summable (D.indicator fun n => ↑(A239428.Valley.level n) ^ p / ↑n)) ∧
      (∀ n ∈ D, OMA.S_oeis_a239428.a n ≤ 1) ∧
        ∀ n > 1,
          n ∉ D →
            OMA.S_oeis_a239428.a n ≤ 1 →
              ∀ d ∈ Finset.Icc 1 (A239428.Valley.len (A239428.Valley.level n)),
                A * ↑(A239428.Valley.level n) ^ 2 * ↑(A239428.Valley.len (A239428.Valley.level n)) *
                    ↑(A239428.ordered (n - d)).card ≤
                  ↑n
```

- `A239428.Valley.if_windows` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Valley.if_windows {A : ℝ} (ha : 0 < A)
  (h :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∃ d ∈ Finset.Icc 1 (A239428.Valley.len (A239428.Valley.level n)),
        ↑n <
          A * ↑(A239428.Valley.level n) ^ 2 * ↑(A239428.Valley.len (A239428.Valley.level n)) *
            ↑(A239428.ordered (n - d)).card)
  (p : ℕ) : Summable ({n | OMA.S_oeis_a239428.a n ≤ 1}.indicator fun n => ↑(A239428.Valley.level n) ^ p / ↑n)
```

- `A239428.Search.counting` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.counting (b k : ℕ) : (b + 2 * k).primeCounting = b.primeCounting + (A239428.Search.sieveSet b k).card
```

- `A239428.Search.exclude` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.exclude {p b k : ℕ} (hp : Nat.Prime p) (hb : p ≤ b) :
  (A239428.Sift.support (A239428.Search.sieveSet b k) p).card + 1 ≤ p
```

- `A239428.Search.uniform` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.uniform :
  ∃ D,
    ∀ (k b : ℕ),
      1600 ≤ A239428.Triple.order k → k ≤ b → A239428.Triple.order k * (A239428.Search.sieveSet b k).card ≤ D * k
```

- `A239428.Search.pnt_lower` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.pnt_lower :
  ∀ᶠ (n : ℕ) in Filter.atTop, n ≤ 4 * OMA.S_oeis_a239428.intervalCount n * A239428.Triple.order n
```

- `A239428.Search.first_size` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.first_size :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    n ≤ 4 * OMA.S_oeis_a239428.intervalCount n * A239428.Triple.order n ∧ n ≤ OMA.S_oeis_a239428.intervalCount n ^ 2
```

- `A239428.Search.distance` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.distance :
  ∃ D,
    ∀ (n k g : ℕ),
      1600 ≤ A239428.Triple.order g →
        k ≤ n / 2 →
          OMA.S_oeis_a239428.intervalCount (n - k) + g ≤ OMA.S_oeis_a239428.intervalCount n →
            A239428.Triple.order g * g ≤ D * k
```

- `A239428.Search.square_index` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.square_index {n r : ℕ} (hr : 0 < A239428.Triple.order r)
  (hn : n ≤ 4 * OMA.S_oeis_a239428.intervalCount n * A239428.Triple.order n)
  (hs : n ≤ OMA.S_oeis_a239428.intervalCount n ^ 2) (hp : OMA.S_oeis_a239428.intervalCount n ≤ 4 * r ^ 2) :
  n ≤ 192 * r ^ 2 * A239428.Triple.order r
```

- `A239428.Search.growth_clash` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.growth_clash {r n k C D : ℕ} (hr : 0 < r) (ho : 192 * D ^ 2 * C ^ 2 < A239428.Triple.order r)
  (hn : n ≤ 192 * r ^ 2 * A239428.Triple.order r) (hk : k ≤ C * n.sqrt) (hg : A239428.Triple.order r * r ≤ D * k) :
  False
```

- `A239428.Search.legendre_of_sqrt` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.legendre_of_sqrt (C : ℕ) (h : ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k ∈ A239428.reps n, k ≤ C * n.sqrt) :
  ∀ᶠ (r : ℕ) in Filter.atTop, ∃ p, Nat.Prime p ∧ r ^ 2 < p ∧ p < (r + 1) ^ 2
```

- `A239428.Search.wheel_pos` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.wheel_pos (r : ℕ) : 0 < A239428.Search.wheel r
```

- `A239428.Search.composite` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.composite {r p : ℕ} (hl : A239428.Search.wheel r + 2 ≤ p) (hu : p ≤ A239428.Search.wheel r + r) :
  ¬Nat.Prime p
```

- `A239428.Search.wheel_bound` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.wheel_bound {n g : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ A239428.Triple.order g)
  (hn : n ≤ (A239428.Search.wheel (g + 1) + (g + 1)) ^ 2) :
  A239428.Triple.order n * A239428.Triple.order (A239428.Triple.order n) ≤ 32 * (A239428.Triple.order g * g)
```

- `A239428.Search.long_desert` · line 377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.long_desert :
  ∃ B,
    ∀ (N : ℕ),
      ∃ n > N,
        ∀ k ≤ n / 2,
          Nat.Prime (OMA.S_oeis_a239428.intervalCount (n - k)) →
            A239428.Triple.order n * A239428.Triple.order (A239428.Triple.order n) ≤ B * k
```

- `A239428.Search.no_log_witness` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.no_log_witness (C N : ℕ) : ∃ n > N, ∀ k ∈ A239428.reps n, C * A239428.Triple.order n < k
```

- `A239428.Search.interval_good` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.interval_good :
  ∀ᶠ (t : ℕ) in Filter.atTop, ∃ x, t < x ∧ x ≤ 2 * t ∧ Nat.Prime (OMA.S_oeis_a239428.intervalCount x)
```

- `A239428.Search.before` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.before {n : ℕ} (h : ∃ x, n / 2 < x ∧ x ≤ 2 * (n / 2) ∧ Nat.Prime (OMA.S_oeis_a239428.intervalCount x)) :
  ∃ y,
    n / 2 < y ∧
      y ≤ n ∧
        Nat.Prime (OMA.S_oeis_a239428.intervalCount y) ∧
          ∀ (t : ℕ), y < t → t ≤ n → ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount t)
```

- `A239428.Search.least_of_gap` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.least_of_gap {n y s : ℕ} (hy : Nat.Prime (OMA.S_oeis_a239428.intervalCount y))
  (he : ∀ (t : ℕ), y < t → t ≤ n → ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount t)) (hl : s ≤ y) (hu : y + s ≤ n)
  (hs : Nat.Prime (OMA.S_oeis_a239428.intervalCount s)) : A239428.Search.Least (y + s) s
```

- `A239428.Search.least_family` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.least_family :
  ∃ B,
    ∀ (M : ℕ),
      ∃ y H,
        M < y ∧
          M ≤ H ∧
            (∀ s ≤ 2 * H, Nat.Prime (OMA.S_oeis_a239428.intervalCount s) → A239428.Search.Least (y + s) s) ∧
              ∀ s ∈ Finset.Ioc H (2 * H),
                A239428.Triple.order (y + s) * A239428.Triple.order (A239428.Triple.order (y + s)) < B * s
```

- `A239428.Search.fixed_least` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.fixed_least {s : ℕ} (hs : Nat.Prime (OMA.S_oeis_a239428.intervalCount s)) (M : ℕ) :
  ∃ n > M, A239428.Search.Least n s
```

- `A239428.Search.large_least` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Search.large_least :
  ∃ B,
    ∀ (M : ℕ),
      ∃ n > M,
        ∃ s, A239428.Search.Least n s ∧ A239428.Triple.order n * A239428.Triple.order (A239428.Triple.order n) < B * s
```

- `A239428.Scale.half_mass` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.half_mass {m n : ℕ} (hm : 32 ≤ m) (hn : 2 ^ m ≤ n) :
  2 ^ (m + 1) < 64 * (m + 1) ^ 2 * (A239428.good 0 (n / 2)).card
```

- `A239428.Scale.quadratic` · line 561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.quadratic {n : ℕ} (hm : 32 ≤ A239428.Triple.order n) :
  4 ^ (A239428.Triple.order n + 1) <
    4096 * (A239428.Triple.order n + 1) ^ 4 * A239428.Scale.G n (A239428.Triple.order n + 1)
```

- `A239428.Scale.grow` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.grow {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) {j : ℕ} {c : ℝ} (hc : 0 < c)
  (h : ∀ i < j, ↑(A239428.Scale.G n (i + 1)) ≤ c * ↑(A239428.Scale.G n i)) : ↑(A239428.Scale.G n j) ≤ 3 * c ^ j
```

- `A239428.Scale.jump` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.jump {n : ℕ} (hm : 32 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) {c : ℝ} (hc : 0 < c)
  (hp :
    12288 * (↑(A239428.Triple.order n) + 1) ^ 4 * c ^ (A239428.Triple.order n + 1) ≤ 4 ^ (A239428.Triple.order n + 1)) :
  ∃ i ≤ A239428.Triple.order n, c * ↑(A239428.Scale.G n i) < ↑(A239428.Scale.G n (i + 1))
```

- `A239428.Scale.factor` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.factor {c : ℝ} (hc : 0 < c) (hc' : c < 4) : ∀ᶠ (J : ℕ) in Filter.atTop, 12288 * ↑J ^ 4 * c ^ J ≤ 4 ^ J
```

- `A239428.Scale.eventual_jump` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.eventual_jump {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    OMA.S_oeis_a239428.a n ≤ 1 → ∃ i ≤ A239428.Triple.order n, c * ↑(A239428.Scale.G n i) < ↑(A239428.Scale.G n (i + 1))
```

- `A239428.Scale.three_step` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.three_step (J : ℕ) (hJ : 128 ≤ J) : 3 * (J + 1) ^ 4 ≤ 4 * J ^ 4
```

- `A239428.Scale.factor_three` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.factor_three (J : ℕ) (hJ : 128 ≤ J) : 12288 * J ^ 4 * 3 ^ J ≤ 4 ^ J
```

- `A239428.Scale.triple_jump` · line 648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.triple_jump {n : ℕ} (hm : 127 ≤ A239428.Triple.order n) (ha : OMA.S_oeis_a239428.a n ≤ 1) :
  ∃ i ≤ A239428.Triple.order n, 3 * A239428.Scale.F n i + 2 ^ i < A239428.Scale.F n (i + 1)
```

- `A239428.Scale.margin_iteration` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Scale.margin_iteration {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) {j : ℕ} {B c : ℝ} (hb : 1 ≤ B) (hc : 2 ≤ c)
  (h : ∀ i < j, ↑(A239428.Scale.F n (i + 1)) ≤ c * ↑(A239428.Scale.F n i) + (c - 2) * B * 2 ^ i) :
  ↑(A239428.Scale.F n j) + B * 2 ^ j ≤ 3 * B * c ^ j
```

22 more declarations are in [`Finish2.lean`](lean/Finish2.lean).

### [`FiniteCore.lean`](lean/FiniteCore.lean)

**verified (not standalone, imports `Scanning.lean`).**

- `A239428.covered_sound` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.covered_sound {N L e r B : ℕ} (hL : 2 * (1 + N) < L) (he : L ≤ 2 ^ e) (hr : L ≤ (r + 2) ^ 2)
  (hc : A239428.covered N L e r B = 2 ^ (N - 52) - 1) {n : ℕ} (h : 53 ≤ n) (hn : n ≤ N) : 1 < OMA.S_oeis_a239428.a n
```

- `A239428.scanC_correct` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.scanC_correct {p L : ℕ} (hp : ∀ k < L, p.testBit k = true ↔ Nat.Prime k) {j i : ℕ} (hi : 1 ≤ i)
  (hb : 2 * (i + j) < L) :
  A239428.scanC p j i (OMA.S_oeis_a239428.intervalCount i) = OMA.S_oeis_a239428.intervalCount (i + j)
```

- `A239428.certify_mask` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.certify_mask {s B : ℕ} (hs : A239428.SoundMask s)
  (hc : (A239428.combine s B).2 >>> 53 &&& 2 ^ 99948 - 1 = 2 ^ 99948 - 1) {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 100000) :
  1 < OMA.S_oeis_a239428.a n
```

- `A239428.midpoint` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.midpoint : OMA.S_oeis_a239428.intervalCount 50001 = 4459
```

- `A239428.fullMask_sound` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.fullMask_sound : A239428.SoundMask A239428.fullMask
```

- `A239428.certified` · line 78 · verified · axioms `propext`

```lean
A239428.certified : (A239428.combine A239428.fullMask 1542).2 >>> 53 &&& 2 ^ 99948 - 1 = 2 ^ 99948 - 1
```

- `A239428.through_100000` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.through_100000 {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 100000) : 1 < OMA.S_oeis_a239428.a n
```

### [`General.lean`](lean/General.lean)

**verified (not standalone, imports `LocalCore.lean`).**

- `A239428.Sift.euler_pos` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.euler_pos {p : ℕ} (hp : Nat.Prime p) : 0 < A239428.Sift.euler p
```

- `A239428.Sift.product_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.product_bound (Y : ℕ) (_hy : 1 ≤ Y) : Real.log ↑Y ^ 2 * ∏ p ∈ Y.primesLE, A239428.Sift.euler p ≤ 1
```

- `A239428.Sift.prime_log_bound` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.prime_log_bound (Y : ℕ) (hy : 1 ≤ Y) : ∑ p ∈ Y.primesLE, Real.log ↑p / ↑p ≤ 2 * Real.log ↑Y
```

- `A239428.Sift.prime_info` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.prime_info {K Y p : ℕ} : p ∈ A239428.Sift.primes K Y ↔ Nat.Prime p ∧ K < p ∧ p ≤ Y
```

- `A239428.Sift.v_bounds` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.v_bounds (T : Finset ℕ) {p : ℕ} (hp : 5 ≤ p) : 0 < A239428.Sift.v T p ∧ A239428.Sift.v T p ≤ 1
```

- `A239428.Sift.euler_local` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.euler_local (T : Finset ℕ) {p : ℕ} (hp : 9 ≤ p) :
  (if p ∈ T then 3 / 2 else 1) ≤ (1 + A239428.Sift.v T p) * A239428.Sift.euler p
```

- `A239428.Sift.euler_full` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.euler_full (K Y : ℕ) (T : Finset ℕ) (hk : 8 ≤ K) (hy : K ≤ Y) (ht : T ⊆ A239428.Sift.primes K Y) :
  ((3 / 2) ^ T.card * ∏ p ∈ K.primesLE, A239428.Sift.euler p) * Real.log ↑Y ^ 2 ≤
    ∏ p ∈ A239428.Sift.primes K Y, (1 + A239428.Sift.v T p)
```

- `A239428.Sift.weighted_sum` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.weighted_sum (T : ℕ → ℝ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < T p ∧ 5 ≤ p) :
  ∑ D ∈ P.powerset, A239428.Sift.mass T D * Real.log ↑(A239428.Sift.modulus D) =
    (∏ p ∈ P, (1 + T p)) * ∑ p ∈ P, T p / (1 + T p) * Real.log ↑p
```

- `A239428.Sift.log_cost` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.log_cost {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (_hy : K ≤ Y) (ht : T ⊆ A239428.Sift.primes K Y)
  (hm : A239428.Sift.modulus T ≤ Y) :
  ∑ p ∈ A239428.Sift.primes K Y, A239428.Sift.v T p / (1 + A239428.Sift.v T p) * Real.log ↑p ≤ 5 * Real.log ↑Y
```

- `A239428.Sift.retained` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.retained {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : T ⊆ A239428.Sift.primes K Y)
  (hm : A239428.Sift.modulus T ≤ Y) :
  ((3 / 2) ^ T.card * ∏ p ∈ K.primesLE, A239428.Sift.euler p) * Real.log ↑Y ^ 2 ≤
    2 * A239428.Sift.total (A239428.Sift.v T) (A239428.Sift.primes K Y) Y
```

- `A239428.Sift.modulus_pos` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.modulus_pos {U : Finset ℕ} (h : ∀ p ∈ U, Nat.Prime p) : 0 < A239428.Sift.modulus U
```

- `A239428.Sift.tensor_mod` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.tensor_mod (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hs : D ⊆ U) (x : ℕ) :
  A239428.Sift.tensor w D (x % A239428.Sift.modulus U) = A239428.Sift.tensor w D x
```

- `A239428.Sift.tensor_total` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.tensor_total (w : ℕ → ℕ → ℝ) {D : Finset ℕ} (hd : ∀ p ∈ D, Nat.Prime p) :
  ∑ x ∈ Finset.range (A239428.Sift.modulus D), A239428.Sift.tensor w D x = ∏ p ∈ D, ∑ i ∈ Finset.range p, w p i
```

- `A239428.Sift.partial_period` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.partial_period {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
  (hz : ∑ i ∈ Finset.range d, f i ≤ ↑d * a) (hs : ∀ (i : ℕ), f (d + i) = f i) (hf : ∀ (i : ℕ), f i ≤ 1) (n : ℕ) :
  ∑ i ∈ Finset.range n, f i ≤ ↑n * a + ↑d
```

- `A239428.Sift.Tests.prime` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.Tests.prime {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (self : A239428.Sift.Tests T P w) (p : ℕ) :
  p ∈ P → Nat.Prime p
```

- `A239428.Sift.Tests.pos` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.Tests.pos {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (self : A239428.Sift.Tests T P w) (p : ℕ) :
  p ∈ P → 0 < T p
```

- `A239428.Sift.Tests.bound` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.Tests.bound {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (self : A239428.Sift.Tests T P w) (p : ℕ) :
  p ∈ P → ∀ i < p, |w p i| ≤ 1
```

- `A239428.Sift.Tests.zero` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.Tests.zero {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (self : A239428.Sift.Tests T P w) (p : ℕ) :
  p ∈ P → ∑ i ∈ Finset.range p, w p i = 0
```

- `A239428.Sift.Tests.diag` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.Tests.diag {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (self : A239428.Sift.Tests T P w) (p : ℕ) :
  p ∈ P → ∑ i ∈ Finset.range p, w p i ^ 2 ≤ ↑p * T p
```

- `A239428.Sift.diag_mean` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.diag_mean {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) {D : Finset ℕ}
  (hd : D ⊆ P) :
  ∑ x ∈ Finset.range (A239428.Sift.modulus D), A239428.Sift.tensor w D x * A239428.Sift.tensor w D x ≤
    ↑(A239428.Sift.modulus D) * A239428.Sift.mass T D
```

- `A239428.Sift.restrict_eq` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.restrict_eq (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hd : D ⊆ U) (x : ℕ) :
  (∏ p ∈ U, if p ∈ D then w p (x % p) else 1) = A239428.Sift.tensor w D x
```

- `A239428.Sift.off_mean` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.off_mean {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) {D E : Finset ℕ}
  (hd : D ⊆ P) (he : E ⊆ P) (hne : D ≠ E) :
  ∑ x ∈ Finset.range (A239428.Sift.modulus (D ∪ E)), A239428.Sift.tensor w D x * A239428.Sift.tensor w E x = 0
```

- `A239428.Sift.tensor_le` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.tensor_le {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) {D : Finset ℕ}
  (hd : D ⊆ P) (x : ℕ) : |A239428.Sift.tensor w D x| ≤ 1
```

- `A239428.Sift.gram` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.gram {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) {D E : Finset ℕ} {Y : ℕ}
  (hd : D ∈ A239428.Sift.small P Y) (he : E ∈ A239428.Sift.small P Y) (X : ℕ) :
  ∑ x ∈ Finset.range X, A239428.Sift.tensor w D x * A239428.Sift.tensor w E x ≤
    (if D = E then ↑X * A239428.Sift.mass T D else 0) + ↑Y ^ 20
```

- `A239428.Sift.small_size` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.small_size {P : Finset ℕ} {Y : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : (A239428.Sift.small P Y).card ≤ Y ^ 10
```

- `A239428.Sift.second_moment` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.second_moment {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) (Y X : ℕ) :
  ∑ x ∈ Finset.range X, (∑ D ∈ A239428.Sift.small P Y, A239428.Sift.tensor w D x) ^ 2 ≤
    ↑X * A239428.Sift.total T P Y + ↑Y ^ 40
```

- `A239428.Sift.sieve_bound` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.sieve_bound {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ} (h : A239428.Sift.Tests T P w) {Y X : ℕ}
  (hy : 1 ≤ Y) (hx : Y ^ 40 ≤ X) {A : Finset ℕ} (ha : A ⊆ Finset.range X) (hs : ∀ x ∈ A, ∀ p ∈ P, w p (x % p) = T p) :
  ↑A.card * A239428.Sift.total T P Y ≤ 2 * ↑X
```

- `A239428.Sift.cost_aux` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.cost_aux {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hv : 0 < T p) (hlt : (A239428.Sift.support A p).card < p)
  (hh : T p * ↑(A239428.Sift.support A p).card ≤ ↑p - ↑(A239428.Sift.support A p).card) :
  (A239428.Sift.support A p).card < p ∧ 0 ≤ A239428.Sift.cost T A p ∧ A239428.Sift.cost T A p ≤ 1
```

- `A239428.Sift.test_zero` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.test_zero {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hp : (A239428.Sift.support A p).card < p) :
  ∑ i ∈ Finset.range p, A239428.Sift.test T A p i = 0
```

- `A239428.Sift.admissible_aux` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.admissible_aux {T : ℕ → ℝ} {A P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hv : ∀ p ∈ P, 0 < T p ∧ T p ≤ 1)
  (ha : ∀ p ∈ P, (A239428.Sift.support A p).card < p ∧ 0 ≤ A239428.Sift.cost T A p ∧ A239428.Sift.cost T A p ≤ 1) :
  A239428.Sift.Tests T P (A239428.Sift.test T A)
```

- `A239428.Sift.cost_bounds` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.cost_bounds {T A : Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
  (hh : if p ∈ T then 2 * (A239428.Sift.support A p).card ≤ p else (A239428.Sift.support A p).card + 2 ≤ p) :
  (A239428.Sift.support A p).card < p ∧
    0 ≤ A239428.Sift.cost (A239428.Sift.v T) A p ∧ A239428.Sift.cost (A239428.Sift.v T) A p ≤ 1
```

- `A239428.Sift.admissible` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.admissible {T A : Finset ℕ} {K Y : ℕ} (hk : 8 ≤ K)
  (ha :
    ∀ p ∈ A239428.Sift.primes K Y,
      if p ∈ T then 2 * (A239428.Sift.support A p).card ≤ p else (A239428.Sift.support A p).card + 2 ≤ p) :
  A239428.Sift.Tests (A239428.Sift.v T) (A239428.Sift.primes K Y) (A239428.Sift.test (A239428.Sift.v T) A)
```

- `A239428.Sift.bound` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.bound {T A : Finset ℕ} {K Y X : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : T ⊆ A239428.Sift.primes K Y)
  (hm : A239428.Sift.modulus T ≤ Y) (hx : Y ^ 40 ≤ X) (hs : A ⊆ Finset.range X)
  (ha :
    ∀ p ∈ A239428.Sift.primes K Y,
      if p ∈ T then 2 * (A239428.Sift.support A p).card ≤ p else (A239428.Sift.support A p).card + 2 ≤ p) :
  ↑A.card * (A239428.Sift.gain K T * Real.log ↑Y ^ 2) ≤ 4 * ↑X
```

- `A239428.Sift.no_root` · line 619 · verified · axioms `Quot.sound`, `propext`

```lean
A239428.Sift.no_root {p x : ℕ} (hp : Nat.Prime p) (h₁ : 2 < p) (h₂ : p < x) (hx : Nat.Prime (2 * x - 1)) :
  x % p ≠ (p + 1) / 2
```

- `A239428.Sift.support_two` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.support_two {A : Finset ℕ} {p a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b)
  (h : ∀ x ∈ A, x % p ≠ a ∧ x % p ≠ b) : (A239428.Sift.support A p).card + 2 ≤ p
```

- `A239428.Sift.two_roots` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.two_roots {A : Finset ℕ} {j p : ℕ} {b : Bool} (hp : Nat.Prime p) (hj : 0 < j) (hl : 2 * j + 5 < p)
  (ha : ∀ x ∈ A, p < x ∧ Nat.Prime (2 * x - 1) ∧ A239428.Sift.gateAt j b x) : (A239428.Sift.support A p).card + 2 ≤ p
```

- `A239428.Sift.enter_bound` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.enter_bound (N : ℕ) :
  (OMA.S_oeis_a239428.intervalCount (2 * N)).primeCounting ≤
    (OMA.S_oeis_a239428.intervalCount N).primeCounting + (A239428.Sift.enters N).card
```

- `A239428.Sift.enter_many` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.enter_many : ∀ᶠ (N : ℕ) in Filter.atTop, ↑N / 2 ≤ ↑(A239428.Sift.enters N).card * Real.log ↑N ^ 2
```

- `A239428.Sift.enter_info` · line 703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.enter_info {N x : ℕ} (_hN : 1 ≤ N) (hx : x ∈ A239428.Sift.enters N) :
  N < x ∧ x ≤ 2 * N ∧ Nat.Prime (OMA.S_oeis_a239428.intervalCount x) ∧ Nat.Prime (2 * x - 1)
```

- `A239428.Sift.thin_cost` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Sift.thin_cost {q N L : ℕ} (hq : 0 < q) :
  {x ∈ A239428.good N (3 * N) | x % q ∉ A239428.Sift.rich N L q}.card ≤ q * L
```

12 more declarations are in [`General.lean`](lean/General.lean).

### [`J1.lean`](lean/J1.lean)

**verified (not standalone, imports `Final3.lean`).**

- `A239428.Center.q_nonneg` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.q_nonneg (x : ℕ) : 0 ≤ A239428.Center.q x
```

- `A239428.Center.q_bound` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.q_bound (x : ℕ) : A239428.Center.q x ≤ 1
```

- `A239428.Center.P_nonneg` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.P_nonneg (t : ℕ) : 0 ≤ A239428.Center.P t
```

- `A239428.Center.P_mono` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.P_mono : Monotone A239428.Center.P
```

- `A239428.Center.P_bound` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.P_bound (t : ℕ) : A239428.Center.P t ≤ A239428.Center.R t
```

- `A239428.Center.C_eq` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.C_eq (t : ℕ) :
  A239428.Center.C t = ∑ x ∈ Finset.range (t + 1), A239428.Center.q x * A239428.Center.q (t - x)
```

- `A239428.Center.expand` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.expand (b : ℝ) (t : ℕ) : A239428.Center.C t = A239428.Center.base b t + A239428.Center.corr b t
```

### [`J10.lean`](lean/J10.lean)

**verified (not standalone, imports `J9.lean`).**

- `A239428.Center.lag_P` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.lag_P (n k : ℕ) : A239428.Center.atLag A239428.Center.P n k = A239428.Center.pre (n + 1 - k)
```

- `A239428.Center.lag_base` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.lag_base (n k : ℕ) (b : ℝ) :
  A239428.Center.atLag (A239428.Center.base b) n k = 2 * b * A239428.Center.pre (n + 1 - k) - b ^ 2 * ↑(n + 1 - k)
```

- `A239428.Center.Lower.prefix` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.prefix {n x y : ℕ} {b ε : ℝ} (h : A239428.Center.Lower n ε) (hb : 0 ≤ b)
  (hu : A239428.Center.β n b ≤ 2) (hxy : x ≤ y) (hy : y ≤ n + 1) :
  (2 * b * A239428.Center.pre x - b ^ 2 * ↑x - (2 * b * A239428.Center.pre y - b ^ 2 * ↑y)) * Real.log ↑n ^ 4 ≤
    4 * ε * ↑n
```

- `A239428.Center.Lower.single` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.single {n : ℕ} {b ε : ℝ} (h : A239428.Center.Lower n ε) (hb : 0 ≤ b)
  (hu : A239428.Center.β n b ≤ 2) (i : ℕ) :
  A239428.Center.diff (A239428.Center.base b) n i * Real.log ↑n ^ 4 ≤ 2 * ε * ↑n
```

### [`J100.lean`](lean/J100.lean)

**verified (not standalone, imports `J99.lean`).**

- `A239428.Thin.Setup.dropped` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.Setup.dropped {k Y H N v Z : ℕ} {A : Finset ℕ} (h : A239428.Thin.Setup N H Y k Z)
  (g : A239428.Moment.Gate A N Z v) (hv : v ≤ 3 * k ^ 3) :
  (A239428.Thin.losers A (A239428.Thin.blocked Y) (A239428.Thin.allowance H k)).card * H * k ^ 5 ≤ 2 ^ 100 * N
```

### [`J101.lean`](lean/J101.lean)

**verified (not standalone, imports `J100.lean`).**

- `A239428.Thin.colors_card` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.colors_card (k : ℕ) : (A239428.Thin.colors k).card = 2 * k ^ 3
```

- `A239428.Thin.Setup.layer_gate` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.Setup.layer_gate {k Y H N Z : ℕ} (h : A239428.Thin.Setup N H Y k Z) {i : ℕ × Bool}
  (hi : i ∈ A239428.Thin.colors k) :
  A239428.Moment.Gate (A239428.Thin.layer N i) N Z (A239428.Moment.offset i.1 i.2) ∧
    A239428.Moment.offset i.1 i.2 ≤ 3 * k ^ 3
```

- `A239428.Thin.Setup.waste_cost` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.Setup.waste_cost {k Y H N Z : ℕ} (h : A239428.Thin.Setup N H Y k Z) :
  2 ^ 130 * (A239428.Thin.waste N H Y k).card * H ≤ N
```

### [`J102.lean`](lean/J102.lean)

**verified (not standalone, imports `J101.lean`).**

- `A239428.Thin.split_grid` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.split_grid {H N : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (Y k : ℕ) :
  (A239428.Partial.cells N H 0).card ≤
    (A239428.Thin.tall f N H k).card + (A239428.Thin.waste N H Y k).card + (A239428.Thin.kept f N H Y k).card
```

- `A239428.Thin.piece_sub` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.piece_sub {k H N J q : ℕ} {f : ℕ → ℕ} : A239428.Thin.piece f N H J k q ⊆ A239428.Asymmetric.batch N H J q
```

- `A239428.Thin.piece_sum` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.piece_sum {H N J : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (hn : 0 < N) (hj : 0 < J)
  (hh : 0 < H) (k : ℕ) :
  (A239428.Thin.kept f N H (J * H) k).card =
    ∑ q ∈ A239428.Asymmetric.groups N (J * H), (A239428.Thin.piece f N H J k q).card
```

- `A239428.Thin.pieces` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.pieces (f : ℕ → ℕ) (N H J k q : ℕ) :
  (A239428.Thin.piece f N H J k q).card ≤ ∑ i ∈ A239428.Thin.colors k, (A239428.Thin.mono f N H J k q i).card
```

### [`J103.lean`](lean/J103.lean)

**verified (not standalone, imports `J102.lean`).**

- `A239428.Thin.mono_sub` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.mono_sub {k H N J q : ℕ} {f : ℕ → ℕ} {i : ℕ × Bool} :
  A239428.Thin.mono f N H J k q i ⊆ A239428.Asymmetric.batch N H J q
```

- `A239428.Thin.translated_sub` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.translated_sub {k H N J q : ℕ} {f : ℕ → ℕ} {i : ℕ × Bool} :
  A239428.Thin.translated f N H J k q i ⊆ A239428.Asymmetric.values f N H J q
```

- `A239428.Thin.translated_card` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.translated_card {k H N J q : ℕ} {f : ℕ → ℕ} {i : ℕ × Bool} (hf : A239428.Partial.Select f H N)
  (hj : 0 < J) : (A239428.Thin.translated f N H J k q i).card = (A239428.Thin.mono f N H J k q i).card
```

- `A239428.Thin.translated_info` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.translated_info {k x H N J q : ℕ} {f : ℕ → ℕ} {i : ℕ × Bool} (hf : A239428.Partial.Select f H N)
  (hj : 0 < J) (hi : i ∈ A239428.Thin.colors k) (hx : x ∈ A239428.Thin.translated f N H J k q i) :
  q * (J * H) + x ∈ A239428.Thin.layer N i ∧
    (A239428.Thin.neighbors (A239428.Thin.layer N i) (A239428.Thin.blocked (J * H)) (q * (J * H) + x)).card ≤
      A239428.Thin.allowance H k
```

- `A239428.Thin.translated_sparse` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.translated_sparse {k H N J q : ℕ} {f : ℕ → ℕ} {i : ℕ × Bool} (hf : A239428.Partial.Select f H N)
  (hj : 0 < J) (hi : i ∈ A239428.Thin.colors k) :
  A239428.Thin.sparse (A239428.Thin.translated f N H J k q i) (A239428.Thin.blocked (J * H))
    (A239428.Thin.allowance H k)
```

### [`J104.lean`](lean/J104.lean)

**verified (not standalone, imports `J103.lean`).**

- `A239428.Thin.Setup.afford` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.Setup.afford {k Y H N M Z : ℕ} (h : A239428.Thin.Setup N H Y k Z) (hm : M ≤ k) :
  2 ^ 130 * A239428.Thin.expense Y H k M * H ≤ Y
```

- `A239428.Thin.local_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.local_bound {k H N J Z : ℕ} {f : ℕ → ℕ} (h : A239428.Thin.Setup N H (J * H) k Z)
  (he : J * H ≤ 8 * A239428.Triple.order (J * H) ^ 2 * (A239428.Sift.enters (J * H)).card)
  (hf : A239428.Partial.Select f H N) (q M : ℕ) :
  (A239428.Thin.piece f N H J k q).card * H ≤
    A239428.Thin.expense (J * H) H k M * H +
      A239428.Thin.factor (J * H) * (A239428.Asymmetric.hits (J * H) (q * (J * H)) M).card
```

### [`J105.lean`](lean/J105.lean)

**verified (not standalone, imports `J104.lean`).**

- `A239428.Thin.cost_kept` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.cost_kept {k X H N M J Z : ℕ} {f : ℕ → ℕ} (h : A239428.Thin.Setup N H (J * H) k Z)
  (he : J * H ≤ 8 * A239428.Triple.order (J * H) ^ 2 * (A239428.Sift.enters (J * H)).card)
  (hf : A239428.Partial.Select f H N) (hm : M ≤ k) (hn : X ≤ N) (hx : 2 * N + 3 * (J * H) ≤ 3 * X) :
  2 ^ 130 * (A239428.Thin.kept f N H (J * H) k).card * H ≤
    3 * N + 2 ^ 132 * A239428.Thin.factor (J * H) * (A239428.Partial.goodTotals X M).card
```

- `A239428.Thin.cases_grid` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.cases_grid {k X H N M J Z : ℕ} {f : ℕ → ℕ} (h : A239428.Thin.Setup N H (J * H) k Z)
  (he : J * H ≤ 8 * A239428.Triple.order (J * H) ^ 2 * (A239428.Sift.enters (J * H)).card)
  (hf : A239428.Partial.Select f H N) (hm : M ≤ k) (hn : X ≤ N) (hx : 2 * N + 3 * (J * H) ≤ 3 * X)
  (hc : 2 * N ≤ 2 ^ 124 * (H * (A239428.Partial.cells N H 0).card)) :
  X ≤ 2 ^ 132 * A239428.Thin.factor (J * H) * (A239428.Partial.goodTotals X M).card ∨
    N ≤ 2 ^ 124 * H * (A239428.Thin.tall f N H k).card
```

### [`J106.lean`](lean/J106.lean)

**verified (not standalone, imports `J105.lean`).**

- `A239428.Thin.count_windows` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.count_windows {X H N R : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (hn : 0 < N) (hx : N ≤ X)
  (hr : R ≤ X) :
  (A239428.Partial.cells N H 0).card * R ≤ ∑ t ∈ Finset.Ioc 0 (3 * X), (A239428.Thin.covered f N H R t).card
```

- `A239428.Thin.covered_cap` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.covered_cap {H N R : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (hr : H ≤ R) (t : ℕ) :
  (A239428.Thin.covered f N H R t).card * H ≤ 3 * R
```

### [`J107.lean`](lean/J107.lean)

**verified (not standalone, imports `J106.lean`).**

- `A239428.Thin.score_mass` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.score_mass {X H N M R : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (hn : 0 < N) (hx : N ≤ X)
  (hr : R ≤ X) (hw : H ≤ R) (hu : 0 < R) (hm : 2 ^ 130 * M * H ≤ R)
  (hc : X ≤ 2 ^ 124 * (H * (A239428.Partial.cells N H 0).card)) : X ≤ 2 ^ 127 * (A239428.Thin.scores f N H R X M).card
```

- `A239428.Thin.lift_window` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.lift_window {x X H N R : ℕ} {f : ℕ → ℕ} (hf : A239428.Partial.Select f H N) (hn : 0 < N) (hx : 2 * N ≤ X)
  (hx' : 0 < X) (ha : x ∈ A239428.Frequency.long X R) (t : ℕ) :
  (A239428.Thin.covered f N H R t).card ≤ OMA.S_oeis_a239428.a (x + t)
```

- `A239428.Thin.push_scores` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.push_scores {k n X H N M : ℕ} {f g : ℕ → ℕ} {W : ℕ} (hf : A239428.Partial.Select f W n)
  (hg : A239428.Partial.Select g H N) (hn : 0 < n) (hu : 2 * n ≤ N) (hx : X ≤ N) (hv : 2 * N + 3 * H ≤ 3 * X)
  (hh : 0 < H) :
  (A239428.Thin.tall g N H k).card * (A239428.Thin.scores f n W (k ^ 3) H M).card ≤
    (A239428.Partial.goodTotals X M).card * 5
```

### [`J108.lean`](lean/J108.lean)

**verified (not standalone, imports `J107.lean`).**

- `A239428.Thin.inner_grid` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.inner_grid :
  ∀ᶠ (H : ℕ) in Filter.atTop,
    ∀ (k : ℕ),
      k ^ 20 ≤ H →
        2 ^ 220 ≤ k →
          A239428.Triple.order H ≤ k →
            ∀ (M : ℕ),
              2 ^ 130 * M ≤ k →
                ∃ n,
                  0 < n ∧
                    n ≤ H ∧
                      ∃ f,
                        A239428.Partial.Select f (k ^ 2) n ∧
                          H ≤ 2 ^ 127 * (A239428.Thin.scores f n (k ^ 2) (k ^ 3) H M).card
```

- `A239428.Thin.two_scales` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.two_scales {k X H N M J Z : ℕ} (h : A239428.Thin.Setup N H (J * H) k Z)
  (he : J * H ≤ 8 * A239428.Triple.order (J * H) ^ 2 * (A239428.Sift.enters (J * H)).card) (hm : 2 ^ 130 * M ≤ k)
  (hn : X ≤ N) (hx : 2 * N + 3 * (J * H) ≤ 3 * X) (hc : 2 * N ≤ 2 ^ 124 * (H * (A239428.Partial.cells N H 0).card))
  (hi :
    ∃ n,
      0 < n ∧
        n ≤ H ∧
          ∃ f, A239428.Partial.Select f (k ^ 2) n ∧ H ≤ 2 ^ 127 * (A239428.Thin.scores f n (k ^ 2) (k ^ 3) H M).card) :
  X ≤ 2 ^ 254 * A239428.Thin.factor (J * H) * (A239428.Partial.goodTotals X M).card
```

### [`J109.lean`](lean/J109.lean)

**verified (not standalone, imports `J108.lean`).**

- `A239428.Thin.fourth_rank` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.fourth_rank (H : ℕ) : A239428.Triple.order (H ^ 4) ≤ A239428.Translates.rank H * 4
```

- `A239428.Thin.plenty` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.plenty : ∀ᶠ (H : ℕ) in Filter.atTop, A239428.Triple.order (H ^ 4) ^ 20 ≤ H
```

- `A239428.Thin.width_tends` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.width_tends : Filter.Tendsto A239428.Thin.width Filter.atTop Filter.atTop
```

- `A239428.Thin.segment_tends` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.segment_tends : Filter.Tendsto A239428.Thin.segment Filter.atTop Filter.atTop
```

- `A239428.Thin.slack` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.slack :
  ∀ᶠ (X : ℕ) in Filter.atTop,
    5 * A239428.Thin.segment X ≤ X ∧ 4 * A239428.Thin.segment X ≤ 2 ^ (A239428.Triple.order X / 160)
```

### [`J11.lean`](lean/J11.lean)

**verified (not standalone, imports `J10.lean`).**

- `A239428.Center.Lower.max_single` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.max_single {n : ℕ} {b ε : ℝ} (h : A239428.Center.Lower n ε) (hb : 0 ≤ b)
  (hu : A239428.Center.β n b ≤ 2) (i : ℕ) :
  max (A239428.Center.diff (A239428.Center.base b) n i) 0 * Real.log ↑n ^ 4 ≤ 2 * ε * ↑n
```

- `A239428.Center.Lower.sum_tail` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.sum_tail {n : ℕ} {b ε : ℝ} (h : A239428.Center.Lower n ε) (hb : 0 ≤ b)
  (hu : A239428.Center.β n b ≤ 2) (i j : ℕ) :
  A239428.Center.rise (A239428.Center.base b) n (i + j) * Real.log ↑n ^ 4 ≤
    A239428.Center.rise (A239428.Center.base b) n i * Real.log ↑n ^ 4 + ↑j * (2 * ε * ↑n)
```

- `A239428.Center.scaled_short` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.scaled_short {n i : ℕ} {b : ℝ} (hb : 0 ≤ b) (hu : A239428.Center.β n b ≤ 2) (hi : 2 ^ i ≤ n + 1) :
  A239428.Center.rise (A239428.Center.base b) n i * Real.log ↑n ^ 4 ≤ 2 * 2 ^ i
```

- `A239428.Center.Lower.two_parts` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.two_parts {n j : ℕ} {b ε : ℝ} (h : A239428.Center.Lower n ε) (hb : 0 ≤ b)
  (hu : A239428.Center.β n b ≤ 2) (hl : 1 ≤ j) (hj : j ≤ A239428.Triple.order n + 1) (hn : n ≠ 0) :
  A239428.Center.rise (A239428.Center.base b) n (A239428.Triple.order n + 1) * Real.log ↑n ^ 4 ≤
    (4 / 2 ^ j + 2 * ↑j * ε) * ↑n
```

### [`J110.lean`](lean/J110.lean)

**verified (not standalone, imports `J109.lean`).**

- `A239428.Thin.size_bound` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.size_bound {X : ℕ} (h : 3200 ≤ A239428.Triple.order X) :
  ↑(A239428.Thin.width X) ≤ (1000 * Real.log ↑(2 ^ (A239428.Triple.order X / 160))) ^ 2
```

### [`J111.lean`](lean/J111.lean)

**verified (not standalone, imports `J110.lean`).**

- `A239428.Thin.optimal` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.optimal :
  ∀ᶠ (X : ℕ) in Filter.atTop,
    ∀ (M : ℕ),
      2 ^ 130 * M ≤ A239428.Triple.order (A239428.Thin.segment X) →
        X ≤ 2 ^ 254 * A239428.Thin.factor (A239428.Thin.segment X) * (A239428.Partial.goodTotals X M).card
```

### [`J112.lean`](lean/J112.lean)

**verified (not standalone, imports `J111.lean`).**

- `A239428.Thin.rank_sixteen` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.rank_sixteen {i : ℕ} (hi : 0 < i) : A239428.Translates.rank (16 * i) ≤ 5 * A239428.Translates.rank i
```

- `A239428.Thin.small_step` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.small_step (j : ℕ) :
  A239428.Triple.order (A239428.Thin.segment (A239428.Harmonic.step j)) ≤ 16 * A239428.Translates.rank j
```

- `A239428.Thin.step_factor` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.step_factor (j : ℕ) :
  A239428.Thin.factor (A239428.Thin.segment (A239428.Harmonic.step j)) ≤ 2 ^ 52 * A239428.Thin.weight j
```

### [`J113.lean`](lean/J113.lean)

**verified (not standalone, imports `J112.lean`).**

- `A239428.Thin.cut_tends` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.cut_tends : Filter.Tendsto A239428.Thin.cut Filter.atTop Filter.atTop
```

- `A239428.Thin.abundant` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.abundant :
  ∀ᶠ (j : ℕ) in Filter.atTop, A239428.Harmonic.step j ≤ 2 ^ 306 * A239428.Thin.weight j * (A239428.Thin.zone j).card
```

- `A239428.Thin.zone_basic` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.zone_basic {t j : ℕ} (hj : 0 < j) (ht : t ∈ A239428.Thin.zone j) :
  0 < t ∧
    t * A239428.Translates.rank t ≤ 15 * A239428.Harmonic.step j * j ∧
      2 * A239428.Triple.order (A239428.Triple.order t) ≤
        A239428.Triple.order (A239428.Thin.segment (A239428.Harmonic.step j))
```

### [`J114.lean`](lean/J114.lean)

**verified (not standalone, imports `J113.lean`).**

- `A239428.Thin.apart` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.apart {x j i : ℕ} (h : i < j) (hx : x ∈ A239428.Thin.zone i) (hy : x ∈ A239428.Thin.zone j) : False
```

- `A239428.Thin.sum_zones` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.sum_zones {f : ℕ → ℝ} (hf : ∀ (i : ℕ), 0 ≤ f i) (hs : Summable f) :
  Summable fun i => ∑ x ∈ A239428.Thin.zone i, f x
```

### [`J115.lean`](lean/J115.lean)

**verified (not standalone, imports `J114.lean`).**

- `A239428.Thin.zone_lower` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.zone_lower (M : ℕ) :
  ∀ᶠ (j : ℕ) in Filter.atTop,
    ↑(A239428.Thin.zone j).card ≤
      15 * ↑(A239428.Harmonic.step j) * ↑j * ∑ t ∈ A239428.Thin.zone j, A239428.Thin.mass M t
```

### [`J116.lean`](lean/J116.lean)

**verified (not standalone, imports `J115.lean`).**

- `A239428.Thin.third` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.third : ¬Summable fun j => 1 / (↑j * ↑(A239428.Thin.weight j))
```

### [`J117.lean`](lean/J117.lean)

**verified (not standalone, imports `J116.lean`).**

- `A239428.Thin.divergence` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Thin.divergence (M : ℕ) :
  ¬Summable fun t =>
      if
          M ≤ OMA.S_oeis_a239428.a t ∧
            A239428.Triple.order (A239428.Triple.order t) ≤ 2 ^ 130 * OMA.S_oeis_a239428.a t then
        1 / (↑t * ↑(A239428.Translates.rank t))
      else 0
```

### [`J118.lean`](lean/J118.lean)

**verified (not standalone, imports `J117.lean`).**

- `A239428.Local.size_mono` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.size_mono : Monotone A239428.Local.size
```

- `A239428.Local.rest_mono` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.rest_mono (j : ℕ) : Monotone (A239428.Local.rest j)
```

- `A239428.Local.obtain_pack` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.obtain_pack {n : ℕ} (hn : 53 ≤ n) (j : ℕ) :
  ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ A239428.Local.rest j n ∧ A239428.Cyclic.Pack (j * A239428.Spread.cost) (n - m)
```

- `A239428.Local.shorten` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.shorten {b x n j H : ℕ} (hx : x + 53 ≤ n) (hh : A239428.Local.rest j n ≤ H)
  (h : ∀ i ≤ H, A239428.Basis.defect (x + 53 + i) ≤ b) : A239428.Basis.defect n ≤ j * A239428.Spread.cost + b
```

### [`J119.lean`](lean/J119.lean)

**verified (not standalone, imports `J118.lean`).**

- `A239428.Local.shift` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.shift {b x n j H : ℕ} (hx : x + 53 ≤ n) (hh : A239428.Local.rest j n ≤ H)
  (h : ∀ i ≤ H, A239428.Cyclic.Pack b (x + i)) : A239428.Basis.defect n ≤ j * A239428.Spread.cost + b
```

- `A239428.Local.runs` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.runs {x n j H : ℕ} (hx : x + 53 ≤ n) (hh : A239428.Local.rest j n ≤ H)
  (h : ∀ i ≤ H, Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + i))) :
  A239428.Basis.defect n ≤ j * A239428.Spread.cost + 1
```

- `A239428.Local.short_all` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.short_all {n j H N : ℕ} (hn : 0 < N) (hx : 2 * N + 53 ≤ n) (hh : A239428.Local.rest j n ≤ H)
  (hd : j * A239428.Spread.cost + 1 < A239428.Basis.defect n) : A239428.Sift.enters N ⊆ A239428.Frequency.short N H
```

- `A239428.Local.coeff_pos` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.coeff_pos {H : ℕ} (hp : 0 < H) : 0 < A239428.Local.coeff H
```

### [`J12.lean`](lean/J12.lean)

**verified (not standalone, imports `J11.lean`).**

- `A239428.Center.small_base` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.small_base {ε : ℝ} (he : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (b : ℝ),
      0 ≤ b →
        A239428.Center.β n b ≤ 2 →
          A239428.Center.rise (A239428.Center.base b) n (A239428.Triple.order n + 1) * Real.log ↑n ^ 4 ≤ ε * ↑n
```

- `A239428.Center.base_limit` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.base_limit {b : ℕ → ℝ} (hb : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ b n ∧ A239428.Center.β n (b n) ≤ 2) :
  Filter.Tendsto
    (fun n => A239428.Center.rise (A239428.Center.base (b n)) n (A239428.Triple.order n + 1) * Real.log ↑n ^ 4 / ↑n)
    Filter.atTop (nhds 0)
```

### [`J120.lean`](lean/J120.lean)

**verified (not standalone, imports `J119.lean`).**

- `A239428.Local.uniform_gate` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.uniform_gate {H N : ℕ} (hh : A239428.Sift.enters N ⊆ A239428.Frequency.short N H) (hH : 0 < H)
  (hk : 1600 ≤ A239428.Triple.order N) (hy : 2 * H + 8 ≤ A239428.Triple.depth (A239428.Triple.order N))
  (hm : N ≤ 8 * A239428.Triple.order N ^ 2 * (A239428.Sift.enters N).card) :
  ∃ A ⊆ A239428.good N (2 * N),
    (∀ q ∈ A239428.Sift.primes (2 * H + 8) (A239428.Triple.depth (A239428.Triple.order N)),
        (A239428.Sift.support A q).card + 2 ≤ q) ∧
      A239428.Local.coeff H * ↑N ≤ ↑A.card * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 2
```

### [`J121.lean`](lean/J121.lean)

**verified (not standalone, imports `J120.lean`).**

- `A239428.Local.exists_valid` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.exists_valid : ∃ C, A239428.Local.Valid C
```

- `A239428.Local.lower` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.lower {H : ℕ} (hH : 0 < H) : A239428.Sift.factor 8 ≤ 2 ^ 18 * ↑H ^ 2 * A239428.Sift.factor (2 * H + 8)
```

- `A239428.Local.limit_large` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.limit_large {H C : ℕ} (h : A239428.Local.Valid C) (hH : 0 < H) : 2 * H + 8 ≤ A239428.Local.limit C H
```

- `A239428.Local.sufficient` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.sufficient {H C : ℕ} (h : A239428.Local.Valid C) (hH : 0 < H) :
  2048 ≤ ↑(A239428.Local.limit C H) * (A239428.Local.coeff H * A239428.Sift.factor (2 * H + 8))
```

### [`J122.lean`](lean/J122.lean)

**verified (not standalone, imports `J121.lean`).**

- `A239428.Local.remove_coeff` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.remove_coeff {H C : ℕ} (h : A239428.Local.Valid C) (hp : 0 < H) :
  A239428.Sift.factor 8 ^ 2 ≤
    A239428.Local.penalty C H * (A239428.Local.coeff H ^ 2 * A239428.Sift.factor (A239428.Local.limit C H) ^ 2 / 96)
```

- `A239428.Local.apply_density` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.apply_density {H N C M : ℕ} (h : A239428.Local.Valid C) (hp : 0 < H) (hk : 1600 ≤ A239428.Triple.order N)
  (hy : A239428.Local.limit C H ≤ A239428.Triple.depth (A239428.Triple.order N))
  (he : N ≤ 8 * A239428.Triple.order N ^ 2 * (A239428.Sift.enters N).card)
  (hs : A239428.Sift.enters N ⊆ A239428.Frequency.short N H)
  (hm : 2 ^ 49 * ↑M * ↑H ^ 2 * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 4 ≤ ↑N) :
  A239428.Sift.factor 8 ^ 2 * ↑N ≤ A239428.Local.penalty C H * ↑(A239428.Sift.high N M).card
```

### [`J123.lean`](lean/J123.lean)

**verified (not standalone, imports `J122.lean`).**

- `A239428.Local.alternatives` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.alternatives :
  ∃ C,
    10 ≤ C ∧
      ∀ᶠ (N : ℕ) in Filter.atTop,
        ∀ (n j H M : ℕ),
          2 * N + 53 ≤ n →
            0 < H →
              A239428.Local.rest j n ≤ H →
                A239428.Local.limit C H ≤ A239428.Triple.depth (A239428.Triple.order N) →
                  2 ^ 49 * ↑M * ↑H ^ 2 * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 4 ≤ ↑N →
                    A239428.Basis.defect n ≤ j * A239428.Spread.cost + 1 ∨
                      A239428.Sift.factor 8 ^ 2 * ↑N ≤ A239428.Local.penalty C H * ↑(A239428.Sift.high N M).card
```

- `A239428.Local.nearby` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.nearby {H N C M : ℕ} (h : A239428.Local.Valid C) (hp : 0 < H) (hk : 1600 ≤ A239428.Triple.order N)
  (hy : A239428.Local.limit C H ≤ A239428.Triple.depth (A239428.Triple.order N))
  (he : N ≤ 8 * A239428.Triple.order N ^ 2 * (A239428.Sift.enters N).card)
  (hm : 2 ^ 49 * ↑M * ↑H ^ 2 * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 4 ≤ ↑N)
  (hf : A239428.Local.penalty C H * ↑(A239428.Sift.high N M).card < A239428.Sift.factor 8 ^ 2 * ↑N) :
  ∃ x ∈ A239428.Sift.enters N, ∀ i ≤ H, Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + i))
```

### [`J124.lean`](lean/J124.lean)

**verified (not standalone, imports `J123.lean`).**

- `A239428.Local.short_gate` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.short_gate {H N : ℕ} (hH : 0 < H) (hk : 1600 ≤ A239428.Triple.order N)
  (hm : N ≤ 16 * A239428.Triple.order N ^ 2 * (A239428.Frequency.short N H).card) :
  ∃ A ⊆ A239428.good N (2 * N),
    (∀ q ∈ A239428.Sift.primes (2 * H + 8) (A239428.Triple.depth (A239428.Triple.order N)),
        (A239428.Sift.support A q).card + 2 ≤ q) ∧
      A239428.Local.coeff H * ↑N ≤ ↑A.card * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 2
```

### [`J125.lean`](lean/J125.lean)

**verified (not standalone, imports `J124.lean`).**

- `A239428.Local.dense_short` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.dense_short {H N C M : ℕ} (h : A239428.Local.Valid C) (hp : 0 < H) (hk : 1600 ≤ A239428.Triple.order N)
  (hy : A239428.Local.limit C H ≤ A239428.Triple.depth (A239428.Triple.order N))
  (hs : N ≤ 16 * A239428.Triple.order N ^ 2 * (A239428.Frequency.short N H).card)
  (hm : 2 ^ 49 * ↑M * ↑H ^ 2 * Real.log ↑(A239428.Triple.depth (A239428.Triple.order N)) ^ 4 ≤ ↑N) :
  A239428.Sift.factor 8 ^ 2 * ↑N ≤ A239428.Local.penalty C H * ↑(A239428.Sift.high N M).card
```

- `A239428.Local.many_long` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.many_long {H N : ℕ} (he : N ≤ 8 * A239428.Triple.order N ^ 2 * (A239428.Sift.enters N).card)
  (ht : ¬N ≤ 16 * A239428.Triple.order N ^ 2 * (A239428.Frequency.short N H).card) :
  N ≤ 16 * A239428.Triple.order N ^ 2 * (A239428.Frequency.long N H).card
```

### [`J126.lean`](lean/J126.lean)

**verified (not standalone, imports `J125.lean`).**

- `A239428.Local.no_gain` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.no_gain {p q : ℕ} (h : ¬Nat.Prime p) (hl : p ≤ q + 1) : p.primeCounting ≤ q.primeCounting
```

- `A239428.Local.flat` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.flat {k : ℕ} (hk : 0 < k) (h : ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount k))
  (h' : ¬Nat.Prime (OMA.S_oeis_a239428.intervalCount (k + 1))) :
  (OMA.S_oeis_a239428.intervalCount k).primeCounting = (OMA.S_oeis_a239428.intervalCount (k + 1)).primeCounting
```

- `A239428.Local.flat_gap` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.flat_gap {x n H : ℕ} (hx : x + H < n) (hg : A239428.Local.gap n x H) (i : ℕ) :
  i ≤ H →
    (OMA.S_oeis_a239428.intervalCount (n - (x + i))).primeCounting =
      (OMA.S_oeis_a239428.intervalCount (n - x)).primeCounting
```

### [`J127.lean`](lean/J127.lean)

**verified (not standalone, imports `J126.lean`).**

- `A239428.Local.zero_iff` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.zero_iff {x n H : ℕ} : A239428.Local.weight n x H = 0 ↔ A239428.Local.gap n x H
```

- `A239428.Local.reflected_mass` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.reflected_mass {n H N : ℕ} (hn : 0 < N) (hx : 4 * N + 2 * H ≤ n) :
  ∑ x ∈ A239428.Frequency.long N H, A239428.Local.weight n x H ≤ OMA.S_oeis_a239428.a n
```

### [`J128.lean`](lean/J128.lean)

**verified (not standalone, imports `J127.lean`).**

- `A239428.Local.back_step` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.back_step {x n j : ℕ} (hx : x + (j + 1) < n) :
  A239428.Local.back n x j ≤ A239428.Local.back n x (j + 1) + 1 ∧
    A239428.Local.back n x (j + 1) ≤ A239428.Local.back n x j + 1
```

- `A239428.Local.back_cross` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.back_cross {x n j p H i : ℕ} (hx : x + H < n) (hi : i ≤ H) (hj : j ≤ H)
  (hl : A239428.Local.back n x j < p) (hu : p ≤ A239428.Local.back n x i) : ∃ r ≤ H, A239428.Local.back n x r = p
```

- `A239428.Local.back_le` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.back_le {x n j H i : ℕ} (hx : x + H < n) (hi : i ≤ H) (hj : j ≤ H) :
  A239428.Local.level n x i ≤ A239428.Local.level n x j + A239428.Local.weight n x H
```

### [`J129.lean`](lean/J129.lean)

**verified (not standalone, imports `J128.lean`).**

- `A239428.Local.osc_le` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.osc_le {x n H : ℕ} (hx : x + H < n) : A239428.Local.oscillation n x H ≤ A239428.Local.weight n x H
```

- `A239428.Local.osc_bound` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.osc_bound {x n j H i : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
  A239428.Local.level n x i - A239428.Local.level n x j ≤ A239428.Local.oscillation n x H
```

- `A239428.Local.variation` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.variation {n H N : ℕ} (hn : 0 < N) (hx : 4 * N + 2 * H ≤ n) :
  ∑ x ∈ A239428.Frequency.long N H, A239428.Local.oscillation n x H ≤ OMA.S_oeis_a239428.a n
```

- `A239428.Local.dry_large` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.dry_large {n H N : ℕ} (hn : 0 < N) (hx : 4 * N + 2 * H ≤ n) :
  (A239428.Frequency.long N H).card ≤ (A239428.Local.dry n N H).card + OMA.S_oeis_a239428.a n
```

### [`J13.lean`](lean/J13.lean)

**verified (not standalone, imports `J12.lean`).**

- `A239428.Center.q_zero` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.q_zero : A239428.Center.q 0 = 0
```

- `A239428.Center.lag_q` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.lag_q (n k : ℕ) : A239428.Center.atLag A239428.Center.q n k = A239428.Center.q (n - k)
```

- `A239428.Center.window_eq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.window_eq (n h : ℕ) : A239428.Center.window n h = A239428.Center.last A239428.Center.C n h
```

- `A239428.Center.window_F` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.window_F (n i : ℕ) : A239428.Center.window n (2 ^ i) = ↑(A239428.Scale.F n i)
```

### [`J130.lean`](lean/J130.lean)

**verified (not standalone, imports `J129.lean`).**

- `A239428.Local.dry_info` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.dry_info {x n H N : ℕ} (hn : 0 < N) (hx : 4 * N + 2 * H ≤ n) (he : x ∈ A239428.Local.dry n N H) :
  N < x ∧
    x ≤ 2 * N ∧
      Nat.Prime (2 * x - 1) ∧
        (∀ i ≤ H,
            Nat.Prime (OMA.S_oeis_a239428.intervalCount (x + i)) ∧
              ¬Nat.Prime (A239428.Local.back n x i) ∧ A239428.Local.level n x i = A239428.Local.level n x 0) ∧
          ∀ y ∈ A239428.Local.dry n N H, x < y → x + H < y
```

- `A239428.Local.pressure` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Local.pressure {n : ℕ} (ha : OMA.S_oeis_a239428.a n ≤ 1) : A239428.Local.Pressure n
```

### [`J131.lean`](lean/J131.lean)

**verified (not standalone, imports `J130.lean`).**

- `A239428.Boundary.value_zero` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.value_zero : A239428.Boundary.value 0 = 0
```

- `A239428.Boundary.rise_value` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.rise_value (t : ℕ) : A239428.Boundary.value (t + 1) ≤ A239428.Boundary.value t + 1
```

- `A239428.Boundary.value_minor` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.value_minor : A239428.Boundary.Minor fun t => ↑(A239428.Boundary.value t)
```

- `A239428.Boundary.le_record` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.le_record (t : ℕ) : A239428.Boundary.value t ≤ A239428.Boundary.record t
```

- `A239428.Boundary.record_minor` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.record_minor : A239428.Boundary.Minor fun t => ↑(A239428.Boundary.record t)
```

### [`J132.lean`](lean/J132.lean)

**verified (not standalone, imports `J131.lean`).**

- `A239428.Boundary.q_zero` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.q_zero : A239428.Center.q 0 = 0
```

- `A239428.Boundary.shift` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.shift {U : ℕ → ℝ} (n : ℕ) (h : U 0 = 0) :
  ∑ x ∈ Finset.range n, A239428.Center.q (x + 1) * U (n - 1 - x) = ∑ x ∈ Finset.range n, A239428.Center.q x * U (n - x)
```

- `A239428.Boundary.by_parts` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.by_parts {U : ℕ → ℝ} (n : ℕ) (h : U 0 = 0) :
  A239428.Boundary.total n U = ∑ x ∈ Finset.range n, A239428.Center.q x * (U (n - x) - U (n - 1 - x))
```

- `A239428.Boundary.upper` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.upper {U : ℕ → ℝ} (n : ℕ) (h : A239428.Boundary.Minor U) :
  A239428.Boundary.total n U ≤ A239428.Center.C n
```

- `A239428.Boundary.limit` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.limit {n : ℕ} {U : ℕ → ℝ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (h : A239428.Boundary.Minor U) :
  A239428.Boundary.total n U ≤ 2
```

### [`J133.lean`](lean/J133.lean)

**verified (not standalone, imports `J132.lean`).**

- `A239428.Boundary.linear` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.linear (n : ℕ) : (A239428.Boundary.total n fun t => ↑t) = A239428.Center.pre n
```

- `A239428.Boundary.split_error` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.split_error (n : ℕ) (U : ℕ → ℝ) :
  A239428.Boundary.total n (A239428.Boundary.error n U) =
    A239428.Center.pre n - Real.log ↑n ^ 2 * A239428.Boundary.total n U
```

- `A239428.Boundary.pressure` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.pressure {n : ℕ} {U : ℕ → ℝ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (h : A239428.Boundary.Minor U) :
  A239428.Center.pre n - 2 * Real.log ↑n ^ 2 ≤ A239428.Boundary.total n (A239428.Boundary.error n U)
```

- `A239428.Boundary.asymptotic` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.asymptotic {ε : ℝ} (he : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    OMA.S_oeis_a239428.a n ≤ 1 →
      ∀ (U : ℕ → ℝ),
        A239428.Boundary.Minor U →
          (1 - ε) * ↑n ≤ A239428.Boundary.total n (A239428.Boundary.error n U) * Real.log ↑n ^ 2
```

### [`J134.lean`](lean/J134.lean)

**verified (not standalone, imports `J133.lean`).**

- `A239428.Boundary.abel` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.abel {H : ℕ} (s f : ℕ → ℝ) (h₀ : f 0 = 0) (h₁ : f H = 0) :
  ∑ i ∈ Finset.range H, (s i - s (i + 1)) * f (i + 1) = ∑ i ∈ Finset.range H, s i * (f (i + 1) - f i)
```

- `A239428.Boundary.integrate` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.integrate (U : ℕ → ℝ) (n b H : ℕ) :
  A239428.Boundary.stress U n b H =
    A239428.Boundary.span U b H * A239428.Boundary.mass n b H - ↑H * A239428.Boundary.paired U n b H
```

### [`J135.lean`](lean/J135.lean)

**verified (not standalone, imports `J134.lean`).**

- `A239428.Boundary.mass_eq` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.mass_eq {b n H : ℕ} (hu : b + H ≤ n) :
  A239428.Boundary.mass n b H = A239428.Center.pre (n - b) - A239428.Center.pre (n - b - H)
```

- `A239428.Boundary.paired_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.paired_le {b n H : ℕ} {U : ℕ → ℝ} (hu : b + H ≤ n) (h : A239428.Boundary.Minor U) :
  A239428.Boundary.paired U n b H ≤ A239428.Center.C n
```

- `A239428.Boundary.required` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Boundary.required {b n H : ℕ} {U : ℕ → ℝ} (ha : OMA.S_oeis_a239428.a n ≤ 1) (hu : b + H ≤ n)
  (h : A239428.Boundary.Minor U) :
  A239428.Boundary.span U b H * A239428.Boundary.mass n b H ≤ A239428.Boundary.stress U n b H + 2 * ↑H
```

### [`J14.lean`](lean/J14.lean)

**verified (not standalone, imports `J13.lean`).**

- `A239428.Center.Lower.first` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.first {n h : ℕ} {ε : ℝ} (hl : A239428.Center.Lower n ε) (hh : h ≤ n) :
  (↑h - ε * ↑n) * A239428.Center.P (n - h) ≤ A239428.Center.window n h * Real.log ↑n ^ 2
```

- `A239428.Center.Lower.prefix_mass` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.prefix_mass {n m : ℕ} {ε : ℝ} (hl : A239428.Center.Lower n ε) (hm : m ≤ n) :
  ↑m + 1 - ε * ↑n ≤ A239428.Center.P m * Real.log ↑n ^ 2
```

- `A239428.Center.Lower.mass` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.mass {n h : ℕ} {ε : ℝ} (hl : A239428.Center.Lower n ε) (hh : h ≤ n) (hp : ε * ↑n ≤ ↑h) :
  (↑h - ε * ↑n) * (↑n - ↑h - ε * ↑n) ≤ A239428.Center.window n h * Real.log ↑n ^ 4
```

### [`J15.lean`](lean/J15.lean)

**verified (not standalone, imports `J14.lean`).**

- `A239428.Center.Lower.average` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.Lower.average {n i : ℕ} {ε δ : ℝ} (hl : A239428.Center.Lower n ε) (hd : δ ≤ 1) (hh : 2 ^ i ≤ δ * ↑n)
  (hp : ε * ↑n ≤ δ * 2 ^ i) : (1 - 2 * δ) * ↑n ≤ A239428.Center.avg A239428.Center.C n i * Real.log ↑n ^ 4
```

- `A239428.Center.dyadic` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.dyadic {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ A239428.Triple.order n) :
  2 ^ (A239428.Triple.order n - k) * 2 ^ k ≤ ↑n ∧ ↑n < 2 ^ (A239428.Triple.order n - k) * 2 ^ (k + 1)
```

- `A239428.Center.macroscopic` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.macroscopic {δ : ℝ} {k : ℕ} (hd : 0 < δ) (hu : δ ≤ 1) (hk : 1 ≤ δ * 2 ^ k) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    2 ^ (A239428.Triple.order n - k) ≤ δ * ↑n ∧
      (1 - 2 * δ) * ↑n ≤ A239428.Center.avg A239428.Center.C n (A239428.Triple.order n - k) * Real.log ↑n ^ 4
```

### [`J16.lean`](lean/J16.lean)

**verified (not standalone, imports `J15.lean`).**

- `A239428.Center.short_any` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.short_any {n i : ℕ} {b δ B : ℝ} (hb : 0 ≤ b) (hu : A239428.Center.β n b ≤ B) (hd : δ ≤ 1)
  (hh : 2 ^ i ≤ δ * ↑n) : A239428.Center.rise (A239428.Center.base b) n i * Real.log ↑n ^ 4 ≤ B ^ 2 * δ * ↑n / 2
```

- `A239428.Center.negligible` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.negligible {δ : ℝ} (hd : 0 < δ) : ∀ᶠ (n : ℕ) in Filter.atTop, 2 * Real.log ↑n ^ 4 ≤ δ * ↑n
```

- `A239428.Center.concentrate` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.concentrate {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (B : ℝ) {k : ℕ} (hk : 1 ≤ δ * 2 ^ k) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    2 ^ (A239428.Triple.order n - k) ≤ δ * ↑n ∧
      (OMA.S_oeis_a239428.a n ≤ 1 →
        ∀ (b : ℝ),
          0 ≤ b →
            A239428.Center.β n b ≤ B →
              (1 - (3 + B ^ 2 / 2) * δ) * ↑n ≤
                A239428.Center.rise (A239428.Center.corr b) n (A239428.Triple.order n - k) * Real.log ↑n ^ 4)
```

### [`J17.lean`](lean/J17.lean)

**verified (not standalone, imports `J16.lean`).**

- `A239428.Center.local_pressure` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.local_pressure {ε : ℝ} (he : 0 < ε) (B : ℝ) :
  ∃ k,
    ∀ᶠ (n : ℕ) in Filter.atTop,
      2 ^ (A239428.Triple.order n - k) ≤ ε * ↑n ∧
        (OMA.S_oeis_a239428.a n ≤ 1 →
          ∀ (b : ℝ),
            0 ≤ b →
              A239428.Center.β n b ≤ B →
                (1 - ε) * ↑n ≤
                  A239428.Center.rise (A239428.Center.corr b) n (A239428.Triple.order n - k) * Real.log ↑n ^ 4)
```

- `A239428.Center.via_center` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.via_center
  (h :
    ∀ n > 8389969,
      A239428.Point.Previous n →
        A239428.Point.Tests n →
          A239428.Point.Fork n →
            A239428.Point.Charges n →
              ∃ b i,
                2 + A239428.Center.rise (A239428.Center.base b) n i + A239428.Center.rise (A239428.Center.corr b) n i <
                  A239428.Center.avg A239428.Center.C n i) :
  (∀ (n : ℕ), 9 < n → 0 < OMA.S_oeis_a239428.a n) ∧
    ∀ (n : ℕ), 1 ≤ n → (OMA.S_oeis_a239428.a n = 1 ↔ n ∈ [8, 10, 11, 26, 33, 50, 52])
```

### [`J18.lean`](lean/J18.lean)

**verified (not standalone, imports `J17.lean`).**

- `A239428.Cyclic.Spaced.sub` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.sub {L T : Finset ℕ} (h : A239428.Cyclic.Spaced L) (hs : T ⊆ L) : A239428.Cyclic.Spaced T
```

- `A239428.Cyclic.select` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.select (T : Finset ℕ) (ht : ∀ a ∈ T, 0 < a) :
  ∃ L ⊆ T, A239428.Cyclic.Spaced L ∧ ∀ b ∈ T, ∃ a ∈ L, a ≤ b ∧ b < 2 * a
```

### [`J19.lean`](lean/J19.lean)

**verified (not standalone, imports `J18.lean`).**

- `A239428.Cyclic.Spaced.small` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.small {L : Finset ℕ} (h : A239428.Cyclic.Spaced L) (hl : L.Nonempty) : ∑ a ∈ L, a < 2 * L.max' hl
```

- `A239428.Cyclic.Spaced.remove` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.remove {L : Finset ℕ} (h : A239428.Cyclic.Spaced L) (hl : L.Nonempty) :
  ∑ a ∈ L.erase (L.max' hl), a < L.max' hl
```

- `A239428.Cyclic.phase_unit` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_unit {P : ℕ} [NeZero P] (a : ℕ) (x : ZMod P) : ‖A239428.Cyclic.phase a x‖ = 1
```

- `A239428.Cyclic.phase_plus` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_plus {P : ℕ} [NeZero P] (a b : ℕ) (x : ZMod P) :
  A239428.Cyclic.phase (a + b) x = A239428.Cyclic.phase a x * A239428.Cyclic.phase b x
```

- `A239428.Cyclic.phase_cancel` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_cancel {P : ℕ} [NeZero P] (a : ℕ) (x : ZMod P) (ha : a ≤ P) :
  A239428.Cyclic.phase (P - a) x = (starRingEnd ℂ) (A239428.Cyclic.phase a x)
```

- `A239428.Cyclic.phase_sub` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_sub {P : ℕ} [NeZero P] {a b : ℕ} (ha : a ≤ b) (x : ZMod P) :
  A239428.Cyclic.phase (b - a) x = A239428.Cyclic.phase b x * (starRingEnd ℂ) (A239428.Cyclic.phase a x)
```

- `A239428.Cyclic.phase_origin` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_origin {P : ℕ} [NeZero P] (x : ZMod P) : A239428.Cyclic.phase 0 x = 1
```

### [`J2.lean`](lean/J2.lean)

**verified (not standalone, imports `J1.lean`).**

- `A239428.Center.last_eq` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.last_eq (f : ℕ → ℝ) (n h : ℕ) : A239428.Center.last f n h = ∑ t ∈ Finset.Icc (n + 1 - h) n, f t
```

- `A239428.Center.avg_C` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.avg_C (n i : ℕ) : A239428.Center.avg A239428.Center.C n i = ↑(A239428.Scale.F n i) / 2 ^ i
```

- `A239428.Center.diff_C` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_C (n i : ℕ) : A239428.Center.diff A239428.Center.C n i = A239428.Point.changeAt n i
```

- `A239428.Center.rise_C` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.rise_C (n j : ℕ) : A239428.Center.rise A239428.Center.C n j = A239428.Point.variation n j
```

- `A239428.Center.diff_haar` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_haar (f : ℕ → ℝ) (n i : ℕ) :
  A239428.Center.diff f n i =
    (∑ k ∈ Finset.range (2 ^ i), (A239428.Center.atLag f n (k + 2 ^ i) - A239428.Center.atLag f n k)) / 2 ^ (i + 1)
```

### [`J20.lean`](lean/J20.lean)

**verified (not standalone, imports `J19.lean`).**

- `A239428.Cyclic.split_phase` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.split_phase (z : ℂ) : ↑(1 + z.re / 8) = 1 + (z + (starRingEnd ℂ) z) / 16
```

- `A239428.Cyclic.twist_insert` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.twist_insert {P : ℕ} [NeZero P] {L : Finset ℕ} {a b : ℕ} (ha : a ∉ L) (h : a ≤ b) :
  A239428.Cyclic.twist P (insert a L) b =
    A239428.Cyclic.twist P L b + (A239428.Cyclic.twist P L (b + a) + A239428.Cyclic.twist P L (b - a)) / 16
```

- `A239428.Cyclic.twist_empty` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.twist_empty {P : ℕ} [NeZero P] {b : ℕ} (hb : 0 < b) (hp : b < P) : A239428.Cyclic.twist P ∅ b = 0
```

- `A239428.Cyclic.twist_vanish` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.twist_vanish {P : ℕ} [NeZero P] {L : Finset ℕ} {b : ℕ} (hl : ∑ a ∈ L, a < b) (hu : b + ∑ a ∈ L, a < P) :
  A239428.Cyclic.twist P L b = 0
```

### [`J21.lean`](lean/J21.lean)

**verified (not standalone, imports `J20.lean`).**

- `A239428.Cyclic.untwist_insert` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.untwist_insert {P : ℕ} [NeZero P] {L : Finset ℕ} {a : ℕ} (ha : a ∉ L) (hp : a ≤ P) :
  A239428.Cyclic.twist P (insert a L) 0 =
    A239428.Cyclic.twist P L 0 + (A239428.Cyclic.twist P L a + A239428.Cyclic.twist P L (P - a)) / 16
```

- `A239428.Cyclic.Spaced.total` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.total {P : ℕ} [NeZero P] {L : Finset ℕ} (ht : A239428.Cyclic.Spaced L) (hp : ∀ a ∈ L, 2 * a ≤ P) :
  A239428.Cyclic.twist P L 0 = ↑P
```

- `A239428.Cyclic.Spaced.sum` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.sum {P : ℕ} [NeZero P] {L : Finset ℕ} (ht : A239428.Cyclic.Spaced L) (hp : ∀ a ∈ L, 2 * a ≤ P) :
  ∑ x, A239428.Cyclic.riesz L x = ↑P
```

- `A239428.Cyclic.phase_range` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.phase_range {P : ℕ} [NeZero P] (a : ℕ) (x : ZMod P) : |(A239428.Cyclic.phase a x).re| ≤ 1
```

- `A239428.Cyclic.riesz_nonneg` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.riesz_nonneg {P : ℕ} [NeZero P] (L : Finset ℕ) (x : ZMod P) : 0 ≤ A239428.Cyclic.riesz L x
```

### [`J22.lean`](lean/J22.lean)

**verified (not standalone, imports `J21.lean`).**

- `A239428.Cyclic.exp_factor` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.exp_factor {u : ℝ} (hu : |u| ≤ 1) : Real.exp (u / 8 - 1 / 32) ≤ 1 + u / 8
```

- `A239428.Cyclic.score_lower` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.score_lower {P : ℕ} [NeZero P] (L : Finset ℕ) (x : ZMod P) :
  Real.exp (A239428.Cyclic.score L x) ≤ A239428.Cyclic.riesz L x
```

- `A239428.Cyclic.tangent` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.tangent {P : ℕ} [NeZero P] (L : Finset ℕ) (x : ZMod P) (t : ℝ) :
  Real.exp t * (1 + A239428.Cyclic.score L x - t) ≤ A239428.Cyclic.riesz L x
```

- `A239428.Cyclic.score_sum` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.score_sum {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L : Finset ℕ}
  (ht : ∀ a ∈ L, A239428.Cyclic.Strong A a) : ↑L.card / 32 * ↑A.card ≤ ∑ x ∈ A, A239428.Cyclic.score L x
```

### [`J23.lean`](lean/J23.lean)

**verified (not standalone, imports `J22.lean`).**

- `A239428.Cyclic.Spaced.exponential` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.exponential {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L : Finset ℕ} (hl : A239428.Cyclic.Spaced L)
  (hp : ∀ a ∈ L, 2 * a ≤ P) (hs : ∀ a ∈ L, A239428.Cyclic.Strong A a) : Real.exp (↑L.card / 32) * ↑A.card ≤ ↑P
```

- `A239428.Cyclic.Spaced.size` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Spaced.size {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L : Finset ℕ} {d : ℕ}
  (hl : A239428.Cyclic.Spaced L) (hp : ∀ a ∈ L, 2 * a ≤ P) (hs : ∀ a ∈ L, A239428.Cyclic.Strong A a)
  (hd : P ≤ 2 ^ d * A.card) : L.card ≤ 32 * d
```

### [`J24.lean`](lean/J24.lean)

**verified (not standalone, imports `J23.lean`).**

- `A239428.Cyclic.norm_sub_sq` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.norm_sub_sq (u v : ℂ) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * (starRingEnd ℂ) v).re
```

- `A239428.Cyclic.norm_one_sub` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.norm_one_sub {u : ℂ} (hu : ‖u‖ = 1) : ‖u - 1‖ ^ 2 = 2 - 2 * u.re
```

- `A239428.Cyclic.gap` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.gap {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : 2 * u.re + 2 * v.re - 3 ≤ (u * (starRingEnd ℂ) v).re
```

- `A239428.Cyclic.mean_sq` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.mean_sq (u v : ℂ) : 4 * ‖(u + v) / 2‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2
```

- `A239428.Cyclic.mean_bound` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.mean_bound {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖(u + v) / 2‖ ≤ 1
```

### [`J25.lean`](lean/J25.lean)

**verified (not standalone, imports `J24.lean`).**

- `A239428.Cyclic.mu_zero` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.mu_zero {P : ℕ} [NeZero P] {A : Finset (ZMod P)} (ha : A.Nonempty) : A239428.Cyclic.mu A 0 = 1
```

- `A239428.Cyclic.zero_high` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.zero_high {P : ℕ} [NeZero P] {A : Finset (ZMod P)} (ha : A.Nonempty) : A239428.Cyclic.High A 0
```

- `A239428.Cyclic.mu_bound` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.mu_bound {P : ℕ} [NeZero P] (A : Finset (ZMod P)) (z : ZMod P) : ‖A239428.Cyclic.mu A z‖ ≤ 1
```

- `A239428.Cyclic.lazy_bound` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.lazy_bound {P : ℕ} [NeZero P] (A : Finset (ZMod P)) (z : ZMod P) : ‖A239428.Cyclic.lazyStep A z‖ ≤ 1
```

- `A239428.Cyclic.lazy_gap` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.lazy_gap {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {z : ZMod P} (hz : ¬A239428.Cyclic.High A z) :
  ‖A239428.Cyclic.lazyStep A z‖ ≤ 31 / 32
```

- `A239428.Cyclic.mu_real` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.mu_real {P : ℕ} [NeZero P] {A : Finset (ZMod P)} (ha : A.Nonempty) (z : ZMod P) :
  (A239428.Cyclic.mu A z).re * ↑A.card = ∑ x ∈ A, (ZMod.stdAddChar (z * x)).re
```

### [`J26.lean`](lean/J26.lean)

**verified (not standalone, imports `J25.lean`).**

- `A239428.Cyclic.High.strong` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.High.strong {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {z w : ZMod P} (ha : A.Nonempty)
  (hz : A239428.Cyclic.High A z) (hw : A239428.Cyclic.High A w) : A239428.Cyclic.Strong A (z - w).val
```

- `A239428.Cyclic.High.orient` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.High.orient {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {z w : ZMod P} (ha : A.Nonempty)
  (hz : A239428.Cyclic.High A z) (hw : A239428.Cyclic.High A w) (hne : z ≠ w) :
  (z - w).val ∈ A239428.Cyclic.important A ∨ (w - z).val ∈ A239428.Cyclic.important A
```

- `A239428.Cyclic.bands` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.bands {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {d : ℕ} (hd : P ≤ 2 ^ d * A.card) :
  ∃ L, L.card ≤ 32 * d ∧ (∀ a ∈ L, 0 < a ∧ 2 * a ≤ P) ∧ ∀ b ∈ A239428.Cyclic.important A, ∃ a ∈ L, a ≤ b ∧ b < 2 * a
```

### [`J27.lean`](lean/J27.lean)

**verified (not standalone, imports `J26.lean`).**

- `A239428.Cyclic.chord` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.chord {P : ℕ} [NeZero P] {n : ℕ} (hl : P ≤ 64 * n) (hu : 2 * n ≤ P) : 1 / 16 ≤ ‖ZMod.stdAddChar ↑n - 1‖
```

- `A239428.Cyclic.chord_step` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.chord_step {P : ℕ} [NeZero P] {x : ℕ} (z : ZMod P) (hl : P ≤ 64 * (z.val * x))
  (hu : 2 * (z.val * x) ≤ P) : 1 / 16 ≤ ‖ZMod.stdAddChar (z * ↑x) - 1‖
```

### [`J28.lean`](lean/J28.lean)

**verified (not standalone, imports `J27.lean`).**

- `A239428.Cyclic.Pack.grow` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Pack.grow {n k r : ℕ} (h : A239428.Cyclic.Pack k n) (hu : k ≤ r) : A239428.Cyclic.Pack r n
```

- `A239428.Cyclic.Pack.join` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Pack.join {m n k r : ℕ} (h : A239428.Cyclic.Pack k n) (h' : A239428.Cyclic.Pack r m) :
  A239428.Cyclic.Pack (k + r) (n + m)
```

- `A239428.Cyclic.empty_pack` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.empty_pack (k : ℕ) : A239428.Cyclic.Pack k 0
```

- `A239428.Cyclic.single_pack` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.single_pack {n : ℕ} (h : Nat.Prime (OMA.S_oeis_a239428.intervalCount n)) : A239428.Cyclic.Pack 1 n
```

- `A239428.Cyclic.pair_pack` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.pair_pack {n : ℕ} (h : 0 < OMA.S_oeis_a239428.a n) : A239428.Cyclic.Pack 2 n
```

- `A239428.Cyclic.small_pack` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.small_pack {n : ℕ} (hn : 10 ≤ n) (hu : n ≤ 8389969) : A239428.Cyclic.Pack 2 n
```

- `A239428.Cyclic.can_shift` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.can_shift {n : ℕ} (hn : 10 ≤ n) : ∃ x ≤ n, n < 4 * x ∧ A239428.Cyclic.Pack 2 x
```

### [`J29.lean`](lean/J29.lean)

**verified (not standalone, imports `J28.lean`).**

- `A239428.Cyclic.Move.bound` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Move.bound {P : ℕ} (self : A239428.Cyclic.Move P) : self.start + self.width ≤ P
```

- `A239428.Cyclic.Move.left` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Move.left {P : ℕ} (self : A239428.Cyclic.Move P) : A239428.Cyclic.Pack 2 self.start
```

- `A239428.Cyclic.Move.right` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Move.right {P : ℕ} (self : A239428.Cyclic.Move P) : A239428.Cyclic.Pack 2 (self.start + self.width)
```

- `A239428.Cyclic.make_move` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.make_move {P a : ℕ} (hp : 7 ≤ P) (ha : 0 < a) : ∃ M, A239428.Cyclic.Covers M a
```

- `A239428.Cyclic.Move.dist` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Cyclic.Move.dist {P : ℕ} [NeZero P] (M : A239428.Cyclic.Move P) (z w : ZMod P) :
  dist (M.tone z) (M.tone w) = ‖M.tone (z - w) - 1‖
```

### [`J3.lean`](lean/J3.lean)

**verified (not standalone, imports `J2.lean`).**

- `A239428.Center.lag_mono` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.lag_mono {f : ℕ → ℝ} (hf : Monotone f) (h₀ : ∀ (k : ℕ), 0 ≤ f k) (n : ℕ) :
  Antitone (A239428.Center.atLag f n)
```

- `A239428.Center.diff_mono` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_mono {f : ℕ → ℝ} (hf : Monotone f) (h₀ : ∀ (k : ℕ), 0 ≤ f k) (n i : ℕ) :
  A239428.Center.diff f n i ≤ 0
```

- `A239428.Center.diff_P` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_P (n i : ℕ) : A239428.Center.diff A239428.Center.P n i ≤ 0
```

- `A239428.Center.diff_R` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_R (n i : ℕ) : A239428.Center.diff A239428.Center.R n i ≤ 0
```

- `A239428.Center.avg_linear` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.avg_linear {u v w : ℕ → ℝ} {s t : ℝ} (he : ∀ (x : ℕ), u x = s * v x + t * w x) (n i : ℕ) :
  A239428.Center.avg u n i = s * A239428.Center.avg v n i + t * A239428.Center.avg w n i
```

- `A239428.Center.diff_linear` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_linear {u v w : ℕ → ℝ} {s t : ℝ} (he : ∀ (x : ℕ), u x = s * v x + t * w x) (n i : ℕ) :
  A239428.Center.diff u n i = s * A239428.Center.diff v n i + t * A239428.Center.diff w n i
```

- `A239428.Center.diff_base` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_base (b : ℝ) (n i : ℕ) :
  A239428.Center.diff (A239428.Center.base b) n i =
    2 * b * A239428.Center.diff A239428.Center.P n i - b ^ 2 * A239428.Center.diff A239428.Center.R n i
```

- `A239428.Center.diff_expand` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.diff_expand (b : ℝ) (n i : ℕ) :
  A239428.Point.changeAt n i =
    A239428.Center.diff (A239428.Center.base b) n i + A239428.Center.diff (A239428.Center.corr b) n i
```

- `A239428.Center.variation_bound` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A239428.Center.variation_bound (b : ℝ) (n j : ℕ) :
  A239428.Point.variation n j ≤
    A239428.Center.rise (A239428.Center.base b) n j + A239428.Center.rise (A239428.Center.corr b) n j
```

### [`J30.lean`](lean/J30.lean)

**verified (not standalone, imports `J29.lean`).**

3 declarations are in [`J30.lean`](lean/J30.lean).

### [`J31.lean`](lean/J31.lean)

**verified (not standalone, imports `J30.lean`).**

2 declarations are in [`J31.lean`](lean/J31.lean).

### [`J32.lean`](lean/J32.lean)

**verified (not standalone, imports `J31.lean`).**

4 declarations are in [`J32.lean`](lean/J32.lean).

### [`J33.lean`](lean/J33.lean)

**verified (not standalone, imports `J32.lean`).**

4 declarations are in [`J33.lean`](lean/J33.lean).

### [`J34.lean`](lean/J34.lean)

**verified (not standalone, imports `J33.lean`).**

4 declarations are in [`J34.lean`](lean/J34.lean).

### [`J35.lean`](lean/J35.lean)

**verified (not standalone, imports `J34.lean`).**

2 declarations are in [`J35.lean`](lean/J35.lean).

### [`J36.lean`](lean/J36.lean)

**verified (not standalone, imports `J35.lean`).**

3 declarations are in [`J36.lean`](lean/J36.lean).

### [`J37.lean`](lean/J37.lean)

**verified (not standalone, imports `J36.lean`).**

3 declarations are in [`J37.lean`](lean/J37.lean).

### [`J38.lean`](lean/J38.lean)

**verified (not standalone, imports `J37.lean`).**

6 declarations are in [`J38.lean`](lean/J38.lean).

### [`J39.lean`](lean/J39.lean)

**verified (not standalone, imports `J38.lean`).**

6 declarations are in [`J39.lean`](lean/J39.lean).

### [`J4.lean`](lean/J4.lean)

**verified (not standalone, imports `J3.lean`).**

6 declarations are in [`J4.lean`](lean/J4.lean).

### [`J40.lean`](lean/J40.lean)

**verified (not standalone, imports `J39.lean`).**

5 declarations are in [`J40.lean`](lean/J40.lean).

### [`J41.lean`](lean/J41.lean)

**verified (not standalone, imports `J40.lean`).**

5 declarations are in [`J41.lean`](lean/J41.lean).

### [`J42.lean`](lean/J42.lean)

**verified (not standalone, imports `J41.lean`).**

5 declarations are in [`J42.lean`](lean/J42.lean).

### [`J43.lean`](lean/J43.lean)

**verified (not standalone, imports `J42.lean`).**

2 declarations are in [`J43.lean`](lean/J43.lean).

### [`J44.lean`](lean/J44.lean)

**verified (not standalone, imports `J43.lean`).**

4 declarations are in [`J44.lean`](lean/J44.lean).

### [`J45.lean`](lean/J45.lean)

**verified (not standalone, imports `J44.lean`).**

3 declarations are in [`J45.lean`](lean/J45.lean).

### [`J46.lean`](lean/J46.lean)

**verified (not standalone, imports `J45.lean`).**

2 declarations are in [`J46.lean`](lean/J46.lean).

### [`J47.lean`](lean/J47.lean)

**verified (not standalone, imports `J46.lean`).**

3 declarations are in [`J47.lean`](lean/J47.lean).

### [`J48.lean`](lean/J48.lean)

**verified (not standalone, imports `J47.lean`).**

4 declarations are in [`J48.lean`](lean/J48.lean).

### [`J49.lean`](lean/J49.lean)

**verified (not standalone, imports `J48.lean`).**

6 declarations are in [`J49.lean`](lean/J49.lean).

### [`J5.lean`](lean/J5.lean)

**verified (not standalone, imports `J4.lean`).**

5 declarations are in [`J5.lean`](lean/J5.lean).

### [`J50.lean`](lean/J50.lean)

**verified (not standalone, imports `J49.lean`).**

3 declarations are in [`J50.lean`](lean/J50.lean).

### [`J51.lean`](lean/J51.lean)

**verified (not standalone, imports `J50.lean`).**

5 declarations are in [`J51.lean`](lean/J51.lean).

### [`J52.lean`](lean/J52.lean)

**verified (not standalone, imports `J51.lean`).**

2 declarations are in [`J52.lean`](lean/J52.lean).

### [`J53.lean`](lean/J53.lean)

**verified (not standalone, imports `J52.lean`).**

4 declarations are in [`J53.lean`](lean/J53.lean).

### [`J54.lean`](lean/J54.lean)

**verified (not standalone, imports `J53.lean`).**

2 declarations are in [`J54.lean`](lean/J54.lean).

### [`J55.lean`](lean/J55.lean)

**verified (not standalone, imports `J54.lean`).**

4 declarations are in [`J55.lean`](lean/J55.lean).

### [`J56.lean`](lean/J56.lean)

**verified (not standalone, imports `J55.lean`).**

3 declarations are in [`J56.lean`](lean/J56.lean).

### [`J57.lean`](lean/J57.lean)

**verified (not standalone, imports `J56.lean`).**

2 declarations are in [`J57.lean`](lean/J57.lean).

### [`J58.lean`](lean/J58.lean)

**verified (not standalone, imports `J57.lean`).**

4 declarations are in [`J58.lean`](lean/J58.lean).

### [`J59.lean`](lean/J59.lean)

**verified (not standalone, imports `J58.lean`).**

3 declarations are in [`J59.lean`](lean/J59.lean).

### [`J6.lean`](lean/J6.lean)

**verified (not standalone, imports `J5.lean`).**

6 declarations are in [`J6.lean`](lean/J6.lean).

### [`J60.lean`](lean/J60.lean)

**verified (not standalone, imports `J59.lean`).**

3 declarations are in [`J60.lean`](lean/J60.lean).

### [`J61.lean`](lean/J61.lean)

**verified (not standalone, imports `J60.lean`).**

5 declarations are in [`J61.lean`](lean/J61.lean).

### [`J62.lean`](lean/J62.lean)

**verified (not standalone, imports `J61.lean`).**

4 declarations are in [`J62.lean`](lean/J62.lean).

### [`J63.lean`](lean/J63.lean)

**verified (not standalone, imports `J62.lean`).**

2 declarations are in [`J63.lean`](lean/J63.lean).

### [`J64.lean`](lean/J64.lean)

**verified (not standalone, imports `J63.lean`).**

2 declarations are in [`J64.lean`](lean/J64.lean).

### [`J65.lean`](lean/J65.lean)

**verified (not standalone, imports `J64.lean`).**

3 declarations are in [`J65.lean`](lean/J65.lean).

### [`J66.lean`](lean/J66.lean)

**verified (not standalone, imports `J65.lean`).**

4 declarations are in [`J66.lean`](lean/J66.lean).

### [`J67.lean`](lean/J67.lean)

**verified (not standalone, imports `J66.lean`).**

2 declarations are in [`J67.lean`](lean/J67.lean).

### [`J68.lean`](lean/J68.lean)

**verified (not standalone, imports `J67.lean`).**

3 declarations are in [`J68.lean`](lean/J68.lean).

### [`J69.lean`](lean/J69.lean)

**verified (not standalone, imports `J68.lean`).**

6 declarations are in [`J69.lean`](lean/J69.lean).

### [`J7.lean`](lean/J7.lean)

**verified (not standalone, imports `J6.lean`).**

5 declarations are in [`J7.lean`](lean/J7.lean).

### [`J70.lean`](lean/J70.lean)

**verified (not standalone, imports `J69.lean`).**

1 declarations are in [`J70.lean`](lean/J70.lean).

### [`J71.lean`](lean/J71.lean)

**verified (not standalone, imports `J70.lean`).**

5 declarations are in [`J71.lean`](lean/J71.lean).

### [`J72.lean`](lean/J72.lean)

**verified (not standalone, imports `J71.lean`).**

2 declarations are in [`J72.lean`](lean/J72.lean).

### [`J73.lean`](lean/J73.lean)

**verified (not standalone, imports `J72.lean`).**

3 declarations are in [`J73.lean`](lean/J73.lean).

### [`J74.lean`](lean/J74.lean)

**verified (not standalone, imports `J73.lean`).**

4 declarations are in [`J74.lean`](lean/J74.lean).

### [`J75.lean`](lean/J75.lean)

**verified (not standalone, imports `J74.lean`).**

3 declarations are in [`J75.lean`](lean/J75.lean).

### [`J76.lean`](lean/J76.lean)

**verified (not standalone, imports `J75.lean`).**

4 declarations are in [`J76.lean`](lean/J76.lean).

### [`J77.lean`](lean/J77.lean)

**verified (not standalone, imports `J76.lean`).**

3 declarations are in [`J77.lean`](lean/J77.lean).

### [`J78.lean`](lean/J78.lean)

**verified (not standalone, imports `J77.lean`).**

2 declarations are in [`J78.lean`](lean/J78.lean).

### [`J79.lean`](lean/J79.lean)

**verified (not standalone, imports `J78.lean`).**

4 declarations are in [`J79.lean`](lean/J79.lean).

### [`J8.lean`](lean/J8.lean)

**verified (not standalone, imports `J7.lean`).**

2 declarations are in [`J8.lean`](lean/J8.lean).

### [`J80.lean`](lean/J80.lean)

**verified (not standalone, imports `J79.lean`).**

3 declarations are in [`J80.lean`](lean/J80.lean).

### [`J81.lean`](lean/J81.lean)

**verified (not standalone, imports `J80.lean`).**

3 declarations are in [`J81.lean`](lean/J81.lean).

### [`J82.lean`](lean/J82.lean)

**verified (not standalone, imports `J81.lean`).**

3 declarations are in [`J82.lean`](lean/J82.lean).

### [`J83.lean`](lean/J83.lean)

**verified (not standalone, imports `J82.lean`).**

2 declarations are in [`J83.lean`](lean/J83.lean).

### [`J84.lean`](lean/J84.lean)

**verified (not standalone, imports `J83.lean`).**

2 declarations are in [`J84.lean`](lean/J84.lean).

### [`J85.lean`](lean/J85.lean)

**verified (not standalone, imports `J84.lean`).**

4 declarations are in [`J85.lean`](lean/J85.lean).

### [`J86.lean`](lean/J86.lean)

**verified (not standalone, imports `J85.lean`).**

2 declarations are in [`J86.lean`](lean/J86.lean).

### [`J87.lean`](lean/J87.lean)

**verified (not standalone, imports `J86.lean`).**

3 declarations are in [`J87.lean`](lean/J87.lean).

### [`J88.lean`](lean/J88.lean)

**verified (not standalone, imports `J87.lean`).**

2 declarations are in [`J88.lean`](lean/J88.lean).

### [`J89.lean`](lean/J89.lean)

**verified (not standalone, imports `J88.lean`).**

5 declarations are in [`J89.lean`](lean/J89.lean).

### [`J9.lean`](lean/J9.lean)

**verified (not standalone, imports `J8.lean`).**

2 declarations are in [`J9.lean`](lean/J9.lean).

### [`J90.lean`](lean/J90.lean)

**verified (not standalone, imports `J89.lean`).**

4 declarations are in [`J90.lean`](lean/J90.lean).

### [`J91.lean`](lean/J91.lean)

**verified (not standalone, imports `J90.lean`).**

2 declarations are in [`J91.lean`](lean/J91.lean).

### [`J92.lean`](lean/J92.lean)

**verified (not standalone, imports `J91.lean`).**

2 declarations are in [`J92.lean`](lean/J92.lean).

### [`J93.lean`](lean/J93.lean)

**verified (not standalone, imports `J92.lean`).**

2 declarations are in [`J93.lean`](lean/J93.lean).

### [`J94.lean`](lean/J94.lean)

**verified (not standalone, imports `J93.lean`).**

2 declarations are in [`J94.lean`](lean/J94.lean).

### [`J95.lean`](lean/J95.lean)

**verified (not standalone, imports `J94.lean`).**

2 declarations are in [`J95.lean`](lean/J95.lean).

### [`J96.lean`](lean/J96.lean)

**verified (not standalone, imports `J95.lean`).**

2 declarations are in [`J96.lean`](lean/J96.lean).

### [`J97.lean`](lean/J97.lean)

**verified (not standalone, imports `J96.lean`).**

3 declarations are in [`J97.lean`](lean/J97.lean).

### [`J98.lean`](lean/J98.lean)

**verified (not standalone, imports `J97.lean`).**

2 declarations are in [`J98.lean`](lean/J98.lean).

### [`J99.lean`](lean/J99.lean)

**verified (not standalone, imports `J98.lean`).**

10 declarations are in [`J99.lean`](lean/J99.lean).

### [`K1.lean`](lean/K1.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K1.lean`](lean/K1.lean).

### [`K2.lean`](lean/K2.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K2.lean`](lean/K2.lean).

### [`K3.lean`](lean/K3.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K3.lean`](lean/K3.lean).

### [`K4.lean`](lean/K4.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K4.lean`](lean/K4.lean).

### [`K5.lean`](lean/K5.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K5.lean`](lean/K5.lean).

### [`K6.lean`](lean/K6.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K6.lean`](lean/K6.lean).

### [`K7.lean`](lean/K7.lean)

**verified (not standalone, imports `X4.lean`).**

26 declarations are in [`K7.lean`](lean/K7.lean).

### [`K8.lean`](lean/K8.lean)

**verified (not standalone, imports `X4.lean`).**

21 declarations are in [`K8.lean`](lean/K8.lean).

### [`Kend.lean`](lean/Kend.lean)

**verified (not standalone, imports `K1.lean`, `K2.lean`, `K3.lean`, `K4.lean`, `K5.lean`, `K6.lean`, `K7.lean`, `K8.lean`).**

204 declarations are in [`Kend.lean`](lean/Kend.lean).

### [`Lag.lean`](lean/unverified/Lag.lean)

**unverified (not standalone, imports `Pointwise.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pointwise'

8 declarations are in [`Lag.lean`](lean/unverified/Lag.lean).

### [`Local1.lean`](lean/Local1.lean)

**verified (not standalone, imports `LocalCore.lean`).**

10 declarations are in [`Local1.lean`](lean/Local1.lean).

### [`Local10.lean`](lean/Local10.lean)

**verified (not standalone, imports `Local9.lean`).**

4 declarations are in [`Local10.lean`](lean/Local10.lean).

### [`Local11.lean`](lean/Local11.lean)

**verified (not standalone, imports `Local10.lean`).**

5 declarations are in [`Local11.lean`](lean/Local11.lean).

### [`Local12.lean`](lean/Local12.lean)

**verified (not standalone, imports `Local11.lean`).**

3 declarations are in [`Local12.lean`](lean/Local12.lean).

### [`Local13.lean`](lean/Local13.lean)

**verified (not standalone, imports `Local12.lean`).**

4 declarations are in [`Local13.lean`](lean/Local13.lean).

### [`Local14.lean`](lean/Local14.lean)

**verified (not standalone, imports `Local13.lean`).**

2 declarations are in [`Local14.lean`](lean/Local14.lean).

### [`Local15.lean`](lean/Local15.lean)

**verified (not standalone, imports `Local14.lean`).**

10 declarations are in [`Local15.lean`](lean/Local15.lean).

### [`Local16.lean`](lean/Local16.lean)

**verified (not standalone, imports `Local15.lean`).**

6 declarations are in [`Local16.lean`](lean/Local16.lean).

### [`Local17.lean`](lean/Local17.lean)

**verified (not standalone, imports `Local16.lean`, `Million.lean`).**

11 declarations are in [`Local17.lean`](lean/Local17.lean).

### [`Local18.lean`](lean/Local18.lean)

**verified (not standalone, imports `Local17.lean`).**

3 declarations are in [`Local18.lean`](lean/Local18.lean).

### [`Local19.lean`](lean/Local19.lean)

**verified (not standalone, imports `Local18.lean`).**

4 declarations are in [`Local19.lean`](lean/Local19.lean).

### [`Local2.lean`](lean/Local2.lean)

**verified (not standalone, imports `Local1.lean`).**

17 declarations are in [`Local2.lean`](lean/Local2.lean).

### [`Local20.lean`](lean/unverified/Local20.lean)

**unverified (not standalone, imports `Local19.lean`) — fails.**

First error

> Function expected at
>   event
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   x
> 
> Hint: The identifier `event` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

3 declarations are in [`Local20.lean`](lean/unverified/Local20.lean).

### [`Local21.lean`](lean/unverified/Local21.lean)

**unverified (not standalone, imports `Edges2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Edges2'

6 declarations are in [`Local21.lean`](lean/unverified/Local21.lean).

### [`Local22.lean`](lean/unverified/Local22.lean)

**unverified (not standalone, imports `Local21.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local21'

2 declarations are in [`Local22.lean`](lean/unverified/Local22.lean).

### [`Local23.lean`](lean/unverified/Local23.lean)

**unverified (not standalone, imports `Local22.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local22'

3 declarations are in [`Local23.lean`](lean/unverified/Local23.lean).

### [`Local3.lean`](lean/Local3.lean)

**verified (not standalone, imports `Local2.lean`).**

4 declarations are in [`Local3.lean`](lean/Local3.lean).

### [`Local4.lean`](lean/Local4.lean)

**verified (not standalone, imports `Local3.lean`).**

6 declarations are in [`Local4.lean`](lean/Local4.lean).

### [`Local5.lean`](lean/Local5.lean)

**verified (not standalone, imports `Local4.lean`).**

7 declarations are in [`Local5.lean`](lean/Local5.lean).

### [`Local6.lean`](lean/Local6.lean)

**verified (not standalone, imports `Local5.lean`).**

2 declarations are in [`Local6.lean`](lean/Local6.lean).

### [`Local7.lean`](lean/Local7.lean)

**verified (not standalone, imports `Local6.lean`).**

4 declarations are in [`Local7.lean`](lean/Local7.lean).

### [`Local8.lean`](lean/Local8.lean)

**verified (not standalone, imports `General.lean`).**

7 declarations are in [`Local8.lean`](lean/Local8.lean).

### [`Local9.lean`](lean/Local9.lean)

**verified (not standalone, imports `Local8.lean`).**

5 declarations are in [`Local9.lean`](lean/Local9.lean).

### [`LocalCore.lean`](lean/LocalCore.lean)

**verified (not standalone, imports `ShortCore.lean`).**

21 declarations are in [`LocalCore.lean`](lean/LocalCore.lean).

### [`Mid4.lean`](lean/unverified/Mid4.lean)

**unverified (not standalone, imports `Prefix4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prefix4'

186 declarations are in [`Mid4.lean`](lean/unverified/Mid4.lean).

### [`Million.lean`](lean/Million.lean)

**verified (not standalone, imports `BigCert.lean`, `FiniteCore.lean`).**

10 declarations are in [`Million.lean`](lean/Million.lean).

### [`Pnt.lean`](lean/Pnt.lean)

**verified.**

63 declarations are in [`Pnt.lean`](lean/Pnt.lean).

### [`Pointwise.lean`](lean/unverified/Pointwise.lean)

**unverified (not standalone, imports `Tail.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tail'

21 declarations are in [`Pointwise.lean`](lean/unverified/Pointwise.lean).

### [`Pop.lean`](lean/Pop.lean)

**verified (not standalone, imports `Million.lean`).**

4 declarations are in [`Pop.lean`](lean/Pop.lean).

### [`Pre109.lean`](lean/Pre109.lean)

**verified (not standalone, imports `Verify2.lean`).**

47 declarations are in [`Pre109.lean`](lean/Pre109.lean).

### [`Prefix3.lean`](lean/Prefix3.lean)

**verified.**

1,271 declarations are in [`Prefix3.lean`](lean/Prefix3.lean).

### [`Prefix4.lean`](lean/unverified/Prefix4.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,943 declarations are in [`Prefix4.lean`](lean/unverified/Prefix4.lean).

### [`R1.lean`](lean/unverified/R1.lean)

**unverified (not standalone, imports `Tent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tent'

8 declarations are in [`R1.lean`](lean/unverified/R1.lean).

### [`R10.lean`](lean/unverified/R10.lean)

**unverified (not standalone, imports `R9.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R9'

3 declarations are in [`R10.lean`](lean/unverified/R10.lean).

### [`R100.lean`](lean/unverified/R100.lean)

**unverified (not standalone, imports `R99.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R99'

3 declarations are in [`R100.lean`](lean/unverified/R100.lean).

### [`R101.lean`](lean/unverified/R101.lean)

**unverified (not standalone, imports `R100.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R100'

3 declarations are in [`R101.lean`](lean/unverified/R101.lean).

### [`R102.lean`](lean/unverified/R102.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

1 declarations are in [`R102.lean`](lean/unverified/R102.lean).

### [`R103.lean`](lean/unverified/R103.lean)

**unverified (not standalone, imports `R102.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R102'

2 declarations are in [`R103.lean`](lean/unverified/R103.lean).

### [`R104.lean`](lean/unverified/R104.lean)

**unverified (not standalone, imports `R103.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R103'

3 declarations are in [`R104.lean`](lean/unverified/R104.lean).

### [`R105.lean`](lean/unverified/R105.lean)

**unverified (not standalone, imports `R104.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R104'

3 declarations are in [`R105.lean`](lean/unverified/R105.lean).

### [`R106.lean`](lean/unverified/R106.lean)

**unverified (not standalone, imports `R105.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R105'

2 declarations are in [`R106.lean`](lean/unverified/R106.lean).

### [`R107.lean`](lean/unverified/R107.lean)

**unverified (not standalone, imports `R106.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R106'

4 declarations are in [`R107.lean`](lean/unverified/R107.lean).

### [`R108.lean`](lean/unverified/R108.lean)

**unverified (not standalone, imports `R107.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R107'

2 declarations are in [`R108.lean`](lean/unverified/R108.lean).

### [`R109.lean`](lean/R109.lean)

**verified (not standalone, imports `Pre109.lean`).**

3 declarations are in [`R109.lean`](lean/R109.lean).

### [`R11.lean`](lean/unverified/R11.lean)

**unverified (not standalone, imports `R10.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R10'

4 declarations are in [`R11.lean`](lean/unverified/R11.lean).

### [`R110.lean`](lean/R110.lean)

**verified (not standalone, imports `R109.lean`).**

4 declarations are in [`R110.lean`](lean/R110.lean).

### [`R111.lean`](lean/R111.lean)

**verified (not standalone, imports `R110.lean`).**

2 declarations are in [`R111.lean`](lean/R111.lean).

### [`R112.lean`](lean/R112.lean)

**verified (not standalone, imports `R111.lean`).**

2 declarations are in [`R112.lean`](lean/R112.lean).

### [`R113.lean`](lean/unverified/R113.lean)

**unverified (not standalone, imports `Finish2.lean`) — fails.**

First error

> `A239428.Scale.reflection_bound` has already been declared

1 declarations are in [`R113.lean`](lean/unverified/R113.lean).

### [`R114.lean`](lean/unverified/R114.lean)

**unverified (not standalone, imports `R113.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R113'

3 declarations are in [`R114.lean`](lean/unverified/R114.lean).

### [`R12.lean`](lean/unverified/R12.lean)

**unverified (not standalone, imports `R11.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R11'

3 declarations are in [`R12.lean`](lean/unverified/R12.lean).

### [`R13.lean`](lean/unverified/R13.lean)

**unverified (not standalone, imports `R12.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R12'

6 declarations are in [`R13.lean`](lean/unverified/R13.lean).

### [`R14.lean`](lean/unverified/R14.lean)

**unverified (not standalone, imports `R13.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R13'

3 declarations are in [`R14.lean`](lean/unverified/R14.lean).

### [`R15.lean`](lean/unverified/R15.lean)

**unverified (not standalone, imports `R14.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R14'

4 declarations are in [`R15.lean`](lean/unverified/R15.lean).

### [`R16.lean`](lean/unverified/R16.lean)

**unverified (not standalone, imports `R15.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R15'

4 declarations are in [`R16.lean`](lean/unverified/R16.lean).

### [`R17.lean`](lean/unverified/R17.lean)

**unverified (not standalone, imports `R16.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R16'

4 declarations are in [`R17.lean`](lean/unverified/R17.lean).

### [`R18.lean`](lean/unverified/R18.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

4 declarations are in [`R18.lean`](lean/unverified/R18.lean).

### [`R19.lean`](lean/unverified/R19.lean)

**unverified (not standalone, imports `R18.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R18'

5 declarations are in [`R19.lean`](lean/unverified/R19.lean).

### [`R2.lean`](lean/unverified/R2.lean)

**unverified (not standalone, imports `R1.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R1'

5 declarations are in [`R2.lean`](lean/unverified/R2.lean).

### [`R20.lean`](lean/unverified/R20.lean)

**unverified (not standalone, imports `R19.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R19'

5 declarations are in [`R20.lean`](lean/unverified/R20.lean).

### [`R21.lean`](lean/unverified/R21.lean)

**unverified (not standalone, imports `R20.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R20'

4 declarations are in [`R21.lean`](lean/unverified/R21.lean).

### [`R22.lean`](lean/unverified/R22.lean)

**unverified (not standalone, imports `R21.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R21'

4 declarations are in [`R22.lean`](lean/unverified/R22.lean).

### [`R23.lean`](lean/unverified/R23.lean)

**unverified (not standalone, imports `R22.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R22'

2 declarations are in [`R23.lean`](lean/unverified/R23.lean).

### [`R24.lean`](lean/unverified/R24.lean)

**unverified (not standalone, imports `R23.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R23'

5 declarations are in [`R24.lean`](lean/unverified/R24.lean).

### [`R25.lean`](lean/unverified/R25.lean)

**unverified (not standalone, imports `R24.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R24'

5 declarations are in [`R25.lean`](lean/unverified/R25.lean).

### [`R26.lean`](lean/unverified/R26.lean)

**unverified (not standalone, imports `R25.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R25'

5 declarations are in [`R26.lean`](lean/unverified/R26.lean).

### [`R27.lean`](lean/unverified/R27.lean)

**unverified (not standalone, imports `R26.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R26'

4 declarations are in [`R27.lean`](lean/unverified/R27.lean).

### [`R28.lean`](lean/unverified/R28.lean)

**unverified (not standalone, imports `R27.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R27'

3 declarations are in [`R28.lean`](lean/unverified/R28.lean).

### [`R29.lean`](lean/unverified/R29.lean)

**unverified (not standalone, imports `R28.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R28'

2 declarations are in [`R29.lean`](lean/unverified/R29.lean).

### [`R3.lean`](lean/unverified/R3.lean)

**unverified (not standalone, imports `R2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R2'

4 declarations are in [`R3.lean`](lean/unverified/R3.lean).

### [`R30.lean`](lean/unverified/R30.lean)

**unverified (not standalone, imports `R29.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R29'

3 declarations are in [`R30.lean`](lean/unverified/R30.lean).

### [`R31.lean`](lean/unverified/R31.lean)

**unverified (not standalone, imports `R30.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R30'

3 declarations are in [`R31.lean`](lean/unverified/R31.lean).

### [`R32.lean`](lean/unverified/R32.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R32.lean`](lean/unverified/R32.lean).

### [`R33.lean`](lean/unverified/R33.lean)

**unverified (not standalone, imports `R32.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R32'

4 declarations are in [`R33.lean`](lean/unverified/R33.lean).

### [`R34.lean`](lean/unverified/R34.lean)

**unverified (not standalone, imports `R33.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R33'

3 declarations are in [`R34.lean`](lean/unverified/R34.lean).

### [`R35.lean`](lean/unverified/R35.lean)

**unverified (not standalone, imports `R34.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R34'

2 declarations are in [`R35.lean`](lean/unverified/R35.lean).

### [`R36.lean`](lean/unverified/R36.lean)

**unverified (not standalone, imports `R35.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R35'

5 declarations are in [`R36.lean`](lean/unverified/R36.lean).

### [`R37.lean`](lean/unverified/R37.lean)

**unverified (not standalone, imports `R36.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R36'

7 declarations are in [`R37.lean`](lean/unverified/R37.lean).

### [`R38.lean`](lean/unverified/R38.lean)

**unverified (not standalone, imports `R37.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R37'

3 declarations are in [`R38.lean`](lean/unverified/R38.lean).

### [`R39.lean`](lean/unverified/R39.lean)

**unverified (not standalone, imports `R38.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R38'

2 declarations are in [`R39.lean`](lean/unverified/R39.lean).

### [`R4.lean`](lean/unverified/R4.lean)

**unverified (not standalone, imports `R3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R3'

5 declarations are in [`R4.lean`](lean/unverified/R4.lean).

### [`R40.lean`](lean/unverified/R40.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R40.lean`](lean/unverified/R40.lean).

### [`R41.lean`](lean/unverified/R41.lean)

**unverified (not standalone, imports `R40.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R40'

3 declarations are in [`R41.lean`](lean/unverified/R41.lean).

### [`R42.lean`](lean/unverified/R42.lean)

**unverified (not standalone, imports `R41.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R41'

3 declarations are in [`R42.lean`](lean/unverified/R42.lean).

### [`R43.lean`](lean/unverified/R43.lean)

**unverified (not standalone, imports `R42.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R42'

3 declarations are in [`R43.lean`](lean/unverified/R43.lean).

### [`R44.lean`](lean/unverified/R44.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

2 declarations are in [`R44.lean`](lean/unverified/R44.lean).

### [`R45.lean`](lean/unverified/R45.lean)

**unverified (not standalone, imports `R44.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R44'

2 declarations are in [`R45.lean`](lean/unverified/R45.lean).

### [`R46.lean`](lean/unverified/R46.lean)

**unverified (not standalone, imports `R45.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R45'

2 declarations are in [`R46.lean`](lean/unverified/R46.lean).

### [`R47.lean`](lean/unverified/R47.lean)

**unverified (not standalone, imports `R46.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R46'

3 declarations are in [`R47.lean`](lean/unverified/R47.lean).

### [`R48.lean`](lean/unverified/R48.lean)

**unverified (not standalone, imports `R47.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R47'

5 declarations are in [`R48.lean`](lean/unverified/R48.lean).

### [`R49.lean`](lean/unverified/R49.lean)

**unverified (not standalone, imports `R48.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R48'

5 declarations are in [`R49.lean`](lean/unverified/R49.lean).

### [`R5.lean`](lean/unverified/R5.lean)

**unverified (not standalone, imports `R4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R4'

4 declarations are in [`R5.lean`](lean/unverified/R5.lean).

### [`R50.lean`](lean/unverified/R50.lean)

**unverified (not standalone, imports `R49.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R49'

3 declarations are in [`R50.lean`](lean/unverified/R50.lean).

### [`R51.lean`](lean/unverified/R51.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R51.lean`](lean/unverified/R51.lean).

### [`R52.lean`](lean/unverified/R52.lean)

**unverified (not standalone, imports `R51.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R51'

2 declarations are in [`R52.lean`](lean/unverified/R52.lean).

### [`R53.lean`](lean/unverified/R53.lean)

**unverified (not standalone, imports `R52.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R52'

3 declarations are in [`R53.lean`](lean/unverified/R53.lean).

### [`R54.lean`](lean/unverified/R54.lean)

**unverified (not standalone, imports `R53.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R53'

3 declarations are in [`R54.lean`](lean/unverified/R54.lean).

### [`R55.lean`](lean/unverified/R55.lean)

**unverified (not standalone, imports `R54.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R54'

4 declarations are in [`R55.lean`](lean/unverified/R55.lean).

### [`R56.lean`](lean/unverified/R56.lean)

**unverified (not standalone, imports `R55.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R55'

5 declarations are in [`R56.lean`](lean/unverified/R56.lean).

### [`R57.lean`](lean/unverified/R57.lean)

**unverified (not standalone, imports `R56.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R56'

2 declarations are in [`R57.lean`](lean/unverified/R57.lean).

### [`R58.lean`](lean/unverified/R58.lean)

**unverified (not standalone, imports `R57.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R57'

1 declarations are in [`R58.lean`](lean/unverified/R58.lean).

### [`R59.lean`](lean/unverified/R59.lean)

**unverified (not standalone, imports `R58.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R58'

4 declarations are in [`R59.lean`](lean/unverified/R59.lean).

### [`R6.lean`](lean/unverified/R6.lean)

**unverified (not standalone, imports `R5.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R5'

2 declarations are in [`R6.lean`](lean/unverified/R6.lean).

### [`R60.lean`](lean/unverified/R60.lean)

**unverified (not standalone, imports `R59.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R59'

3 declarations are in [`R60.lean`](lean/unverified/R60.lean).

### [`R61.lean`](lean/unverified/R61.lean)

**unverified (not standalone, imports `R60.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R60'

2 declarations are in [`R61.lean`](lean/unverified/R61.lean).

### [`R62.lean`](lean/unverified/R62.lean)

**unverified (not standalone, imports `R61.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R61'

2 declarations are in [`R62.lean`](lean/unverified/R62.lean).

### [`R63.lean`](lean/unverified/R63.lean)

**unverified (not standalone, imports `R62.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R62'

6 declarations are in [`R63.lean`](lean/unverified/R63.lean).

### [`R64.lean`](lean/unverified/R64.lean)

**unverified (not standalone, imports `R63.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R63'

2 declarations are in [`R64.lean`](lean/unverified/R64.lean).

### [`R65.lean`](lean/unverified/R65.lean)

**unverified (not standalone, imports `R64.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R64'

3 declarations are in [`R65.lean`](lean/unverified/R65.lean).

### [`R66.lean`](lean/unverified/R66.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R66.lean`](lean/unverified/R66.lean).

### [`R67.lean`](lean/unverified/R67.lean)

**unverified (not standalone, imports `R66.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R66'

2 declarations are in [`R67.lean`](lean/unverified/R67.lean).

### [`R68.lean`](lean/unverified/R68.lean)

**unverified (not standalone, imports `R67.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R67'

2 declarations are in [`R68.lean`](lean/unverified/R68.lean).

### [`R69.lean`](lean/unverified/R69.lean)

**unverified (not standalone, imports `R68.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R68'

3 declarations are in [`R69.lean`](lean/unverified/R69.lean).

### [`R7.lean`](lean/unverified/R7.lean)

**unverified (not standalone, imports `R6.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R6'

7 declarations are in [`R7.lean`](lean/unverified/R7.lean).

### [`R70.lean`](lean/unverified/R70.lean)

**unverified (not standalone, imports `R69.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R69'

2 declarations are in [`R70.lean`](lean/unverified/R70.lean).

### [`R71.lean`](lean/unverified/R71.lean)

**unverified (not standalone, imports `R70.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R70'

2 declarations are in [`R71.lean`](lean/unverified/R71.lean).

### [`R72.lean`](lean/unverified/R72.lean)

**unverified (not standalone, imports `R71.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R71'

3 declarations are in [`R72.lean`](lean/unverified/R72.lean).

### [`R73.lean`](lean/unverified/R73.lean)

**unverified (not standalone, imports `R72.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R72'

2 declarations are in [`R73.lean`](lean/unverified/R73.lean).

### [`R74.lean`](lean/unverified/R74.lean)

**unverified (not standalone, imports `R73.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R73'

2 declarations are in [`R74.lean`](lean/unverified/R74.lean).

### [`R75.lean`](lean/unverified/R75.lean)

**unverified (not standalone, imports `R74.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R74'

3 declarations are in [`R75.lean`](lean/unverified/R75.lean).

### [`R76.lean`](lean/unverified/R76.lean)

**unverified (not standalone, imports `R75.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R75'

1 declarations are in [`R76.lean`](lean/unverified/R76.lean).

### [`R77.lean`](lean/unverified/R77.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

2 declarations are in [`R77.lean`](lean/unverified/R77.lean).

### [`R78.lean`](lean/unverified/R78.lean)

**unverified (not standalone, imports `R77.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R77'

2 declarations are in [`R78.lean`](lean/unverified/R78.lean).

### [`R79.lean`](lean/unverified/R79.lean)

**unverified (not standalone, imports `R78.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R78'

9 declarations are in [`R79.lean`](lean/unverified/R79.lean).

### [`R8.lean`](lean/unverified/R8.lean)

**unverified (not standalone, imports `R7.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R7'

6 declarations are in [`R8.lean`](lean/unverified/R8.lean).

### [`R80.lean`](lean/unverified/R80.lean)

**unverified (not standalone, imports `R79.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R79'

3 declarations are in [`R80.lean`](lean/unverified/R80.lean).

### [`R81.lean`](lean/unverified/R81.lean)

**unverified (not standalone, imports `R80.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R80'

2 declarations are in [`R81.lean`](lean/unverified/R81.lean).

### [`R82.lean`](lean/unverified/R82.lean)

**unverified (not standalone, imports `R81.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R81'

3 declarations are in [`R82.lean`](lean/unverified/R82.lean).

### [`R83.lean`](lean/unverified/R83.lean)

**unverified (not standalone, imports `R82.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R82'

2 declarations are in [`R83.lean`](lean/unverified/R83.lean).

### [`R84.lean`](lean/unverified/R84.lean)

**unverified (not standalone, imports `R83.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R83'

1 declarations are in [`R84.lean`](lean/unverified/R84.lean).

### [`R85.lean`](lean/unverified/R85.lean)

**unverified (not standalone, imports `R84.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R84'

3 declarations are in [`R85.lean`](lean/unverified/R85.lean).

### [`R86.lean`](lean/unverified/R86.lean)

**unverified (not standalone, imports `R85.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R85'

3 declarations are in [`R86.lean`](lean/unverified/R86.lean).

### [`R87.lean`](lean/unverified/R87.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R87.lean`](lean/unverified/R87.lean).

### [`R88.lean`](lean/unverified/R88.lean)

**unverified (not standalone, imports `R87.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R87'

4 declarations are in [`R88.lean`](lean/unverified/R88.lean).

### [`R89.lean`](lean/unverified/R89.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R89.lean`](lean/unverified/R89.lean).

### [`R9.lean`](lean/unverified/R9.lean)

**unverified (not standalone, imports `R8.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R8'

8 declarations are in [`R9.lean`](lean/unverified/R9.lean).

### [`R90.lean`](lean/unverified/R90.lean)

**unverified (not standalone, imports `R89.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R89'

4 declarations are in [`R90.lean`](lean/unverified/R90.lean).

### [`R91.lean`](lean/unverified/R91.lean)

**unverified (not standalone, imports `R90.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R90'

2 declarations are in [`R91.lean`](lean/unverified/R91.lean).

### [`R92.lean`](lean/unverified/R92.lean)

**unverified (not standalone, imports `Bundle2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bundle2'

3 declarations are in [`R92.lean`](lean/unverified/R92.lean).

### [`R93.lean`](lean/unverified/R93.lean)

**unverified (not standalone, imports `R92.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R92'

4 declarations are in [`R93.lean`](lean/unverified/R93.lean).

### [`R94.lean`](lean/unverified/R94.lean)

**unverified (not standalone, imports `R93.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R93'

3 declarations are in [`R94.lean`](lean/unverified/R94.lean).

### [`R95.lean`](lean/unverified/R95.lean)

**unverified (not standalone, imports `R94.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R94'

3 declarations are in [`R95.lean`](lean/unverified/R95.lean).

### [`R96.lean`](lean/unverified/R96.lean)

**unverified (not standalone, imports `R95.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R95'

3 declarations are in [`R96.lean`](lean/unverified/R96.lean).

### [`R97.lean`](lean/unverified/R97.lean)

**unverified (not standalone, imports `R96.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R96'

3 declarations are in [`R97.lean`](lean/unverified/R97.lean).

### [`R98.lean`](lean/unverified/R98.lean)

**unverified (not standalone, imports `R97.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R97'

3 declarations are in [`R98.lean`](lean/unverified/R98.lean).

### [`R99.lean`](lean/unverified/R99.lean)

**unverified (not standalone, imports `R98.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'R98'

2 declarations are in [`R99.lean`](lean/unverified/R99.lean).

### [`Resume3.lean`](lean/Resume3.lean)

**verified (not standalone, imports `Final3.lean`).**

No named theorems or lemmas found.

### [`Round2part.lean`](lean/unverified/Round2part.lean)

**unverified — fails.**

First error

> unknown namespace `A239428.Sift`

375 declarations are in [`Round2part.lean`](lean/unverified/Round2part.lean).

### [`Round3part.lean`](lean/unverified/Round3part.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

578 declarations are in [`Round3part.lean`](lean/unverified/Round3part.lean).

### [`Scanning.lean`](lean/Scanning.lean)

**verified (not standalone, imports `AvgCore.lean`).**

6 declarations are in [`Scanning.lean`](lean/Scanning.lean).

### [`ShortCore.lean`](lean/ShortCore.lean)

**verified (not standalone, imports `AvgCore.lean`, `Pnt.lean`).**

14 declarations are in [`ShortCore.lean`](lean/ShortCore.lean).

### [`T87.lean`](lean/T87.lean)

**verified (not standalone, imports `D86.lean`).**

1 declarations are in [`T87.lean`](lean/T87.lean).

### [`Tail.lean`](lean/unverified/Tail.lean)

**unverified — fails · excluded sibling `Audit5.lean`.**

First error

> unknown module prefix 'Audit5'

27 declarations are in [`Tail.lean`](lean/unverified/Tail.lean).

### [`Tail3.lean`](lean/unverified/Tail3.lean)

**unverified (not standalone, imports `Verified3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Verified3'

65 declarations are in [`Tail3.lean`](lean/unverified/Tail3.lean).

### [`Tent.lean`](lean/unverified/Tent.lean)

**unverified (not standalone, imports `Lag.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Lag'

1 declarations are in [`Tent.lean`](lean/unverified/Tent.lean).

### [`Trial4.lean`](lean/Trial4.lean)

**verified (not standalone, imports `X4.lean`).**

2 declarations are in [`Trial4.lean`](lean/Trial4.lean).

### [`Try87.lean`](lean/unverified/Try87.lean)

**unverified (not standalone, imports `D86.lean`) — fails.**

First error

> Unknown constant `Bool.and_eq_true.mp`

3 declarations are in [`Try87.lean`](lean/unverified/Try87.lean).

### [`Try872.lean`](lean/unverified/Try872.lean)

**unverified (not standalone, imports `D86.lean`) — fails.**

First error

> maximum recursion depth has been reached
> use `set_option maxRecDepth <num>` to increase limit
> use `set_option diagnostics true` to get diagnostic information

4 declarations are in [`Try872.lean`](lean/unverified/Try872.lean).

### [`Try873.lean`](lean/Try873.lean)

**verified (not standalone, imports `D86.lean`).**

4 declarations are in [`Try873.lean`](lean/Try873.lean).

### [`Verified3.lean`](lean/unverified/Verified3.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,293 declarations are in [`Verified3.lean`](lean/unverified/Verified3.lean).

### [`Verify2.lean`](lean/Verify2.lean)

**verified.**

730 declarations are in [`Verify2.lean`](lean/Verify2.lean).

### [`X1.lean`](lean/X1.lean)

**verified (not standalone, imports `J45.lean`).**

4 declarations are in [`X1.lean`](lean/X1.lean).

### [`X2.lean`](lean/X2.lean)

**verified (not standalone, imports `X1.lean`).**

5 declarations are in [`X2.lean`](lean/X2.lean).

### [`X3.lean`](lean/X3.lean)

**verified (not standalone, imports `X2.lean`).**

4 declarations are in [`X3.lean`](lean/X3.lean).

### [`X4.lean`](lean/X4.lean)

**verified (not standalone, imports `X3.lean`).**

3 declarations are in [`X4.lean`](lean/X4.lean).

### [`avg.lean`](lean/unverified/avg.lean)

**unverified — fails.**

First error

> unknown namespace `Filter`

8 declarations are in [`avg.lean`](lean/unverified/avg.lean).

### [`avgtotal.lean`](lean/unverified/avgtotal.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

88 declarations are in [`avgtotal.lean`](lean/unverified/avgtotal.lean).

### [`avgtotalcheck.lean`](lean/avgtotalcheck.lean)

**verified.**

88 declarations are in [`avgtotalcheck.lean`](lean/avgtotalcheck.lean).

### [`base.lean`](lean/base.lean)

**verified.**

No named theorems or lemmas found.

### [`basisAll.lean`](lean/unverified/basisAll.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

27 declarations are in [`basisAll.lean`](lean/unverified/basisAll.lean).

### [`bench.lean`](lean/unverified/bench.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

No named theorems or lemmas found.

### [`bench2.lean`](lean/unverified/bench2.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

3 declarations are in [`bench2.lean`](lean/unverified/bench2.lean).

### [`bench2check.lean`](lean/bench2check.lean)

**verified.**

3 declarations are in [`bench2check.lean`](lean/bench2check.lean).

### [`bench3.lean`](lean/unverified/bench3.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

3 declarations are in [`bench3.lean`](lean/unverified/bench3.lean).

### [`bench3check.lean`](lean/bench3check.lean)

**verified.**

3 declarations are in [`bench3check.lean`](lean/bench3check.lean).

### [`bench4.lean`](lean/unverified/bench4.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

3 declarations are in [`bench4.lean`](lean/unverified/bench4.lean).

### [`bench4check.lean`](lean/bench4check.lean)

**verified.**

3 declarations are in [`bench4check.lean`](lean/bench4check.lean).

### [`benchbits.lean`](lean/unverified/benchbits.lean)

**unverified — fails.**

First error

> Application type mismatch: The argument
>   n
> has type
>   ℕ
> but is expected to have type
>   Nat
> in the application
>   Nat.testBit
>     131826845888053858879945743634255686270879041281037915284639065474110649264333394528878667627010472226755902533740885709880028965487811821875603911454293415973244472806511026857442584564491272280004694589237448406561335318252378416482937812508432168135036466774308297079410619926821456722981219513705232082612282989040767747520666744308245157172282618516131225006763314756928856769486305090914715030286431380556879686940225850830348878562002553561771791254878773893784628288370603622571724705169495764391904729932696505439285425310834122359136527247140696025411451745927977177991176249515196787705626718407103464715296527578901230370197761374678866497296254759125809954152760961918490885147622769305347662462589509474847497291731519227063534739947733908643481020269334004

No named theorems or lemmas found.

### [`benchbitscheck.lean`](lean/benchbitscheck.lean)

**verified.**

No named theorems or lemmas found.

### [`benchcheck.lean`](lean/benchcheck.lean)

**verified.**

No named theorems or lemmas found.

### [`bitcount.lean`](lean/unverified/bitcount.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

1 declarations are in [`bitcount.lean`](lean/unverified/bitcount.lean).

### [`bits.lean`](lean/unverified/bits.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

3 declarations are in [`bits.lean`](lean/unverified/bits.lean).

### [`bitscheck.lean`](lean/bitscheck.lean)

**verified.**

3 declarations are in [`bitscheck.lean`](lean/bitscheck.lean).

### [`ch.lean`](lean/unverified/ch.lean)

**unverified (not standalone, imports `Finish2.lean`) — fails.**

First error

> Unknown constant `Finset.exists_lt_card_fiber_of_mul_lt_card`

No named theorems or lemmas found.

### [`ch3.lean`](lean/ch3.lean)

**verified.**

No named theorems or lemmas found.

### [`core.lean`](lean/unverified/core.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

39 declarations are in [`core.lean`](lean/unverified/core.lean).

### [`countlem.lean`](lean/unverified/countlem.lean)

**unverified — fails.**

First error

> Function expected at
>   intervalCount
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   100001
> 
> Hint: The identifier `intervalCount` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

1 declarations are in [`countlem.lean`](lean/unverified/countlem.lean).

### [`edge.lean`](lean/unverified/edge.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

12 declarations are in [`edge.lean`](lean/unverified/edge.lean).

### [`edgeall.lean`](lean/unverified/edgeall.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

51 declarations are in [`edgeall.lean`](lean/unverified/edgeall.lean).

### [`edgeallcheck.lean`](lean/edgeallcheck.lean)

**verified.**

51 declarations are in [`edgeallcheck.lean`](lean/edgeallcheck.lean).

### [`finalhelp.lean`](lean/unverified/finalhelp.lean)

**unverified (not standalone, imports `Local6.lean`) — fails.**

First error

> Unknown identifier `tendsto_pow_const_atTop_of_one_lt`

No named theorems or lemmas found.

### [`finite.lean`](lean/unverified/finite.lean)

**unverified — fails.**

First error

> Function expected at
>   intervalCount
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   50001
> 
> Hint: The identifier `intervalCount` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

4 declarations are in [`finite.lean`](lean/unverified/finite.lean).

### [`gap.lean`](lean/unverified/gap.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

4 declarations are in [`gap.lean`](lean/unverified/gap.lean).

### [`gapcheck.lean`](lean/gapcheck.lean)

**verified (not standalone, imports `AvgCore.lean`).**

4 declarations are in [`gapcheck.lean`](lean/gapcheck.lean).

### [`hue.lean`](lean/unverified/hue.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

12 declarations are in [`hue.lean`](lean/unverified/hue.lean).

### [`huecheck.lean`](lean/huecheck.lean)

**verified (not standalone, imports `ShortCore.lean`).**

12 declarations are in [`huecheck.lean`](lean/huecheck.lean).

### [`lagAll.lean`](lean/unverified/lagAll.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

8 declarations are in [`lagAll.lean`](lean/unverified/lagAll.lean).

### [`leading.lean`](lean/leading.lean)

**verified.**

271 declarations are in [`leading.lean`](lean/leading.lean).

### [`levelbench.lean`](lean/levelbench.lean)

**verified (not standalone, imports `AvgCore.lean`).**

No named theorems or lemmas found.

### [`local1.lean`](lean/unverified/local1.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

10 declarations are in [`local1.lean`](lean/unverified/local1.lean).

### [`local10.lean`](lean/unverified/local10.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

4 declarations are in [`local10.lean`](lean/unverified/local10.lean).

### [`local11.lean`](lean/unverified/local11.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

5 declarations are in [`local11.lean`](lean/unverified/local11.lean).

### [`local12.lean`](lean/unverified/local12.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

3 declarations are in [`local12.lean`](lean/unverified/local12.lean).

### [`local13.lean`](lean/unverified/local13.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

4 declarations are in [`local13.lean`](lean/unverified/local13.lean).

### [`local14.lean`](lean/unverified/local14.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

2 declarations are in [`local14.lean`](lean/unverified/local14.lean).

### [`local15.lean`](lean/unverified/local15.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

10 declarations are in [`local15.lean`](lean/unverified/local15.lean).

### [`local16.lean`](lean/unverified/local16.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

6 declarations are in [`local16.lean`](lean/unverified/local16.lean).

### [`local17.lean`](lean/unverified/local17.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

11 declarations are in [`local17.lean`](lean/unverified/local17.lean).

### [`local18.lean`](lean/unverified/local18.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log`

3 declarations are in [`local18.lean`](lean/unverified/local18.lean).

### [`local2.lean`](lean/unverified/local2.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

12 declarations are in [`local2.lean`](lean/unverified/local2.lean).

### [`local3.lean`](lean/unverified/local3.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log`

4 declarations are in [`local3.lean`](lean/unverified/local3.lean).

### [`local4.lean`](lean/unverified/local4.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

6 declarations are in [`local4.lean`](lean/unverified/local4.lean).

### [`local5.lean`](lean/unverified/local5.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

7 declarations are in [`local5.lean`](lean/unverified/local5.lean).

### [`local6.lean`](lean/unverified/local6.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

2 declarations are in [`local6.lean`](lean/unverified/local6.lean).

### [`local7.lean`](lean/unverified/local7.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

4 declarations are in [`local7.lean`](lean/unverified/local7.lean).

### [`local8.lean`](lean/unverified/local8.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log`

7 declarations are in [`local8.lean`](lean/unverified/local8.lean).

### [`local9.lean`](lean/unverified/local9.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

5 declarations are in [`local9.lean`](lean/unverified/local9.lean).

### [`loghelp.lean`](lean/unverified/loghelp.lean)

**unverified (not standalone, imports `Local16.lean`) — fails.**

First error

> Unknown constant `Nat.log_mul_base_pow`

No named theorems or lemmas found.

### [`mass.lean`](lean/unverified/mass.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

8 declarations are in [`mass.lean`](lean/unverified/mass.lean).

### [`mod2help.lean`](lean/unverified/mod2help.lean)

**unverified (not standalone, imports `ShortCore.lean`) — fails.**

First error

> Unknown constant `Nat.primeFactors_factorial`

No named theorems or lemmas found.

### [`modcheck.lean`](lean/modcheck.lean)

**verified (not standalone, imports `AvgCore.lean`).**

17 declarations are in [`modcheck.lean`](lean/modcheck.lean).

### [`modhelp.lean`](lean/unverified/modhelp.lean)

**unverified (not standalone, imports `AvgCore.lean`) — fails.**

First error

> Unknown constant `Finset.sum_range_mul`

No named theorems or lemmas found.

### [`moduli.lean`](lean/unverified/moduli.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

17 declarations are in [`moduli.lean`](lean/unverified/moduli.lean).

### [`morehelp.lean`](lean/unverified/morehelp.lean)

**unverified (not standalone, imports `Local8.lean`) — fails.**

First error

> Unknown constant `Nat.ModEq.mul_left_cancel_iff`

No named theorems or lemmas found.

### [`original.lean`](lean/unverified/original.lean)

**unverified — contains sorry/admit, axioms outside the allowed set.**

1 declarations are in [`original.lean`](lean/unverified/original.lean).

### [`parity.lean`](lean/unverified/parity.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 1
> numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

9 declarations are in [`parity.lean`](lean/unverified/parity.lean).

### [`parityall.lean`](lean/unverified/parityall.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

60 declarations are in [`parityall.lean`](lean/unverified/parityall.lean).

### [`parityallcheck.lean`](lean/parityallcheck.lean)

**verified.**

60 declarations are in [`parityallcheck.lean`](lean/parityallcheck.lean).

### [`pointwise.lean`](lean/unverified/pointwise.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log`

21 declarations are in [`pointwise.lean`](lean/unverified/pointwise.lean).

### [`popbench.lean`](lean/popbench.lean)

**verified (not standalone, imports `Million.lean`).**

2 declarations are in [`popbench.lean`](lean/popbench.lean).

### [`popcert.lean`](lean/unverified/popcert.lean)

**unverified — fails.**

First error

> Function expected at
>   pop
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   17
> 
> Hint: The identifier `pop` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

2 declarations are in [`popcert.lean`](lean/unverified/popcert.lean).

### [`proof.r1.lean`](lean/unverified/proof.r1.lean)

**unverified — fails.**

First error

> unsolved goals
> n : ℕ
> hn : n > 1000001
> ⊢ (∃ D, 2 < (A239428.Lag.pool n D).card) ∨
>     ∃ d, 1 ≤ d ∧ d + 53 ≤ n ∧ (A239428.Lag.same n d).card ≤ 2 * (A239428.Lag.opposite n d).card

406 declarations are in [`proof.r1.lean`](lean/unverified/proof.r1.lean).

### [`proof.r2.lean`](lean/unverified/proof.r2.lean)

**unverified — fails.**

First error

> unsolved goals
> n : ℕ
> hn : n > 1000001
> hj : A239428.Scale.abrupt n
> ⊢ (∃ d ≤ n, 2 * (d + 1) + A239428.Fan.profile n d < (A239428.ordered (n - d)).card) ∨
>     (∃ D, 2 < (A239428.Lag.pool n D).card) ∨
>       ∃ d, 1 ≤ d ∧ d + 53 ≤ n ∧ (A239428.Lag.same n d).card ≤ 2 * (A239428.Lag.opposite n d).card

781 declarations are in [`proof.r2.lean`](lean/unverified/proof.r2.lean).

### [`proof.r3.lean`](lean/unverified/proof.r3.lean)

**unverified — fails.**

First error

> unsolved goals
> n : ℕ
> hn : n > 8389969
> hp : A239428.Point.Previous n
> ht : A239428.Point.Tests n
> hf : A239428.Point.Fork n
> hc : A239428.Point.Charges n
> ⊢ 1 < a n

1,339 declarations are in [`proof.r3.lean`](lean/unverified/proof.r3.lean).

### [`proofpart.lean`](lean/proofpart.lean)

**verified.**

353 declarations are in [`proofpart.lean`](lean/proofpart.lean).

### [`query.lean`](lean/unverified/query.lean)

**unverified — fails.**

First error

> unknown namespace `Filter`

No named theorems or lemmas found.

### [`querycheck.lean`](lean/unverified/querycheck.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.recOnMulOfConst`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,358 declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

### [`salvage.r1.lean`](lean/salvage.r1.lean)

**verified.**

410 declarations are in [`salvage.r1.lean`](lean/salvage.r1.lean).

### [`salvage.r2.lean`](lean/salvage.r2.lean)

**verified.**

792 declarations are in [`salvage.r2.lean`](lean/salvage.r2.lean).

### [`salvage.r3.lean`](lean/unverified/salvage.r3.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,358 declarations are in [`salvage.r3.lean`](lean/unverified/salvage.r3.lean).

### [`sb.lean`](lean/unverified/sb.lean)

**unverified (not standalone, imports `Million.lean`) — fails.**

First error

> Unknown constant `Finset.card_Ioc`

No named theorems or lemmas found.

### [`scale.lean`](lean/unverified/scale.lean)

**unverified — fails.**

First error

> Function expected at
>   SoundMask
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   s
> 
> Hint: The identifier `SoundMask` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

15 declarations are in [`scale.lean`](lean/unverified/scale.lean).

### [`scalecheck.lean`](lean/scalecheck.lean)

**verified (not standalone, imports `Pop.lean`).**

15 declarations are in [`scalecheck.lean`](lean/scalecheck.lean).

### [`segbench.lean`](lean/segbench.lean)

**verified (not standalone, imports `Scanning.lean`).**

1 declarations are in [`segbench.lean`](lean/segbench.lean).

### [`segcert.lean`](lean/unverified/segcert.lean)

**unverified — fails.**

First error

> Function expected at
>   correct
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   50001
> 
> Hint: The identifier `correct` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

21 declarations are in [`segcert.lean`](lean/unverified/segcert.lean).

### [`segdef.lean`](lean/unverified/segdef.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

No named theorems or lemmas found.

### [`segend.lean`](lean/unverified/segend.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

1 declarations are in [`segend.lean`](lean/unverified/segend.lean).

### [`segment.lean`](lean/segment.lean)

**verified (not standalone, imports `Scanning.lean`).**

8 declarations are in [`segment.lean`](lean/segment.lean).

### [`segproof.lean`](lean/unverified/segproof.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

8 declarations are in [`segproof.lean`](lean/unverified/segproof.lean).

### [`sharp.lean`](lean/unverified/sharp.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

21 declarations are in [`sharp.lean`](lean/unverified/sharp.lean).

### [`sharpcheck.lean`](lean/sharpcheck.lean)

**verified.**

21 declarations are in [`sharpcheck.lean`](lean/sharpcheck.lean).

### [`sharptotal.lean`](lean/unverified/sharptotal.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

68 declarations are in [`sharptotal.lean`](lean/unverified/sharptotal.lean).

### [`sharptotalcheck.lean`](lean/sharptotalcheck.lean)

**verified.**

68 declarations are in [`sharptotalcheck.lean`](lean/sharptotalcheck.lean).

### [`short.lean`](lean/unverified/short.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

14 declarations are in [`short.lean`](lean/unverified/short.lean).

### [`shortcheck.lean`](lean/shortcheck.lean)

**verified (not standalone, imports `AvgCore.lean`, `Pnt.lean`).**

14 declarations are in [`shortcheck.lean`](lean/shortcheck.lean).

### [`sizes.lean`](lean/unverified/sizes.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 2
> numerals are polymorphic in Lean, but the numeral `2` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

No named theorems or lemmas found.

### [`sizescheck.lean`](lean/sizescheck.lean)

**verified.**

No named theorems or lemmas found.

### [`tailseg.lean`](lean/unverified/tailseg.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

1 declarations are in [`tailseg.lean`](lean/unverified/tailseg.lean).

### [`telesc.lean`](lean/telesc.lean)

**verified (not standalone, imports `General.lean`).**

No named theorems or lemmas found.

### [`tentAll.lean`](lean/unverified/tentAll.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

1 declarations are in [`tentAll.lean`](lean/unverified/tentAll.lean).

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

48 declarations are in [`test.lean`](lean/unverified/test.lean).

### [`testcheck.lean`](lean/testcheck.lean)

**verified.**

48 declarations are in [`testcheck.lean`](lean/testcheck.lean).

### [`timepack.lean`](lean/timepack.lean)

**verified (not standalone, imports `D70.lean`).**

1 declarations are in [`timepack.lean`](lean/timepack.lean).

### [`whole.lean`](lean/unverified/whole.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a239428`

52 declarations are in [`whole.lean`](lean/unverified/whole.lean).

### [`wholecheck.lean`](lean/wholecheck.lean)

**verified.**

52 declarations are in [`wholecheck.lean`](lean/wholecheck.lean).

## Beaten and unfiled work

- [`oeis-a239428.lean`](unfiled/oeis-a239428.lean) · unfiled · Proof attempt for A239428: Number of ordered ways to write n = k + m with 0 < k <= m such that pi(2*k) - pi(k) and pi(2*m) - pi(m) are both prime, where pi(x · `type_of% @OMA.S_oeis_a239428.main` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
