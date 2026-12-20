## 2026-12-19 18:12 UTC
Read the parent index and proof, allv2 descent, grind3 construction, audits and checker logic. Using read-only imports of the original Cup files compiled locally. First objective is to derive exports, splitting, shaving and arbitrary target descent in the existing game, then use the shortest sufficient certificate chains.

## 18:19 UTC
Kernel checked Export.lean, Replay.lean, Transport.lean, Descent.lean, Closure.lean. Z is a suspended export with a stem of l ancestors, no sink yet. The splitting and shaving lemmas leave *every* surviving stack ready. The descent embeds the stem isometrically, even for ordinary Z, then collects in the actual tree. Partial descents handle any run length. SmallData.lean checked for the depth-16 plan. Original Cup.Main build in progress. For further depths the next obstacle is checking the grind3 bank economically. The old replay on a list of ~1024 moves has high kernel cost.

## 18:22 UTC
The small derivation uses 59 off-tree direct certificates and 73 ordinary bands plus short mixed states. The final four exports per distance close a column by induction with four-layer conversions at all weights from 76. Investigating a faster packed-integer kernel replay for grind3 bank witnesses. Heap.lean proves the distance test from the two shifts to the common ancestor. Prototype timed 4.27 s for four truncated samples, without soundness proof at that point.

## 18:35 UTC
Replaced the development target of depth 16 by 100, using fastZ and fastBand on expanded bank moves. Packed.lean and Bank.lean check the move semantics, ancestor test, endpoints and initial/final configurations. Packing.lean, Exchange.lean and Groups.lean checked. They prove the exact packing lemma, realization by Cross, group subdivision and [F3]. Working on the arithmetic of the large construction.

## 18:47 UTC
Root rebuild completed. Tall, Chains, Columns checked with depth 100. Thus all h >= 4 through depth 100, including every vertex for 4 <= h <= 100. Design.layout checked for both band and export parameters. Need the weight induction, the export construction including tails, and middle finite coverage. Working on the four donors and the band theorem.

## 18:49 UTC
Printed axioms for bounded and finite_range, standard three only. Inventory.tally_ok counts four kinds on the replayed configuration. Primer89, Primer90 and Primer199 checked. To keep large witnesses small, upper donor weights can also come from the already checked level-53 mix states if the next cutoff is lowered to 2^39. Donor.lean has a packing result for arbitrary incoming packets.

## 19:00 UTC
All four [F1] donors and the unconditional band theorem passed (Cup.Large.bandTheorem). The 200 donor needed 10 independently checked chunks to avoid a kernel recursion limit. No change to [F1]. Above 2^46 use floor(sqrt(w)/10) to simplify the level estimates. Working toward [F2], ZP is a suspended export with an empty stem, sufficient for all sink substitutions.

## 19:10 UTC
TailReplay.lean checks long stems using compact indices with an explicit proof of the four possible distance cases. Segment.lean proves collection onto any interval point. Plus.lean proves the stronger splitting and shaving rules. Assembling the remaining path charges and the upper supplies.

## 19:23 UTC
Half and Assembly pass. Large.export_all and Large.exportTheorem pass with just the three standard axioms. Finish.lean proves high and of_middle, reducing the full statement to four Z exports for each remaining c. The full grind3 data contain over 110,000 distinct height-7 plays before selection, so a direct expansion is costly. Exploring an alternative for large h. Shave each difficult left sibling to m' so its remaining leaves are 4 to 7 levels above the target. Export to right leaves using large weights. Each packet should then make a right leaf of load 4..8 ready. Can split a T3 receiver to make that special load. This could give all vertices at all sufficiently large heights, leaving only finitely many actual trees.

## 19:31 UTC
The new relay argument works. Cup.veryTall and Cup.outside are checked with only propext, Classical.choice and Quot.sound. Every target above height 65485 is solved. In the height 65486 base, stage the target half, where a sibling of the target path with local target depth t can be shaved down to t-7 through t-4 and its survivors prepared for any remote leaf. Their depth deficits d are 4..8. A remote leaf of load d then becomes ready for the actual target. The right half supplies one such leaf per request using Extra.cutBlock, the adjusted Design.layout, Half, Assembly, Relay.harvest. The number of requests is bounded by using ordinary large exports on the top levels. Near, Waiting and Deliver implement the transfers and final jumps. Above the base use A.next. This bypasses [F5] and [F6] for the infinite range. Remaining unconditional gap includes depths 101..h in h=101..65485.

## 19:42 UTC
Improved cutoff. Buffer.lean uses variable splits of a fixed reserve. A swap of the two extreme packet sizes moves three cups, and two unit swaps settle the remainder. Kits checks the tighter counts with four extra donors and the two sets of upper plays for levels 31 and 37. Core.lean decouples the supply criterion from the layout and charge. Medium.improvedExport (namespace Cup.Large) gives all weights from 5400 on. Cup.veryTall now covers heights >= 5307. Cup.deep covers h >= 2746 with h + depth >= 5408. For the transfer we only need to list vertices strictly shallower than the target in the staged tree. The new Middle condition needs c=102 through 2700, m=c-2..c+1 and m+c<5400.

## 19:57 UTC
Seven.lean checked. Fingerprint, Allocation, Records, Layer, Cargo and Seven verify each arithmetic record, including the exact receiver loads and conservation of the stock. choose.py found a sparse replacement for the large grind3 tables above c=724. It uses 2875 width-4 bands, 42 width-7 bands and 1976 exports. row_data.py generated 4893 recipe proofs and 56 underlying direct plays. Testing the data now. Next step is to prove the column closures using ZP.shave.

## 20:08 UTC
Timed rebuild started 19:58:40 UTC. The sparse tables use a checked flat range from 746 through 3620, and ZP rather than ordinary Z for all its columns. Climb.lean passed. close_rows.py wrote all the jumps and columns. Testing RecordData and tables. Looking for ways to further reduce the finite gap. With a tighter test for packing identical receivers the original choice of 15/6/7/8/9 still leaves 265 holes in an X scan at c=102..745. Studying more flexible initial loads from T7.

## 20:17 UTC
The smaller construction appears sufficient to finish the whole problem. lowplan.py found every remaining path. The larger tables and Reduction.lean passed in the development build. The timed rebuild is at Cup/Data/Mix20. The new Plates.lean replays 240-cup groups, with counts of the arbitrary preloads checked by directly computing the final population. Flex.lean verifies the same three kinds of packing as Records but accepts these more general receiver groups. low_data.py generated 1,231 such records, 249 ingredient plays including 130 new height-7 plays, and 100 additional bank plays. Span.lean and the underlying verified arithmetic lemmas passed. Now checking the data, the final column terms and a graph-theoretic restatement.

## 20:26 UTC
All seven FlexData files passed. The optional test_checks.py reduced three positive checks and twelve deliberate rejections with decide +kernel. The graph statement now uses a separate graph game formulation, with the transfer proved in GraphGame.lean. The original Python checker passed on its own data, independently of the new records. The timed build has finished the parent project, and is at the last BankData file. The separate development build is processing the additional short witnesses.

## 20:37 UTC
Full statement proved in the development build. All.lean closes the remaining interval without any assumption. Cup.middleExports, Cup.allExports, Cup.allTargets, Cup.Solvable.graph and Cup.stackable all report exactly propext, Classical.choice, Quot.sound. The full-height graph theorem is in terms of Mathlib's SimpleGraph.dist and Nat.card. There is no remaining open proof obligation. The separate measured clean rebuild is running through the upper play modules. The final documentation will record its time, peak RSS and the complete Main.lean output.

## 20:49 UTC
Timed build has passed the original root proof, all eight donors, all four sets of upper exports, the infinite construction, the alternative relay proof and the finite checkers. It is currently checking RecordData. There are 177 local Lean modules reachable from Main.lean. The new packing tables have 4,893 rows in RecordData and 1,231 rows in FlexData. All were checked in development. The source digests still agree with the saved development list. Will compare again after the build regenerates the remaining tables.

## 21:05 UTC
The measured build has checked the upper intervals, both types of donor preparation and all 6,124 aggregate records. The last regeneration comparison differed in 26 ShortData files only by a blank line after the namespace. Removing that blank line in memory reproduced every recorded digest. No changes to any data or proof terms. The measured build is checking the regenerated short plays now, followed by LTable, LowTable, All and Main. Removed the duplicate development objects.

## 21:17 UTC
Finished. The clean command ended at 21:16:19 UTC with exit 0. GNU time recorded 1:17:38 wall time and 12,822,656 KiB maximum RSS. All 46 parent modules and 177 local Lean modules were compiled from source. The development and clean results agree. A fresh lean -j1 Main.lean with OBJ=rebuild reproduced the report byte for byte. Checked all 43 axiom lists, the two final signatures, the local source import inventory and 15 kernel regression cases. The 6,124 packing records and the four-height continuations close all 2,599 columns from 102 to 2,700. Larger distances follow from improvedExport. No missing case remains. See STATUS.md and faithfulness.md.
