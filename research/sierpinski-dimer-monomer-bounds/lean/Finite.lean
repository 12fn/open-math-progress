-- Printed by lean/bind.py. Each row is checked against the enumeration.
import Packed
open Packed

set_option maxHeartbeats 10000000

theorem checked3 :
    validate 3 (result 3) = true ∧ small 3 (result 3) = true ∧
    (List.range 4).map (entry 3 (result 3)) =
     [4,
      4,
      3,
      2] := by decide +kernel

theorem checked4 :
    validate 4 (result 4) = true ∧ small 4 (result 4) = true ∧
    (List.range 5).map (entry 4 (result 4)) =
     [51,
      57,
      62,
      60,
      54] := by decide +kernel

theorem checked5 :
    validate 5 (result 5) = true ∧ small 5 (result 5) = true ∧
    (List.range 6).map (entry 5 (result 5)) =
     [2460,
      3168,
      3990,
      4852,
      5683,
      6204] := by decide +kernel

theorem checked6 :
    validate 6 (result 6) = true ∧ small 6 (result 6) = true ∧
    (List.range 7).map (entry 6 (result 6)) =
     [513619,
      741295,
      1052796,
      1468766,
      2005250,
      2669682,
      3436360] := by decide +kernel

theorem checked7 :
    validate 7 (result 7) = true ∧ small 7 (result 7) = true ∧
    (List.range 8).map (entry 7 (result 7)) =
     [509709696,
      807611616,
      1265715720,
      1960234704,
      2996169264,
      4512917172,
      6684235137,
      9708907770] := by decide +kernel

theorem checked8 :
    validate 8 (result 8) = true ∧ small 8 (result 8) = true ∧
    (List.range 9).map (entry 8 (result 8)) =
     [2590569730617,
      4445338095807,
      7567591827294,
      12774208068696,
      21368758353570,
      35398972285518,
      58024008012388,
      94012348960576,
      150373161944124] := by decide +kernel

theorem checked9 :
    validate 9 (result 9) = true ∧ small 9 (result 9) = true ∧
    (List.range 10).map (entry 9 (result 9)) =
     [71972142178289680,
      132378987334059520,
      242016743266891320,
      439662708000887600,
      793419966228012500,
      1421802986439858960,
      2529009844268323270,
      4463047540538677780,
      7809877403758982745,
      13542767786741386760] := by decide +kernel

theorem checked10 :
    validate 10 (result 10) = true ∧ small 10 (result 10) = true ∧
    (List.range 11).map (entry 10 (result 10)) =
     [11572569464349559854105,
      22633733735700268719105,
      44057344612883230476840,
      85337719273443022419870,
      164453226502370181716790,
      315233673895536989475150,
      600914496144676524969312,
      1138866872297438646217980,
      2145315183550613165270268,
      4015408072660487443008252,
      7465055301517964189263776] := by decide +kernel

theorem checked11 :
    validate 11 (result 11) = true ∧ small 11 (result 11) = true ∧
    (List.range 12).map (entry 11 (result 11)) =
     [11332749125368045400133079296,
      23418847565765161134920559360,
      48209490146005704196476623424,
      98852613136422861645460500864,
      201874164290769851798499523680,
      410539373916591040864252704288,
      831286154891853069756426923880,
      1675726732766180357736221858832,
      3362346326462102158738505927772,
      6714158280726102978401936865460,
      13340328424508859125018071429819,
      26367847685534977376599806102090] := by decide +kernel

theorem checked12 :
    validate 12 (result 12) = true ∧ small 12 (result 12) = true ∧
    (List.range 13).map (entry 12 (result 12)) =
     [70775590368575601248957366910425851,
      153731567994965831147014002715964041,
      332869896516036931706152699153020390,
      718431876737820863652417366016785044,
      1545475436061067626392469896009480294,
      3313354040540449153289313057840575442,
      7078876517269808550825283243233203572,
      15069909064987213312060187812126110760,
      31964139980883223064429743152411743988,
      67542129456299854245441259002149562428,
      142165961593567133440349207151664158344,
      298038005436577269805682185554834320304,
      622220746534543243824469106269343046280] := by decide +kernel
