import Mathlib

/-!
# Polynomials between 0 and the half circle: the constant π/2 is too small

R. Pierre, Q. I. Rahman and G. Schmeisser (J. Approx. Theory 57, 1989) asked how large `|P'|` can be on `[-1, 1]`,
if `P` is a polynomial of degree at most `n` with `0 ≤ P x ≤ √(1 - x²)` on `[-1, 1]`. They conjectured the bound
`(π/2 + o(1)) n`. This file proves that it is false (`conjecture_false`).

* `P₀ = (1 - X²) p² / 130`, where `p = 3 T₀ + 7 T₂ + 8 T₄ + 9 T₆ + 16 T₈` with Chebyshev polynomials `T_k`.
  It has degree 18, it is admissible (`admissible_P₀`), and `P₀'(1) = -1849/65`. Here `1849/65 > 9 π`.
* `lift`: if `P` is admissible, then so is `P(T_k) / k`; the derivative at 1 is multiplied by `k`.
-/

open Polynomial Real

namespace CircularMajorant

/-- `P` lies between 0 and the upper half of the unit circle on `[-1, 1]`. -/
def Admissible (P : ℝ[X]) : Prop := ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ P.eval x ∧ P.eval x ≤ √(1 - x ^ 2)

/-! ## One polynomial inequality in one variable -/

/-- `130² - (1 - y) r(y)⁴`, where `r(x²) = p(x)`. -/
private def H (y : ℝ) : ℝ := 130 ^ 2 - (1 - y) * (2048 * y ^ 4 - 3808 * y ^ 3 + 2192 * y ^ 2 - 400 * y + 11) ^ 4

/-! On each of 11 intervals `[a, b]` the polynomial `H` has only nonnegative coefficients in the powers of
`u = y - a` and `v = b - y`. -/

private lemma piece0 (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ (1/8)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = 0 + u := ⟨y - 0, by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/8) - u := ⟨(1/8) - u, by linarith, rfl⟩
  have e : H (0 + u) = 5086815779114975232 * (u ^ 0 * v ^ 17) + 690026053781988311040 * (u ^ 1 * v ^ 16) + 5776055673287010680832 * (u ^ 2 * v ^ 15) + 25932223457733210275840 * (u ^ 3 * v ^ 14) + 85949763295615947636736 * (u ^ 4 * v ^ 13) + 229020127622474049257472 * (u ^ 5 * v ^ 12) + 482381252456746208722944 * (u ^ 6 * v ^ 11) + 780347406143763177799680 * (u ^ 7 * v ^ 10) + 956507451630208432472064 * (u ^ 8 * v ^ 9) + 884459158174222876934144 * (u ^ 9 * v ^ 8) + 614461800275860126695424 * (u ^ 10 * v ^ 7) + 317793818087339449122816 * (u ^ 11 * v ^ 6) + 120139485846407420575744 * (u ^ 12 * v ^ 5) + 32154622870427191476224 * (u ^ 13 * v ^ 4) + 5780645720590185922560 * (u ^ 14 * v ^ 3) + 642373404921497124864 * (u ^ 15 * v ^ 2) + 39505366525868507136 * (u ^ 16 * v ^ 1) + 1291283949061931008 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece1 (y : ℝ) (h0 : (1/8) ≤ y) (h1 : y ≤ (1/4)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (1/8) + u := ⟨y - (1/8), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/8) - u := ⟨(1/8) - u, by linarith, rfl⟩
  have e : H ((1/8) + u) = 1291283949061931008 * (u ^ 0 * v ^ 17) + 4398287742237147136 * (u ^ 1 * v ^ 16) + 80660144383395364864 * (u ^ 2 * v ^ 15) + 1552565177534749081600 * (u ^ 3 * v ^ 14) + 12281423505318198902784 * (u ^ 4 * v ^ 13) + 55263469628277819179008 * (u ^ 5 * v ^ 12) + 163760736783713764900864 * (u ^ 6 * v ^ 11) + 344123462082936048713728 * (u ^ 7 * v ^ 10) + 534641866520284106850304 * (u ^ 8 * v ^ 9) + 629126001694105250299904 * (u ^ 9 * v ^ 8) + 567867245522389657714688 * (u ^ 10 * v ^ 7) + 394626651843441490657280 * (u ^ 11 * v ^ 6) + 210078478832857335726080 * (u ^ 12 * v ^ 5) + 84371648996321936801792 * (u ^ 13 * v ^ 4) + 24808700281613465944064 * (u ^ 14 * v ^ 3) + 5053012164932211310592 * (u ^ 15 * v ^ 2) + 638608967009694646272 * (u ^ 16 * v ^ 1) + 37801983819124834304 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece2 (y : ℝ) (h0 : (1/4) ≤ y) (h1 : y ≤ (1/2)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (1/4) + u := ⟨y - (1/4), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/4) - u := ⟨(1/4) - u, by linarith, rfl⟩
  have e : H ((1/4) + u) = 288406248620032 * (u ^ 0 * v ^ 17) + 4964319158599680 * (u ^ 1 * v ^ 16) + 39483764811759616 * (u ^ 2 * v ^ 15) + 196240551857618944 * (u ^ 3 * v ^ 14) + 690768059085881344 * (u ^ 4 * v ^ 13) + 1820233113322651648 * (u ^ 5 * v ^ 12) + 3644025988955766784 * (u ^ 6 * v ^ 11) + 5512638050376613888 * (u ^ 7 * v ^ 10) + 6237752151985094656 * (u ^ 8 * v ^ 9) + 5242273546322837504 * (u ^ 9 * v ^ 8) + 3275172277724905472 * (u ^ 10 * v ^ 7) + 1550271267284713472 * (u ^ 11 * v ^ 6) + 588398021197168640 * (u ^ 12 * v ^ 5) + 196468803599597568 * (u ^ 13 * v ^ 4) + 59557400960565248 * (u ^ 14 * v ^ 3) + 14486993408884736 * (u ^ 15 * v ^ 2) + 2277556732559360 * (u ^ 16 * v ^ 1) + 164574556848128 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece3 (y : ℝ) (h0 : (1/2) ≤ y) (h1 : y ≤ (3/4)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (1/2) + u := ⟨y - (1/2), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/4) - u := ⟨(1/4) - u, by linarith, rfl⟩
  have e : H ((1/2) + u) = 164574556848128 * (u ^ 0 * v ^ 17) + 3317978200276992 * (u ^ 1 * v ^ 16) + 31133736892366848 * (u ^ 2 * v ^ 15) + 177110758931300352 * (u ^ 3 * v ^ 14) + 676943771346141184 * (u ^ 4 * v ^ 13) + 1839496327797407744 * (u ^ 5 * v ^ 12) + 3697581879642292224 * (u ^ 6 * v ^ 11) + 5692655003223719936 * (u ^ 7 * v ^ 10) + 6944335748191485952 * (u ^ 8 * v ^ 9) + 6901550003395756032 * (u ^ 9 * v ^ 8) + 5632772580613029888 * (u ^ 10 * v ^ 7) + 3696370524918644736 * (u ^ 11 * v ^ 6) + 1867249639275626496 * (u ^ 12 * v ^ 5) + 688758255446392832 * (u ^ 13 * v ^ 4) + 174925696466944000 * (u ^ 14 * v ^ 3) + 28357882885963776 * (u ^ 15 * v ^ 2) + 2591996120137728 * (u ^ 16 * v ^ 1) + 100480491454464 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece4 (y : ℝ) (h0 : (3/4) ≤ y) (h1 : y ≤ (13/16)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (3/4) + u := ⟨y - (3/4), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/16) - u := ⟨(1/16) - u, by linarith, rfl⟩
  have e : H ((3/4) + u) = 1726241698731721412837376 * (u ^ 0 * v ^ 17) + 25550097530698651247050752 * (u ^ 1 * v ^ 16) + 174624634528235353553240064 * (u ^ 2 * v ^ 15) + 729277107429261570159411200 * (u ^ 3 * v ^ 14) + 2074227927958448504043470848 * (u ^ 4 * v ^ 13) + 4235350859601018965295366144 * (u ^ 5 * v ^ 12) + 6367404918603431133319266304 * (u ^ 6 * v ^ 11) + 7095675897429273457398382592 * (u ^ 7 * v ^ 10) + 5798378546108843670538027008 * (u ^ 8 * v ^ 9) + 3360021203399306811243757568 * (u ^ 9 * v ^ 8) + 1289458837916467258829307904 * (u ^ 10 * v ^ 7) + 305408391345148947968557056 * (u ^ 11 * v ^ 6) + 90930583205467114151346176 * (u ^ 12 * v ^ 5) + 88295946695248950115434496 * (u ^ 13 * v ^ 4) + 62542466298476995446571008 * (u ^ 14 * v ^ 3) + 24305044328425196525453312 * (u ^ 15 * v ^ 2) + 5032314493037801686171648 * (u ^ 16 * v ^ 1) + 441923052774595212869632 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece5 (y : ℝ) (h0 : (13/16) ≤ y) (h1 : y ≤ (7/8)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (13/16) + u := ⟨y - (13/16), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/16) - u := ⟨(1/16) - u, by linarith, rfl⟩
  have e : H ((13/16) + u) = 441923052774595212869632 * (u ^ 0 * v ^ 17) + 9993069301298435551395840 * (u ^ 1 * v ^ 16) + 103677121260595338369040384 * (u ^ 2 * v ^ 15) + 655159313989932048965435392 * (u ^ 3 * v ^ 14) + 2828886429123709770328440832 * (u ^ 4 * v ^ 13) + 8876504834646555169222819840 * (u ^ 5 * v ^ 12) + 21004466328978106219881299968 * (u ^ 6 * v ^ 11) + 38359311822435343364855431168 * (u ^ 7 * v ^ 10) + 54827223898748412215506763776 * (u ^ 8 * v ^ 9) + 61771061105023322819724836864 * (u ^ 9 * v ^ 8) + 54925358578730049551867052032 * (u ^ 10 * v ^ 7) + 38366526232935407156216201216 * (u ^ 11 * v ^ 6) + 20815626345211841545295101952 * (u ^ 12 * v ^ 5) + 8595219872389655461600690176 * (u ^ 13 * v ^ 4) + 2610735383549139447191699456 * (u ^ 14 * v ^ 3) + 550108289556521307418394624 * (u ^ 15 * v ^ 2) + 71852326537945720102584320 * (u ^ 16 * v ^ 1) + 4383794914556232385691648 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece6 (y : ℝ) (h0 : (7/8) ≤ y) (h1 : y ≤ (15/16)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (7/8) + u := ⟨y - (7/8), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/16) - u := ⟨(1/16) - u, by linarith, rfl⟩
  have e : H ((7/8) + u) = 4383794914556232385691648 * (u ^ 0 * v ^ 17) + 77196700556966181010931712 * (u ^ 1 * v ^ 16) + 635618273860848681951952896 * (u ^ 2 * v ^ 15) + 3251240900118458304282230784 * (u ^ 3 * v ^ 14) + 11576598203057203243519049728 * (u ^ 4 * v ^ 13) + 30468369726557543379362643968 * (u ^ 5 * v ^ 12) + 61419042187921673165702430720 * (u ^ 6 * v ^ 11) + 96938210903341458236647669760 * (u ^ 7 * v ^ 10) + 121383455801862433715299287040 * (u ^ 8 * v ^ 9) + 121388184356873100199993540608 * (u ^ 9 * v ^ 8) + 97038165454559708055626317824 * (u ^ 10 * v ^ 7) + 61706082783022904787521765376 * (u ^ 11 * v ^ 6) + 30847379213602811211027578880 * (u ^ 12 * v ^ 5) + 11870543861505210559257116672 * (u ^ 13 * v ^ 4) + 3394430660179249016980111360 * (u ^ 14 * v ^ 3) + 678977079772353799724728320 * (u ^ 15 * v ^ 2) + 84678945790674130207506432 * (u ^ 16 * v ^ 1) + 4946224001179597085343744 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece7 (y : ℝ) (h0 : (15/16) ≤ y) (h1 : y ≤ (31/32)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (15/16) + u := ⟨y - (15/16), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/32) - u := ⟨(1/32) - u, by linarith, rfl⟩
  have e : H ((15/16) + u) = 648311472282612149170175213568 * (u ^ 0 * v ^ 17) + 10982423151868990006560326418432 * (u ^ 1 * v ^ 16) + 87443566076356931820754116280320 * (u ^ 2 * v ^ 15) + 434486462665621730647029453946880 * (u ^ 3 * v ^ 14) + 1508353631119449865920761187794944 * (u ^ 4 * v ^ 13) + 3880903672750992891080705335885824 * (u ^ 5 * v ^ 12) + 7659602959721610531161915642609664 * (u ^ 6 * v ^ 11) + 11838331007167936825710782145626112 * (u ^ 7 * v ^ 10) + 14496429171155712170305921530986496 * (u ^ 8 * v ^ 9) + 14134427198706735500213982265868288 * (u ^ 9 * v ^ 8) + 10964340922355638985001521008082944 * (u ^ 10 * v ^ 7) + 6721827543897158312612086941745152 * (u ^ 11 * v ^ 6) + 3213427705054747884916666330513408 * (u ^ 12 * v ^ 5) + 1171312480514086700170178824503296 * (u ^ 13 * v ^ 4) + 313921238082885076772413413261312 * (u ^ 14 * v ^ 3) + 58194895874740048674443017322496 * (u ^ 15 * v ^ 2) + 6650175204552232613083864891392 * (u ^ 16 * v ^ 1) + 351995514095291564031144361984 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece8 (y : ℝ) (h0 : (31/32) ≤ y) (h1 : y ≤ (63/64)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (31/32) + u := ⟨y - (31/32), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/64) - u := ⟨(1/64) - u, by linarith, rfl⟩
  have e : H ((31/32) + u) = 46136756023498055880690153813966848 * (u ^ 0 * v ^ 17) + 740661396393665308426534752733888512 * (u ^ 1 * v ^ 16) + 5564956518281044217709795790163017728 * (u ^ 2 * v ^ 15) + 25973514144211910771650703680698580992 * (u ^ 3 * v ^ 14) + 84278011470830060152204818700004491264 * (u ^ 4 * v ^ 13) + 201571347775764569532129716992017956864 * (u ^ 5 * v ^ 12) + 367585475336993785952883267433685581824 * (u ^ 6 * v ^ 11) + 521370513215071679790192724920202428416 * (u ^ 7 * v ^ 10) + 581372077788517428953452864341595389952 * (u ^ 8 * v ^ 9) + 511567237476597259790428023444694106112 * (u ^ 9 * v ^ 8) + 354341669886470794527205450113443954688 * (u ^ 10 * v ^ 7) + 191504172914722144728465172752494493696 * (u ^ 11 * v ^ 6) + 79445492651278070319458796050470404096 * (u ^ 12 * v ^ 5) + 24638359233308765203075455082343432192 * (u ^ 13 * v ^ 4) + 5478992917571242883671908686894202880 * (u ^ 14 * v ^ 3) + 816243731497923795144408975525543936 * (u ^ 15 * v ^ 2) + 72065753104822926412274896950263808 * (u ^ 16 * v ^ 1) + 2829191502829069367143158496886784 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece9 (y : ℝ) (h0 : (63/64) ≤ y) (h1 : y ≤ (127/128)) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (63/64) + u := ⟨y - (63/64), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/128) - u := ⟨(1/128) - u, by linarith, rfl⟩
  have e : H ((63/64) + u) = 370827788658811780090188070503944552448 * (u ^ 0 * v ^ 17) + 4733207415322025086944948151318097166336 * (u ^ 1 * v ^ 16) + 26870349231856164298373199367448322637824 * (u ^ 2 * v ^ 15) + 87898810590302715139162054792179152322560 * (u ^ 3 * v ^ 14) + 177343151565372585939627419617455090171904 * (u ^ 4 * v ^ 13) + 212935608057611078811577691138846242111488 * (u ^ 5 * v ^ 12) + 124887960239764161655329615432945776984064 * (u ^ 6 * v ^ 11) + 53442012367359491863355053502504242249728 * (u ^ 7 * v ^ 10) + 331452900554413623300885464588372687192064 * (u ^ 8 * v ^ 9) + 1071222275584503945924730345934026182754304 * (u ^ 9 * v ^ 8) + 1855696521499175215208470389939858495766528 * (u ^ 10 * v ^ 7) + 2093266288574864206827274054895448474255360 * (u ^ 11 * v ^ 6) + 1650595438067468413929580762001811586416640 * (u ^ 12 * v ^ 5) + 927748897539479602642585028699438503165952 * (u ^ 13 * v ^ 4) + 367204394838768193446601205884867810689024 * (u ^ 14 * v ^ 3) + 97793048405495297931577810388995635412992 * (u ^ 15 * v ^ 2) + 15789736158556666190970866268705549975552 * (u ^ 16 * v ^ 1) + 1171131409095471522722123686804920991744 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma piece10 (y : ℝ) (h0 : (127/128) ≤ y) (h1 : y ≤ 1) : 0 ≤ H y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = (127/128) + u := ⟨y - (127/128), by linarith, by ring⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, 0 ≤ v ∧ v = (1/128) - u := ⟨(1/128) - u, by linarith, rfl⟩
  have e : H ((127/128) + u) = 1171131409095471522722123686804920991744 * (u ^ 0 * v ^ 17) + 24028731750689365581581339082661763743744 * (u ^ 1 * v ^ 16) + 229616977879618488181345375412295055704064 * (u ^ 2 * v ^ 15) + 1358468566698256056443070153025107458523136 * (u ^ 3 * v ^ 14) + 5577772240383686367109420737031834152468480 * (u ^ 4 * v ^ 13) + 16880812538929032873430439079693439121489920 * (u ^ 5 * v ^ 12) + 39022478328176568470392904370872383103303680 * (u ^ 6 * v ^ 11) + 70423323933593630088274790901369181220896768 * (u ^ 7 * v ^ 10) + 100508120893077878224307544740796279216406528 * (u ^ 8 * v ^ 9) + 114147675563312432560974251920776401285808128 * (u ^ 9 * v ^ 8) + 103207838258920156437570092352503784126021632 * (u ^ 10 * v ^ 7) + 73899154101199219974524583690885258102702080 * (u ^ 11 * v ^ 6) + 41405046378508108167978700206685254726975488 * (u ^ 12 * v ^ 5) + 17778110388887351092830489184210776938774528 * (u ^ 13 * v ^ 4) + 5650796721096360092348368373482069503770624 * (u ^ 14 * v ^ 3) + 1253227300418724606137239036614539692998656 * (u ^ 15 * v ^ 2) + 173192171902247437911384194828437504917504 * (u ^ 16 * v ^ 1) + 11231976564382539126037169659368911667200 * (u ^ 17 * v ^ 0) := by
    rw [hv', H]; ring
  rw [e]; positivity

private lemma H_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ H y := by
  rcases le_total y (1/8) with h | h; · exact piece0 y h0 h
  rcases le_total y (1/4) with h' | h'; · exact piece1 y h h'
  rcases le_total y (1/2) with h | h; · exact piece2 y h' h
  rcases le_total y (3/4) with h' | h'; · exact piece3 y h h'
  rcases le_total y (13/16) with h | h; · exact piece4 y h' h
  rcases le_total y (7/8) with h' | h'; · exact piece5 y h h'
  rcases le_total y (15/16) with h | h; · exact piece6 y h' h
  rcases le_total y (31/32) with h' | h'; · exact piece7 y h h'
  rcases le_total y (63/64) with h | h; · exact piece8 y h' h
  rcases le_total y (127/128) with h' | h'; · exact piece9 y h h'
  exact piece10 y h' h1

/-! ## The polynomial of degree 18 -/

/-- `p = 3 T₀ + 7 T₂ + 8 T₄ + 9 T₆ + 16 T₈`, written out. -/
noncomputable def p : ℝ[X] := C 2048 * X ^ 8 - C 3808 * X ^ 6 + C 2192 * X ^ 4 - C 400 * X ^ 2 + C 11

/-- The example `(1 - X²) p² / 130`. -/
noncomputable def P₀ : ℝ[X] := C (1 / 130) * ((1 - X ^ 2) * p ^ 2)

/-- `p` in terms of Chebyshev polynomials: `p(cos t) = 3 + 7 cos 2t + 8 cos 4t + 9 cos 6t + 16 cos 8t`. -/
theorem p_cos (t : ℝ) :
    p.eval (cos t) = 3 + 7 * cos (2 * t) + 8 * cos (4 * t) + 9 * cos (6 * t) + 16 * cos (8 * t) := by
  have h2 := cos_two_mul t
  have h4 : cos (4 * t) = 2 * cos (2 * t) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have h6 : cos (6 * t) = 4 * cos (2 * t) ^ 3 - 3 * cos (2 * t) := by rw [← cos_three_mul]; ring_nf
  have h8 : cos (8 * t) = 2 * cos (4 * t) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  rw [h8, h6, h4, h2]
  simp only [p, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem admissible_P₀ : Admissible P₀ := by
  rintro x ⟨h1, h2⟩
  have hx : 0 ≤ 1 - x ^ 2 := by nlinarith
  have e : P₀.eval x = 1 / 130 * ((1 - x ^ 2) * p.eval x ^ 2) := by simp [P₀]
  rw [e]
  refine ⟨by positivity, Real.le_sqrt_of_sq_le ?_⟩
  have h := H_nonneg (sq_nonneg x) (by linarith)
  have hp : p.eval x = 2048 * (x ^ 2) ^ 4 - 3808 * (x ^ 2) ^ 3 + 2192 * (x ^ 2) ^ 2 - 400 * x ^ 2 + 11 := by
    simp only [p, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [H, ← hp] at h
  nlinarith [mul_nonneg hx h]

theorem natDegree_p : p.natDegree = 8 := by unfold p; compute_degree!

theorem natDegree_P₀ : P₀.natDegree = 18 := by
  have h2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hp : p ≠ 0 := fun h => by simpa [h] using natDegree_p
  have hq : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h => by simp [h] at h2
  rw [P₀, natDegree_C_mul (by norm_num), natDegree_mul hq (pow_ne_zero 2 hp), natDegree_pow, h2, natDegree_p]

theorem deriv_P₀ : P₀.derivative.eval 1 = -(1849 / 65) := by
  simp [P₀, p, derivative_mul, derivative_pow]; norm_num

/-! ## Lifting to higher degrees -/

private lemma abs_sin_nat_mul_le (k : ℕ) (t : ℝ) : |sin (k * t)| ≤ k * |sin t| := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    calc |sin (k * t) * cos t + cos (k * t) * sin t|
        ≤ |sin (k * t)| * |cos t| + |cos (k * t)| * |sin t| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |sin (k * t)| * 1 + 1 * |sin t| := by
          gcongr
          · exact abs_cos_le_one _
          · exact abs_cos_le_one _
      _ ≤ (k + 1) * |sin t| := by linarith

/-- `P(T_k) / k`, where `T_k` is the Chebyshev polynomial. -/
noncomputable def lift (P : ℝ[X]) (k : ℕ) : ℝ[X] := C (1 / k : ℝ) * P.comp (Chebyshev.T ℝ k)

theorem Admissible.lift {P : ℝ[X]} (hP : Admissible P) {k : ℕ} (hk : k ≠ 0) :
    Admissible (CircularMajorant.lift P k) := by
  rintro x ⟨h1, h2⟩
  have hk' : (0 : ℝ) < k := by positivity
  obtain ⟨t, rfl⟩ : ∃ t, cos t = x := ⟨arccos x, cos_arccos h1 h2⟩
  have e : (CircularMajorant.lift P k).eval (cos t) = 1 / k * P.eval (cos (k * t)) := by
    have := Chebyshev.T_real_cos t (k : ℤ)
    simp only [Int.cast_natCast] at this
    simp only [CircularMajorant.lift, eval_mul, eval_C, eval_comp, this]
  have s : ∀ a : ℝ, √(1 - cos a ^ 2) = |sin a| := fun a => by
    rw [← sin_sq, sqrt_sq_eq_abs]
  obtain ⟨h3, h4⟩ := hP (cos (k * t)) ⟨neg_one_le_cos _, cos_le_one _⟩
  rw [s] at h4
  rw [e, s]
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hk']
  exact h4.trans (abs_sin_nat_mul_le k t)

theorem natDegree_lift (P : ℝ[X]) {k : ℕ} (hk : k ≠ 0) :
    (lift P k).natDegree = P.natDegree * k := by
  have : (1 / k : ℝ) ≠ 0 := by positivity
  rw [lift, natDegree_C_mul this, natDegree_comp, Chebyshev.natDegree_T]; simp

theorem deriv_lift (P : ℝ[X]) {k : ℕ} (hk : k ≠ 0) :
    (lift P k).derivative.eval 1 = k * P.derivative.eval 1 := by
  have h : (derivative (Chebyshev.T ℝ k)).eval 1 = (k : ℝ) ^ 2 := by
    have := Chebyshev.derivative_T_eval_one (R := ℝ) (k : ℤ)
    simpa using this
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [lift, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, eval_mul, eval_C, eval_comp,
    Chebyshev.T_eval_one, h]
  field_simp

/-! ## The conjecture is false -/

/-- `1849/1170 > π/2`. -/
theorem constant_gt : π / 2 < 1849 / 1170 := by have := pi_lt_d4; norm_num at this ⊢; linarith

/-- For every multiple `n = 18 k` there is an admissible polynomial of degree exactly `n` with
`P'(1) = -(1849/1170) n`, and `1849/1170 > π/2`. -/
theorem example_multiple (k : ℕ) (hk : k ≠ 0) : ∃ P : ℝ[X], P.natDegree = 18 * k ∧ Admissible P ∧
    P.derivative.eval 1 = -(1849 / 1170 * ((18 * k : ℕ) : ℝ)) := by
  refine ⟨lift P₀ k, by rw [natDegree_lift _ hk, natDegree_P₀], admissible_P₀.lift hk, ?_⟩
  rw [deriv_lift _ hk, deriv_P₀]; push_cast; ring

/-- All large degrees, not only the multiples of 18. -/
theorem example_all : ∀ n : ℕ, 5000 ≤ n → ∃ P : ℝ[X], P.natDegree ≤ n ∧ Admissible P ∧
    (π / 2 + 1 / 1000) * n < |P.derivative.eval 1| := by
  intro n hn
  have hk : n / 18 ≠ 0 := by omega
  obtain ⟨P, h1, h2, h3⟩ := example_multiple (n / 18) hk
  refine ⟨P, by omega, h2, ?_⟩
  have h4 : (n : ℝ) ≤ ((18 * (n / 18) : ℕ) : ℝ) + 17 := by exact_mod_cast (by omega : n ≤ 18 * (n / 18) + 17)
  have h5 : (5000 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 := pi_lt_d4
  rw [h3, abs_neg]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  nlinarith [mul_lt_mul_of_pos_right h6 (by linarith : (0 : ℝ) < n)]

/-- **The conjecture is false**: it is not true that for every `ε > 0` and all large `n`, every polynomial `P` of
degree at most `n` with `0 ≤ P x ≤ √(1 - x²)` on `[-1, 1]` has `|P'(x)| ≤ (π/2 + ε) n` on `[-1, 1]`. -/
theorem conjecture_false : ¬ ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ P : ℝ[X], P.natDegree ≤ n → Admissible P →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.derivative.eval x| ≤ (π / 2 + ε) * n := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 1000) (by norm_num)
  obtain ⟨P, h1, h2, h3⟩ := example_all (max N 5000) (le_max_right _ _)
  exact absurd (hN _ (le_max_left _ _) P h1 h2 1 ⟨by norm_num, le_rfl⟩) (not_le.2 h3)

end CircularMajorant

#print axioms CircularMajorant.example_multiple
#print axioms CircularMajorant.example_all
#print axioms CircularMajorant.conjecture_false
