# oeis-a261310

A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1.

[Left to Solve](https://lefttosolve.com/p/oeis-a261310) · [OEIS A261310](https://oeis.org/A261310)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T10:27:10Z
- Time spent · 712 min
- Outcome · checkpoint → checkpoint → checkpoint → checkpoint → checkpoint → released (gap)

**Approach.** For consecutive zeros b<n write P=10b+9, B=floor(sqrt(11P+10)), g(i)=gcd(a(i),10i+9). Use the constant candidate on unit steps, divisibility at jumps, the verified prefix through the 64th zero, weighted separation of reduced fractions, local prime support restrictions and bounds after deleting selected jumps. Cut the event list into stretches whose sizes have common multiples at most B. A composite output forces every cut product to exceed P^112.

**Where it broke.** ZeroSpacing.of_cut_products requires a uniform upper bound. In particular it would suffice to find E ⊆ events b n with CutCover b n E (B b) and ∏ i ∈ E, g i ≤ (X b)^112 for every ConstrainedCycle. Each uncut stretch has drift less than B, but no estimate controls the accumulated product of the cuts when the prime factors change arbitrarily. The analogous prefix bound before the first crossing of P/16 also remains unproved.

**Salvage.** `ZeroSpacing.step`, `ZeroSpacing.reset`, `ZeroSpacing.charge`, `ZeroSpacing.dec_mod`, `ZeroSpacing.budget`, `ZeroSpacing.small_gap`, `ZeroSpacing.Cycle.pos_g`, `ZeroSpacing.Cycle.advance`, `ZeroSpacing.Cycle.decrease`, `ZeroSpacing.Cycle.size`, `ZeroSpacing.Cycle.hstep`, `ZeroSpacing.Cycle.separation`, `ZeroSpacing.jmono`, `ZeroSpacing.Cycle.anchored`, `ZeroSpacing.Cycle.first_large`, `ZeroSpacing.Cycle.scale`, `ZeroSpacing.Cycle.crossings`, `ZeroSpacing.Cycle.many_jumps`, `ZeroSpacing.Cycle.candidate_cap`, `ZeroSpacing.Cycle.time_bound`, `ZeroSpacing.Cycle.composite_needs_jumps`, `ZeroSpacing.Cycle.previous`, `ZeroSpacing.Cycle.before`, `ZeroSpacing.Cycle.jump_comp`, `ZeroSpacing.Cycle.exp_bound`, `ZeroSpacing.Cycle.one_small`, `ZeroSpacing.Cycle.pair_step`, `ZeroSpacing.Cycle.pair_bound`, `ZeroSpacing.Cycle.at_least_81`, `ZeroSpacing.Cycle.cut`, `ZeroSpacing.Cycle.reverse_step`, `ZeroSpacing.Cycle.large_jump`, `ZeroSpacing.Cycle.pre_bound`, `ZeroSpacing.Cycle.group`, `ZeroSpacing.Cycle.single`, `ZeroSpacing.Cycle.block2`, `ZeroSpacing.Cycle.block3`, `ZeroSpacing.Cycle.block4`, `ZeroSpacing.Cycle.block5`, `ZeroSpacing.Cycle.block6`, `ZeroSpacing.Cycle.block7`, `ZeroSpacing.Cycle.block8`, `ZeroSpacing.Cycle.at_least_142`, `ZeroSpacing.Cycle.no_large`, `ZeroSpacing.Cycle.find_large`, `ZeroSpacing.Cycle.inside`, `ZeroSpacing.Cycle.first_two`, `ZeroSpacing.mem_triangle`, `ZeroSpacing.tri_size`, `ZeroSpacing.tri_empty`, `ZeroSpacing.Cycle.divide`, `ZeroSpacing.Cycle.jump_tree`, `ZeroSpacing.sum_floor`, `ZeroSpacing.sq_card`, `ZeroSpacing.cover`, `ZeroSpacing.tri_lower`, `ZeroSpacing.Cycle.quadratic`, `ZeroSpacing.Cycle.jump_lower`, `ZeroSpacing.mono_L`, `ZeroSpacing.Cycle.count_big`, `ZeroSpacing.Cycle.no_big`, `ZeroSpacing.Cycle.oversized`, `ZeroSpacing.Cycle.dichotomy`, `ZeroSpacing.positive_residue`, `ZeroSpacing.Cycle.residue`, `ZeroSpacing.Cycle.common_multiple`, `ZeroSpacing.Cycle.lost`, `ZeroSpacing.Cycle.large_multiple`, `ZeroSpacing.Cycle.heavy_no_large`, `ZeroSpacing.Cycle.heavy_find_large`, `ZeroSpacing.Cycle.heavy_inside`, `ZeroSpacing.Cycle.heavy_first_two`, `ZeroSpacing.Cycle.heavy_divide`, `ZeroSpacing.Cycle.heavy_jump_tree`, `ZeroSpacing.Cycle.heavy_quadratic`, `ZeroSpacing.Cycle.combined_bound`, `Verify.mp_eq`, `Verify.listed`, `Verify.luc`, `Verify.direct`, `Verify.factored`, `Verify.skip`, `Verify.jump`, `Verify.restart`, `Verify.first`, `Verify.checked_prefix`, `ZeroSpacing.last_zero`, `ZeroSpacing.necessary`, `ZeroSpacing.prime_of_few_jumps`, `ZeroSpacing.Cycle.Tail.block2`, `ZeroSpacing.Cycle.Tail.block3`, `ZeroSpacing.Cycle.Tail.block4`, `ZeroSpacing.Cycle.Tail.block5`, `ZeroSpacing.Cycle.Tail.block6`, `ZeroSpacing.Cycle.Tail.block7`, `ZeroSpacing.Cycle.Tail.block8`, `ZeroSpacing.Cycle.Tail.block9`, `ZeroSpacing.Cycle.Tail.block10`, `ZeroSpacing.Cycle.Tail.block11`, `ZeroSpacing.Cycle.Tail.block12`, `ZeroSpacing.Cycle.Tail.block13`, `ZeroSpacing.Cycle.Tail.block14`, `ZeroSpacing.Cycle.scale_tail`, `ZeroSpacing.Cycle.tail_count`, `Verify.full_prefix`, `ZeroSpacing.tail_zero`, `ZeroSpacing.tail_necessary`, `ZeroSpacing.prime_of_tail_bound`, `ZeroSpacing.Cycle.reverse_count`, `ZeroSpacing.Cycle.split_index`, `ZeroSpacing.Cycle.two_sided`, `ZeroSpacing.Cycle.final_divisor`, `ZeroSpacing.Cycle.final_previous`, `ZeroSpacing.smaller`, `ZeroSpacing.terminal_big`, `ZeroSpacing.terminal_condition`, `ZeroSpacing.exclude_residue`, `ZeroSpacing.arbitrarily_large_exclusions`, `ZeroSpacing.Power.positive`, `ZeroSpacing.Power.divides`, `ZeroSpacing.Power.order`, `ZeroSpacing.Power.coprime_transfer`, `ZeroSpacing.Power.coprime`, `ZeroSpacing.Power.inverse`, `ZeroSpacing.Power.residue`, `ZeroSpacing.Power.getprime`, `ZeroSpacing.Power.blocked`, `ZeroSpacing.Power.exclude`, `ZeroSpacing.Power.infinite_exclusions`, `ZeroSpacing.Cycle.last_jump`, `ZeroSpacing.Cycle.has_trace`, `ZeroSpacing.Cycle.zero_trace`, `ZeroSpacing.two_moves`, `ZeroSpacing.preceding_mod_three`, `ZeroSpacing.no_seven`, `ZeroSpacing.exclude_trace`, `ZeroSpacing.unavoidable`, `ZeroSpacing.exclude_seven_family`, `ZeroSpacing.reduction`, `ZeroSpacing.Cycle.new_anchor`, `ZeroSpacing.Cycle.anchor_back`, `ZeroSpacing.Cycle.cost_interval`, `ZeroSpacing.Cycle.end_bound`, `ZeroSpacing.Cycle.split_at_count`, `ZeroSpacing.Cycle.interior_bound`, `ZeroSpacing.Cycle.heavy_group`, `ZeroSpacing.Cycle.start_group`, `ZeroSpacing.Cycle.finish_group`, `ZeroSpacing.Cycle.cost_bound`, `ZeroSpacing.Cycle.scale_cost`, `ZeroSpacing.Cycle.many_oversize`, `ZeroSpacing.Cycle.tail_many`, `ZeroSpacing.prime_of_counts`, `ZeroSpacing.flip_triangle`, `ZeroSpacing.tri_loss`, `ZeroSpacing.tri_square`, `ZeroSpacing.loss_bound`, `ZeroSpacing.pivot_budget`, `ZeroSpacing.band_aux`, `ZeroSpacing.band`, `ZeroSpacing.spread`, `ZeroSpacing.mem_pool`, `ZeroSpacing.Cycle.pool_grow`, `ZeroSpacing.Cycle.pool_inside`, `ZeroSpacing.Cycle.dense_divide`, `ZeroSpacing.Cycle.total_pool`, `ZeroSpacing.Cycle.half`, `ZeroSpacing.Cycle.top_pivots`, `ZeroSpacing.Cycle.many_fit`, `ZeroSpacing.Cycle.absolute_quadratic`, `ZeroSpacing.Cycle.fixed_bound`, `ZeroSpacing.Test.sound`, `ZeroSpacing.Test.sample_ok`, `ZeroSpacing.Test.false_test`, `ZeroSpacing.Prior.measure`, `ZeroSpacing.Cycle.history`, `ZeroSpacing.Cycle.complete_history`, `ZeroSpacing.Run.go`, `ZeroSpacing.History.replay`, `ZeroSpacing.Prior.composite`, `ZeroSpacing.History.touches`, `ZeroSpacing.Cycle.growth_estimate`, `ZeroSpacing.Cycle.prime_by_growth`, `ZeroSpacing.obstruction`, `ZeroSpacing.of_no_crossing`, `ZeroSpacing.of_growth_bounds`, `ZeroSpacing.counts_le`, `ZeroSpacing.Cycle.scale_general`, `ZeroSpacing.Cycle.log_bound`, `ZeroSpacing.Cycle.unconditional_spacing`, `ZeroSpacing.Cycle.exceptional_spacing`, `ZeroSpacing.prior_scale`, `ZeroSpacing.Reach.bounds`, `ZeroSpacing.Touches.large_rest`, `ZeroSpacing.next_ignored`, `ZeroSpacing.next_kept`, `ZeroSpacing.Cycle.kept_bound`, `ZeroSpacing.Cycle.kept_necessary`, `ZeroSpacing.of_small_remainder`, `ZeroSpacing.of_sparse_jumps`, `ZeroSpacing.Cycle.robust_residue`, `ZeroSpacing.Cycle.robust_multiple`, `ZeroSpacing.Cycle.pair_remainder`, `Verify.p2`, `Verify.p3`, `Verify.p5`, `Verify.p7`, `Verify.p11`, `Verify.p13`, `Verify.p17`, `Verify.p19`, `Verify.p23`, `Verify.p29`, `Verify.p31`, `Verify.p37`, `Verify.p41`, `Verify.p43`, `Verify.p47`, `Verify.p53`, `Verify.p59`, `Verify.p61`, `Verify.p67`, `Verify.p71`, `Verify.p73`, `Verify.p79`, `Verify.p83`, `Verify.p89`, `Verify.p97`, `Verify.p101`, `Verify.p103`, `Verify.p107`, `Verify.p109`, `Verify.p113`, `Verify.p127`, `Verify.p131`, `Verify.p137`, `Verify.p139`, `Verify.p149`, `Verify.p151`, `Verify.p157`, `Verify.p163`, `Verify.p167`, `Verify.p173`, `Verify.p179`, `Verify.p181`, `Verify.p191`, `Verify.p193`, `Verify.p197`, `Verify.p199`, `Verify.p211`, `Verify.p223`, `Verify.p227`, `Verify.p229`, `Verify.p233`, `Verify.p239`, `Verify.p241`, `Verify.p251`, `Verify.p257`, `Verify.p263`, `Verify.p269`, `Verify.p271`, `Verify.p277`, `Verify.p281`, `Verify.p283`, `Verify.p293`, `Verify.p307`, `Verify.p311`, `Verify.p313`, `Verify.p317`, `Verify.p331`, `Verify.p337`, `Verify.p347`, `Verify.p349`, `Verify.p353`, `Verify.p359`, `Verify.p367`, `Verify.p373`, `Verify.p379`, `Verify.p383`, `Verify.p389`, `Verify.p397`, `Verify.p401`, `Verify.p409`, `Verify.p419`, `Verify.p421`, `Verify.p431`, `Verify.p433`, `Verify.p439`, `Verify.p443`, `Verify.p449`, `Verify.p457`, `Verify.p461`, `Verify.p463`, `Verify.p467`, `Verify.p479`, `Verify.p487`, `Verify.p491`, `Verify.p499`, `Verify.p503`, `Verify.p509`, `Verify.p523`, `Verify.p541`, `Verify.p547`, `Verify.p557`, `Verify.p563`, `Verify.p569`, `Verify.p571`, `Verify.p577`, `Verify.p587`, `Verify.p593`, `Verify.p599`, `Verify.p601`, `Verify.p607`, `Verify.p613`, `Verify.p617`, `Verify.p619`, `Verify.p631`, `Verify.p641`, `Verify.p643`, `Verify.p647`, `Verify.p653`, `Verify.p659`, `Verify.p661`, `Verify.p673`, `Verify.p677`, `Verify.p683`, `Verify.p691`, `Verify.p701`, `Verify.p709`, `Verify.p719`, `Verify.p727`, `Verify.p739`, `Verify.p743`, `Verify.p761`, `Verify.p769`, `Verify.p787`, `Verify.p797`, `Verify.p809`, `Verify.p811`, `Verify.p821`, `Verify.p823`, `Verify.p827`, `Verify.p839`, `Verify.p853`, `Verify.p859`, `Verify.p863`, `Verify.p877`, `Verify.p883`, `Verify.p919`, `Verify.p929`, `Verify.p937`, `Verify.p953`, `Verify.p967`, `Verify.p971`, `Verify.p977`, `Verify.p997`, `Verify.p1009`, `Verify.p1013`, `Verify.p1019`, `Verify.p1033`, `Verify.p1039`, `Verify.p1051`, `Verify.p1061`, `Verify.p1063`, `Verify.p1087`, `Verify.p1091`, `Verify.p1093`, `Verify.p1097`, `Verify.p1109`, `Verify.p1123`, `Verify.p1151`, `Verify.p1153`, `Verify.p1171`, `Verify.p1187`, `Verify.p1193`, `Verify.p1201`, `Verify.p1217`, `Verify.p1229`, `Verify.p1231`, `Verify.p1249`, `Verify.p1297`, `Verify.p1301`, `Verify.p1303`, `Verify.p1307`, `Verify.p1327`, `Verify.p1367`, `Verify.p1381`, `Verify.p1409`, `Verify.p1423`, `Verify.p1433`, `Verify.p1439`, `Verify.p1489`, `Verify.p1499`, `Verify.p1523`, `Verify.p1553`, `Verify.p1559`, `Verify.p1567`, `Verify.p1583`, `Verify.p1609`, `Verify.p1613`, `Verify.p1619`, `Verify.p1621`, `Verify.p1627`, `Verify.p1637`, `Verify.p1667`, `Verify.p1669`, `Verify.p1697`, `Verify.p1699`, `Verify.p1721`, `Verify.p1723`, `Verify.p1733`, `Verify.p1753`, `Verify.p1777`, `Verify.p1787`, `Verify.p1789`, `Verify.p1801`, `Verify.p1831`, `Verify.p1847`, `Verify.p1879`, `Verify.p1889`, `Verify.p1901`, `Verify.p1907`, `Verify.p1931`, `Verify.p1949`, `Verify.p1973`, `Verify.p1987`, `Verify.p2017`, `Verify.p2027`, `Verify.p2029`, `Verify.p2039`, `Verify.p2069`, `Verify.p2089`, `Verify.p2113`, `Verify.p2137`, `Verify.p2141`, `Verify.p2153`, `Verify.p2161`, `Verify.p2221`, `Verify.p2273`, `Verify.p2281`, `Verify.p2287`, `Verify.p2293`, `Verify.p2297`, `Verify.p2309`, `Verify.p2311`, `Verify.p2333`, `Verify.p2339`, `Verify.p2377`, `Verify.p2383`, `Verify.p2389`, `Verify.p2411`, `Verify.p2417`, `Verify.p2459`, `Verify.p2467`, `Verify.p2477`, `Verify.p2503`, `Verify.p2539`, `Verify.p2549`, `Verify.p2557`, `Verify.p2609`, `Verify.p2657`, `Verify.p2671`, `Verify.p2677`, `Verify.p2683`, `Verify.p2687`, `Verify.p2707`, `Verify.p2711`, `Verify.p2719`, `Verify.p2731`, `Verify.p2789`, `Verify.p2801`, `Verify.p2819`, `Verify.p2837`, `Verify.p2843`, `Verify.p2861`, `Verify.p2953`, `Verify.p2957`, `Verify.p2969`, `Verify.p2999`, `Verify.p3001`, `Verify.p3019`, `Verify.p3067`, `Verify.p3079`, `Verify.p3137`, `Verify.p3167`, `Verify.p3191`, `Verify.p3313`, `Verify.p3319`, `Verify.p3463`, `Verify.p3467`, `Verify.p3539`, `Verify.p3541`, `Verify.p3557`, `Verify.p3571`, `Verify.p3631`, `Verify.p3637`, `Verify.p3671`, `Verify.p3739`, `Verify.p3769`, `Verify.p3793`, `Verify.p3803`, `Verify.p3823`, `Verify.p3853`, `Verify.p3877`, `Verify.p3881`, `Verify.p3919`, `Verify.p3943`, `Verify.p4013`, `Verify.p4019`, `Verify.p4027`, `Verify.p4139`, `Verify.p4153`, `Verify.p4217`, `Verify.p4219`, `Verify.p4297`, `Verify.p4349`, `Verify.p4373`, `Verify.p4421`, `Verify.p4423`, `Verify.p4519`, `Verify.p4547`, `Verify.p4643`, `Verify.p4651`, `Verify.p4679`, `Verify.p4723`, `Verify.p4751`, `Verify.p4793`, `Verify.p4831`, `Verify.p4919`, `Verify.p4967`, `Verify.p4993`, `Verify.p5113`, `Verify.p5153`, `Verify.p5171`, `Verify.p5179`, `Verify.p5231`, `Verify.p5273`, `Verify.p5303`, `Verify.p5309`, `Verify.p5333`, `Verify.p5347`, `Verify.p5419`, `Verify.p5623`, `Verify.p5653`, `Verify.p5741`, `Verify.p5827`, `Verify.p5881`, `Verify.p5897`, `Verify.p5987`, `Verify.p6043`, `Verify.p6053`, `Verify.p6131`, `Verify.p6133`, `Verify.p6151`, `Verify.p6247`, `Verify.p6263`, `Verify.p6269`, `Verify.p6277`, `Verify.p6287`, `Verify.p6449`, `Verify.p6451`, `Verify.p6473`, `Verify.p6577`, `Verify.p6701`, `Verify.p6733`, `Verify.p6761`, `Verify.p6763`, `Verify.p6829`, `Verify.p6841`, `Verify.p6991`, `Verify.p7043`, `Verify.p7057`, `Verify.p7109`, `Verify.p7159`, `Verify.p7229`, `Verify.p7243`, `Verify.p7321`, `Verify.p7517`, `Verify.p7649`, `Verify.p7757`, `Verify.p7817`, `Verify.p7829`, `Verify.p7841`, `Verify.p7993`, `Verify.p8039`, `Verify.p8171`, `Verify.p8287`, `Verify.p8467`, `Verify.p8537`, `Verify.p8641`, `Verify.p8663`, `Verify.p8741`, `Verify.p8747`, `Verify.p8779`, `Verify.p9221`, `Verify.p9293`, `Verify.p9319`, `Verify.p9479`, `Verify.p9539`, `Verify.p9661`, `Verify.p9787`, `Verify.p9811`, `Verify.p9839`, `Verify.p9871`, `Verify.p10067`, `Verify.p10099`, `Verify.p10271`, `Verify.p10303`, `Verify.p10501`, `Verify.p10613`, `Verify.p10627`, `Verify.p10733`, `Verify.p10771`, `Verify.p10781`, `Verify.p10837`, `Verify.p10937`, `Verify.p11027`, `Verify.p11087`, `Verify.p11257`, `Verify.p11491`, `Verify.p11519`, `Verify.p11689`, `Verify.p11719`, `Verify.p11863`, `Verify.p11927`, `Verify.p11933`, `Verify.p12073`, `Verify.p12107`, `Verify.p12163`, `Verify.p12601`, `Verify.p12889`, `Verify.p12899`, `Verify.p13093`, `Verify.p13151`, `Verify.p13451`, `Verify.p13457`, `Verify.p13553`, `Verify.p13591`, `Verify.p13669`, `Verify.p13691`, `Verify.p13697`, `Verify.p13721`, `Verify.p13729`, `Verify.p14177`, `Verify.p14221`, `Verify.p14407`, `Verify.p14419`, `Verify.p14503`, `Verify.p14813`, `Verify.p14957`, `Verify.p15173`, `Verify.p15241`, `Verify.p15269`, `Verify.p15299`, `Verify.p15413`, `Verify.p15497`, `Verify.p15683`, `Verify.p15749`, `Verify.p15881`, `Verify.p15887`, `Verify.p16361`, `Verify.p16381`, `Verify.p16421`, `Verify.p16823`, `Verify.p17207`, `Verify.p17231`, `Verify.p17291`, `Verify.p17489`, `Verify.p17491`, `Verify.p17891`, `Verify.p17987`, `Verify.p18427`, `Verify.p18443`, `Verify.p18793`, `Verify.p18869`, `Verify.p18959`, `Verify.p19009`, `Verify.p19081`, `Verify.p20029`, `Verify.p20051`, `Verify.p20129`, `Verify.p20407`, `Verify.p21089`, `Verify.p21319`, `Verify.p21563`, `Verify.p21589`, `Verify.p21893`, `Verify.p21997`, `Verify.p22091`, `Verify.p22291`, `Verify.p22697`, `Verify.p23677`, `Verify.p23857`, `Verify.p23929`, `Verify.p24091`, `Verify.p25037`, `Verify.p25391`, `Verify.p25471`, `Verify.p25799`, `Verify.p25939`, `Verify.p26309`, `Verify.p26317`, `Verify.p26903`, `Verify.p27107`, `Verify.p27397`, `Verify.p27457`, `Verify.p27541`, `Verify.p27791`, `Verify.p29129`, `Verify.p29297`, `Verify.p29581`, `Verify.p29803`, `Verify.p30211`, `Verify.p30269`, `Verify.p30713`, `Verify.p31189`, `Verify.p31963`, `Verify.p32143`, `Verify.p32609`, `Verify.p32843`, `Verify.p33083`, `Verify.p33601`, `Verify.p33739`, `Verify.p34403`, `Verify.p34631`, `Verify.p35401`, `Verify.p36307`, `Verify.p36739`, `Verify.p36887`, `Verify.p37691`, `Verify.p38197`, `Verify.p40177`, `Verify.p40763`, `Verify.p40933`, `Verify.p41263`, `Verify.p41617`, `Verify.p42473`, `Verify.p42509`, `Verify.p42787`, `Verify.p43261`, `Verify.p43313`, `Verify.p43801`, `Verify.p46181`, `Verify.p47297`, `Verify.p48221`, `Verify.p52313`, `Verify.p54181`, `Verify.p54413`, `Verify.p54917`, `Verify.p56149`, `Verify.p56813`, `Verify.p57973`, `Verify.p58231`, `Verify.p58763`, `Verify.p59581`, `Verify.p59723`, `Verify.p60509`, `Verify.p60659`, `Verify.p60901`, `Verify.p62459`, `Verify.p64037`, `Verify.p64373`, `Verify.p65551`, `Verify.p67103`, `Verify.p67631`, `Verify.p67943`, `Verify.p68543`, `Verify.p69661`, `Verify.p69911`, `Verify.p70573`, `Verify.p72367`, `Verify.p74167`, `Verify.p74471`, `Verify.p76471`, `Verify.p76631`, `Verify.p77479`, `Verify.p77621`, `Verify.p78713`, `Verify.p79159`, `Verify.p79333`, `Verify.p81071`, `Verify.p81527`, `Verify.p81547`, `Verify.p82787`, `Verify.p84947`, `Verify.p85103`, `Verify.p85837`, `Verify.p86077`, `Verify.p86263`, `Verify.p92363`, `Verify.p93557`, `Verify.p93701`, `Verify.p94291`, `Verify.p95891`, `Verify.p96443`, `Verify.p98711`, `Verify.p100493`, `Verify.p101209`, `Verify.p102103`, `Verify.p105239`, `Verify.p109589`, `Verify.p109619`, `Verify.p109831`, `Verify.p112249`, `Verify.p113167`, `Verify.p113417`, `Verify.p118717`, `Verify.p119657`, `Verify.p119971`, `Verify.p120619`, `Verify.p121019`, `Verify.p121313`, `Verify.p121631`, `Verify.p124919`, `Verify.p126257`, `Verify.p128747`, `Verify.p129379`, `Verify.p135841`, `Verify.p136189`, `Verify.p137087`, `Verify.p138959`, `Verify.p140617`, `Verify.p140629`, `Verify.p142357`, `Verify.p146309`, `Verify.p147331`, `Verify.p148471`, `Verify.p156833`, `Verify.p157427`, `Verify.p157733`, `Verify.p161033`, `Verify.p162143`, `Verify.p163781`, `Verify.p164653`, `Verify.p167341`, `Verify.p168991`, `Verify.p169399`, `Verify.p170029`, `Verify.p175783`, `Verify.p176599`, `Verify.p178819`, `Verify.p182549`, `Verify.p184631`, `Verify.p187171`, `Verify.p197423`, `Verify.p199559`, `Verify.p200987`, `Verify.p207293`, `Verify.p210403`, `Verify.p211811`, `Verify.p219143`, `Verify.p223507`, `Verify.p228913`, `Verify.p229703`, `Verify.p229753`, `Verify.p231379`, `Verify.p234653`, `Verify.p243263`, `Verify.p251561`, `Verify.p253361`, `Verify.p261347`, `Verify.p262657`, `Verify.p273641`, `Verify.p273941`, `Verify.p275573`, `Verify.p277919`, `Verify.p280303`, `Verify.p286753`, `Verify.p289469`, `Verify.p318313`, `Verify.p322039`, `Verify.p327343`, `Verify.p330413`, `Verify.p352579`, `Verify.p357169`, `Verify.p359599`, `Verify.p361531`, `Verify.p369263`, `Verify.p391399`, `Verify.p420041`, `Verify.p435779`, `Verify.p448111`, `Verify.p458863`, `Verify.p476929`, `Verify.p482051`, `Verify.p485161`, `Verify.p486527`, `Verify.p497729`, `Verify.p497839`, `Verify.p514561`, `Verify.p516127`, `Verify.p518137`, `Verify.p518737`, `Verify.p522637`, `Verify.p531877`, `Verify.p546479`, `Verify.p550903`, `Verify.p560029`, `Verify.p569711`, `Verify.p571933`, `Verify.p574813`, `Verify.p576167`, `Verify.p625483`, `Verify.p636721`, `Verify.p647551`, `Verify.p658613`, `Verify.p672787`, `Verify.p682901`, `Verify.p722123`, `Verify.p730633`, `Verify.p757297`, `Verify.p763429`, `Verify.p836189`, `Verify.p851813`, `Verify.p874651`, `Verify.p929749`, `Verify.p982687`, `Verify.p990313`, `Verify.p996781`, `Verify.p999749`, `Verify.p1018679`, `Verify.p1056203`, `Verify.p1109113`, `Verify.p1116431`, `Verify.p1137673`, `Verify.p1145299`, `Verify.p1148507`, `Verify.p1157171`, `Verify.p1199711`, `Verify.p1200383`, `Verify.p1215457`, `Verify.p1226801`, `Verify.p1262869`, `Verify.p1365043`, `Verify.p1378219`, `Verify.p1386773`, `Verify.p1474141`, `Verify.p1507427`, `Verify.p1562707`, `Verify.p1564067`, `Verify.p1591417`, `Verify.p1615651`, `Verify.p1626379`, `Verify.p1703627`, `Verify.p1745599`, `Verify.p1767973`, `Verify.p1822481`, `Verify.p1838989`, `Verify.p1899473`, `Verify.p1942771`, `Verify.p2000953`, `Verify.p2050777`, `Verify.p2072549`, `Verify.p2089831`, `Verify.p2114771`, `Verify.p2201669`, `Verify.p2385829`, `Verify.p2394313`, `Verify.p2488319`, `Verify.p2577943`, `Verify.p2701579`, `Verify.p2728819`, `Verify.p2815649`, `Verify.p2824651`, `Verify.p2843153`, `Verify.p2846339`, `Verify.p2934973`, `Verify.p3055093`, `Verify.p3067747`, `Verify.p3180013`, `Verify.p3404983`, `Verify.p3486233`, `Verify.p3611711`, `Verify.p3928669`, `Verify.p4030339`, `Verify.p4072613`, `Verify.p4373027`, `Verify.p4605659`, `Verify.p4651813`, `Verify.p4722121`, `Verify.p4780543`, `Verify.p4879499`, `Verify.p5090339`, `Verify.p5692471`, `Verify.p5757239`, `Verify.p5787107`, `Verify.p6011561`, `Verify.p6306961`, `Verify.p6343033`, `Verify.p6365669`, `Verify.p6618047`, `Verify.p6785111`, `Verify.p6972467`, `Verify.p7360807`, `Verify.p7941767`, `Verify.p8066339`, `Verify.p8203109`, `Verify.p8426819`, `Verify.p8593883`, `Verify.p9220583`, `Verify.p9235531`, `Verify.p9466829`, `Verify.p9633961`, `Verify.p9639863`, `Verify.p9758999`, `Verify.p9952961`, `Verify.p10049959`, `Verify.p10747337`, `Verify.p10930573`, `Verify.p10934887`, `Verify.p11051393`, `Verify.p11706473`, `Verify.p11857931`, `Verify.p12398843`, `Verify.p13078309`, `Verify.p13309357`, `Verify.p13570223`, `Verify.p13843877`, `Verify.p13906439`, `Verify.p13939493`, `Verify.p14689039`, `Verify.p15737927`, `Verify.p16918169`, `Verify.p17473889`, `Verify.p17837377`, `Verify.p18441167`, `Verify.p19674511`, `Verify.p20009531`, `Verify.p20274521`, `Verify.p22413931`, `Verify.p23790589`, `Verify.p24797687`, `Verify.p24899377`, `Verify.p26203951`, `Verify.p28721587`, `Verify.p32267903`, `Verify.p34746449`, `Verify.p34947779`, `Verify.p34984217`, `Verify.p35633219`, `Verify.p36246667`, `Verify.p36458581`, `Verify.p37384891`, `Verify.p38125547`, `Verify.p40033291`, `Verify.p40042397`, `Verify.p40126951`, `Verify.p42077939`, `Verify.p43006547`, `Verify.p43213789`, `Verify.p45442651`, `Verify.p45980687`, `Verify.p52596673`, `Verify.p52674887`, `Verify.p53462957`, `Verify.p55219447`, `Verify.p55568003`, `Verify.p55992061`, `Verify.p59717767`, `Verify.p60023389`, `Verify.p62601179`, `Verify.p62999179`, `Verify.p63580417`, `Verify.p69709399`, `Verify.p73541801`, `Verify.p74382083`, `Verify.p75269281`, `Verify.p77077489`, `Verify.p79150601`, `Verify.p84155879`, `Verify.p84561937`, `Verify.p85533739`, `Verify.p87278869`, `Verify.p88144751`, `Verify.p90926569`, `Verify.p93934889`, `Verify.p96341911`, `Verify.p96895681`, `Verify.p100467379`, `Verify.p105404447`, `Verify.p107152271`, `Verify.p111680857`, `Verify.p113237063`, `Verify.p114304163`, `Verify.p116095241`, `Verify.p125202359`, `Verify.p126422291`, `Verify.p131123411`, `Verify.p132616717`, `Verify.p132968153`, `Verify.p143124257`, `Verify.p152232793`, `Verify.p153418571`, `Verify.p156629219`, `Verify.p158479081`, `Verify.p176133521`, `Verify.p181212487`, `Verify.p187289033`, `Verify.p202594897`, `Verify.p214445669`, `Verify.p218901409`, `Verify.p228953267`, `Verify.p237418777`, `Verify.p248415221`, `Verify.p248989577`, `Verify.p256125739`, `Verify.p266693311`, `Verify.p309031633`, `Verify.p340423201`, `Verify.p359940803`, `Verify.p366812239`, `Verify.p401560087`, `Verify.p409186103`, `Verify.p454678841`, `Verify.p454931341`, `Verify.p470484323`, `Verify.p471556933`, `Verify.p475113649`, `Verify.p520256017`, `Verify.p548923847`, `Verify.p570145889`, `Verify.p582924863`, `Verify.p634043363`, `Verify.p676038683`, `Verify.p727155731`, `Verify.p818372207`, `Verify.p846466391`, `Verify.p869707841`, `Verify.p874032457`, `Verify.p875100329`, `Verify.p940968647`, `Verify.p1000476551`, `Verify.p1065479797`, `Verify.p1253033753`, `Verify.p1393142893`, `Verify.p1401153619`, `Verify.p1472711963`, `Verify.p1472769983`, `Verify.p1556642023`, `Verify.p1573480933`, `Verify.p1583012021`, `Verify.p1591732403`, `Verify.p1630259219`, `Verify.p1763977013`, `Verify.p1926093649`, `Verify.p2025948971`, `Verify.p2039187173`, `Verify.p2100869413`, `Verify.p2261505307`, `Verify.p2506067507`, `Verify.p2595165409`, `Verify.p2945539967`, `Verify.p3161309803`, `Verify.p3260518439`, `Verify.p3277848383`, `Verify.p3340988549`, `Verify.p3461430521`, `Verify.p3640027067`, `Verify.p4078374347`, `Verify.p4104919921`, `Verify.p4337938351`, `Verify.p5226205969`, `Verify.p5295009673`, `Verify.p6061032881`, `Verify.p6462200597`, `Verify.p6827372611`, `Verify.p7787105281`, `Verify.p8016510163`, `Verify.p8152486669`, `Verify.p8465795141`, `Verify.p8547075973`, `Verify.p8594921831`, `Verify.p8724441379`, `Verify.p9317184853`, `Verify.p9657964219`, `Verify.p9706874509`, `Verify.p10617423493`, `Verify.p11453281207`, `Verify.p11524740137`, `Verify.p17210900297`, `Verify.p21761323267`, `Verify.p22357369891`, `Verify.p23752985183`, `Verify.p24871824017`, `Verify.p25096730423`, `Verify.p26348344657`, `Verify.p26723946869`, `Verify.p28336170871`, `Verify.p29353347173`, `Verify.p30373254253`, `Verify.p30542844559`, `Verify.p30745988873`, `Verify.p32728116521`, `Verify.p34486831789`, `Verify.p36261446269`, `Verify.p38514554093`, `Verify.p41729851313`, `Verify.p43043214197`, `Verify.p46805930531`, `Verify.p50712896323`, `Verify.p54955869953`, `Verify.p55565044243`, `Verify.p57488152069`, `Verify.p57860072423`, `Verify.p66819770981`, `Verify.p87244413791`, `Verify.p97361035487`, `Verify.p111389088649`, `Verify.p120291240337`, `Verify.p122865094171`, `Verify.p123831776657`, `Verify.p131766480509`, `Verify.p136753215569`, `Verify.p145045785077`, `Verify.p155709924541`, `Verify.p161661790723`, `Verify.p172679741999`, `Verify.p173843355943`, `Verify.p181200101821`, `Verify.p185225296939`, `Verify.p208732306631`, `Verify.p211800386921`, `Verify.p220749477401`, `Verify.p243277891463`, `Verify.p259243242431`, `Verify.p261170556071`, `Verify.p307480551019`, `Verify.p374438902249`, `Verify.p382617218567`, `Verify.p443299932571`, `Verify.p447501514741`, `Verify.p574522792079`, `Verify.p632360271769`, `Verify.p703360724887`, `Verify.p803058329407`, `Verify.p870550825087`, `Verify.p936681709507`, `Verify.p968731666127`, `Verify.p995542169387`, `Verify.p1042559318623`, `Verify.p1061096893553`, `Verify.p1125806793851`, `Verify.p1131675607079`, `Verify.p1230529633943`, `Verify.p1377038133461`, `Verify.p1555888171777`, `Verify.p1733644873199`, `Verify.p1761156867397`, `Verify.p1854474369497`, `Verify.p1933946934119`, `Verify.p2086120271317`, `Verify.p2137768666471`, `Verify.p2143681323869`, `Verify.p2478355947377`, `Verify.p2631418169923`, `Verify.p2692167274171`, `Verify.p3108235355983`, `Verify.p3362961876683`, `Verify.p3947523899411`, `Verify.p4311047971367`, `Verify.p4475015147411`, `Verify.p4789135585973`, `Verify.p4866771312527`, `Verify.p4888424081309`, `Verify.p4993012846853`, `Verify.p5337958955359`, `Verify.p5375462891593`, `Verify.p5673912121403`, `Verify.p5723036269781`, `Verify.p5889894689759`, `Verify.p6955957188049`, `Verify.p7037584777777`, `Verify.p8388845487629`, `Verify.p8717076737693`, `Verify.p8754040067809`, `Verify.p9578271171947`, `Verify.p9761276717077`, `Verify.p28150339111109`, `Verify.p30598672261831`, `Verify.p41938448151227`, `Verify.p47676620593853`, `Verify.p49468404320039`, `Verify.p60911300176799`, `Verify.p68405199247573`, `Verify.p76515529068529`, `Verify.p78383981139119`, `Verify.p86843658631001`, `Verify.p102566769776903`, `Verify.p117482027515219`, `Verify.p133254094507217`, `Verify.p204260836370509`, `Verify.p255056706797699`, `Verify.p275782918535027`, `Verify.p292185929359067`, `Verify.p425346824576783`, `Verify.p586493355778199`, `Verify.p622823046172097`, `Verify.p723964781428813`, `Verify.p738714649654411`, `Verify.p841670819753809`, `Verify.p970841128991441`, `Verify.p995003023220663`, `Verify.p995351036713763`, `Verify.p1125433286038231`, `Verify.p1437591359421859`, `Verify.p1540551132853247`, `Verify.p1639894488468937`, `Verify.p1949158940165713`, `Verify.p2174093288550203`, `Verify.p2398608119012297`, `Verify.p2473533079727621`, `Verify.p3322798439677667`, `Verify.p3561725111042809`, `Verify.p3584500414223023`, `Verify.p3621465734970989`, `Verify.p3872107499616539`, `Verify.p3980606352909397`, `Verify.p4351646885967263`, `Verify.p4728774817830821`, `Verify.p4805923655981419`, `Verify.p7399817007085781`, `Verify.p7571015151138601`, `Verify.p7840559689599971`, `Verify.p8637269701612361`, `Verify.p9258379017291889`, `Verify.p9457549635661643`, `Verify.p9689035603140409`, `Verify.p14664211017020891`, `Verify.p15416499792843577`, `Verify.p20093142228254611`, `Verify.p20257799148688159`, `Verify.p22629889942712827`, `Verify.p36511639254655561`, `Verify.p37119598651334819`, `Verify.p39568499468940973`, `Verify.p52078127355551651`, `Verify.p57721110410351111`, `Verify.p64334515521814147`, `Verify.p73341362332929143`, `Verify.p76189352740797427`, `Verify.p101842168949117209`, `Verify.p119442124405651561`, `Verify.p135463076934233093`, `Verify.p156313156052385071`, `Verify.p188068576946844959`, `Verify.p203035271352285947`, `Verify.p250333057186145083`, `Verify.p254872857004571779`, `Verify.p296635607473282739`, `Verify.p324389778286244533`, `Verify.p368112327136539049`, `Verify.p376137153893689919`, `Verify.p410048245174977007`, `Verify.p461397481836993563`, `Verify.p505937669536202513`, `Verify.p533158058892798029`, `Verify.p647690318144147867`, `Verify.p692492403129037487`, `Verify.p895878533675007073`, `Verify.p896439258509256179`, `Verify.p1120263858440288929`, `Verify.p1388536218100195237`, `Verify.p1525431467355825433`, `Verify.p1792878517018512359`, `Verify.p2308869622555045817`, `Verify.p3561435111708883223`, `Verify.p5048575116434256101`, `Verify.p5908334066109576727`, `Verify.p6560771922799632113`, `Verify.p9068528446784520661`, `Verify.p12184165575468836419`, `Verify.p12322902442843176229`, `Verify.p15254314673558254331`, `Verify.p21718128767026672577`, `Verify.p23654706212833165843`, `Verify.p30469665737677649429`, `Verify.p42841109356867005109`, `Verify.p58440701590581647941`, `Verify.p66014320921248022937`, `Verify.p72656310681991866623`, `Verify.p81669337491470122279`, `Verify.p91969972909904215667`, `Verify.p96815439918999667387`, `Verify.p135551926871245562989`, `Verify.p137811497507351242541`, `Verify.p141928237276998995059`, `Verify.p142219260691586136659`, `Verify.p194208411911332435181`, `Verify.p242641173047129954711`, `Verify.p260446063361542244843`, `Verify.p661359607832591478479`, `Verify.p745907829533753094031`, `Verify.p1061697769274428918837`, `Verify.p1426130337502299602027`, `Verify.p1491071195583701093269`, `Verify.p2207887781533463114017`, `Verify.p5352248904026212390627`, `Verify.p7134672349548796791833`, `Verify.p13227192156651829569581`, `Verify.p16240153148218155043183`, `Verify.p16401783151420712025949`, `Verify.p25540519430023366950553`, `Verify.p26690529035184295018211`, `Verify.p32485510520932907925181`, `Verify.p32540953301612214723569`, `Verify.p34676047697229713618009`, `Verify.p88920788508890282280601`, `Verify.p94240349551927332719177`, `Verify.p101186394118807773044501`, `Verify.p180419614665627832248469`, `Verify.p252733212176567467823131`, `Verify.p780459227249571650653591`, `Verify.p973463237435956040473439`, `Verify.p1169291026671707163109177`, `Verify.p1674228852546196053109913`, `Verify.p1984615761321906154733149`, `Verify.p6994440400306546145318803`, `Verify.p10617920726213454298853609`, `Verify.p13341332682707544616549181`, `Verify.p13751424212736854684683693`, `Verify.p21830773374540967702064629`, `Verify.p29840011461336041830359899`, `Verify.p31844384734247500945714507`, `Verify.p114145955909398857766889317`, `Verify.p116866633931305137691464017`, `Verify.p155107943406055569716247337`, `Verify.p240138507119950644722709589`, `Verify.p1148898033257458171690948601`, `Verify.p1916476669683993643817352023`, `Verify.p2641523578319361268075016449`, `Verify.p22740891805592160669381497617`, `Verify.p22937295237445266094845589153`, `Verify.p29056759361512973948725106389`, `Verify.p319624352976641293354033168009`, `Verify.p985075212953864851267285649413`, `Verify.p3166520550856731763634342779711`, `Verify.p3515867882743043909369667840289`, `Verify.p38674546710173483003066346243169`, `Verify.p63472036585993713399992481065359`, `Verify.p81936402708504464803836159632261`, `Verify.p195793235955618920038555417011529`, `Verify.p425420013811908277416478698175549`, `Verify.p1147201557932817171271619886588623`, `Verify.p2104959250496839839585102684453101`, `Verify.p2349518831467427040462665004138349`, `Verify.p4679620151930991051581265274766749`, `Verify.p25310054911127314340544866821843507`, `Verify.p29647043982873924673238837943202399`, `Verify.p51475821671240901567393594684103789`, `Verify.p52581979005695809608484232146377823`, `Verify.p566234038383649916751502265741290249`, `Verify.p6228574422220149083623177680612823969`, `Verify.p68514318644421639919854954486730290349`, `Verify.s1`, `Verify.s2`, `Verify.s3`, `Verify.s4`, `Verify.s5`, `Verify.s6`, `Verify.s7`, `Verify.s8`, `Verify.s9`, `Verify.s10`, `Verify.s11`, `Verify.s12`, `Verify.s13`, `Verify.s14`, `Verify.s15`, `Verify.s16`, `Verify.s17`, `Verify.s18`, `Verify.s19`, `Verify.s20`, `Verify.s21`, `Verify.s22`, `Verify.s23`, `Verify.s24`, `Verify.s25`, `Verify.s26`, `Verify.s27`, `Verify.s28`, `Verify.s29`, `Verify.s30`, `Verify.s31`, `Verify.s32`, `Verify.s33`, `Verify.s34`, `Verify.s35`, `Verify.s36`, `Verify.s37`, `Verify.s38`, `Verify.s39`, `Verify.s40`, `Verify.s41`, `Verify.s42`, `Verify.s43`, `Verify.s44`, `Verify.s45`, `Verify.s46`, `Verify.s47`, `Verify.s48`, `Verify.s49`, `Verify.s50`, `Verify.s51`, `Verify.s52`, `Verify.s53`, `Verify.s54`, `Verify.s55`, `Verify.s56`, `Verify.s57`, `Verify.s58`, `Verify.s59`, `Verify.s60`, `Verify.s61`, `Verify.s62`, `Verify.s63`, `Verify.s64`, `Verify.s65`, `Verify.s66`, `Verify.s67`, `Verify.s68`, `Verify.s69`, `Verify.s70`, `Verify.s71`, `Verify.s72`, `Verify.s73`, `Verify.s74`, `Verify.s75`, `Verify.s76`, `Verify.s77`, `Verify.s78`, `Verify.s79`, `Verify.s80`, `Verify.s81`, `Verify.s82`, `Verify.s83`, `Verify.s84`, `Verify.s85`, `Verify.s86`, `Verify.s87`, `Verify.s88`, `Verify.s89`, `Verify.s90`, `Verify.s91`, `Verify.s92`, `Verify.s93`, `Verify.s94`, `Verify.s95`, `Verify.s96`, `Verify.s97`, `Verify.s98`, `Verify.s99`, `Verify.s100`, `Verify.s101`, `Verify.s102`, `Verify.s103`, `Verify.s104`, `Verify.s105`, `Verify.s106`, `Verify.s107`, `Verify.s108`, `Verify.s109`, `Verify.s110`, `Verify.s111`, `Verify.s112`, `Verify.s113`, `Verify.s114`, `Verify.s115`, `Verify.s116`, `Verify.s117`, `Verify.s118`, `Verify.s119`, `Verify.s120`, `Verify.s121`, `Verify.s122`, `Verify.s123`, `Verify.s124`, `Verify.s125`, `Verify.s126`, `Verify.s127`, `Verify.s128`, `Verify.s129`, `Verify.s130`, `Verify.s131`, `Verify.s132`, `Verify.s133`, `Verify.s134`, `Verify.s135`, `Verify.s136`, `Verify.s137`, `Verify.s138`, `Verify.s139`, `Verify.s140`, `Verify.s141`, `Verify.s142`, `Verify.s143`, `Verify.s144`, `Verify.s145`, `Verify.s146`, `Verify.s147`, `Verify.s148`, `Verify.s149`, `Verify.s150`, `Verify.s151`, `Verify.s152`, `Verify.s153`, `Verify.s154`, `Verify.s155`, `Verify.s156`, `Verify.s157`, `Verify.s158`, `Verify.s159`, `Verify.s160`, `Verify.s161`, `Verify.s162`, `Verify.s163`, `Verify.s164`, `Verify.s165`, `Verify.s166`, `Verify.s167`, `Verify.s168`, `Verify.s169`, `Verify.s170`, `Verify.s171`, `Verify.s172`, `Verify.s173`, `Verify.s174`, `Verify.s175`, `Verify.s176`, `Verify.s177`, `Verify.s178`, `Verify.s179`, `Verify.s180`, `Verify.s181`, `Verify.s182`, `Verify.s183`, `Verify.s184`, `Verify.s185`, `Verify.s186`, `Verify.s187`, `Verify.s188`, `Verify.s189`, `Verify.s190`, `Verify.s191`, `Verify.s192`, `Verify.s193`, `Verify.s194`, `Verify.s195`, `Verify.s196`, `Verify.s197`, `Verify.s198`, `Verify.s199`, `Verify.s200`, `Verify.s201`, `Verify.s202`, `Verify.s203`, `Verify.s204`, `Verify.s205`, `Verify.s206`, `Verify.s207`, `Verify.s208`, `Verify.s209`, `Verify.s210`, `Verify.s211`, `Verify.s212`, `Verify.s213`, `Verify.s214`, `Verify.s215`, `Verify.s216`, `Verify.s217`, `Verify.s218`, `Verify.s219`, `Verify.s220`, `Verify.s221`, `Verify.s222`, `Verify.s223`, `Verify.s224`, `Verify.s225`, `Verify.s226`, `Verify.s227`, `Verify.s228`, `Verify.s229`, `Verify.s230`, `Verify.s231`, `Verify.s232`, `Verify.s233`, `Verify.s234`, `Verify.s235`, `Verify.s236`, `Verify.s237`, `Verify.s238`, `Verify.s239`, `Verify.s240`, `Verify.s241`, `Verify.s242`, `Verify.s243`, `Verify.s244`, `Verify.s245`, `Verify.s246`, `Verify.s247`, `Verify.s248`, `Verify.s249`, `Verify.s250`, `Verify.s251`, `Verify.s252`, `Verify.s253`, `Verify.s254`, `Verify.s255`, `Verify.s256`, `Verify.s257`, `Verify.s258`, `Verify.s259`, `Verify.s260`, `Verify.s261`, `Verify.s262`, `Verify.s263`, `Verify.s264`, `Verify.s265`, `Verify.s266`, `Verify.s267`, `Verify.s268`, `Verify.s269`, `Verify.s270`, `Verify.s271`, `Verify.s272`, `Verify.s273`, `Verify.s274`, `Verify.s275`, `Verify.s276`, `Verify.s277`, `Verify.s278`, `Verify.s279`, `Verify.s280`, `Verify.s281`, `Verify.s282`, `Verify.s283`, `Verify.s284`, `Verify.s285`, `Verify.s286`, `Verify.s287`, `Verify.s288`, `Verify.s289`, `Verify.s290`, `Verify.s291`, `Verify.s292`, `Verify.s293`, `Verify.s294`, `Verify.s295`, `Verify.s296`, `Verify.s297`, `Verify.s298`, `Verify.s299`, `Verify.s300`, `Verify.s301`, `Verify.s302`, `Verify.s303`, `Verify.s304`, `Verify.s305`, `Verify.s306`, `Verify.s307`, `Verify.s308`, `Verify.s309`, `Verify.s310`, `Verify.s311`, `Verify.s312`, `Verify.s313`, `Verify.s314`, `Verify.s315`, `Verify.s316`, `Verify.s317`, `Verify.s318`, `Verify.s319`, `Verify.s320`, `Verify.s321`, `Verify.s322`, `Verify.s323`, `Verify.s324`, `Verify.s325`, `Verify.s326`, `Verify.s327`, `Verify.s328`, `Verify.s329`, `Verify.s330`, `Verify.s331`, `Verify.s332`, `Verify.s333`, `Verify.s334`, `Verify.s335`, `Verify.s336`, `Verify.s337`, `Verify.s338`, `Verify.s339`, `Verify.s340`, `Verify.s341`, `Verify.s342`, `Verify.s343`, `Verify.s344`, `Verify.s345`, `Verify.s346`, `Verify.s347`, `Verify.s348`, `Verify.s349`, `Verify.s350`, `Verify.s351`, `Verify.s352`, `Verify.s353`, `Verify.s354`, `Verify.s355`, `Verify.s356`, `Verify.s357`, `Verify.s358`, `Verify.s359`, `Verify.s360`, `Verify.s361`, `Verify.s362`, `Verify.s363`, `Verify.s364`, `Verify.s365`, `Verify.s366`, `Verify.s367`, `Verify.s368`, `Verify.s369`, `Verify.s370`, `Verify.s371`, `Verify.s372`, `Verify.s373`, `Verify.s374`, `Verify.s375`, `Verify.s376`, `Verify.s377`, `Verify.s378`, `Verify.s379`, `Verify.s380`, `Verify.s381`, `Verify.s382`, `Verify.s383`, `Verify.s384`, `Verify.s385`, `Verify.s386`, `Verify.s387`, `Verify.s388`, `Verify.s389`, `Verify.s390`, `Verify.s391`, `Verify.s392`, `Verify.s393`, `Verify.s394`, `Verify.s395`, `Verify.s396`, `Verify.s397`, `Verify.s398`, `Verify.s399`, `Verify.s400`, `Verify.s401`, `Verify.s402`, `Verify.s403`, `Verify.s404`, `Verify.s405`, `Verify.s406`, `Verify.s407`, `Verify.s408`, `Verify.s409`, `Verify.s410`, `Verify.s411`, `Verify.s412`, `Verify.s413`, `Verify.s414`, `Verify.s415`, `Verify.s416`, `Verify.s417`, `Verify.s418`, `Verify.s419`, `Verify.s420`, `Verify.s421`, `Verify.s422`, `Verify.s423`, `Verify.s424`, `Verify.s425`, `Verify.s426`, `Verify.s427`, `Verify.s428`, `Verify.s429`, `Verify.s430`, `Verify.s431`, `Verify.s432`, `Verify.s433`, `Verify.s434`, `Verify.s435`, `Verify.s436`, `Verify.s437`, `Verify.s438`, `Verify.s439`, `Verify.s440`, `Verify.s441`, `Verify.s442`, `Verify.s443`, `Verify.s444`, `Verify.s445`, `Verify.s446`, `Verify.s447`, `Verify.s448`, `Verify.s449`, `Verify.s450`, `Verify.s451`, `Verify.s452`, `Verify.s453`, `Verify.s454`, `Verify.s455`, `Verify.s456`, `Verify.s457`, `Verify.s458`, `Verify.s459`, `Verify.s460`, `Verify.s461`, `Verify.s462`, `Verify.s463`, `Verify.s464`, `Verify.s465`, `Verify.s466`, `Verify.s467`, `Verify.s468`, `Verify.s469`, `Verify.s470`, `Verify.s471`, `Verify.s472`, `Verify.s473`, `Verify.s474`, `Verify.s475`, `Verify.s476`, `Verify.s477`, `Verify.s478`, `Verify.s479`, `Verify.s480`, `Verify.s481`, `Verify.s482`, `Verify.s483`, `Verify.s484`, `Verify.s485`, `Verify.s486`, `Verify.s487`, `Verify.s488`, `Verify.s489`, `Verify.s490`, `Verify.s491`, `Verify.s492`, `Verify.s493`, `Verify.s494`, `Verify.s495`, `Verify.s496`, `Verify.s497`, `Verify.s498`, `Verify.s499`, `Verify.s500`, `Verify.s501`, `Verify.s502`, `Verify.s503`, `Verify.s504`, `Verify.s505`, `Verify.s506`, `Verify.s507`, `Verify.s508`, `Verify.s509`, `Verify.s510`, `Verify.s511`, `Verify.s512`, `Verify.s513`, `Verify.s514`, `Verify.s515`, `Verify.s516`, `Verify.s517`, `Verify.s518`, `Verify.s519`, `Verify.s520`, `Verify.s521`, `Verify.s522`, `Verify.s523`, `Verify.s524`, `Verify.s525`, `Verify.s526`, `Verify.s527`, `Verify.s528`, `Verify.s529`, `Verify.s530`, `Verify.s531`, `Verify.s532`, `Verify.s533`, `Verify.s534`, `Verify.s535`, `Verify.s536`, `Verify.s537`, `Verify.s538`, `Verify.s539`, `Verify.s540`, `Verify.s541`, `Verify.s542`, `Verify.s543`, `Verify.s544`, `Verify.s545`, `Verify.s546`, `Verify.s547`, `Verify.s548`, `Verify.s549`, `Verify.s550`, `Verify.s551`, `Verify.s552`, `Verify.s553`, `Verify.s554`, `Verify.s555`, `Verify.s556`, `Verify.s557`, `Verify.s558`, `Verify.s559`, `Verify.s560`, `Verify.s561`, `Verify.s562`, `Verify.s563`, `Verify.s564`, `Verify.s565`, `Verify.s566`, `Verify.s567`, `Verify.s568`, `Verify.s569`, `Verify.s570`, `Verify.s571`, `Verify.s572`, `Verify.s573`, `Verify.s574`, `Verify.s575`, `Verify.s576`, `Verify.s577`, `Verify.s578`, `Verify.s579`, `Verify.s580`, `Verify.s581`, `Verify.s582`, `Verify.s583`, `Verify.s584`, `Verify.s585`, `Verify.s586`, `Verify.s587`, `Verify.s588`, `Verify.s589`, `Verify.s590`, `Verify.s591`, `Verify.s592`, `Verify.s593`, `Verify.s594`, `Verify.s595`, `Verify.s596`, `Verify.s597`, `Verify.s598`, `Verify.s599`, `Verify.s600`, `Verify.p521`, `Verify.p733`, `Verify.p751`, `Verify.p757`, `Verify.p773`, `Verify.p829`, `Verify.p857`, `Verify.p881`, `Verify.p887`, `Verify.p907`, `Verify.p911`, `Verify.p941`, `Verify.p947`, `Verify.p983`, `Verify.p991`, `Verify.p1021`, `Verify.p1031`, `Verify.p1049`, `Verify.p1069`, `Verify.p1103`, `Verify.p1117`, `Verify.p1129`, `Verify.p1163`, `Verify.p1181`, `Verify.p1213`, `Verify.p1223`, `Verify.p1237`, `Verify.p1259`, `Verify.p1277`, `Verify.p1279`, `Verify.p1283`, `Verify.p1289`, `Verify.p1291`, `Verify.p1319`, `Verify.p1321`, `Verify.p1361`, `Verify.p1373`, `Verify.p1399`, `Verify.p1427`, `Verify.p1429`, `Verify.p1451`, `Verify.p1453`, `Verify.p1459`, `Verify.p1471`, `Verify.p1481`, `Verify.p1483`, `Verify.p1487`, `Verify.p1493`, `Verify.p1511`, `Verify.p1531`, `Verify.p1543`, `Verify.p1549`, `Verify.p1571`, `Verify.p1579`, `Verify.p1597`, `Verify.p1601`, `Verify.p1607`, `Verify.p1657`, `Verify.p1663`, `Verify.p1693`, `Verify.p1709`, `Verify.p1741`, `Verify.p1747`, `Verify.p1759`, `Verify.p1783`, `Verify.p1811`, `Verify.p1823`, `Verify.p1861`, `Verify.p1867`, `Verify.p1871`, `Verify.p1873`, `Verify.p1877`, `Verify.p1913`, `Verify.p1933`, `Verify.p1951`, `Verify.p1979`, `Verify.p1993`, `Verify.p1997`, `Verify.p1999`, `Verify.p2003`, `Verify.p2011`, `Verify.p2053`, `Verify.p2063`, `Verify.p2081`, `Verify.p2083`, `Verify.p2087`, `Verify.p2099`, `Verify.p2111`, `Verify.p2129`, `Verify.p2131`, `Verify.p2143`, `Verify.p2179`, `Verify.p2203`, `Verify.p2207`, `Verify.p2213`, `Verify.p2237`, `Verify.p2239`, `Verify.p2251`, `Verify.p2267`, `Verify.p2269`, `Verify.p2351`, `Verify.p2357`, `Verify.p2371`, `Verify.p2381`, `Verify.p2393`, `Verify.p2399`, `Verify.p2423`, `Verify.p2437`, `Verify.p2441`, `Verify.p2447`, `Verify.p2473`, `Verify.p2521`, `Verify.p2531`, `Verify.p2543`, `Verify.p2551`, `Verify.p2579`, `Verify.p2591`, `Verify.p2617`, `Verify.p2633`, `Verify.p2647`, `Verify.p2659`, `Verify.p2663`, `Verify.p2689`, `Verify.p2693`, `Verify.p2699`, `Verify.p2713`, `Verify.p2729`, `Verify.p2741`, `Verify.p2753`, `Verify.p2767`, `Verify.p2777`, `Verify.p2791`, `Verify.p2803`, `Verify.p2833`, `Verify.p2851`, `Verify.p2857`, `Verify.p2879`, `Verify.p2887`, `Verify.p2903`, `Verify.p2909`, `Verify.p2917`, `Verify.p2939`, `Verify.p2963`, `Verify.p3023`, `Verify.p3041`, `Verify.p3061`, `Verify.p3089`, `Verify.p3109`, `Verify.p3121`, `Verify.p3163`, `Verify.p3169`, `Verify.p3181`, `Verify.p3203`, `Verify.p3221`, `Verify.p3229`, `Verify.p3253`, `Verify.p3259`, `Verify.p3271`, `Verify.p3299`, `Verify.p3301`, `Verify.p3307`, `Verify.p3323`, `Verify.p3329`, `Verify.p3331`, `Verify.p3343`, `Verify.p3347`, `Verify.p3359`, `Verify.p3361`, `Verify.p3371`, `Verify.p3373`, `Verify.p3389`, `Verify.p3391`, `Verify.p3407`, `Verify.p3413`, `Verify.p3433`, `Verify.p3461`, `Verify.p3469`, `Verify.p3491`, `Verify.p3511`, `Verify.p3517`, `Verify.p3527`, `Verify.p3529`, `Verify.p3533`, `Verify.p3547`, `Verify.p3559`, `Verify.p3581`, `Verify.p3593`, `Verify.p3613`, `Verify.p3617`, `Verify.p3623`, `Verify.p3643`, `Verify.p3659`, `Verify.p3677`, `Verify.p3691`, `Verify.p3701`, `Verify.p3709`, `Verify.p3733`, `Verify.p3761`, `Verify.p3779`, `Verify.p3821`, `Verify.p3833`, `Verify.p3847`, `Verify.p3851`, `Verify.p3907`, `Verify.p3923`, `Verify.p3929`, `Verify.p3931`, `Verify.p3967`, `Verify.p4001`, `Verify.p4003`, `Verify.p4007`, `Verify.p4021`, `Verify.p4051`, `Verify.p4057`, `Verify.p4073`, `Verify.p4079`, `Verify.p4091`, `Verify.p4111`, `Verify.p4133`, `Verify.p4177`, `Verify.p4229`, `Verify.p4231`, `Verify.p4241`, `Verify.p4243`, `Verify.p4253`, `Verify.p4259`, `Verify.p4271`, `Verify.p4327`, `Verify.p4357`, `Verify.p4363`, `Verify.p4391`, `Verify.p4397`, `Verify.p4441`, `Verify.p4447`, `Verify.p4481`, `Verify.p4493`, `Verify.p4513`, `Verify.p4517`, `Verify.p4523`, `Verify.p4549`, `Verify.p4583`, `Verify.p4591`, `Verify.p4603`, `Verify.p4621`, `Verify.p4721`, `Verify.p4729`, `Verify.p4789`, `Verify.p4799`, `Verify.p4813`, `Verify.p4817`, `Verify.p4861`, `Verify.p4877`, `Verify.p4889`, `Verify.p4937`, `Verify.p4943`, `Verify.p4951`, `Verify.p4987`, `Verify.p4999`, `Verify.p5003`, `Verify.p5009`, `Verify.p5021`, `Verify.p5023`, `Verify.p5051`, `Verify.p5077`, `Verify.p5081`, `Verify.p5087`, `Verify.p5099`, `Verify.p5119`, `Verify.p5147`, `Verify.p5167`, `Verify.p5197`, `Verify.p5209`, `Verify.p5227`, `Verify.p5233`, `Verify.p5261`, `Verify.p5279`, `Verify.p5381`, `Verify.p5387`, `Verify.p5399`, `Verify.p5431`, `Verify.p5449`, `Verify.p5477`, `Verify.p5479`, `Verify.p5501`, `Verify.p5519`, `Verify.p5521`, `Verify.p5527`, `Verify.p5531`, `Verify.p5557`, `Verify.p5569`, `Verify.p5573`, `Verify.p5591`, `Verify.p5641`, `Verify.p5647`, `Verify.p5651`, `Verify.p5657`, `Verify.p5669`, `Verify.p5683`, `Verify.p5717`, `Verify.p5737`, `Verify.p5779`, `Verify.p5791`, `Verify.p5807`, `Verify.p5851`, `Verify.p5927`, `Verify.p6007`, `Verify.p6011`, `Verify.p6047`, `Verify.p6067`, `Verify.p6073`, `Verify.p6079`, `Verify.p6143`, `Verify.p6199`, `Verify.p6203`, `Verify.p6211`, `Verify.p6217`, `Verify.p6299`, `Verify.p6317`, `Verify.p6323`, `Verify.p6329`, `Verify.p6359`, `Verify.p6389`, `Verify.p6421`, `Verify.p6469`, `Verify.p6521`, `Verify.p6529`, `Verify.p6553`, `Verify.p6571`, `Verify.p6581`, `Verify.p6689`, `Verify.p6709`, `Verify.p6719`, `Verify.p6779`, `Verify.p6857`, `Verify.p6869`, `Verify.p6883`, `Verify.p6907`, `Verify.p6947`, `Verify.p6949`, `Verify.p6959`, `Verify.p6971`, `Verify.p7013`, `Verify.p7019`, `Verify.p7039`, `Verify.p7069`, `Verify.p7121`, `Verify.p7177`, `Verify.p7193`, `Verify.p7207`, `Verify.p7211`, `Verify.p7237`, `Verify.p7247`, `Verify.p7253`, `Verify.p7283`, `Verify.p7307`, `Verify.p7369`, `Verify.p7393`, `Verify.p7433`, `Verify.p7459`, `Verify.p7523`, `Verify.p7529`, `Verify.p7559`, `Verify.p7573`, `Verify.p7639`, `Verify.p7643`, `Verify.p7669`, `Verify.p7691`, `Verify.p7699`, `Verify.p7717`, `Verify.p7741`, `Verify.p7789`, `Verify.p7853`, `Verify.p7867`, `Verify.p7879`, `Verify.p7883`, `Verify.p7901`, `Verify.p7927`, `Verify.p7951`, `Verify.p7963`, `Verify.p8017`, `Verify.p8053`, `Verify.p8059`, `Verify.p8093`, `Verify.p8111`, `Verify.p8117`, `Verify.p8123`, `Verify.p8147`, `Verify.p8167`, `Verify.p8191`, `Verify.p8221`, `Verify.p8233`, `Verify.p8237`, `Verify.p8243`, `Verify.p8317`, `Verify.p8377`, `Verify.p8419`, `Verify.p8429`, `Verify.p8443`, `Verify.p8521`, `Verify.p8539`, `Verify.p8623`, `Verify.p8669`, `Verify.p8677`, `Verify.p8681`, `Verify.p8693`, `Verify.p8731`, `Verify.p8753`, `Verify.p8783`, `Verify.p8803`, `Verify.p8821`, `Verify.p8831`, `Verify.p8867`, `Verify.p8893`, `Verify.p8923`, `Verify.p8929`, `Verify.p8933`, `Verify.p8941`, `Verify.p8951`, `Verify.p8971`, `Verify.p9001`, `Verify.p9013`, `Verify.p9029`, `Verify.p9049`, `Verify.p9067`, `Verify.p9161`, `Verify.p9173`, `Verify.p9181`, `Verify.p9203`, `Verify.p9239`, `Verify.p9257`, `Verify.p9341`, `Verify.p9371`, `Verify.p9403`, `Verify.p9413`, `Verify.p9433`, `Verify.p9437`, `Verify.p9473`, `Verify.p9533`, `Verify.p9601`, `Verify.p9613`, `Verify.p9631`, `Verify.p9677`, `Verify.p9697`, `Verify.p9721`, `Verify.p9817`, `Verify.p9829`, `Verify.p9887`, `Verify.p9907`, `Verify.p9973`, `Verify.p10037`, `Verify.p10091`, `Verify.p10093`, `Verify.p10141`, `Verify.p10159`, `Verify.p10163`, `Verify.p10223`, `Verify.p10243`, `Verify.p10267`, `Verify.p10301`, `Verify.p10321`, `Verify.p10331`, `Verify.p10333`, `Verify.p10369`, `Verify.p10457`, `Verify.p10459`, `Verify.p10499`, `Verify.p10651`, `Verify.p10657`, `Verify.p10667`, `Verify.p10687`, `Verify.p10711`, `Verify.p10789`, `Verify.p10799`, `Verify.p10831`, `Verify.p10847`, `Verify.p10861`, `Verify.p10867`, `Verify.p10957`, `Verify.p10987`, `Verify.p11117`, `Verify.p11119`, `Verify.p11177`, `Verify.p11197`, `Verify.p11299`, `Verify.p11311`, `Verify.p11317`, `Verify.p11329`, `Verify.p11351`, `Verify.p11369`, `Verify.p11393`, `Verify.p11447`, `Verify.p11483`, `Verify.p11497`, `Verify.p11549`, `Verify.p11593`, `Verify.p11617`, `Verify.p11621`, `Verify.p11681`, `Verify.p11701`, `Verify.p11777`, `Verify.p11779`, `Verify.p11801`, `Verify.p11813`, `Verify.p11827`, `Verify.p11959`, `Verify.p11987`, `Verify.p12037`, `Verify.p12101`, `Verify.p12119`, `Verify.p12143`, `Verify.p12251`, `Verify.p12277`, `Verify.p12289`, `Verify.p12391`, `Verify.p12421`, `Verify.p12433`, `Verify.p12451`, `Verify.p12553`, `Verify.p12613`, `Verify.p12637`, `Verify.p12641`, `Verify.p12659`, `Verify.p12743`, `Verify.p12781`, `Verify.p12823`, `Verify.p12853`, `Verify.p12911`, `Verify.p12917`, `Verify.p13037`, `Verify.p13043`, `Verify.p13099`, `Verify.p13171`, `Verify.p13219`, `Verify.p13267`, `Verify.p13337`, `Verify.p13463`, `Verify.p13499`, `Verify.p13567`, `Verify.p13619`, `Verify.p13693`, `Verify.p13757`, `Verify.p13759`, `Verify.p13763`, `Verify.p13859`, `Verify.p13883`, `Verify.p13901`, `Verify.p13933`, `Verify.p14009`, `Verify.p14011`, `Verify.p14051`, `Verify.p14071`, `Verify.p14143`, `Verify.p14153`, `Verify.p14173`, `Verify.p14243`, `Verify.p14321`, `Verify.p14347`, `Verify.p14369`, `Verify.p14411`, `Verify.p14437`, `Verify.p14461`, `Verify.p14479`, `Verify.p14551`, `Verify.p14557`, `Verify.p14593`, `Verify.p14657`, `Verify.p14683`, `Verify.p14737`, `Verify.p14879`, `Verify.p14939`, `Verify.p15013`, `Verify.p15053`, `Verify.p15073`, `Verify.p15107`, `Verify.p15161`, `Verify.p15233`, `Verify.p15259`, `Verify.p15263`, `Verify.p15277`, `Verify.p15287`, `Verify.p15307`, `Verify.p15361`, `Verify.p15373`, `Verify.p15383`, `Verify.p15391`, `Verify.p15461`, `Verify.p15493`, `Verify.p15551`, `Verify.p15581`, `Verify.p15607`, `Verify.p15649`, `Verify.p15671`, `Verify.p15737`, `Verify.p15739`, `Verify.p15791`, `Verify.p15797`, `Verify.p15959`, `Verify.p15991`, `Verify.p16001`, `Verify.p16063`, `Verify.p16069`, `Verify.p16073`, `Verify.p16097`, `Verify.p16183`, `Verify.p16217`, `Verify.p16229`, `Verify.p16427`, `Verify.p16487`, `Verify.p16519`, `Verify.p16631`, `Verify.p16633`, `Verify.p16703`, `Verify.p16747`, `Verify.p16759`, `Verify.p16811`, `Verify.p16843`, `Verify.p16889`, `Verify.p16903`, `Verify.p16937`, `Verify.p16943`, `Verify.p16963`, `Verify.p17029`, `Verify.p17033`, `Verify.p17117`, `Verify.p17137`, `Verify.p17167`, `Verify.p17189`, `Verify.p17333`, `Verify.p17509`, `Verify.p17609`, `Verify.p17627`, `Verify.p17683`, `Verify.p17713`, `Verify.p17749`, `Verify.p17761`, `Verify.p17791`, `Verify.p17903`, `Verify.p17923`, `Verify.p18181`, `Verify.p18233`, `Verify.p18287`, `Verify.p18397`, `Verify.p18413`, `Verify.p18461`, `Verify.p18481`, `Verify.p18493`, `Verify.p18517`, `Verify.p18521`, `Verify.p18553`, `Verify.p18593`, `Verify.p18713`, `Verify.p18719`, `Verify.p18731`, `Verify.p18743`, `Verify.p18773`, `Verify.p18787`, `Verify.p18859`, `Verify.p18917`, `Verify.p18979`, `Verify.p19001`, `Verify.p19069`, `Verify.p19121`, `Verify.p19181`, `Verify.p19333`, `Verify.p19373`, `Verify.p19447`, `Verify.p19463`, `Verify.p19483`, `Verify.p19489`, `Verify.p19531`, `Verify.p19553`, `Verify.p19603`, `Verify.p19727`, `Verify.p19889`, `Verify.p19927`, `Verify.p19991`, `Verify.p20021`, `Verify.p20047`, `Verify.p20063`, `Verify.p20089`, `Verify.p20113`, `Verify.p20249`, `Verify.p20323`, `Verify.p20347`, `Verify.p20411`, `Verify.p20431`, `Verify.p20477`, `Verify.p20593`, `Verify.p20663`, `Verify.p20707`, `Verify.p20749`, `Verify.p20807`, `Verify.p20897`, `Verify.p20939`, `Verify.p20959`, `Verify.p20981`, `Verify.p20983`, `Verify.p21067`, `Verify.p21169`, `Verify.p21481`, `Verify.p21521`, `Verify.p21601`, `Verify.p21683`, `Verify.p21701`, `Verify.p21727`, `Verify.p21737`, `Verify.p21821`, `Verify.p21839`, `Verify.p21943`, `Verify.p22037`, `Verify.p22067`, `Verify.p22079`, `Verify.p22171`, `Verify.p22229`, `Verify.p22259`, `Verify.p22277`, `Verify.p22391`, `Verify.p22409`, `Verify.p22709`, `Verify.p22721`, `Verify.p22751`, `Verify.p22811`, `Verify.p22937`, `Verify.p23059`, `Verify.p23087`, `Verify.p23099`, `Verify.p23279`, `Verify.p23311`, `Verify.p23339`, `Verify.p23459`, `Verify.p23603`, `Verify.p23627`, `Verify.p23743`, `Verify.p23827`, `Verify.p23957`, `Verify.p23971`, `Verify.p24029`, `Verify.p24113`, `Verify.p24239`, `Verify.p24317`, `Verify.p24421`, `Verify.p24691`, `Verify.p24733`, `Verify.p24809`, `Verify.p24821`, `Verify.p24841`, `Verify.p25031`, `Verify.p25073`, `Verify.p25097`, `Verify.p25303`, `Verify.p25309`, `Verify.p25357`, `Verify.p25409`, `Verify.p25457`, `Verify.p25579`, `Verify.p25633`, `Verify.p25657`, `Verify.p25747`, `Verify.p26107`, `Verify.p26153`, `Verify.p26209`, `Verify.p26249`, `Verify.p26263`, `Verify.p26417`, `Verify.p26479`, `Verify.p26497`, `Verify.p26557`, `Verify.p26647`, `Verify.p26729`, `Verify.p26759`, `Verify.p26821`, `Verify.p26987`, `Verify.p27091`, `Verify.p27127`, `Verify.p27277`, `Verify.p27481`, `Verify.p27487`, `Verify.p27527`, `Verify.p27529`, `Verify.p27743`, `Verify.p27749`, `Verify.p27793`, `Verify.p27901`, `Verify.p27961`, `Verify.p28019`, `Verify.p28051`, `Verify.p28087`, `Verify.p28097`, `Verify.p28151`, `Verify.p28309`, `Verify.p28393`, `Verify.p28477`, `Verify.p28571`, `Verify.p28663`, `Verify.p28687`, `Verify.p28753`, `Verify.p28771`, `Verify.p28817`, `Verify.p28859`, `Verify.p28949`, `Verify.p29033`, `Verify.p29167`, `Verify.p29759`, `Verify.p29833`, `Verify.p29837`, `Verify.p30133`, `Verify.p30323`, `Verify.p30341`, `Verify.p30427`, `Verify.p30497`, `Verify.p30637`, `Verify.p30703`, `Verify.p30809`, `Verify.p30817`, `Verify.p30839`, `Verify.p30931`, `Verify.p31039`, `Verify.p31151`, `Verify.p31183`, `Verify.p31223`, `Verify.p31319`, `Verify.p31469`, `Verify.p31531`, `Verify.p31649`, `Verify.p31859`, `Verify.p32003`, `Verify.p32059`, `Verify.p32099`, `Verify.p32141`, `Verify.p32191`, `Verify.p32203`, `Verify.p32213`, `Verify.p32563`, `Verify.p32719`, `Verify.p32779`, `Verify.p32969`, `Verify.p32993`, `Verify.p33161`, `Verify.p33181`, `Verify.p33191`, `Verify.p33547`, `Verify.p33577`, `Verify.p33637`, `Verify.p33773`, `Verify.p34217`, `Verify.p34337`, `Verify.p34381`, `Verify.p34429`, `Verify.p34457`, `Verify.p34487`, `Verify.p35327`, `Verify.p35381`, `Verify.p35423`, `Verify.p35449`, `Verify.p35569`, `Verify.p36137`, `Verify.p36319`, `Verify.p36467`, `Verify.p36563`, `Verify.p37361`, `Verify.p37409`, `Verify.p37423`, `Verify.p37501`, `Verify.p37507`, `Verify.p37547`, `Verify.p37619`, `Verify.p37633`, `Verify.p37649`, `Verify.p37663`, `Verify.p37699`, `Verify.p37957`, `Verify.p37993`, `Verify.p38543`, `Verify.p38669`, `Verify.p38699`, `Verify.p38707`, `Verify.p38713`, `Verify.p38993`, `Verify.p39107`, `Verify.p39409`, `Verify.p39659`, `Verify.p39779`, `Verify.p39929`, `Verify.p40087`, `Verify.p40189`, `Verify.p40459`, `Verify.p40499`, `Verify.p40637`, `Verify.p40823`, `Verify.p40927`, `Verify.p40973`, `Verify.p41161`, `Verify.p41231`, `Verify.p41381`, `Verify.p41491`, `Verify.p41539`, `Verify.p41681`, `Verify.p41771`, `Verify.p41777`, `Verify.p41959`, `Verify.p42181`, `Verify.p42487`, `Verify.p42571`, `Verify.p42899`, `Verify.p43037`, `Verify.p43397`, `Verify.p43487`, `Verify.p43691`, `Verify.p43787`, `Verify.p43961`, `Verify.p44351`, `Verify.p44497`, `Verify.p44533`, `Verify.p44789`, `Verify.p44819`, `Verify.p45337`, `Verify.p45641`, `Verify.p46021`, `Verify.p46141`, `Verify.p46199`, `Verify.p46327`, `Verify.p46457`, `Verify.p46559`, `Verify.p46727`, `Verify.p47251`, `Verify.p47279`, `Verify.p47659`, `Verify.p47797`, `Verify.p47837`, `Verify.p47951`, `Verify.p48337`, `Verify.p48541`, `Verify.p48731`, `Verify.p48757`, `Verify.p49009`, `Verify.p49109`, `Verify.p49253`, `Verify.p49451`, `Verify.p49937`, `Verify.p50147`, `Verify.p50359`, `Verify.p50461`, `Verify.p50951`, `Verify.p51031`, `Verify.p51199`, `Verify.p52027`, `Verify.p52081`, `Verify.p52189`, `Verify.p52289`, `Verify.p52453`, `Verify.p52543`, `Verify.p52783`, `Verify.p52837`, `Verify.p52883`, `Verify.p52999`, `Verify.p53047`, `Verify.p53381`, `Verify.p53629`, `Verify.p53633`, `Verify.p54499`, `Verify.p54559`, `Verify.p54581`, `Verify.p54623`, `Verify.p54983`, `Verify.p55411`, `Verify.p55487`, `Verify.p55871`, `Verify.p55897`, `Verify.p55921`, `Verify.p56131`, `Verify.p56629`, `Verify.p56731`, `Verify.p57899`, `Verify.p58151`, `Verify.p58511`, `Verify.p58963`, `Verify.p59243`, `Verify.p59471`, `Verify.p59833`, `Verify.p60259`, `Verify.p60337`, `Verify.p60521`, `Verify.p61091`, `Verify.p61417`, `Verify.p61609`, `Verify.p61933`, `Verify.p62099`, `Verify.p62207`, `Verify.p62311`, `Verify.p62627`, `Verify.p62653`, `Verify.p62731`, `Verify.p62761`, `Verify.p62773`, `Verify.p63029`, `Verify.p63059`, `Verify.p63131`, `Verify.p63311`, `Verify.p63317`, `Verify.p63367`, `Verify.p63389`, `Verify.p63467`, `Verify.p63527`, `Verify.p63761`, `Verify.p63781`, `Verify.p63841`, `Verify.p64007`, `Verify.p64013`, `Verify.p64123`, `Verify.p64451`, `Verify.p64591`, `Verify.p64633`, `Verify.p64921`, `Verify.p65099`, `Verify.p65633`, `Verify.p65809`, `Verify.p66403`, `Verify.p66721`, `Verify.p67153`, `Verify.p67547`, `Verify.p67801`, `Verify.p68227`, `Verify.p68261`, `Verify.p68449`, `Verify.p68669`, `Verify.p68737`, `Verify.p68819`, `Verify.p69239`, `Verify.p69401`, `Verify.p69491`, `Verify.p69497`, `Verify.p70067`, `Verify.p70501`, `Verify.p70663`, `Verify.p70921`, `Verify.p71287`, `Verify.p71293`, `Verify.p71593`, `Verify.p72091`, `Verify.p72227`, `Verify.p72649`, `Verify.p73417`, `Verify.p73589`, `Verify.p73709`, `Verify.p73819`, `Verify.p73973`, `Verify.p74311`, `Verify.p74411`, `Verify.p74707`, `Verify.p75149`, `Verify.p75181`, `Verify.p75239`, `Verify.p75337`, `Verify.p75541`, `Verify.p75679`, `Verify.p75731`, `Verify.p75821`, `Verify.p75913`, `Verify.p76163`, `Verify.p76507`, `Verify.p76603`, `Verify.p76847`, `Verify.p77369`, `Verify.p77587`, `Verify.p77933`, `Verify.p79357`, `Verify.p79559`, `Verify.p79997`, `Verify.p80369`, `Verify.p81233`, `Verify.p82361`, `Verify.p82463`, `Verify.p82837`, `Verify.p83267`, `Verify.p83299`, `Verify.p83791`, `Verify.p83933`, `Verify.p84131`, `Verify.p84247`, `Verify.p85597`, `Verify.p85667`, `Verify.p86627`, `Verify.p86929`, `Verify.p87383`, `Verify.p87509`, `Verify.p87641`, `Verify.p87943`, `Verify.p88007`, `Verify.p88427`, `Verify.p88843`, `Verify.p88937`, `Verify.p88951`, `Verify.p89153`, `Verify.p89561`, `Verify.p89611`, `Verify.p90067`, `Verify.p90709`, `Verify.p90841`, `Verify.p92761`, `Verify.p92767`, `Verify.p92821`, `Verify.p92899`, `Verify.p93307`, `Verify.p93493`, `Verify.p94559`, `Verify.p94597`, `Verify.p94907`, `Verify.p95089`, `Verify.p95527`, `Verify.p95857`, `Verify.p96337`, `Verify.p96419`, `Verify.p96821`, `Verify.p97303`, `Verify.p97687`, `Verify.p97883`, `Verify.p97987`, `Verify.p98443`, `Verify.p98947`, `Verify.p99137`, `Verify.p99149`, `Verify.p99259`, `Verify.p99487`, `Verify.p99991`, `Verify.p100297`, `Verify.p100393`, `Verify.p100519`, `Verify.p100703`, `Verify.p100769`, `Verify.p100829`, `Verify.p100927`, `Verify.p101197`, `Verify.p101419`, `Verify.p101467`, `Verify.p101603`, `Verify.p102077`, `Verify.p102229`, `Verify.p102317`, `Verify.p102911`, `Verify.p103141`, `Verify.p103289`, `Verify.p103349`, `Verify.p103399`, `Verify.p104579`, `Verify.p105359`, `Verify.p105613`, `Verify.p105953`, `Verify.p106703`, `Verify.p108991`, `Verify.p109717`, `Verify.p110261`, `Verify.p110597`, `Verify.p110849`, `Verify.p110899`, `Verify.p111103`, `Verify.p111791`, `Verify.p112459`, `Verify.p112691`, `Verify.p113111`, `Verify.p113501`, `Verify.p114203`, `Verify.p114479`, `Verify.p114691`, `Verify.p114743`, `Verify.p115249`, `Verify.p117223`, `Verify.p117529`, `Verify.p117763`, `Verify.p118661`, `Verify.p118757`, `Verify.p119489`, `Verify.p120577`, `Verify.p120917`, `Verify.p121171`, `Verify.p122027`, `Verify.p122099`, `Verify.p123191`, `Verify.p123637`, `Verify.p123931`, `Verify.p124951`, `Verify.p125053`, `Verify.p125669`, `Verify.p126443`, `Verify.p128591`, `Verify.p128837`, `Verify.p128873`, `Verify.p130579`, `Verify.p131111`, `Verify.p131267`, `Verify.p132313`, `Verify.p132589`, `Verify.p132637`, `Verify.p132761`, `Verify.p133241`, `Verify.p133283`, `Verify.p133351`, `Verify.p133769`, `Verify.p134207`, `Verify.p134293`, `Verify.p134341`, `Verify.p134371`, `Verify.p135281`, `Verify.p135497`, `Verify.p135671`, `Verify.p135851`, `Verify.p136523`, `Verify.p137183`, `Verify.p137339`, `Verify.p138181`, `Verify.p138841`, `Verify.p139813`, `Verify.p139939`, `Verify.p141277`, `Verify.p142019`, `Verify.p142157`, `Verify.p142657`, `Verify.p143807`, `Verify.p144839`, `Verify.p144967`, `Verify.p145031`, `Verify.p145679`, `Verify.p145709`, `Verify.p146407`, `Verify.p147089`, `Verify.p147571`, `Verify.p147607`, `Verify.p147863`, `Verify.p148079`, `Verify.p148387`, `Verify.p148399`, `Verify.p149197`, `Verify.p149899`, `Verify.p150961`, `Verify.p151057`, `Verify.p151451`, `Verify.p151579`, `Verify.p151643`, `Verify.p152041`, `Verify.p152657`, `Verify.p153409`, `Verify.p153739`, `Verify.p153997`, `Verify.p154897`, `Verify.p156493`, `Verify.p156691`, `Verify.p157667`, `Verify.p158597`, `Verify.p158863`, `Verify.p160243`, `Verify.p160481`, `Verify.p160649`, `Verify.p160781`, `Verify.p161459`, `Verify.p161831`, `Verify.p162007`, `Verify.p162251`, `Verify.p162853`, `Verify.p162901`, `Verify.p163307`, `Verify.p163337`, `Verify.p163847`, `Verify.p166157`, `Verify.p166303`, `Verify.p167471`, `Verify.p168263`, `Verify.p168523`, `Verify.p169369`, `Verify.p170279`, `Verify.p171293`, `Verify.p171401`, `Verify.p172283`, `Verify.p172717`, `Verify.p173263`, `Verify.p175631`, `Verify.p175673`, `Verify.p176129`, `Verify.p178403`, `Verify.p179243`, `Verify.p181459`, `Verify.p183661`, `Verify.p184693`, `Verify.p185221`, `Verify.p185531`, `Verify.p185767`, `Verify.p186103`, `Verify.p187651`, `Verify.p187699`, `Verify.p188291`, `Verify.p188579`, `Verify.p188869`, `Verify.p189479`, `Verify.p192949`, `Verify.p193301`, `Verify.p193841`, `Verify.p194203`, `Verify.p195131`, `Verify.p197569`, `Verify.p197959`, `Verify.p201499`, `Verify.p201829`, `Verify.p204311`, `Verify.p204427`, `Verify.p204613`, `Verify.p204797`, `Verify.p205171`, `Verify.p205823`, `Verify.p206879`, `Verify.p207257`, `Verify.p207341`, `Verify.p207433`, `Verify.p208933`, `Verify.p209063`, `Verify.p209569`, `Verify.p210173`, `Verify.p213133`, `Verify.p213253`, `Verify.p216071`, `Verify.p217271`, `Verify.p217681`, `Verify.p219001`, `Verify.p219649`, `Verify.p221261`, `Verify.p222419`, `Verify.p223061`, `Verify.p224201`, `Verify.p224563`, `Verify.p225611`, `Verify.p227081`, `Verify.p227743`, `Verify.p232013`, `Verify.p232391`, `Verify.p237547`, `Verify.p238361`, `Verify.p240349`, `Verify.p241069`, `Verify.p242729`, `Verify.p244199`, `Verify.p245039`, `Verify.p246527`, `Verify.p249517`, `Verify.p251081`, `Verify.p252463`, `Verify.p254027`, `Verify.p254873`, `Verify.p256541`, `Verify.p257921`, `Verify.p258659`, `Verify.p259643`, `Verify.p260629`, `Verify.p261959`, `Verify.p262109`, `Verify.p262489`, `Verify.p262723`, `Verify.p264949`, `Verify.p267133`, `Verify.p267401`, `Verify.p268613`, `Verify.p269387`, `Verify.p269519`, `Verify.p271571`, `Verify.p271657`, `Verify.p271703`, `Verify.p271981`, `Verify.p272603`, `Verify.p272771`, `Verify.p275201`, `Verify.p275339`, `Verify.p275911`, `Verify.p277411`, `Verify.p277601`, `Verify.p277663`, `Verify.p277747`, `Verify.p279709`, `Verify.p280883`, `Verify.p286469`, `Verify.p288179`, `Verify.p288551`, `Verify.p293399`, `Verify.p294211`, `Verify.p295033`, `Verify.p295201`, `Verify.p295727`, `Verify.p295777`, `Verify.p296477`, `Verify.p297019`, `Verify.p298679`, `Verify.p299941`, `Verify.p300743`, `Verify.p301153`, `Verify.p301681`, `Verify.p302843`, `Verify.p302903`, `Verify.p306139`, `Verify.p308447`, `Verify.p309671`, `Verify.p310021`, `Verify.p310333`, `Verify.p312857`, `Verify.p313853`, `Verify.p315881`, `Verify.p319001`, `Verify.p319147`, `Verify.p321199`, `Verify.p321313`, `Verify.p322807`, `Verify.p327739`, `Verify.p328121`, `Verify.p328721`, `Verify.p329729`, `Verify.p331349`, `Verify.p331909`, `Verify.p333197`, `Verify.p335527`, `Verify.p335689`, `Verify.p336527`, `Verify.p337097`, `Verify.p338461`, `Verify.p340693`, `Verify.p341273`, `Verify.p341659`, `Verify.p344237`, `Verify.p344753`, `Verify.p345731`, `Verify.p349829`, `Verify.p350429`, `Verify.p358313`, `Verify.p361523`, `Verify.p364031`, `Verify.p364853`, `Verify.p366703`, `Verify.p367849`, `Verify.p372473`, `Verify.p372979`, `Verify.p373717`, `Verify.p374741`, `Verify.p375971`, `Verify.p376631`, `Verify.p379087`, `Verify.p379133`, `Verify.p379931`, `Verify.p382069`, `Verify.p387071`, `Verify.p387683`, `Verify.p390263`, `Verify.p397237`, `Verify.p401827`, `Verify.p404323`, `Verify.p404461`, `Verify.p407741`, `Verify.p407783`, `Verify.p408623`, `Verify.p408637`, `Verify.p413551`, `Verify.p415861`, `Verify.p416851`, `Verify.p417751`, `Verify.p419417`, `Verify.p420103`, `Verify.p420929`, `Verify.p426707`, `Verify.p430277`, `Verify.p432023`, `Verify.p433787`, `Verify.p435541`, `Verify.p436097`, `Verify.p437201`, `Verify.p439429`, `Verify.p440227`, `Verify.p443353`, `Verify.p452131`, `Verify.p453269`, `Verify.p453907`, `Verify.p454231`, `Verify.p460633`, `Verify.p461233`, `Verify.p462373`, `Verify.p470473`, `Verify.p474707`, `Verify.p476143`, `Verify.p477259`, `Verify.p486221`, `Verify.p486653`, `Verify.p491137`, `Verify.p494167`, `Verify.p495389`, `Verify.p495421`, `Verify.p499397`, `Verify.p502081`, `Verify.p505969`, `Verify.p511457`, `Verify.p513083`, `Verify.p518473`, `Verify.p519287`, `Verify.p519889`, `Verify.p524219`, `Verify.p524869`, `Verify.p525893`, `Verify.p531637`, `Verify.p532751`, `Verify.p533321`, `Verify.p536279`, `Verify.p536509`, `Verify.p543233`, `Verify.p543859`, `Verify.p545497`, `Verify.p548201`, `Verify.p548687`, `Verify.p553549`, `Verify.p556799`, `Verify.p558703`, `Verify.p570403`, `Verify.p570491`, `Verify.p572179`, `Verify.p572939`, `Verify.p576341`, `Verify.p576701`, `Verify.p581551`, `Verify.p584809`, `Verify.p587773`, `Verify.p590593`, `Verify.p598007`, `Verify.p600167`, `Verify.p601487`, `Verify.p601763`, `Verify.p606857`, `Verify.p613903`, `Verify.p619589`, `Verify.p626693`, `Verify.p627961`, `Verify.p630709`, `Verify.p634597`, `Verify.p637379`, `Verify.p639713`, `Verify.p640973`, `Verify.p653153`, `Verify.p654943`, `Verify.p655103`, `Verify.p657557`, `Verify.p661883`, `Verify.p663571`, `Verify.p667487`, `Verify.p671921`, `Verify.p673573`, `Verify.p685393`, `Verify.p688147`, `Verify.p690869`, `Verify.p691463`, `Verify.p692281`, `Verify.p693683`, `Verify.p696617`, `Verify.p697757`, `Verify.p702199`, `Verify.p702743`, `Verify.p705017`, `Verify.p709351`, `Verify.p718723`, `Verify.p721141`, `Verify.p726137`, `Verify.p727021`, `Verify.p732467`, `Verify.p734189`, `Verify.p743111`, `Verify.p753229`, `Verify.p758837`, `Verify.p759313`, `Verify.p764593`, `Verify.p773023`, `Verify.p774143`, `Verify.p780931`, `Verify.p790277`, `Verify.p792709`, `Verify.p793633`, `Verify.p796193`, `Verify.p801179`, `Verify.p817679`, `Verify.p829733`, `Verify.p833363`, `Verify.p834671`, `Verify.p835013`, `Verify.p835441`, `Verify.p841859`, `Verify.p843091`, `Verify.p853493`, `Verify.p858269`, `Verify.p862187`, `Verify.p871459`, `Verify.p874403`, `Verify.p875209`, `Verify.p882367`, `Verify.p883339`, `Verify.p888781`, `Verify.p895691`, `Verify.p898153`, `Verify.p902357`, `Verify.p903449`, `Verify.p909691`, `Verify.p909859`, `Verify.p928307`, `Verify.p934319`, `Verify.p939317`, `Verify.p943409`, `Verify.p944473`, `Verify.p948907`, `Verify.p961397`, `Verify.p963241`, `Verify.p963719`, `Verify.p965647`, `Verify.p992591`, `Verify.p996253`, `Verify.p1003931`, `Verify.p1005679`, `Verify.p1006853`, `Verify.p1013239`, `Verify.p1016783`, `Verify.p1025659`, `Verify.p1060223`, `Verify.p1061227`, `Verify.p1063319`, `Verify.p1066643`, `Verify.p1076587`, `Verify.p1079101`, `Verify.p1093111`, `Verify.p1093357`, `Verify.p1096219`, `Verify.p1099223`, `Verify.p1113257`, `Verify.p1135451`, `Verify.p1150957`, `Verify.p1179329`, `Verify.p1191529`, `Verify.p1198363`, `Verify.p1206323`, `Verify.p1224763`, `Verify.p1227719`, `Verify.p1232461`, `Verify.p1253897`, `Verify.p1268777`, `Verify.p1280743`, `Verify.p1281193`, `Verify.p1288891`, `Verify.p1289213`, `Verify.p1290551`, `Verify.p1291229`, `Verify.p1300021`, `Verify.p1301413`, `Verify.p1324649`, `Verify.p1333511`, `Verify.p1339859`, `Verify.p1352293`, `Verify.p1353329`, `Verify.p1357901`, `Verify.p1363837`, `Verify.p1366459`, `Verify.p1367501`, `Verify.p1395661`, `Verify.p1402231`, `Verify.p1402397`, `Verify.p1407551`, `Verify.p1409033`, `Verify.p1416997`, `Verify.p1437011`, `Verify.p1450429`, `Verify.p1454351`, `Verify.p1461769`, `Verify.p1466719`, `Verify.p1471397`, `Verify.p1478189`, `Verify.p1478381`, `Verify.p1480669`, `Verify.p1483991`, `Verify.p1502161`, `Verify.p1507171`, `Verify.p1513273`, `Verify.p1557551`, `Verify.p1570631`, `Verify.p1588949`, `Verify.p1591697`, `Verify.p1596061`, `Verify.p1600891`, `Verify.p1613981`, `Verify.p1621469`, `Verify.p1629427`, `Verify.p1633243`, `Verify.p1633747`, `Verify.p1635619`, `Verify.p1636627`, `Verify.p1645843`, `Verify.p1653749`, `Verify.p1659667`, `Verify.p1662593`, `Verify.p1664561`, `Verify.p1666727`, `Verify.p1681661`, `Verify.p1686749`, `Verify.p1702927`, `Verify.p1717129`, `Verify.p1731073`, `Verify.p1736677`, `Verify.p1743613`, `Verify.p1765349`, `Verify.p1769017`, `Verify.p1770277`, `Verify.p1774363`, `Verify.p1781053`, `Verify.p1784957`, `Verify.p1791473`, `Verify.p1803551`, `Verify.p1824881`, `Verify.p1845559`, `Verify.p1849493`, `Verify.p1859203`, `Verify.p1868051`, `Verify.p1878913`, `Verify.p1883699`, `Verify.p1884209`, `Verify.p1912577`, `Verify.p1914587`, `Verify.p1925899`, `Verify.p1927789`, `Verify.p1937731`, `Verify.p1940423`, `Verify.p1948511`, `Verify.p1971443`, `Verify.p1974029`, `Verify.p1975709`, `Verify.p1988729`, `Verify.p1994299`, `Verify.p2004931`, `Verify.p2013707`, `Verify.p2024339`, `Verify.p2027117`, `Verify.p2042851`, `Verify.p2053951`, `Verify.p2094359`, `Verify.p2094737`, `Verify.p2099477`, `Verify.p2109911`, `Verify.p2115523`, `Verify.p2122193`, `Verify.p2126639`, `Verify.p2134079`, `Verify.p2153903`, `Verify.p2154727`, `Verify.p2184187`, `Verify.p2199803`, `Verify.p2203393`, `Verify.p2212663`, `Verify.p2222653`, `Verify.p2226373`, `Verify.p2237009`, `Verify.p2243669`, `Verify.p2245631`, `Verify.p2259493`, `Verify.p2275667`, `Verify.p2279897`, `Verify.p2312677`, `Verify.p2322851`, `Verify.p2364599`, `Verify.p2396353`, `Verify.p2421733`, `Verify.p2525753`, `Verify.p2593621`, `Verify.p2598989`, `Verify.p2650751`, `Verify.p2651837`, `Verify.p2660521`, `Verify.p2678873`, `Verify.p2684531`, `Verify.p2694031`, `Verify.p2701483`, `Verify.p2726483`, `Verify.p2746781`, `Verify.p2769601`, `Verify.p2769751`, `Verify.p2787289`, `Verify.p2857199`, `Verify.p2871811`, `Verify.p2890091`, `Verify.p2906509`, `Verify.p2914883`, `Verify.p2936183`, `Verify.p2950151`, `Verify.p2951027`, `Verify.p2956763`, `Verify.p2993527`, `Verify.p2999411`, `Verify.p3002089`, `Verify.p3003449`, `Verify.p3027811`, `Verify.p3047483`, `Verify.p3056593`, `Verify.p3092093`, `Verify.p3101971`, `Verify.p3111593`, `Verify.p3113923`, `Verify.p3131771`, `Verify.p3136603`, `Verify.p3169451`, `Verify.p3254813`, `Verify.p3257297`, `Verify.p3266479`, `Verify.p3274681`, `Verify.p3286249`, `Verify.p3346961`, `Verify.p3364393`, `Verify.p3377167`, `Verify.p3377879`, `Verify.p3381269`, `Verify.p3508753`, `Verify.p3520141`, `Verify.p3533357`, `Verify.p3546031`, `Verify.p3567103`, `Verify.p3577313`, `Verify.p3584149`, `Verify.p3592613`, `Verify.p3606467`, `Verify.p3617711`, `Verify.p3640519`, `Verify.p3657151`, `Verify.p3679451`, `Verify.p3685861`, `Verify.p3747307`, `Verify.p3751591`, `Verify.p3784639`, `Verify.p3832403`, `Verify.p3882649`, `Verify.p3895337`, `Verify.p3899653`, `Verify.p3902651`, `Verify.p3918293`, `Verify.p3947023`, `Verify.p3995743`, `Verify.p4015367`, `Verify.p4028707`, `Verify.p4048679`, `Verify.p4062151`, `Verify.p4124221`, `Verify.p4153687`, `Verify.p4169521`, `Verify.p4188719`, `Verify.p4219823`, `Verify.p4237501`, `Verify.p4305953`, `Verify.p4332973`, `Verify.p4339243`, `Verify.p4340659`, `Verify.p4364449`, `Verify.p4409903`, `Verify.p4416133`, `Verify.p4434877`, `Verify.p4440239`, `Verify.p4459711`, `Verify.p4557373`, `Verify.p4579711`, `Verify.p4580357`, `Verify.p4584323`, `Verify.p4588543`, `Verify.p4656989`, `Verify.p4671449`, `Verify.p4680749`, `Verify.p4690801`, `Verify.p4695953`, `Verify.p4727089`, `Verify.p4784057`, `Verify.p4851877`, `Verify.p4854581`, `Verify.p4887031`, `Verify.p4899053`, `Verify.p4904563`, `Verify.p4990091`, `Verify.p5012647`, `Verify.p5025857`, `Verify.p5083049`, `Verify.p5088217`, `Verify.p5163727`, `Verify.p5205653`, `Verify.p5273137`, `Verify.p5297531`, `Verify.p5305667`, `Verify.p5317217`, `Verify.p5332687`, `Verify.p5336813`, `Verify.p5357719`, `Verify.p5384033`, `Verify.p5397719`, `Verify.p5439223`, `Verify.p5479073`, `Verify.p5479583`, `Verify.p5483461`, `Verify.p5512957`, `Verify.p5533573`, `Verify.p5584129`, `Verify.p5604119`, `Verify.p5647267`, `Verify.p5664101`, `Verify.p5790859`, `Verify.p5796841`, `Verify.p5806901`, `Verify.p5900303`, `Verify.p5907773`, `Verify.p5913527`, `Verify.p5953693`, `Verify.p5967547`, `Verify.p5971337`, `Verify.p6021403`, `Verify.p6071407`, `Verify.p6258157`, `Verify.p6287731`, `Verify.p6292063`, `Verify.p6360113`, `Verify.p6369563`, `Verify.p6422509`, `Verify.p6425789`, `Verify.p6451349`, `Verify.p6513289`, `Verify.p6517061`, `Verify.p6547687`, `Verify.p6592567`, `Verify.p6663941`, `Verify.p6676139`, `Verify.p6721159`, `Verify.p6776771`, `Verify.p6897073`, `Verify.p6899587`, `Verify.p6944771`, `Verify.p6963301`, `Verify.p7036331`, `Verify.p7080809`, `Verify.p7114067`, `Verify.p7151017`, `Verify.p7154627`, `Verify.p7256911`, `Verify.p7270933`, `Verify.p7303789`, `Verify.p7387363`, `Verify.p7413997`, `Verify.p7453133`, `Verify.p7474553`, `Verify.p7480783`, `Verify.p7495777`, `Verify.p7561013`, `Verify.p7626991`, `Verify.p7714543`, `Verify.p7733347`, `Verify.p7745033`, `Verify.p7875451`, `Verify.p7905979`, `Verify.p8046119`, `Verify.p8063053`, `Verify.p8073139`, `Verify.p8138107`, `Verify.p8176159`, `Verify.p8209709`, `Verify.p8209907`, `Verify.p8235103`, `Verify.p8248423`, `Verify.p8297591`, `Verify.p8359009`, `Verify.p8369303`, `Verify.p8396281`, `Verify.p8450441`, `Verify.p8492657`, `Verify.p8526403`, `Verify.p8571601`, `Verify.p8623799`, `Verify.p8655629`, `Verify.p8722829`, `Verify.p8738231`, `Verify.p8768341`, `Verify.p9000517`, `Verify.p9107401`, `Verify.p9129641`, `Verify.p9140477`, `Verify.p9233659`, `Verify.p9269543`, `Verify.p9313979`, `Verify.p9396931`, `Verify.p9496787`, `Verify.p9534643`, `Verify.p9636031`, `Verify.p9688139`, `Verify.p9775247`, `Verify.p9818177`, `Verify.p9832741`, `Verify.p9910567`, `Verify.p9963769`, `Verify.p10024717`, `Verify.p10217563`, `Verify.p10260781`, `Verify.p10512049`, `Verify.p10571893`, `Verify.p10668037`, `Verify.p10881191`, `Verify.p10958147`, `Verify.p10959167`, `Verify.p11120411`, `Verify.p11120761`, `Verify.p11187203`, `Verify.p11277247`, `Verify.p11349539`, `Verify.p11585179`, `Verify.p11971679`, `Verify.p12059711`, `Verify.p12220639`, `Verify.p12491399`, `Verify.p12510193`, `Verify.p12546361`, `Verify.p12656899`, `Verify.p12671249`, `Verify.p12815137`, `Verify.p12838127`, `Verify.p12964397`, `Verify.p13010941`, `Verify.p13190677`, `Verify.p13198819`, `Verify.p13292561`, `Verify.p13307449`, `Verify.p13352279`, `Verify.p13400173`, `Verify.p13457329`, `Verify.p13462993`, `Verify.p13673237`, `Verify.p13711339`, `Verify.p13749061`, `Verify.p13809533`, `Verify.p14025551`, `Verify.p14382317`, `Verify.p14494919`, `Verify.p14699161`, `Verify.p15179071`, `Verify.p15179357`, `Verify.p15297097`, `Verify.p15753763`, `Verify.p15774259`, `Verify.p15940049`, `Verify.p15998137`, `Verify.p16147163`, `Verify.p16180781`, `Verify.p16236131`, `Verify.p16262083`, `Verify.p16315771`, `Verify.p16332431`, `Verify.p16419643`, `Verify.p16479257`, `Verify.p16505261`, `Verify.p16614749`, `Verify.p16618507`, `Verify.p16738607`, `Verify.p16747711`, `Verify.p16921601`, `Verify.p17241773`, `Verify.p17294201`, `Verify.p17459927`, `Verify.p17564681`, `Verify.p17603797`, `Verify.p17913031`, `Verify.p18046817`, `Verify.p18115211`, `Verify.p18486133`, `Verify.p18517781`, `Verify.p19064489`, `Verify.p19229461`, `Verify.p19323097`, `Verify.p19335457`, `Verify.p19349959`, `Verify.p19698761`, `Verify.p19759009`, `Verify.p19773409`, `Verify.p19824911`, `Verify.p20040313`, `Verify.p20144777`, `Verify.p20514271`, `Verify.p20543753`, `Verify.p20575757`, `Verify.p20717261`, `Verify.p20720717`, `Verify.p21065971`, `Verify.p21276187`, `Verify.p21287221`, `Verify.p21289439`, `Verify.p21725819`, `Verify.p21835339`, `Verify.p22570433`, `Verify.p22773173`, `Verify.p23584753`, `Verify.p23648731`, `Verify.p23720299`, `Verify.p23964251`, `Verify.p24002081`, `Verify.p24050399`, `Verify.p24117463`, `Verify.p24344227`, `Verify.p24435163`, `Verify.p24601399`, `Verify.p24745327`, `Verify.p24750389`, `Verify.p24899599`, `Verify.p24972589`, `Verify.p25151761`, `Verify.p25306867`, `Verify.p25534381`, `Verify.p25683941`, `Verify.p25713307`, `Verify.p25761893`, `Verify.p25865611`, `Verify.p25913231`, `Verify.p26205059`, `Verify.p26223643`, `Verify.p26378927`, `Verify.p26418247`, `Verify.p26695913`, `Verify.p26736581`, `Verify.p26976601`, `Verify.p27014831`, `Verify.p27194537`, `Verify.p27271729`, `Verify.p27389513`, `Verify.p27393293`, `Verify.p27833747`, `Verify.p27874213`, `Verify.p28129151`, `Verify.p28367189`, `Verify.p28601399`, `Verify.p28658813`, `Verify.p28784549`, `Verify.p29242571`, `Verify.p29739781`, `Verify.p30011417`, `Verify.p30084673`, `Verify.p30322729`, `Verify.p30646181`, `Verify.p30990227`, `Verify.p31001903`, `Verify.p31329659`, `Verify.p31334651`, `Verify.p31547959`, `Verify.p31606931`, `Verify.p31880099`, `Verify.p31992799`, `Verify.p32714527`, `Verify.p32776151`, `Verify.p32949479`, `Verify.p32977781`, `Verify.p33749041`, `Verify.p33771671`, `Verify.p34107257`, `Verify.p34918753`, `Verify.p35129363`, `Verify.p35178179`, `Verify.p35352193`, `Verify.p35479597`, `Verify.p35637887`, `Verify.p35924531`, `Verify.p36203117`, `Verify.p36418997`, `Verify.p36427291`, `Verify.p36504973`, `Verify.p36841949`, `Verify.p36915773`, `Verify.p37035563`, `Verify.p37043351`, `Verify.p37584581`, `Verify.p37683511`, `Verify.p37795117`, `Verify.p38111873`, `Verify.p38160679`, `Verify.p38257207`, `Verify.p38413423`, `Verify.p38747041`, `Verify.p38970053`, `Verify.p39186899`, `Verify.p39343043`, `Verify.p39664853`, `Verify.p39833383`, `Verify.p40163533`, `Verify.p40604257`, `Verify.p40631137`, `Verify.p40654477`, `Verify.p40694363`, `Verify.p41728079`, `Verify.p42269023`, `Verify.p42463237`, `Verify.p42805237`, `Verify.p43044721`, `Verify.p43826681`, `Verify.p44127997`, `Verify.p44161331`, `Verify.p44219309`, `Verify.p44661977`, `Verify.p45348229`, `Verify.p47314633`, `Verify.p48194623`, `Verify.p48246889`, `Verify.p48412619`, `Verify.p48631249`, `Verify.p49500779`, `Verify.p50066711`, `Verify.p51090167`, `Verify.p51653333`, `Verify.p53605999`, `Verify.p53665691`, `Verify.p53801381`, `Verify.p53829317`, `Verify.p55159913`, `Verify.p56001479`, `Verify.p56359021`, `Verify.p56591809`, `Verify.p56725069`, `Verify.p56814077`, `Verify.p57202799`, `Verify.p57317627`, `Verify.p57329267`, `Verify.p57869293`, `Verify.p58485143`, `Verify.p58602847`, `Verify.p58651289`, `Verify.p61081633`, `Verify.p61425671`, `Verify.p62645239`, `Verify.p63534857`, `Verify.p63750131`, `Verify.p63968683`, `Verify.p64317697`, `Verify.p65511007`, `Verify.p65957627`, `Verify.p67824109`, `Verify.p67941257`, `Verify.p68563961`, `Verify.p69187409`, `Verify.p70107353`, `Verify.p70304669`, `Verify.p70356359`, `Verify.p70640569`, `Verify.p70667141`, `Verify.p71091353`, `Verify.p71451917`, `Verify.p71612689`, `Verify.p72358267`, `Verify.p72926257`, `Verify.p73719197`, `Verify.p74798527`, `Verify.p75162583`, `Verify.p76636013`, `Verify.p77395853`, `Verify.p78544679`, `Verify.p79269733`, `Verify.p80630531`, `Verify.p81515999`, `Verify.p81556933`, `Verify.p81643781`, `Verify.p82557823`, `Verify.p83767153`, `Verify.p83878849`, `Verify.p84078259`, `Verify.p84208181`, `Verify.p84361649`, `Verify.p87665177`, `Verify.p89373841`, `Verify.p90103471`, `Verify.p90770819`, `Verify.p90785633`, `Verify.p90922019`, `Verify.p92336591`, `Verify.p94327463`, `Verify.p94339013`, `Verify.p95570287`, `Verify.p96260299`, `Verify.p96805001`, `Verify.p99224941`, `Verify.p100003621`, `Verify.p100835167`, `Verify.p100898783`, `Verify.p101828213`, `Verify.p104858773`, `Verify.p104995753`, `Verify.p105797927`, `Verify.p107288381`, `Verify.p108430463`, `Verify.p110702723`, `Verify.p111767749`, `Verify.p112549289`, `Verify.p117353573`, `Verify.p117940451`, `Verify.p118155461`, `Verify.p119241559`, `Verify.p120542797`, `Verify.p122383967`, `Verify.p123528347`, `Verify.p123733553`, `Verify.p125872633`, `Verify.p126191837`, `Verify.p127965263`, `Verify.p128423969`, `Verify.p129889049`, `Verify.p129900107`, `Verify.p130209713`, `Verify.p130704661`, `Verify.p131470991`, `Verify.p131663881`, `Verify.p131834057`, `Verify.p133064513`, `Verify.p133733711`, `Verify.p134561587`, `Verify.p136853459`, `Verify.p138441169`, `Verify.p139631629`, `Verify.p141395117`, `Verify.p142182707`, `Verify.p142651591`, `Verify.p143012119`, `Verify.p146343713`, `Verify.p148438357`, `Verify.p151545181`, `Verify.p152302363`, `Verify.p153272027`, `Verify.p154330339`, `Verify.p154915249`, `Verify.p156450691`, `Verify.p157491007`, `Verify.p158194111`, `Verify.p159355459`, `Verify.p161261063`, `Verify.p161861429`, `Verify.p165257693`, `Verify.p165364741`, `Verify.p165960811`, `Verify.p169071493`, `Verify.p169195493`, `Verify.p170668271`, `Verify.p170694547`, `Verify.p172487957`, `Verify.p180799049`, `Verify.p182619163`, `Verify.p184667513`, `Verify.p184673183`, `Verify.p187945531`, `Verify.p189505621`, `Verify.p194578393`, `Verify.p195445391`, `Verify.p197402939`, `Verify.p200803997`, `Verify.p202007969`, `Verify.p202805159`, `Verify.p203280949`, `Verify.p205677949`, `Verify.p205793069`, `Verify.p206288569`, `Verify.p206671853`, `Verify.p207990323`, `Verify.p208896047`, `Verify.p210463151`, `Verify.p214215451`, `Verify.p215372579`, `Verify.p217367197`, `Verify.p225619109`, `Verify.p227356501`, `Verify.p228200473`, `Verify.p228523871`, `Verify.p230891597`, `Verify.p235880903`, `Verify.p237202991`, `Verify.p239000299`, `Verify.p242353637`, `Verify.p243228371`, `Verify.p247325209`, `Verify.p250055107`, `Verify.p251781877`, `Verify.p256401241`, `Verify.p257106611`, `Verify.p260531561`, `Verify.p267063707`, `Verify.p268404233`, `Verify.p272603999`, `Verify.p275494073`, `Verify.p278333161`, `Verify.p279319861`, `Verify.p282019993`, `Verify.p285239681`, `Verify.p288060599`, `Verify.p292289947`, `Verify.p302597719`, `Verify.p307239319`, `Verify.p307497181`, `Verify.p309804983`, `Verify.p314192887`, `Verify.p318226679`, `Verify.p320622187`, `Verify.p321994147`, `Verify.p322522127`, `Verify.p330106433`, `Verify.p330515387`, `Verify.p330834703`, `Verify.p331228171`, `Verify.p333730979`, `Verify.p337490411`, `Verify.p342177893`, `Verify.p347780423`, `Verify.p366870827`, `Verify.p369819179`, `Verify.p369991631`, `Verify.p387531913`, `Verify.p391981459`, `Verify.p393176389`, `Verify.p394482337`, `Verify.p398753977`, `Verify.p402033517`, `Verify.p405291221`, `Verify.p410875061`, `Verify.p411586139`, `Verify.p413652431`, `Verify.p415675033`, `Verify.p422389199`, `Verify.p445632437`, `Verify.p457027243`, `Verify.p463284517`, `Verify.p468068017`, `Verify.p470995487`, `Verify.p493569991`, `Verify.p496052987`, `Verify.p503037767`, `Verify.p505864889`, `Verify.p510609403`, `Verify.p511264903`, `Verify.p513840559`, `Verify.p516082097`, `Verify.p520921553`, `Verify.p526924009`, `Verify.p526946821`, `Verify.p529630061`, `Verify.p530976767`, `Verify.p539629949`, `Verify.p542827877`, `Verify.p549610669`, `Verify.p562879381`, `Verify.p568568423`, `Verify.p576121199`, `Verify.p578819113`, `Verify.p593753429`, `Verify.p601513547`, `Verify.p606410531`, `Verify.p619531751`, `Verify.p626306663`, `Verify.p629789819`, `Verify.p632821949`, `Verify.p647010853`, `Verify.p654355921`, `Verify.p658319261`, `Verify.p659954929`, `Verify.p661682191`, `Verify.p664357157`, `Verify.p667968667`, `Verify.p668952989`, `Verify.p673522247`, `Verify.p677044969`, `Verify.p708305063`, `Verify.p709062517`, `Verify.p720284189`, `Verify.p752837773`, `Verify.p757358071`, `Verify.p822711797`, `Verify.p845271541`, `Verify.p858307049`, `Verify.p859520173`, `Verify.p862088651`, `Verify.p862170611`, `Verify.p883300283`, `Verify.p928750237`, `Verify.p951101167`, `Verify.p951808411`, `Verify.p973769081`, `Verify.p987877613`, `Verify.p1004274143`, `Verify.p1011435487`, `Verify.p1020349873`, `Verify.p1030751731`, `Verify.p1033376117`, `Verify.p1041143149`, `Verify.p1055529107`, `Verify.p1093212193`, `Verify.p1128079973`, `Verify.p1145127301`, `Verify.p1163465581`, `Verify.p1174575361`, `Verify.p1179247243`, `Verify.p1186500281`, `Verify.p1187632603`, `Verify.p1200562723`, `Verify.p1222688287`, `Verify.p1228211249`, `Verify.p1239063503`, `Verify.p1256029087`, `Verify.p1266414463`, `Verify.p1282488749`, `Verify.p1288094651`, `Verify.p1289468951`, `Verify.p1300389791`, `Verify.p1359729979`, `Verify.p1367749711`, `Verify.p1408402211`, `Verify.p1440568379`, `Verify.p1443023941`, `Verify.p1457909051`, `Verify.p1488508543`, `Verify.p1524836569`, `Verify.p1531432277`, `Verify.p1542639667`, `Verify.p1547048669`, `Verify.p1551263933`, `Verify.p1559904121`, `Verify.p1589676757`, `Verify.p1593673769`, `Verify.p1608729139`, `Verify.p1620889861`, `Verify.p1632803119`, `Verify.p1646606149`, `Verify.p1659972761`, `Verify.p1681849369`, `Verify.p1711819093`, `Verify.p1776336977`, `Verify.p1801270613`, `Verify.p1840720603`, `Verify.p1863881473`, `Verify.p1874930107`, `Verify.p1879357171`, `Verify.p1922117987`, `Verify.p1953072841`, `Verify.p1980638599`, `Verify.p1992496799`, `Verify.p1995241111`, `Verify.p2122616399`, `Verify.p2126362631`, `Verify.p2142300131`, `Verify.p2190822241`, `Verify.p2197596529`, `Verify.p2198938789`, `Verify.p2201728579`, `Verify.p2213508497`, `Verify.p2229389347`, `Verify.p2243414083`, `Verify.p2283425927`, `Verify.p2286256103`, `Verify.p2291427709`, `Verify.p2317608511`, `Verify.p2336234423`, `Verify.p2345344693`, `Verify.p2352274231`, `Verify.p2376056257`, `Verify.p2406725929`, `Verify.p2457347293`, `Verify.p2561372929`, `Verify.p2570753573`, `Verify.p2639819717`, `Verify.p2640179909`, `Verify.p2653160803`, `Verify.p2660115331`, `Verify.p2742286453`, `Verify.p2744907901`, `Verify.p2774415727`, `Verify.p2789120431`, `Verify.p2820118591`, `Verify.p2888173711`, `Verify.p2978476069`, `Verify.p3011351093`, `Verify.p3088687741`, `Verify.p3158667527`, `Verify.p3163281133`, `Verify.p3212771803`, `Verify.p3276977659`, `Verify.p3339997933`, `Verify.p3416449979`, `Verify.p3471059461`, `Verify.p3522911659`, `Verify.p3572097877`, `Verify.p3590458489`, `Verify.p3605376611`, `Verify.p3618432263`, `Verify.p3626078867`, `Verify.p3658193053`, `Verify.p3683482087`, `Verify.p3705815557`, `Verify.p3730229959`, `Verify.p3779936071`, `Verify.p3807068329`, `Verify.p3875319131`, `Verify.p3885402841`, `Verify.p3945333251`, `Verify.p3984993599`, `Verify.p3993034277`, `Verify.p4026169897`, `Verify.p4071463607`, `Verify.p4156750331`, `Verify.p4180718431`, `Verify.p4210657519`, `Verify.p4277743237`, `Verify.p4407061999`, `Verify.p4483620839`, `Verify.p4502028931`, `Verify.p4594044571`, `Verify.p4627215419`, `Verify.p4708772323`, `Verify.p4715706013`, `Verify.p4846470119`, `Verify.p4849647251`, `Verify.p4895258827`, `Verify.p4944709691`, `Verify.p4961111357`, `Verify.p4982899069`, `Verify.p5018760053`, `Verify.p5166935219`, `Verify.p5253056621`, `Verify.p5277557297`, `Verify.p5317269031`, `Verify.p5346383209`, `Verify.p5567588951`, `Verify.p5572501423`, `Verify.p5602441751`, `Verify.p5790657881`, `Verify.p5803534147`, `Verify.p5961388409`, `Verify.p5962547653`, `Verify.p5971993579`, `Verify.p6095940469`, `Verify.p6130629943`, `Verify.p6131370551`, `Verify.p6250853993`, `Verify.p6301916633`, `Verify.p6389233241`, `Verify.p6470108531`, `Verify.p6478342217`, `Verify.p6792408937`, `Verify.p6884924477`, `Verify.p6921425669`, `Verify.p6967962691`, `Verify.p7066742873`, `Verify.p7210753223`, `Verify.p7228858321`, `Verify.p7241005883`, `Verify.p7279541651`, `Verify.p7478951041`, `Verify.p7500868657`, `Verify.p7590495713`, `Verify.p7640286127`, `Verify.p7703379331`, `Verify.p7846222961`, `Verify.p7969987199`, `Verify.p8187042299`, `Verify.p8776628629`, `Verify.p8864744489`, `Verify.p9021385489`, `Verify.p9199201337`, `Verify.p9205250027`, `Verify.p9309399863`, `Verify.p9335652881`, `Verify.p9463372271`, `Verify.p9529668961`, `Verify.p9572349733`, `Verify.p9587548469`, `Verify.p9601080913`, `Verify.p9611268701`, `Verify.p9743206813`, `Verify.p9829828199`, `Verify.p9958059233`, `Verify.p10052062469`, `Verify.p10154497231`, `Verify.p10338135349`, `Verify.p10767368923`, `Verify.p10891543231`, `Verify.p11093338849`, `Verify.p11135177903`, `Verify.p11206614611`, `Verify.p11337728903`, `Verify.p11421700933`, `Verify.p11494933069`, `Verify.p11535331993`, `Verify.p11634655811`, `Verify.p11716982531`, `Verify.p11915672393`, `Verify.p12048239821`, `Verify.p12051857023`, `Verify.p12069556123`, `Verify.p12128210621`, `Verify.p12570681503`, `Verify.p12879765881`, `Verify.p13767965677`, `Verify.p13842851339`, `Verify.p14139550591`, `Verify.p14280269743`, `Verify.p14406752677`, `Verify.p14977713763`, `Verify.p15114955657`, `Verify.p15145097131`, `Verify.p15254701961`, `Verify.p15305436199`, `Verify.p15850149713`, `Verify.p15875908379`, `Verify.p15960691987`, `Verify.p15973934521`, `Verify.p16611534661`, `Verify.p16952816927`, `Verify.p17013708457`, `Verify.p17405132567`, `Verify.p17442959113`, `Verify.p17779555133`, `Verify.p17810159669`, `Verify.p17834723201`, `Verify.p17866704887`, `Verify.p17883130523`, `Verify.p19104389033`, `Verify.p20240478047`, `Verify.p21215756329`, `Verify.p21298681741`, `Verify.p21581303479`, `Verify.p21677409239`, `Verify.p21832164797`, `Verify.p21982671181`, `Verify.p22017285791`, `Verify.p22546497713`, `Verify.p22591392529`, `Verify.p23070564641`, `Verify.p23071740581`, `Verify.p23098346351`, `Verify.p23544754829`, `Verify.p23860082507`, `Verify.p24281345687`, `Verify.p24721605217`, `Verify.p26015473087`, `Verify.p26597669801`, `Verify.p27006059819`, `Verify.p27127382021`, `Verify.p27376302353`, `Verify.p27524897467`, `Verify.p27805889497`, `Verify.p27819896987`, `Verify.p27881416249`, `Verify.p27987857453`, `Verify.p28867453367`, `Verify.p28998305261`, `Verify.p29012722279`, `Verify.p29300887801`, `Verify.p30060578789`, `Verify.p31069682053`, `Verify.p31178357279`, `Verify.p31288702343`, `Verify.p31721166709`, `Verify.p32176161293`, `Verify.p33591685703`, `Verify.p33731603117`, `Verify.p34002447461`, `Verify.p34396764287`, `Verify.p34402141243`, `Verify.p34691895683`, `Verify.p34826323781`, `Verify.p34838471267`, `Verify.p35377417291`, `Verify.p35595008431`, `Verify.p35741712829`, `Verify.p36039941251`, `Verify.p36315297743`, `Verify.p36578943691`, `Verify.p37679638961`, `Verify.p37796207927`, `Verify.p37963441837`, `Verify.p37975223749`, `Verify.p37992067777`, `Verify.p38865212453`, `Verify.p39127337443`, `Verify.p41083658233`, `Verify.p41550493801`, `Verify.p42753716009`, `Verify.p43071588187`, `Verify.p43081251737`, `Verify.p43754579173`, `Verify.p43920761837`, `Verify.p43967893663`, `Verify.p45735471863`, `Verify.p45824482303`, `Verify.p46054875103`, `Verify.p46367096927`, `Verify.p47089509659`, `Verify.p47511030269`, `Verify.p48245322641`, `Verify.p49657125389`, `Verify.p51134789291`, `Verify.p51884139721`, `Verify.p53151397907`, `Verify.p53841937993`, `Verify.p55916349371`, `Verify.p55961076511`, `Verify.p56149687063`, `Verify.p56882071163`, `Verify.p58157641429`, `Verify.p58494699457`, `Verify.p59251456709`, `Verify.p59476235267`, `Verify.p60073424711`, `Verify.p60670549367`, `Verify.p62042609003`, `Verify.p62345272153`, `Verify.p63589664767`, `Verify.p64584203659`, `Verify.p65496338393`, `Verify.p68156651533`, `Verify.p69438268883`, `Verify.p69528255331`, `Verify.p69785228983`, `Verify.p69927860833`, `Verify.p70301895187`, `Verify.p70710443429`, `Verify.p70959713353`, `Verify.p71890421509`, `Verify.p72630595487`, `Verify.p73822026851`, `Verify.p75451296209`, `Verify.p76527526133`, `Verify.p78520419473`, `Verify.p78884116049`, `Verify.p81149076803`, `Verify.p82147086761`, `Verify.p82319111689`, `Verify.p88892489479`, `Verify.p88940861921`, `Verify.p88977850249`, `Verify.p89809481381`, `Verify.p89809483471`, `Verify.p93558204067`, `Verify.p94143145783`, `Verify.p96756003233`, `Verify.p97931777521`, `Verify.p99276789457`, `Verify.p99337997593`, `Verify.p100579963469`, `Verify.p100843951519`, `Verify.p101412700121`, `Verify.p102790867763`, `Verify.p103760401727`, `Verify.p111638031917`, `Verify.p113276717881`, `Verify.p120146849423`, `Verify.p120516286951`, `Verify.p124482364373`, `Verify.p129397311977`, `Verify.p130146715609`, `Verify.p135015635827`, `Verify.p136147633709`, `Verify.p137105456627`, `Verify.p137177623811`, `Verify.p140621244553`, `Verify.p142224593201`, `Verify.p143334637487`, `Verify.p144365048111`, `Verify.p147115857809`, `Verify.p151922746067`, `Verify.p152658032507`, `Verify.p153942114797`, `Verify.p157940201197`, `Verify.p167540201729`, `Verify.p172310479477`, `Verify.p173406538927`, `Verify.p177881723843`, `Verify.p179691646643`, `Verify.p182638874681`, `Verify.p184670436989`, `Verify.p187125608611`, `Verify.p187406886091`, `Verify.p188599576349`, `Verify.p190938619583`, `Verify.p196568256163`, `Verify.p197963657161`, `Verify.p200167952273`, `Verify.p207675221401`, `Verify.p208151374099`, `Verify.p212588127743`, `Verify.p212753867737`, `Verify.p216930084467`, `Verify.p217532003659`, `Verify.p218288899709`, `Verify.p219079863169`, `Verify.p220353928169`, `Verify.p223035140351`, `Verify.p223775740847`, `Verify.p228494509073`, `Verify.p236882116307`, `Verify.p238313447861`, `Verify.p238586421131`, `Verify.p240230510237`, `Verify.p243800477617`, `Verify.p246482069621`, `Verify.p246501949399`, `Verify.p248601292781`, `Verify.p251070770521`, `Verify.p251982885521`, `Verify.p252177885821`, `Verify.p254996769011`, `Verify.p259510853687`, `Verify.p260273356457`, `Verify.p271842670279`, `Verify.p274355247623`, `Verify.p288248733527`, `Verify.p293965747667`, `Verify.p302851635367`, `Verify.p306917219927`, `Verify.p312017382799`, `Verify.p313940516947`, `Verify.p314441013253`, `Verify.p314907911221`, `Verify.p316145290961`, `Verify.p328519644143`, `Verify.p335307800099`, `Verify.p340440815111`, `Verify.p343568449409`, `Verify.p348152667349`, `Verify.p360878961413`, `Verify.p363968450441`, `Verify.p376572583133`, `Verify.p378845504629`, `Verify.p381892090687`, `Verify.p383775458383`, `Verify.p405037414583`, `Verify.p409053774419`, `Verify.p412103892539`, `Verify.p413098163147`, `Verify.p421811371123`, `Verify.p428415310229`, `Verify.p459165156799`, `Verify.p462228618037`, `Verify.p463426798301`, `Verify.p467677471927`, `Verify.p470122958527`, `Verify.p475962695893`, `Verify.p479377423451`, `Verify.p522044137487`, `Verify.p532614898969`, `Verify.p532711460647`, `Verify.p543918066011`, `Verify.p565020382837`, `Verify.p583444184347`, `Verify.p586074326269`, `Verify.p599009517131`, `Verify.p608441832953`, `Verify.p610208972707`, `Verify.p612044054299`, `Verify.p621996992581`, `Verify.p630866858807`, `Verify.p631254962783`, `Verify.p653953042801`, `Verify.p656970828623`, `Verify.p660518404121`, `Verify.p670615600199`, `Verify.p677518483861`, `Verify.p689241917909`, `Verify.p693127400123`, `Verify.p695924443327`, `Verify.p721757922827`, `Verify.p734195953333`, `Verify.p752561019247`, `Verify.p760625049071`, `Verify.p807955782913`, `Verify.p823670991119`, `Verify.p865559860439`, `Verify.p870530122051`, `Verify.p879548056397`, `Verify.p892400977841`, `Verify.p892932892177`, `Verify.p906810297629`, `Verify.p918507853069`, `Verify.p938891575081`, `Verify.p953144109793`, `Verify.p964314642451`, `Verify.p999074829803`, `Verify.p1031902928611`, `Verify.p1044367405453`, `Verify.p1109063605333`, `Verify.p1121208203987`, `Verify.p1147452834013`, `Verify.p1223123434681`, `Verify.p1234416928127`, `Verify.p1248931078943`, `Verify.p1284389738881`, `Verify.p1307350718767`, `Verify.p1337605089329`, `Verify.p1354807109651`, `Verify.p1403311203487`, `Verify.p1444859811041`, `Verify.p1509025924181`, `Verify.p1532407883207`, `Verify.p1537708398931`, `Verify.p1552850097553`, `Verify.p1557093632383`, `Verify.p1617451659143`, `Verify.p1647341982239`, `Verify.p1691322388057`, `Verify.p1725962358691`, `Verify.p1726920167171`, `Verify.p1779317515123`, `Verify.p1813505511017`, `Verify.p1831401765821`, `Verify.p1834449043171`, `Verify.p1893790378481`, `Verify.p1984684233227`, `Verify.p1988042542553`, `Verify.p2001128553943`, `Verify.p2075813736539`, `Verify.p2085513232967`, `Verify.p2143263059869`, `Verify.p2222276736349`, `Verify.p2322646982609`, `Verify.p2490344133803`, `Verify.p2672015810687`, `Verify.p2676421684213`, `Verify.p2801263352579`, `Verify.p2846847753641`, `Verify.p2873578545403`, `Verify.p2925124579283`, `Verify.p2977728268061`, `Verify.p3065384888441`, `Verify.p3250136375939`, `Verify.p3280681939589`, `Verify.p3459744581089`, `Verify.p3563477549911`, `Verify.p3620867634779`, `Verify.p3698904012889`, `Verify.p3769265688197`, `Verify.p3825760712467`, `Verify.p3865223386777`, `Verify.p3870610849507`, `Verify.p3900807641873`, `Verify.p3965174114977`, `Verify.p4010394559811`, `Verify.p4140131570293`, `Verify.p4190075115701`, `Verify.p4405175719999`, `Verify.p4446525549691`, `Verify.p4475715318241`, `Verify.p4684920416227`, `Verify.p4722521630179`, `Verify.p4732250537299`, `Verify.p4768926597179`, `Verify.p4810369053011`, `Verify.p4940981922439`, `Verify.p5227438476419`, `Verify.p5232964967579`, `Verify.p5277288338383`, `Verify.p5390416349333`, `Verify.p5437517200253`, `Verify.p5824814543371`, `Verify.p5986781893837`, `Verify.p6071377584361`, `Verify.p6460758288989`, `Verify.p6708103517371`, `Verify.p6780862297109`, `Verify.p6855385942177`, `Verify.p7115449994557`, `Verify.p7117270060493`, `Verify.p7299740091169`, `Verify.p7307266202629`, `Verify.p7370028426311`, `Verify.p7636802824381`, `Verify.p7932066056573`, `Verify.p7937835352961`, `Verify.p8046179836999`, `Verify.p8167228873781`, `Verify.p8265703139321`, `Verify.p8280750933641`, `Verify.p8314001188859`, `Verify.p8615524724491`, `Verify.p8817421514189`, `Verify.p9094459714003`, `Verify.p9313539365147`, `Verify.p9611763535837`, `Verify.p9694090356521`, `Verify.p9869112329767`, `Verify.p10011950234051`, `Verify.p10840295741777`, `Verify.p10843864764413`, `Verify.p10881033066103`, `Verify.p11236488830767`, `Verify.p11377528870909`, `Verify.p11494314181613`, `Verify.p12067080012311`, `Verify.p12145122764639`, `Verify.p12458050294831`, `Verify.p12531927219697`, `Verify.p12959414900183`, `Verify.p13210368082421`, `Verify.p13561724594219`, `Verify.p13987047617243`, `Verify.p14355112406983`, `Verify.p14802290435203`, `Verify.p15081600228971`, `Verify.p15838286748127`, `Verify.p16296543138947`, `Verify.p16558449022099`, `Verify.p17587157465201`, `Verify.p17645551658587`, `Verify.p19303250820811`, `Verify.p19429393414843`, `Verify.p19827742583653`, `Verify.p20633384941363`, `Verify.p20891388654179`, `Verify.p22151140561793`, `Verify.p22947208937309`, `Verify.p23312953899089`, `Verify.p24290245529279`, `Verify.p25581609200261`, `Verify.p25948550667463`, `Verify.p26156843310511`, `Verify.p26172154188673`, `Verify.p27389136210101`, `Verify.p28978210109803`, `Verify.p29068270429543`, `Verify.p30151798081919`, `Verify.p31342847744009`, `Verify.p32266299849827`, `Verify.p32693150407297`, `Verify.p33373843346479`, `Verify.p36485369628359`, `Verify.p36581955904031`, `Verify.p36975292409851`, `Verify.p38482952424089`, `Verify.p38579408012461`, `Verify.p38706108495071`, `Verify.p39860964380431`, `Verify.p40674069199403`, `Verify.p41538200690093`, `Verify.p42001001824627`, `Verify.p42388373547427`, `Verify.p42464139967663`, `Verify.p43140576244771`, `Verify.p43425205754849`, `Verify.p46010377575247`, `Verify.p46273703743093`, `Verify.p46545815211121`, `Verify.p46731657193813`, `Verify.p48124734717733`, `Verify.p48580491058559`, `Verify.p51163218400523`, `Verify.p51768621525583`, `Verify.p54855321099977`, `Verify.p55006341397333`, `Verify.p58927361462803`, `Verify.p61553385875207`, `Verify.p61689097630423`, `Verify.p62458256988601`, `Verify.p68553859421771`, `Verify.p68857464499181`, `Verify.p69784552050253`, `Verify.p71383470008183`, `Verify.p83340048013133`, `Verify.p83497786787227`, `Verify.p91155602496001`, `Verify.p92665073541707`, `Verify.p96818575432049`, `Verify.p103156910603207`, `Verify.p103917831872891`, `Verify.p104842384889549`, `Verify.p107398138656829`, `Verify.p110791662136193`, `Verify.p117913071441941`, `Verify.p123360641519201`, `Verify.p124198805553113`, `Verify.p127112754585731`, `Verify.p130439408194453`, `Verify.p136206396892729`, `Verify.p140006820313121`, `Verify.p140697259721609`, `Verify.p141476259127207`, `Verify.p147218912432827`, `Verify.p156941059863067`, `Verify.p163767847804087`, `Verify.p164559779644607`, `Verify.p166680096026267`, `Verify.p167745511996273`, `Verify.p174948873801509`, `Verify.p183884081313997`, `Verify.p198348850226353`, `Verify.p213582425578601`, `Verify.p222073851375011`, `Verify.p225878525866321`, `Verify.p234882010314827`, `Verify.p238637854706701`, `Verify.p246721283038403`, `Verify.p250527787023341`, `Verify.p252436033041827`, `Verify.p265005877672189`, `Verify.p266321088928009`, `Verify.p274229265997871`, `Verify.p291775873676041`, `Verify.p294137658871867`, `Verify.p320745718624003`, `Verify.p325711766374097`, `Verify.p326430991983091`, `Verify.p342779629923541`, `Verify.p375385780082503`, `Verify.p411480757748483`, `Verify.p432612968879969`, `Verify.p492427087001657`, `Verify.p497245088642023`, `Verify.p554172295141189`, `Verify.p579336584670527`, `Verify.p588875649731309`, `Verify.p633568174088929`, `Verify.p663921606585827`, `Verify.p671548504705861`, `Verify.p678746145973271`, `Verify.p745192833318679`, `Verify.p749013547821307`, `Verify.p751712698270291`, `Verify.p765995849809429`, `Verify.p766197161511907`, `Verify.p826652337356983`, `Verify.p840040921878727`, `Verify.p875885428493743`, `Verify.p880101462357329`, `Verify.p910535904358747`, `Verify.p933712368437881`, `Verify.p954435404841271`, `Verify.p1021719003241301`, `Verify.p1092471247825967`, `Verify.p1181317921871393`, `Verify.p1239080481948401`, `Verify.p1284351695479477`, `Verify.p1329499945634317`, `Verify.p1333196548958479`, `Verify.p1357492291946543`, `Verify.p1357582183696507`, `Verify.p1390470917280901`, `Verify.p1463624803073417`, `Verify.p1504480937164901`, `Verify.p1605447798467287`, `Verify.p1724680297265389`, `Verify.p1797596849281099`, `Verify.p1977564837074821`, `Verify.p2018121071828467`, `Verify.p2046522521342687`, `Verify.p2134965997356883`, `Verify.p2193834127982969`, `Verify.p2241359240290217`, `Verify.p2251591524571847`, `Verify.p2308151822785057`, `Verify.p2357094458512121`, `Verify.p2380850350979981`, `Verify.p2393894454969179`, `Verify.p2461864096635599`, `Verify.p2480528993591969`, `Verify.p2564637639348847`, `Verify.p2598747439347749`, `Verify.p2651488597361887`, `Verify.p2753845890966293`, `Verify.p2782332313703377`, `Verify.p2795837292994061`, `Verify.p2841100725813683`, `Verify.p2894267544132187`, `Verify.p2993052573543853`, `Verify.p3098194413825569`, `Verify.p3136840143580331`, `Verify.p3316147117752853`, `Verify.p3501748300211261`, `Verify.p3511619837775767`, `Verify.p3584153332235123`, `Verify.p3589501916816713`, `Verify.p3652933986768427`, `Verify.p3771121593387011`, `Verify.p3884592391219097`, `Verify.p4036540869040081`, `Verify.p4249520007948737`, `Verify.p4467215392179101`, `Verify.p4525018534130447`, `Verify.p4589441787461801`, `Verify.p4757644340293241`, `Verify.p4897913727090031`, `Verify.p4927269236844091`, `Verify.p4972819304961901`, `Verify.p5092290582538619`, `Verify.p5197494878695499`, `Verify.p5261043172324169`, `Verify.p5401802231497747`, `Verify.p5429123173642781`, `Verify.p5953646532148871`, `Verify.p6244518679111007`, `Verify.p7142280533769541`, `Verify.p7395519326230459`, `Verify.p7716293551828559`, `Verify.p8396404337193601`, `Verify.p8851461192886001`, `Verify.p8852371080718463`, `Verify.p9204146299973593`, `Verify.p9538250362631183`, `Verify.p10522086344648339`, `Verify.p11254060811989781`, `Verify.p11442440409276127`, `Verify.p11658582382476031`, `Verify.p11972210294175413`, `Verify.p12077641891397653`, `Verify.p12275969561983139`, `Verify.p12615403148915797`, `Verify.p12841952601647321`, `Verify.p13922684722903669`, `Verify.p13938499829956439`, `Verify.p14077401870061237`, `Verify.p14243847926186129`, `Verify.p14375305949332819`, `Verify.p14375453067551993`, `Verify.p14468456679334963`, `Verify.p14717952339794141`, `Verify.p15271193291985187`, `Verify.p16429333105883381`, `Verify.p16516370748371909`, `Verify.p17046604354882099`, `Verify.p17181491829268861`, `Verify.p17806739270052731`, `Verify.p18076114893771509`, `Verify.p18219341189905327`, `Verify.p18761912580255083`, `Verify.p18853892213841889`, `Verify.p19008144412098689`, `Verify.p19076500725262367`, `Verify.p21716293007619293`, `Verify.p24401014702311557`, `Verify.p26212864730732839`, `Verify.p26526151337318359`, `Verify.p26803292353074607`, `Verify.p27504253644752551`, `Verify.p27757711886214223`, `Verify.p28808898017168627`, `Verify.p29765908919852033`, `Verify.p29942886808513079`, `Verify.p31753279075217677`, `Verify.p32431240724519327`, `Verify.p32961298709850317`, `Verify.p33032741496743819`, `Verify.p34528899028043681`, `Verify.p38957990519816461`, `Verify.p40626383173206671`, `Verify.p40836201155802163`, `Verify.p42679489909260443`, `Verify.p43787160549634031`, `Verify.p46862844553776319`, `Verify.p47720112199283813`, `Verify.p48278731631890303`, `Verify.p48724518446288467`, `Verify.p50866208203625459`, `Verify.p54537970236983641`, `Verify.p56179211325286229`, `Verify.p56309607480244949`, `Verify.p57120335441321749`, `Verify.p57169031512554623`, `Verify.p57552164935626227`, `Verify.p61452554969440339`, `Verify.p62994128066741383`, `Verify.p66024773691345013`, `Verify.p68334315091108411`, `Verify.p79422928096359949`, `Verify.p83740963141673987`, `Verify.p91750069171150199`, `Verify.p94184340281802241`, `Verify.p98425756383500239`, `Verify.p100154318593290593`, `Verify.p100421124087130801`, `Verify.p102395389839762067`, `Verify.p105567229018887149`, `Verify.p108399923210570003`, `Verify.p109303285980992629`, `Verify.p117869697549319169`, `Verify.p118952931857705189`, `Verify.p119467232165292617`, `Verify.p127834122685444321`, `Verify.p130948313055121091`, `Verify.p131839940900151937`, `Verify.p139597728824533141`, `Verify.p150353927835639181`, `Verify.p162262039813731967`, `Verify.p166201430111433551`, `Verify.p170922065213640269`, `Verify.p186412112416875769`, `Verify.p191719588482186251`, `Verify.p198433673915604059`, `Verify.p201258648112929653`, `Verify.p210653982072933463`, `Verify.p225153021588411199`, `Verify.p238883403410743103`, `Verify.p249636348231662921`, `Verify.p258254093428644457`, `Verify.p261896626110242183`, `Verify.p264914544697748107`, `Verify.p303533421501552161`, `Verify.p317300778652118003`, `Verify.p318313816047820309`, `Verify.p320133596971177061`, `Verify.p325011065385653369`, `Verify.p337144037678130271`, `Verify.p338333897955779963`, `Verify.p359819676933818509`, `Verify.p412835968492598449`, `Verify.p425035105348381217`, `Verify.p501745922680903127`, `Verify.p524251109934702901`, `Verify.p539362009269187483`, `Verify.p569253416144301919`, `Verify.p598854821996350217`, `Verify.p600925911559743559`, `Verify.p602719546321123337`, `Verify.p607746616074631349`, `Verify.p637714052085855361`, `Verify.p659766415662186253`, `Verify.p662140109655458923`, `Verify.p696377107211394263`, `Verify.p700108161634280359`, `Verify.p802721424961718663`, `Verify.p818009158160600723`, `Verify.p857856176193972523`, `Verify.p863694745139257709`, `Verify.p948137356199457091`, `Verify.p949545186133805773`, `Verify.p1041362749314150353`, `Verify.p1093349041457734577`, `Verify.p1138466174290484807`, `Verify.p1312773294609699173`, `Verify.p1392754214422788527`, `Verify.p1392888392345734399`, `Verify.p1443134055830389163`, `Verify.p1665341046007872647`, `Verify.p1920801581827062367`, `Verify.p1946859935891684053`, `Verify.p1974442729152038591`, `Verify.p2045345962967109137`, `Verify.p2167314383961131567`, `Verify.p2168337987451515433`, `Verify.p2380322894854479977`, `Verify.p2444228804237508551`, `Verify.p2601542506667946481`, `Verify.p2819844473156268227`, `Verify.p2840121530022941761`, `Verify.p2893294639106260007`, `Verify.p2926711009169272789`, `Verify.p3051189607148111041`, `Verify.p3221222928900608627`, `Verify.p3274249981183723631`, `Verify.p3368411081473712459`, `Verify.p3948885458304077183`, `Verify.p4007551090310715611`, `Verify.p4382479711758604891`, `Verify.p4433060484173791559`, `Verify.p4947866626603200589`, `Verify.p5540756256165928907`, `Verify.p6288440164785449977`, `Verify.p6426543895640673667`, `Verify.p6950774166053187097`, `Verify.p7038023020455030517`, `Verify.p8120013550938719113`, `Verify.p9013899428810208067`, `Verify.p9456083085691152923`, `Verify.p10562742264802784431`, `Verify.p10817412857103765767`, `Verify.p11192193945677398447`, `Verify.p11516606624579684981`, `Verify.p11673649961920341649`, `Verify.p11819072173547502917`, `Verify.p11930375106308402917`, `Verify.p12134755614586512811`, `Verify.p12629347919084902331`, `Verify.p12984860672691528197`, `Verify.p13161315483795983197`, `Verify.p17616404873469852071`, `Verify.p18161421696839514481`, `Verify.p18422156701239605813`, `Verify.p20663334486424352347`, `Verify.p27275727781631991283`, `Verify.p29766920704336938923`, `Verify.p33244537536995573443`, `Verify.p34016043426808875533`, `Verify.p34140802345187525369`, `Verify.p35136524764554240421`, `Verify.p40672431661649638327`, `Verify.p41704644996319122583`, `Verify.p42146657505195862669`, `Verify.p45049779232360387367`, `Verify.p46312067398538825437`, `Verify.p47874453350294498483`, `Verify.p48870799327724218883`, `Verify.p50204319125123611843`, `Verify.p51227380781048161051`, `Verify.p54569473225886281163`, `Verify.p56688329080686030589`, `Verify.p67153163674064390683`, `Verify.p67585239299085716333`, `Verify.p69129477526820486473`, `Verify.p75544298435788009621`, `Verify.p76410583305425796181`, `Verify.p79941654289667176229`, `Verify.p80398492399545315797`, `Verify.p86302421061900395399`, `Verify.p89084559492352696981`, `Verify.p90446741333964659117`, `Verify.p90589461241621878649`, `Verify.p107713783533418065037`, `Verify.p109138946451772562327`, `Verify.p112886194324088629817`, `Verify.p114067271007205899259`, `Verify.p118462777350512304217`, `Verify.p122663360253681420893`, `Verify.p128149963500220663723`, `Verify.p133492186017929804047`, `Verify.p139658396468826335827`, `Verify.p145951347233480459387`, `Verify.p146074588334141051623`, `Verify.p152824090900693175669`, `Verify.p158829241930250663147`, `Verify.p159375163505777531861`, `Verify.p162987761199393116843`, `Verify.p180427218661542783647`, `Verify.p190657243969634735977`, `Verify.p194170323336907493881`, `Verify.p199998719643713137747`, `Verify.p201429343328845746607`, `Verify.p202719699571374385217`, `Verify.p205009867812531795661`, `Verify.p209207070162180158723`, `Verify.p214985104896087020723`, `Verify.p244812709884266827687`, `Verify.p257253859962729509029`, `Verify.p258307551266138942837`, `Verify.p273126418761500202953`, `Verify.p292562898761117548849`, `Verify.p316168215613782146471`, `Verify.p372106745984683330697`, `Verify.p393460786838465561759`, `Verify.p445224264387411711101`, `Verify.p467322134510854882997`, `Verify.p480332788500745266809`, `Verify.p486853932152948329091`, `Verify.p498895402998994768961`, `Verify.p538677055636465560601`, `Verify.p572188012923477680069`, `Verify.p658649339465004203423`, `Verify.p705980528027406876043`, `Verify.p725320646194705943377`, `Verify.p728204734368138063173`, `Verify.p773978659861266500467`, `Verify.p774816178321356907481`, `Verify.p794882197353368648779`, `Verify.p803452136111213552203`, `Verify.p873111571614180498617`, `Verify.p882183653977717844257`, `Verify.p1024041745613758871071`, `Verify.p1118003605502662205399`, `Verify.p1142673407488307207473`, `Verify.p1183966231132009364341`, `Verify.p1265676308320994346233`, `Verify.p1283690351547658712107`, `Verify.p1296054428613254024549`, `Verify.p1651748331557123387299`, `Verify.p1656086177419392865033`, `Verify.p1763800220906376775987`, `Verify.p1816261536763845681187`, `Verify.p1912763082211134446311`, `Verify.p1993482604664784670201`, `Verify.p2314143493951198492949`, `Verify.p2480032799646677767721`, `Verify.p2528508666677045559713`, `Verify.p2556186686705329322737`, `Verify.p2842222672745406252821`, `Verify.p2930020691462782518553`, `Verify.p2994317722390718095061`, `Verify.p3235738612436303383483`, `Verify.p3357808870863253377509`, `Verify.p3595877580914932043893`, `Verify.p3811901806326015915529`, `Verify.p3906553950597570948121`, `Verify.p3926033552420626945931`, `Verify.p4089345628971678414277`, `Verify.p5062322908838575526857`, `Verify.p5257992842565887651593`, `Verify.p5988635444781436190123`, `Verify.p6020657171670351515867`, `Verify.p6291013319216434812001`, `Verify.p6415567410763178470109`, `Verify.p6565261247040284311609`, `Verify.p6781731466335933467579`, `Verify.p6911444862480489374971`, `Verify.p7051763825605897420807`, `Verify.p7144219523634649358143`, `Verify.p7589712284249601791627`, `Verify.p8827008891396672865873`, `Verify.p9221090752510058847923`, `Verify.p9376502969934134399857`, `Verify.p9513901284827957438719`, `Verify.p11630911130322155381711`, `Verify.p12717884374866311969309`, `Verify.p14303232028881085019927`, `Verify.p14520586821026694691951`, `Verify.p14679800765228693168519`, `Verify.p15267460307494538129197`, `Verify.p16134011014411460557133`, `Verify.p18108528223029948830957`, `Verify.p18911458827585792078601`, `Verify.p19320020122080207019201`, `Verify.p20886969437326138086443`, `Verify.p26573727512922113491909`, `Verify.p30641371125984474858329`, `Verify.p31535114427605270992039`, `Verify.p33635409176748340110931`, `Verify.p34640808113549387527607`, `Verify.p38325730511467590753157`, `Verify.p42657491470140385762541`, `Verify.p46160559479612193384767`, `Verify.p48638658104715896483561`, `Verify.p49848062072883946926209`, `Verify.p66772558246601137364513`, `Verify.p75296769898337087870797`, `Verify.p77520270502873995785797`, `Verify.p80861236113169486686461`, `Verify.p89023284412809417617249`, `Verify.p94742104612167652447469`, `Verify.p96973551579117395708531`, `Verify.p105924106696760074390477`, `Verify.p108587072063027449773389`, `Verify.p111691565120425288985639`, `Verify.p130747575526075740175477`, `Verify.p132944401900004247694469`, `Verify.p139643510247158392378997`, `Verify.p144016415155437259297987`, `Verify.p144366296312385412298617`, `Verify.p156207560113874224143457`, `Verify.p197533459043666577378541`, `Verify.p233770896284839521692983`, `Verify.p264459980384868006665923`, `Verify.p334150889122198012186139`, `Verify.p335401081650798661619701`, `Verify.p346032149480627198248901`, `Verify.p364935200376843850097207`, `Verify.p386677442105546110260499`, `Verify.p428065271804932471195403`, `Verify.p462839238597037367279267`, `Verify.p514757330598363268726481`, `Verify.p554711295446472722506973`, `Verify.p581841309474704374251187`, `Verify.p723747410664684828382111`, `Verify.p730823041140096258680461`, `Verify.p779226790875723481664111`, `Verify.p789684596501019888871957`, `Verify.p793560745938169242609283`, `Verify.p972848417818947399141647`, `Verify.p1025451042597843796842701`, `Verify.p1354252306320346472810051`, `Verify.p1545094707143238348747283`, `Verify.p1608501807273488408591647`, `Verify.p2093618607061125770900779`, `Verify.p2231607706844323987165967`, `Verify.p2553040950721519526295301`, `Verify.p2750363748742296872654759`, `Verify.p2773090520307662604861367`, `Verify.p3929481966266468660384741`, `Verify.p4826137990472902993472507`, `Verify.p4831498229158221935616769`, `Verify.p5816230494431136366480643`, `Verify.p5868862735885807466320541`, `Verify.p5891952425261915389770629`, `Verify.p6294824304199551905806111`, `Verify.p7194267345213826101214247`, `Verify.p7534807847611280737488391`, `Verify.p7660569833895099528020797`, `Verify.p9572881653587977829537177`, `Verify.p9990115918252176432185351`, `Verify.p10034823009687806334014629`, `Verify.p10351989295989457413744677`, `Verify.p10945182349803224942350469`, `Verify.p12030194730284370788790661`, `Verify.p12795432668607935845189231`, `Verify.p13698088697757839078252897`, `Verify.p14039224090589853527034379`, `Verify.p14532014979653921702478767`, `Verify.p14812356831261671991583583`, `Verify.p15380615976086037176917531`, `Verify.p18862027293234297431871499`, `Verify.p18884446817928312373436239`, `Verify.p19553842883273523381812699`, `Verify.p20847192535093007660743487`, `Verify.p22427291642121674395108943`, `Verify.p22484365115639121375225371`, `Verify.p22989600115908391114411237`, `Verify.p24453297996956664761073997`, `Verify.p24993547557200798566560173`, `Verify.p28266787297248878896097017`, `Verify.p29112453529151010407458961`, `Verify.p33964390838235653147445871`, `Verify.p36375682296081042474124109`, `Verify.p40853752690167855806718347`, `Verify.p49652204489292267993778259`, `Verify.p54304541819377676815537193`, `Verify.p55004244935941137404915129`, `Verify.p56156896362359414108137517`, `Verify.p59814677207643968713746581`, `Verify.p62983960923666870303598241`, `Verify.p83663759410144154609623721`, `Verify.p86556245882284746606697649`, `Verify.p90871088250175736942428177`, `Verify.p91955822746511696417792741`, `Verify.p117118414467099463415133761`, `Verify.p119026729059162489282790313`, `Verify.p130882775506894521311584511`, `Verify.p167934526701279281920131767`, `Verify.p194827956015236404030666471`, `Verify.p240385076471833577232648121`, `Verify.p247991616218601928650911711`, `Verify.p275336238673713127874084353`, `Verify.p284415185948043923519402363`, `Verify.p331764315388760833954517147`, `Verify.p352915151738632380935161177`, `Verify.p356247838497911798455381097`, `Verify.p361148741106986152413207593`, `Verify.p372815448643809098059185029`, `Verify.p459376407706495183366505473`, `Verify.p480013100212663623387479689`, `Verify.p495983232437203857301823423`, `Verify.p511496030935942821829564529`, `Verify.p584044302407555003383651721`, `Verify.p609239889943635956487878797`, `Verify.p729910291877526647374117019`, `Verify.p779526373821082180775693593`, `Verify.p818641221687857134487543141`, `Verify.p914630546427112884900542797`, `Verify.p1032390385909176477060380273`, `Verify.p1078038567214027107173726123`, `Verify.p1118928769439287432334487407`, `Verify.p1459820583755053294748234039`, `Verify.p1497289196768698091984571919`, `Verify.p1551499144357942231627699109`, `Verify.p1615119945049437371042959007`, `Verify.p1690437032781938904953639351`, `Verify.p1809733562998215665017098163`, `Verify.p1990585892332565003727102883`, `Verify.p2033405339009837058005075239`, `Verify.p2379759559177378850301142589`, `Verify.p2787727900901037812967825503`, `Verify.p2859448980054130919375071363`, `Verify.p2919641167510106589496468079`, `Verify.p3248948825848585776448368923`, `Verify.p3463430436762412006630643927`, `Verify.p3937118629337855661490910467`, `Verify.p4111430325270956290601484061`, `Verify.p4459319412096353801343427103`, `Verify.p4516246948743738130347530023`, `Verify.p5706796823372582476230070921`, `Verify.p5824367551179104035758670877`, `Verify.p5962782968337800242382895301`, `Verify.p6051487935455027954226417587`, `Verify.p6836817345568332992001103837`, `Verify.p7124956769958235969107621941`, `Verify.p7195814181044656604507073233`, `Verify.p7461597940891468513384336241`, `Verify.p8000066281315453020378109733`, `Verify.p8667569786567667657916982233`, `Verify.p10580752591002609487449742631`, `Verify.p11032643754396479309560644089`, `Verify.p11465001475658611620517753093`, `Verify.p12728903425300723159148590559`, `Verify.p19833589200024412209288386459`, `Verify.p21144282892452840932351129741`, `Verify.p23622711776027133968945462803`, `Verify.p23998709279403860157982809119`, `Verify.p29384148196475401286762960377`, `Verify.p30148023684840934037389416851`, `Verify.p52496776410793294140683486303`, `Verify.p54998668539429202513612689773`, `Verify.p66831921244520790184537429141`, `Verify.p70564804926922417105012744633`, `Verify.p103214296941190986002981657707`, `Verify.p104656574043926394519263288497`, `Verify.p105780903353135851944677039177`, `Verify.p107828851791643152727429394429`, `Verify.p112300256571223066777000465619`, `Verify.p112996990938067963425992753893`, `Verify.p176939921387286480017910316277`, `Verify.p196617058595020214608164920383`, `Verify.p210336232635038909436395453297`, `Verify.p211974858762554301166042134511`, `Verify.p231321981125100497006108099929`, `Verify.p232947770722305316887129275231`, `Verify.p247446041473407992103173288909`, `Verify.p266130918394561694009970702677`, `Verify.p284775835774964079510188564177`, `Verify.p307142814498017973174100190809`, `Verify.p314980658464759764844100917819`, `Verify.p376745628642389644427610589661`, `Verify.p448510684276197586485752072647`, `Verify.p458600059026344464820710123721`, `Verify.p469499091457136457658150037173`, `Verify.p552868457567634871813939657097`, `Verify.p618893197784776967585684496991`, `Verify.p653931200866718688854588587669`, `Verify.p666976090327839123832733017993`, `Verify.p856939623892664463667530509543`, `Verify.p997794820753759100485896649183`, `Verify.p1092515504271943153592206011451`, `Verify.p1112836179245111233214702872651`, `Verify.p1255444003137546104650681153921`, `Verify.p1331539604023297105638690332749`, `Verify.p1368399299435940660464030335421`, `Verify.p1441699052064766860658538055113`, `Verify.p1676505135272117029799129592523`, `Verify.p1713879247785328927335061019087`, `Verify.p2614253891645144988929940417511`, `Verify.p2913896583044925140573423964127`, `Verify.p3814273474381684092079730638927`, `Verify.p4298683843628745574659321322697`, `Verify.p4460716171426432818255405862733`, `Verify.p4789598408635190715457171970809`, `Verify.p5212529370051733457280077226407`, `Verify.p6749990496628649121568373599499`, `Verify.p7082194181507354278363136776531`, `Verify.p8208520446280418170560190429433`, `Verify.p8493945492334730384433307986361`, `Verify.p8720811083007050916195170658889`, `Verify.p10341075912361011322846644957113`, `Verify.p13499980993257298243136747198999`, `Verify.p14222599346611677137151815473753`, `Verify.p15251407609309849999836771940297`, `Verify.p15962969109542639560377101263883`, `Verify.p17300388624777202327902456661357`, `Verify.p29138068550726509008347630561573`, `Verify.p31278350273431921996299918447271`, `Verify.p36660177224506701923084669074373`, `Verify.p40668266898341500799756424248723`, `Verify.p47842340410193965357711678781737`, `Verify.p50168553758853686915505884492539`, `Verify.p62302355219043400626267251247953`, `Verify.p69242845793192783376268498570817`, `Verify.p72130834772240358241639460233463`, `Verify.p79793740539995435216231775768623`, `Verify.p102279865241799242659106082699923`, `Verify.p119274478272149738487620890800983`, `Verify.p158287107424639659414347012104451`, `Verify.p176926937107479215752190848652827`, `Verify.p246377773719586444029006635992127`, `Verify.p346726688523607713979574598555317`, `Verify.p463445942003316833552645423835803`, `Verify.p504151785381045470368330768717583`, `Verify.p532859711619231987411234143371687`, `Verify.p555334981806080392791876950228983`, `Verify.p646909397533168660586484124315417`, `Verify.p659602687586162681251144178086639`, `Verify.p667561069647841163824622940804629`, `Verify.p1047871214487266332272048433813013`, `Verify.p1392601737475741366529339885347061`, `Verify.p1412337411153251247393604540600493`, `Verify.p1435986541094241873813758779636241`, `Verify.p1658653731112588855587879825830761`, `Verify.p2140528506990433215593063887127099`, `Verify.p2272859570821309566387419699207033`, `Verify.p2451255168336219735196912916272973`, `Verify.p3168414419731419469664393655033293`, `Verify.p3779744795210047162813499935862887`, `Verify.p3841225113962616813712840458433351`, `Verify.p4237195539289943348474930555230517`, `Verify.p4291853146296619596285771756858881`, `Verify.p4884116408794076864473140044423873`, `Verify.p5109015948248496925296344397008683`, `Verify.p5933300368012771082877591563592043`, `Verify.p6666850051082521122396564301128641`, `Verify.p6989927483221095937205801286640849`, `Verify.p9200869859662557360290373210539599`, `Verify.p9941825951190880369237618587064163`, `Verify.p13001478996617188473260223766271789`, `Verify.p15636478657572325906504289520710617`, `Verify.p16673755116897571388662118318622119`, `Verify.p19580782066088214053609607737377057`, `Verify.p26137296338199748763607548553453887`, `Verify.p37184749082101827059482636588560409`, `Verify.p40960143747577428725173853032696333`, `Verify.p44385503388128431316320047179991701`, `Verify.p58775612937267612221160212655195941`, `Verify.p91427178275897267548170122802981653`, `Verify.p102076824296203375562312237987379829`, `Verify.p114952032004562289280360557201369649`, `Verify.p166055334989985242666265270338661281`, `Verify.p196303496226203703110890380787882319`, `Verify.p257632873067843435133261124130123281`, `Verify.p298714653316593674757131301226806077`, `Verify.p299513199837604553243178435900207737`, `Verify.p309769471973370311070450739216728481`, `Verify.p477300509872475008941358136833476931`, `Verify.p636453819810980168630946820891941763`, `Verify.p851445496462163139612618642452214907`, `Verify.p861105606144703947518748491442172931`, `Verify.p891161517792682524428273609065553231`, `Verify.p1306681877611547275291432504236244667`, `Verify.p1701947510739452534607251812517772589`, `Verify.p1787003157212776600982642676327797299`, `Verify.p1811779409520774326403690002686127237`, `Verify.p2008430685623433147177117083179265059`, `Verify.p2355641954714444437330684569454587829`, `Verify.p3975840583857163770297310488666660757`, `Verify.p4623665675390417417846149913640595003`, `Verify.p4867932752937438578638007289533827529`, `Verify.p4907649216432541526803996038635818231`, `Verify.p5681172936932555171738429434279453139`, `Verify.p6849616462928412226529066987813539769`, `Verify.p7352335455455191802637268068399294269`, `Verify.p7650907546071475543277398317482449379`, `Verify.p7982224249997829456386562881883365861`, `Verify.p8478688840599614859764761006812471581`, `Verify.p11408728099175505907186542883542051901`, `Verify.p12100923316842516285130737581699021227`, `Verify.p12928946076958475388333952255888164127`, `Verify.p13299191791705585930166470278250435577`, `Verify.p13750094149518550525526873287669619081`, `Verify.p21710018107004102206461729122480804951`, `Verify.p23814145217878596192689009327347457863`, `Verify.p28491316822920397492313834621025433747`, `Verify.p33141077435079157756782488083785089917`, `Verify.p41187420255121401337684999213942159823`, `Verify.p55873551245068798853728369118784051893`, `Verify.p65739441593353249226990167822491673351`, `Verify.p80091826460291110869243275361455986187`, `Verify.p90105201286125013134028452696097533187`, `Verify.p92889910109545071761704136568515644391`, `Verify.p155297538517679113015477128937929452719`, `Verify.p155977044503780848819565524327628291941`, `Verify.p174364355861807270984216517047196603163`, `Verify.p181352803992833380629438843065774031707`, `Verify.p189364130551568076696696739905130877033`, `Verify.p208363783303536936611635448160192528799`, `Verify.p240613609804024281595633874447699372371`, `Verify.p417214912301085380692892577245390905451`, `Verify.p580844319208440781686275403921553018897`, `Verify.p637031190943236270219949721576474024653`, `Verify.p753657505088638039108922435923409836069`, `Verify.p852680960288434825102732369117038719549`, `Verify.p953539802941547775798858189336978421687`, `Verify.p955183215252141321396013361125424319803`, `Verify.p1118049700912299384705168193589630568067`, `Verify.p2012061856780978274530692833308184017669`, `Verify.p2197961181138712787047764352735485662321`, `Verify.p2704775561855312205731141772259617823633`, `Verify.p6896212781089630166351369469374088734003`, `Verify.p7556327887196055831694689626240416123423`, `Verify.p8290232555975018429522294401426796008429`, `Verify.p9716951038527334123509528575683156174673`, `Verify.p10469877930822931495256775594436280880733`, `Verify.p13244060850388943107360042849057652464487`, `Verify.p14433258379744416679408679214298324439047`, `Verify.p22807931257063174533964354852347194782567`, `Verify.p26525714381574451987193578843265937230441`, `Verify.p84582995578720231721218087868244156329137`, `Verify.p91192558115725202723151486697963210726489`, `Verify.p98678113667886908396229238939449282946673`, `Verify.p142124258780968664076459114957281336747633`, `Verify.p210512807234069107309701995753922353761637`, `Verify.p215890331187077561449476045398289669316399`, `Verify.p338979020725291683408290579444450894046083`, `Verify.p457699105411942932383451930881749642409761`, `Verify.p485511028976413330054907944009006532211727`, `Verify.p485944778108578118539814116050373389823607`, `Verify.p511539636713469560582646492542631084787987`, `Verify.p523639638955340214120798671135861648264767`, `Verify.p782794107601615255265590734148108394994751`, `Verify.p1003118139272977229954642970803400443509889`, `Verify.p1312414014604611986585024448912209620897853`, `Verify.p1379287441500343691187634084854675609825041`, `Verify.p1988870384786035641183152263147098175864649`, `Verify.p2411997362831592601769900378628533040092341`, `Verify.p2624828029209223973170048897824419241795707`, `Verify.p5196864528284766329173894707546810601165973`, `Verify.p5272811083733620988391698185272720270581407`, `Verify.p11034299532002749529501072678837404878600329`, `Verify.p17489571429235427897797621387562152337518669`, `Verify.p21116369261928034449892174523257696606741631`, `Verify.p23347180383361519444819962664514296148631203`, `Verify.p25666989928053771742063763041473730476175807`, `Verify.p51246263657381544677020425959203060677036553`, `Verify.p73929283915575416551270707724874695350456307`, `Verify.p97497392545595809210274716408958927270183677`, `Verify.p121377294852030244824511799466299731394961949`, `Verify.p286637284866717616139812405744857065484369311`, `Verify.p332978004619992674035961569117455883650434533`, `Verify.p494457259112953484046616643271050965511377633`, `Verify.p586698059574287744615390157321508663079397961`, `Verify.p718675717985505608777785365161264453332922597`, `Verify.p770072496413154642155792023167126992571178999`, `Verify.p1006633817466903049770168569888145937918724023`, `Verify.p1176677338089687335225060140430866058760395039`, `Verify.p1335150243372332693069629794129297045344581429`, `Verify.p1680636771255277515193445267342287302269617597`, `Verify.p1704592748178822472633678984020222341070592727`, `Verify.p1960504483415300031854436977780887600944124163`, `Verify.p2249981005641859700350619617589028652287770087`, `Verify.p2298945632507858750938780408778906037973493453`, `Verify.p3520188357445726467692340943929051978476387767`, `Verify.p3949963311565830251615662299628795804942143241`, `Verify.p4593544695493294321329791030366938624647629069`, `Verify.p5316829714487570080930476901818894310605675377`, `Verify.p7727742984119639343571536798541024127833606043`, `Verify.p11090237791605962839241569254131106246354374633`, `Verify.p14686652677095659623765927735422267498790395709`, `Verify.p18426704249118316848128704019088936271005748759`, `Verify.p23457021791554538051401140643620205134723455713`, `Verify.p44104870504744318895879588053431754920260743741`, `Verify.p45644556723542743129915281705859678027394543753`, `Verify.p46944448981292162969133215918028171003155959433`, `Verify.p67112308518269472374951676253259512103457375323`, `Verify.p117620593886952840766058463121163445732585109127`, `Verify.p161553179448052255861425205089644942486682767329`, `Verify.p377157824587060070141706711861947173333537466057`, `Verify.p662059508134192526889412875328231520042786311727`, `Verify.p668238458523418866986429899402678765946018144219`, `Verify.p1721255342886411455828417106091675219309581991109`, `Verify.p1777084973928574814475677255986094367352577310409`, `Verify.p2239429363903028164459763977662045981135430764649`, `Verify.p2686237797935581056596026863970679167129483398289`, `Verify.p2723547943894131384855185338483350530726862031667`, `Verify.p2993017497214800858016609982264003321287568847413`, `Verify.p4244971884438559366499709771525329387272542502463`, `Verify.p4762849385144475845944502284536429268111348694573`, `Verify.p5533635344795069729950974037438068950279875192937`, `Verify.p7534389304906305018852269154667170495316415326217`, `Verify.p8225830257125597173170531364177175918686456069363`, `Verify.p19547934713214322959232449815847038040878327274469`, `Verify.p135052740487232633816968180567158357808756263870559`, `Verify.p154065659368152775075426154635841235287815630132703`, `Verify.p186746193428654173912392865352195629662090972406283`, `Verify.p215027281845357552551556947974317416801541716909029`, `Verify.p264454217488146756154629172861352196644797665750911`, `Verify.p477798517756545746988518023554569513247227649195251`, `Verify.p587682365782691791470476994064039298634680395444927`, `Verify.p2115633739905174049237033382890817573158381326007289`, `Verify.p2365300100298933078067126427717491584618660050642269`, `Verify.p2891708976049171245791740738234014368440097745063121`, `Verify.p5980030870052957899495907067727734979453399861272319`, `Verify.p10045238220681915808536705858630998427107562864582823`, `Verify.p26018301103288263858738390575820980871952833150222889`, `Verify.p103696839323864654353103201711805454775031816682210111`, `Verify.p286201312136170902446122296109184407170901569735695029`, `Verify.p1511488087591838653069393974828832268906487072340554803`, `Verify.p3148214433497879926907345257201028478879695755677363709`, `Verify.p34630358768476679195980797829211312859290321468703956989`, `Verify.p60693514042895485389593266195740876522472447022546530073`, `Verify.p202539403737306379511298792627063524033469267693634343603`, `Verify.p335127068194456520737237502781791016616276816201910485247`, `Verify.p380933946453243471155788776121324441452193536155740224889`, `Verify.p4190273410985678182713676537334568855974128893576496407769`, `Verify.p24335499012392429303098349140466252526898033158350471186149`, `Verify.p46093007520842460009850441910680257415715417829341414511469`, `Verify.p63473262143778635910855936795919116129981088013848567329829`, `Verify.p77846086412810526820189216750976126738644934727222915746681`, `Verify.p507023082729267060108354861017482831572869595688503502077649`, `Verify.p5577253910021937661191903471192311147301563163739504415392609`, `Verify.p61349793010241314273110938183113653221096068726474204901345149`, `Verify.p674847723112654457004220320014212042693958927763237967850741929`, `Verify.p7423324954239199027046423520156332469633548205395617645572714229`, `Verify.s601`, `Verify.s602`, `Verify.s603`, `Verify.s604`, `Verify.s605`, `Verify.s606`, `Verify.s607`, `Verify.s608`, `Verify.s609`, `Verify.s610`, `Verify.s611`, `Verify.s612`, `Verify.s613`, `Verify.s614`, `Verify.s615`, `Verify.s616`, `Verify.s617`, `Verify.s618`, `Verify.s619`, `Verify.s620`, `Verify.s621`, `Verify.s622`, `Verify.s623`, `Verify.s624`, `Verify.s625`, `Verify.s626`, `Verify.s627`, `Verify.s628`, `Verify.s629`, `Verify.s630`, `Verify.s631`, `Verify.s632`, `Verify.s633`, `Verify.s634`, `Verify.s635`, `Verify.s636`, `Verify.s637`, `Verify.s638`, `Verify.s639`, `Verify.s640`, `Verify.s641`, `Verify.s642`, `Verify.s643`, `Verify.s644`, `Verify.s645`, `Verify.s646`, `Verify.s647`, `Verify.s648`, `Verify.s649`, `Verify.s650`, `Verify.s651`, `Verify.s652`, `Verify.s653`, `Verify.s654`, `Verify.s655`, `Verify.s656`, `Verify.s657`, `Verify.s658`, `Verify.s659`, `Verify.s660`, `Verify.s661`, `Verify.s662`, `Verify.s663`, `Verify.s664`, `Verify.s665`, `Verify.s666`, `Verify.s667`, `Verify.s668`, `Verify.s669`, `Verify.s670`, `Verify.s671`, `Verify.s672`, `Verify.s673`, `Verify.s674`, `Verify.s675`, `Verify.s676`, `Verify.s677`, `Verify.s678`, `Verify.s679`, `Verify.s680`, `Verify.s681`, `Verify.s682`, `Verify.s683`, `Verify.s684`, `Verify.s685`, `Verify.s686`, `Verify.s687`, `Verify.s688`, `Verify.s689`, `Verify.s690`, `Verify.s691`, `Verify.s692`, `Verify.s693`, `Verify.s694`, `Verify.s695`, `Verify.s696`, `Verify.s697`, `Verify.s698`, `Verify.s699`, `Verify.s700`, `Verify.s701`, `Verify.s702`, `Verify.s703`, `Verify.s704`, `Verify.s705`, `Verify.s706`, `Verify.s707`, `Verify.s708`, `Verify.s709`, `Verify.s710`, `Verify.s711`, `Verify.s712`, `Verify.s713`, `Verify.s714`, `Verify.s715`, `Verify.s716`, `Verify.s717`, `Verify.s718`, `Verify.s719`, `Verify.s720`, `Verify.s721`, `Verify.s722`, `Verify.s723`, `Verify.s724`, `Verify.s725`, `Verify.s726`, `Verify.s727`, `Verify.s728`, `Verify.s729`, `Verify.s730`, `Verify.s731`, `Verify.s732`, `Verify.s733`, `Verify.s734`, `Verify.s735`, `Verify.s736`, `Verify.s737`, `Verify.s738`, `Verify.s739`, `Verify.s740`, `Verify.s741`, `Verify.s742`, `Verify.s743`, `Verify.s744`, `Verify.s745`, `Verify.s746`, `Verify.s747`, `Verify.s748`, `Verify.s749`, `Verify.s750`, `Verify.s751`, `Verify.s752`, `Verify.s753`, `Verify.s754`, `Verify.s755`, `Verify.s756`, `Verify.s757`, `Verify.s758`, `Verify.s759`, `Verify.s760`, `Verify.s761`, `Verify.s762`, `Verify.s763`, `Verify.s764`, `Verify.s765`, `Verify.s766`, `Verify.s767`, `Verify.s768`, `Verify.s769`, `Verify.s770`, `Verify.s771`, `Verify.s772`, `Verify.s773`, `Verify.s774`, `Verify.s775`, `Verify.s776`, `Verify.s777`, `Verify.s778`, `Verify.s779`, `Verify.s780`, `Verify.s781`, `Verify.s782`, `Verify.s783`, `Verify.s784`, `Verify.s785`, `Verify.s786`, `Verify.s787`, `Verify.s788`, `Verify.s789`, `Verify.s790`, `Verify.s791`, `Verify.s792`, `Verify.s793`, `Verify.s794`, `Verify.s795`, `Verify.s796`, `Verify.s797`, `Verify.s798`, `Verify.s799`, `Verify.s800`, `Verify.s801`, `Verify.s802`, `Verify.s803`, `Verify.s804`, `Verify.s805`, `Verify.s806`, `Verify.s807`, `Verify.s808`, `Verify.s809`, `Verify.s810`, `Verify.s811`, `Verify.s812`, `Verify.s813`, `Verify.s814`, `Verify.s815`, `Verify.s816`, `Verify.s817`, `Verify.s818`, `Verify.s819`, `Verify.s820`, `Verify.s821`, `Verify.s822`, `Verify.s823`, `Verify.s824`, `Verify.s825`, `Verify.s826`, `Verify.s827`, `Verify.s828`, `Verify.s829`, `Verify.s830`, `Verify.s831`, `Verify.s832`, `Verify.s833`, `Verify.s834`, `Verify.s835`, `Verify.s836`, `Verify.s837`, `Verify.s838`, `Verify.s839`, `Verify.s840`, `Verify.s841`, `Verify.s842`, `Verify.s843`, `Verify.s844`, `Verify.s845`, `Verify.s846`, `Verify.s847`, `Verify.s848`, `Verify.s849`, `Verify.s850`, `Verify.s851`, `Verify.s852`, `Verify.s853`, `Verify.s854`, `Verify.s855`, `Verify.s856`, `Verify.s857`, `Verify.s858`, `Verify.s859`, `Verify.s860`, `Verify.s861`, `Verify.s862`, `Verify.s863`, `Verify.s864`, `Verify.s865`, `Verify.s866`, `Verify.s867`, `Verify.s868`, `Verify.s869`, `Verify.s870`, `Verify.s871`, `Verify.s872`, `Verify.s873`, `Verify.s874`, `Verify.s875`, `Verify.s876`, `Verify.s877`, `Verify.s878`, `Verify.s879`, `Verify.s880`, `Verify.s881`, `Verify.s882`, `Verify.s883`, `Verify.s884`, `Verify.s885`, `Verify.s886`, `Verify.s887`, `Verify.s888`, `Verify.s889`, `Verify.s890`, `Verify.s891`, `Verify.s892`, `Verify.s893`, `Verify.s894`, `Verify.s895`, `Verify.s896`, `Verify.s897`, `Verify.s898`, `Verify.s899`, `Verify.s900`, `Verify.s901`, `Verify.s902`, `Verify.s903`, `Verify.s904`, `Verify.s905`, `Verify.s906`, `Verify.s907`, `Verify.s908`, `Verify.s909`, `Verify.s910`, `Verify.s911`, `Verify.s912`, `Verify.s913`, `Verify.s914`, `Verify.s915`, `Verify.s916`, `Verify.s917`, `Verify.s918`, `Verify.s919`, `Verify.s920`, `Verify.s921`, `Verify.s922`, `Verify.s923`, `Verify.s924`, `Verify.s925`, `Verify.s926`, `Verify.s927`, `Verify.s928`, `Verify.s929`, `Verify.s930`, `Verify.s931`, `Verify.s932`, `Verify.s933`, `Verify.s934`, `Verify.s935`, `Verify.s936`, `Verify.s937`, `Verify.s938`, `Verify.s939`, `Verify.s940`, `Verify.s941`, `Verify.s942`, `Verify.s943`, `Verify.s944`, `Verify.s945`, `Verify.s946`, `Verify.s947`, `Verify.s948`, `Verify.s949`, `Verify.s950`, `Verify.s951`, `Verify.s952`, `Verify.s953`, `Verify.s954`, `Verify.s955`, `Verify.s956`, `Verify.s957`, `Verify.s958`, `Verify.s959`, `Verify.s960`, `Verify.s961`, `Verify.s962`, `Verify.s963`, `Verify.s964`, `Verify.s965`, `Verify.s966`, `Verify.s967`, `Verify.s968`, `Verify.s969`, `Verify.s970`, `Verify.s971`, `Verify.s972`, `Verify.s973`, `Verify.s974`, `Verify.s975`, `Verify.s976`, `Verify.s977`, `Verify.s978`, `Verify.s979`, `Verify.s980`, `Verify.s981`, `Verify.s982`, `Verify.s983`, `Verify.s984`, `Verify.s985`, `Verify.s986`, `Verify.s987`, `Verify.s988`, `Verify.s989`, `Verify.s990`, `Verify.s991`, `Verify.s992`, `Verify.s993`, `Verify.s994`, `Verify.s995`, `Verify.s996`, `Verify.s997`, `Verify.s998`, `Verify.s999`, `Verify.s1000`, `Verify.s1001`, `Verify.s1002`, `Verify.s1003`, `Verify.s1004`, `Verify.s1005`, `Verify.s1006`, `Verify.s1007`, `Verify.s1008`, `Verify.s1009`, `Verify.s1010`, `Verify.s1011`, `Verify.s1012`, `Verify.s1013`, `Verify.s1014`, `Verify.s1015`, `Verify.s1016`, `Verify.s1017`, `Verify.s1018`, `Verify.s1019`, `Verify.s1020`, `Verify.s1021`, `Verify.s1022`, `Verify.s1023`, `Verify.s1024`, `Verify.s1025`, `Verify.s1026`, `Verify.s1027`, `Verify.s1028`, `Verify.s1029`, `Verify.s1030`, `Verify.s1031`, `Verify.s1032`, `Verify.s1033`, `Verify.s1034`, `Verify.s1035`, `Verify.s1036`, `Verify.s1037`, `Verify.s1038`, `Verify.s1039`, `Verify.s1040`, `Verify.s1041`, `Verify.s1042`, `Verify.s1043`, `Verify.s1044`, `Verify.s1045`, `Verify.s1046`, `Verify.s1047`, `Verify.s1048`, `Verify.s1049`, `Verify.s1050`, `Verify.s1051`, `Verify.s1052`, `Verify.s1053`, `Verify.s1054`, `Verify.s1055`, `Verify.s1056`, `Verify.s1057`, `Verify.s1058`, `Verify.s1059`, `Verify.s1060`, `Verify.s1061`, `Verify.s1062`, `Verify.s1063`, `Verify.s1064`, `Verify.s1065`, `Verify.s1066`, `Verify.s1067`, `Verify.s1068`, `Verify.s1069`, `Verify.s1070`, `Verify.s1071`, `Verify.s1072`, `Verify.s1073`, `Verify.s1074`, `Verify.s1075`, `Verify.s1076`, `Verify.s1077`, `Verify.s1078`, `Verify.s1079`, `Verify.s1080`, `Verify.s1081`, `Verify.s1082`, `Verify.s1083`, `Verify.s1084`, `Verify.s1085`, `Verify.s1086`, `Verify.s1087`, `Verify.s1088`, `Verify.s1089`, `Verify.s1090`, `Verify.s1091`, `Verify.s1092`, `Verify.s1093`, `Verify.s1094`, `Verify.s1095`, `Verify.s1096`, `Verify.s1097`, `Verify.s1098`, `Verify.s1099`, `Verify.s1100`, `Verify.s1101`, `Verify.s1102`, `Verify.s1103`, `Verify.s1104`, `Verify.s1105`, `Verify.s1106`, `Verify.s1107`, `Verify.s1108`, `Verify.s1109`, `Verify.s1110`, `Verify.s1111`, `Verify.s1112`, `Verify.s1113`, `Verify.s1114`, `Verify.s1115`, `Verify.s1116`, `Verify.s1117`, `Verify.s1118`, `Verify.s1119`, `Verify.s1120`, `Verify.s1121`, `Verify.s1122`, `Verify.s1123`, `Verify.s1124`, `Verify.s1125`, `Verify.s1126`, `Verify.s1127`, `Verify.s1128`, `Verify.s1129`, `Verify.s1130`, `Verify.s1131`, `Verify.s1132`, `Verify.s1133`, `Verify.s1134`, `Verify.s1135`, `Verify.s1136`, `Verify.s1137`, `Verify.s1138`, `Verify.s1139`, `Verify.s1140`, `Verify.s1141`, `Verify.s1142`, `Verify.s1143`, `Verify.s1144`, `Verify.s1145`, `Verify.s1146`, `Verify.s1147`, `Verify.s1148`, `Verify.s1149`, `Verify.s1150`, `Verify.s1151`, `Verify.s1152`, `Verify.s1153`, `Verify.s1154`, `Verify.s1155`, `Verify.s1156`, `Verify.s1157`, `Verify.s1158`, `Verify.s1159`, `Verify.s1160`, `Verify.s1161`, `Verify.s1162`, `Verify.s1163`, `Verify.s1164`, `Verify.s1165`, `Verify.s1166`, `Verify.s1167`, `Verify.s1168`, `Verify.s1169`, `Verify.s1170`, `Verify.s1171`, `Verify.s1172`, `Verify.s1173`, `Verify.s1174`, `Verify.s1175`, `Verify.s1176`, `Verify.s1177`, `Verify.s1178`, `Verify.s1179`, `Verify.s1180`, `Verify.s1181`, `Verify.s1182`, `Verify.s1183`, `Verify.s1184`, `Verify.s1185`, `Verify.s1186`, `Verify.s1187`, `Verify.s1188`, `Verify.s1189`, `Verify.s1190`, `Verify.s1191`, `Verify.s1192`, `Verify.s1193`, `Verify.s1194`, `Verify.s1195`, `Verify.s1196`, `Verify.s1197`, `Verify.s1198`, `Verify.s1199`, `Verify.s1200`, `Verify.s1201`, `Verify.s1202`, `Verify.s1203`, `Verify.s1204`, `Verify.s1205`, `Verify.s1206`, `Verify.s1207`, `Verify.s1208`, `Verify.s1209`, `Verify.s1210`, `Verify.s1211`, `Verify.s1212`, `Verify.s1213`, `Verify.s1214`, `Verify.s1215`, `Verify.s1216`, `Verify.s1217`, `Verify.s1218`, `Verify.s1219`, `Verify.s1220`, `Verify.s1221`, `Verify.s1222`, `Verify.s1223`, `Verify.s1224`, `Verify.s1225`, `Verify.s1226`, `Verify.s1227`, `Verify.s1228`, `Verify.s1229`, `Verify.s1230`, `Verify.s1231`, `Verify.s1232`, `Verify.s1233`, `Verify.s1234`, `Verify.s1235`, `Verify.s1236`, `Verify.s1237`, `Verify.s1238`, `Verify.s1239`, `Verify.s1240`, `Verify.s1241`, `Verify.s1242`, `Verify.s1243`, `Verify.s1244`, `Verify.s1245`, `Verify.s1246`, `Verify.s1247`, `Verify.s1248`, `Verify.s1249`, `Verify.s1250`, `Verify.s1251`, `Verify.s1252`, `Verify.s1253`, `Verify.s1254`, `Verify.s1255`, `Verify.s1256`, `Verify.s1257`, `Verify.s1258`, `Verify.s1259`, `Verify.s1260`, `Verify.s1261`, `Verify.s1262`, `Verify.s1263`, `Verify.s1264`, `Verify.s1265`, `Verify.s1266`, `Verify.s1267`, `Verify.s1268`, `Verify.s1269`, `Verify.s1270`, `Verify.s1271`, `Verify.s1272`, `Verify.s1273`, `Verify.s1274`, `Verify.s1275`, `Verify.s1276`, `Verify.s1277`, `Verify.s1278`, `Verify.s1279`, `Verify.s1280`, `Verify.s1281`, `Verify.s1282`, `Verify.s1283`, `Verify.s1284`, `Verify.s1285`, `Verify.s1286`, `Verify.s1287`, `Verify.s1288`, `Verify.s1289`, `Verify.s1290`, `Verify.s1291`, `Verify.s1292`, `Verify.s1293`, `Verify.s1294`, `Verify.s1295`, `Verify.s1296`, `Verify.s1297`, `Verify.s1298`, `Verify.s1299`, `Verify.s1300`, `Verify.s1301`, `Verify.s1302`, `Verify.s1303`, `Verify.s1304`, `Verify.s1305`, `Verify.s1306`, `Verify.s1307`, `Verify.s1308`, `Verify.s1309`, `Verify.s1310`, `Verify.s1311`, `Verify.s1312`, `Verify.s1313`, `Verify.s1314`, `Verify.s1315`, `Verify.s1316`, `Verify.s1317`, `Verify.s1318`, `Verify.s1319`, `Verify.s1320`, `Verify.s1321`, `Verify.s1322`, `Verify.s1323`, `Verify.s1324`, `Verify.s1325`, `Verify.s1326`, `Verify.s1327`, `Verify.s1328`, `Verify.s1329`, `Verify.s1330`, `Verify.s1331`, `Verify.s1332`, `Verify.s1333`, `Verify.s1334`, `Verify.s1335`, `Verify.s1336`, `Verify.s1337`, `Verify.s1338`, `Verify.s1339`, `Verify.s1340`, `Verify.s1341`, `Verify.s1342`, `Verify.s1343`, `Verify.s1344`, `Verify.s1345`, `Verify.s1346`, `Verify.s1347`, `Verify.s1348`, `Verify.s1349`, `Verify.s1350`, `Verify.s1351`, `Verify.s1352`, `Verify.s1353`, `Verify.s1354`, `Verify.s1355`, `Verify.s1356`, `Verify.s1357`, `Verify.s1358`, `Verify.s1359`, `Verify.s1360`, `Verify.s1361`, `Verify.s1362`, `Verify.s1363`, `Verify.s1364`, `Verify.s1365`, `Verify.s1366`, `Verify.s1367`, `Verify.s1368`, `Verify.s1369`, `Verify.s1370`, `Verify.s1371`, `Verify.s1372`, `Verify.s1373`, `Verify.s1374`, `Verify.s1375`, `Verify.s1376`, `Verify.s1377`, `Verify.s1378`, `Verify.s1379`, `Verify.s1380`, `Verify.s1381`, `Verify.s1382`, `Verify.s1383`, `Verify.s1384`, `Verify.s1385`, `Verify.s1386`, `Verify.s1387`, `Verify.s1388`, `Verify.s1389`, `Verify.s1390`, `Verify.s1391`, `Verify.s1392`, `Verify.s1393`, `Verify.s1394`, `Verify.s1395`, `Verify.s1396`, `Verify.s1397`, `Verify.s1398`, `Verify.s1399`, `Verify.s1400`, `Verify.s1401`, `Verify.s1402`, `Verify.s1403`, `Verify.s1404`, `Verify.s1405`, `Verify.s1406`, `Verify.s1407`, `Verify.s1408`, `Verify.s1409`, `Verify.s1410`, `Verify.s1411`, `Verify.s1412`, `Verify.s1413`, `Verify.s1414`, `Verify.s1415`, `Verify.s1416`, `Verify.s1417`, `Verify.s1418`, `Verify.s1419`, `Verify.s1420`, `Verify.s1421`, `Verify.s1422`, `Verify.s1423`, `Verify.s1424`, `Verify.s1425`, `Verify.s1426`, `Verify.s1427`, `Verify.s1428`, `Verify.s1429`, `Verify.s1430`, `Verify.s1431`, `Verify.s1432`, `Verify.s1433`, `Verify.s1434`, `Verify.s1435`, `Verify.s1436`, `Verify.s1437`, `Verify.s1438`, `Verify.s1439`, `Verify.s1440`, `Verify.s1441`, `Verify.s1442`, `Verify.s1443`, `Verify.s1444`, `Verify.s1445`, `Verify.s1446`, `Verify.s1447`, `Verify.s1448`, `Verify.s1449`, `Verify.s1450`, `Verify.s1451`, `Verify.s1452`, `Verify.s1453`, `Verify.s1454`, `Verify.s1455`, `Verify.s1456`, `Verify.s1457`, `Verify.s1458`, `Verify.s1459`, `Verify.s1460`, `Verify.s1461`, `Verify.s1462`, `Verify.s1463`, `Verify.s1464`, `Verify.s1465`, `Verify.s1466`, `Verify.s1467`, `Verify.s1468`, `Verify.s1469`, `Verify.s1470`, `Verify.s1471`, `Verify.s1472`, `Verify.s1473`, `Verify.s1474`, `Verify.s1475`, `Verify.s1476`, `Verify.s1477`, `Verify.s1478`, `Verify.s1479`, `Verify.s1480`, `Verify.s1481`, `Verify.s1482`, `Verify.s1483`, `Verify.s1484`, `Verify.s1485`, `Verify.s1486`, `Verify.s1487`, `Verify.s1488`, `Verify.s1489`, `Verify.s1490`, `Verify.s1491`, `Verify.s1492`, `Verify.s1493`, `Verify.s1494`, `Verify.s1495`, `Verify.s1496`, `Verify.s1497`, `Verify.s1498`, `Verify.s1499`, `Verify.s1500`, `Verify.s1501`, `Verify.s1502`, `Verify.s1503`, `Verify.s1504`, `Verify.s1505`, `Verify.s1506`, `Verify.s1507`, `Verify.s1508`, `Verify.s1509`, `Verify.s1510`, `Verify.s1511`, `Verify.s1512`, `Verify.s1513`, `Verify.s1514`, `Verify.s1515`, `Verify.s1516`, `Verify.s1517`, `Verify.s1518`, `Verify.s1519`, `Verify.s1520`, `Verify.s1521`, `Verify.s1522`, `Verify.s1523`, `Verify.s1524`, `Verify.s1525`, `Verify.s1526`, `Verify.s1527`, `Verify.s1528`, `Verify.s1529`, `Verify.s1530`, `Verify.s1531`, `Verify.s1532`, `Verify.s1533`, `Verify.s1534`, `Verify.s1535`, `Verify.s1536`, `Verify.s1537`, `Verify.s1538`, `Verify.s1539`, `Verify.s1540`, `Verify.s1541`, `Verify.s1542`, `Verify.s1543`, `Verify.s1544`, `Verify.s1545`, `Verify.s1546`, `Verify.s1547`, `Verify.s1548`, `Verify.s1549`, `Verify.s1550`, `Verify.s1551`, `Verify.s1552`, `Verify.s1553`, `Verify.s1554`, `Verify.s1555`, `Verify.s1556`, `Verify.s1557`, `Verify.s1558`, `Verify.s1559`, `Verify.s1560`, `Verify.s1561`, `Verify.s1562`, `Verify.s1563`, `Verify.s1564`, `Verify.s1565`, `Verify.s1566`, `Verify.s1567`, `Verify.s1568`, `Verify.s1569`, `Verify.s1570`, `Verify.s1571`, `Verify.s1572`, `Verify.s1573`, `Verify.s1574`, `Verify.s1575`, `Verify.s1576`, `Verify.s1577`, `Verify.s1578`, `Verify.s1579`, `Verify.s1580`, `Verify.s1581`, `Verify.s1582`, `Verify.s1583`, `Verify.s1584`, `Verify.s1585`, `Verify.s1586`, `Verify.s1587`, `Verify.s1588`, `Verify.s1589`, `Verify.s1590`, `Verify.s1591`, `Verify.s1592`, `Verify.s1593`, `Verify.s1594`, `Verify.s1595`, `Verify.s1596`, `Verify.s1597`, `Verify.s1598`, `Verify.s1599`, `Verify.s1600`, `Verify.s1601`, `Verify.s1602`, `Verify.s1603`, `Verify.s1604`, `Verify.s1605`, `Verify.s1606`, `Verify.s1607`, `Verify.s1608`, `Verify.s1609`, `Verify.s1610`, `Verify.s1611`, `Verify.s1612`, `Verify.s1613`, `Verify.s1614`, `Verify.s1615`, `Verify.s1616`, `Verify.s1617`, `Verify.s1618`, `Verify.s1619`, `Verify.s1620`, `Verify.s1621`, `Verify.s1622`, `Verify.s1623`, `Verify.s1624`, `Verify.s1625`, `Verify.s1626`, `Verify.s1627`, `Verify.s1628`, `Verify.s1629`, `Verify.s1630`, `Verify.s1631`, `Verify.s1632`, `Verify.s1633`, `Verify.s1634`, `Verify.s1635`, `Verify.s1636`, `Verify.s1637`, `Verify.s1638`, `Verify.s1639`, `Verify.s1640`, `Verify.s1641`, `Verify.s1642`, `Verify.s1643`, `Verify.s1644`, `Verify.s1645`, `Verify.s1646`, `Verify.s1647`, `Verify.s1648`, `Verify.s1649`, `Verify.s1650`, `Verify.s1651`, `Verify.s1652`, `Verify.s1653`, `Verify.s1654`, `Verify.s1655`, `Verify.s1656`, `Verify.s1657`, `Verify.s1658`, `Verify.s1659`, `Verify.s1660`, `Verify.s1661`, `Verify.s1662`, `Verify.s1663`, `Verify.s1664`, `Verify.s1665`, `Verify.s1666`, `Verify.s1667`, `Verify.s1668`, `Verify.s1669`, `Verify.s1670`, `Verify.s1671`, `Verify.s1672`, `Verify.s1673`, `Verify.s1674`, `Verify.s1675`, `Verify.s1676`, `Verify.s1677`, `Verify.s1678`, `Verify.s1679`, `Verify.s1680`, `Verify.s1681`, `Verify.s1682`, `Verify.s1683`, `Verify.s1684`, `Verify.s1685`, `Verify.s1686`, `Verify.s1687`, `Verify.s1688`, `Verify.s1689`, `Verify.s1690`, `Verify.s1691`, `Verify.s1692`, `Verify.s1693`, `Verify.s1694`, `Verify.s1695`, `Verify.s1696`, `Verify.s1697`, `Verify.s1698`, `Verify.s1699`, `Verify.s1700`, `Verify.s1701`, `Verify.s1702`, `Verify.s1703`, `Verify.s1704`, `Verify.s1705`, `Verify.s1706`, `Verify.s1707`, `Verify.s1708`, `Verify.s1709`, `Verify.s1710`, `Verify.s1711`, `Verify.s1712`, `Verify.s1713`, `Verify.s1714`, `Verify.s1715`, `Verify.s1716`, `Verify.s1717`, `Verify.s1718`, `Verify.s1719`, `Verify.s1720`, `Verify.s1721`, `Verify.s1722`, `Verify.s1723`, `Verify.s1724`, `Verify.s1725`, `Verify.s1726`, `Verify.s1727`, `Verify.s1728`, `Verify.s1729`, `Verify.s1730`, `Verify.s1731`, `Verify.s1732`, `Verify.s1733`, `Verify.s1734`, `Verify.s1735`, `Verify.s1736`, `Verify.s1737`, `Verify.s1738`, `Verify.s1739`, `Verify.s1740`, `Verify.s1741`, `Verify.s1742`, `Verify.s1743`, `Verify.s1744`, `Verify.s1745`, `Verify.s1746`, `Verify.s1747`, `Verify.s1748`, `Verify.s1749`, `Verify.s1750`, `Verify.s1751`, `Verify.s1752`, `Verify.s1753`, `Verify.s1754`, `Verify.s1755`, `Verify.s1756`, `Verify.s1757`, `Verify.s1758`, `Verify.s1759`, `Verify.s1760`, `Verify.s1761`, `Verify.s1762`, `Verify.s1763`, `Verify.s1764`, `Verify.s1765`, `Verify.s1766`, `Verify.s1767`, `Verify.s1768`, `Verify.s1769`, `Verify.s1770`, `Verify.s1771`, `Verify.s1772`, `Verify.s1773`, `Verify.s1774`, `Verify.s1775`, `Verify.s1776`, `Verify.s1777`, `Verify.s1778`, `Verify.s1779`, `Verify.s1780`, `Verify.s1781`, `Verify.s1782`, `Verify.s1783`, `Verify.s1784`, `Verify.s1785`, `Verify.s1786`, `Verify.s1787`, `Verify.s1788`, `Verify.s1789`, `Verify.s1790`, `Verify.s1791`, `Verify.s1792`, `Verify.s1793`, `Verify.s1794`, `Verify.s1795`, `Verify.s1796`, `Verify.s1797`, `Verify.s1798`, `Verify.s1799`, `Verify.s1800`, `Verify.s1801`, `Verify.s1802`, `Verify.s1803`, `Verify.s1804`, `Verify.s1805`, `ZeroSpacing.TopTwo.forget`, `ZeroSpacing.TopTwo.bounds`, `ZeroSpacing.TopTwo.attest`, `ZeroSpacing.TopTwo.paired`, `ZeroSpacing.TopTwo.small`, `ZeroSpacing.TopTwo.product`, `ZeroSpacing.TopTwo.quotient_bound`, `ZeroSpacing.TopTwo.large_rest`, `ZeroSpacing.Touches.two_jumps`, `ZeroSpacing.of_two_removed`, `ZeroSpacing.negative_residue`, `ZeroSpacing.Prior.pay`, `ZeroSpacing.TopTwo.cap`, `ZeroSpacing.TopTwo.composite`, `ZeroSpacing.TopTwo.prime_bound`, `ZeroSpacing.Prior.run_bound`, `ZeroSpacing.Fund.top`, `ZeroSpacing.Fund.bounds`, `ZeroSpacing.Fund.budget`, `ZeroSpacing.Fund.necessary`, `ZeroSpacing.of_budget`, `ZeroSpacing.denom_div`, `ZeroSpacing.ratio_gap`, `ZeroSpacing.ceiling_le`, `ZeroSpacing.Cycle.denom_pos`, `ZeroSpacing.Cycle.denom_gap`, `ZeroSpacing.Cycle.toll_bound`, `ZeroSpacing.previousAt_base`, `ZeroSpacing.previousAt_bound`, `ZeroSpacing.bills_succ`, `ZeroSpacing.fees_succ`, `ZeroSpacing.Cycle.bills_bound`, `ZeroSpacing.Cycle.bills_total`, `ZeroSpacing.Cycle.fee_divisor`, `ZeroSpacing.Cycle.fees_bound`, `ZeroSpacing.Cycle.fees_total`, `ZeroSpacing.Cycle.gap_necessary`, `ZeroSpacing.of_gap_bills`, `ZeroSpacing.Word.split`, `ZeroSpacing.Word.cut`, `ZeroSpacing.Word.positive`, `ZeroSpacing.Word.divides`, `ZeroSpacing.Word.modulus`, `ZeroSpacing.Word.spend`, `ZeroSpacing.Word.under`, `ZeroSpacing.Word.no_repeat`, `ZeroSpacing.Word.different`, `ZeroSpacing.Word.count_tails`, `ZeroSpacing.Word.count_windows`, `ZeroSpacing.Word.mem_tails`, `ZeroSpacing.Word.mem_windows`, `ZeroSpacing.Word.distinct_windows`, `ZeroSpacing.Word.size`, `ZeroSpacing.Cycle.word`, `ZeroSpacing.Cycle.bound_by_sizes`, `ZeroSpacing.Cycle.four_sizes`, `ZeroSpacing.size_spacing`, `ZeroSpacing.mem_events`, `ZeroSpacing.mem_ordinary`, `ZeroSpacing.unique_exceptional`, `ZeroSpacing.sizes_card`, `ZeroSpacing.ordinary_sum`, `ZeroSpacing.ordinary_bound`, `ZeroSpacing.Cycle.relaxed`, `ZeroSpacing.Cycle.relaxed_total`, `ZeroSpacing.Cycle.few_values`, `ZeroSpacing.Cycle.size_bound`, `ZeroSpacing.Cycle.length_bound`, `ZeroSpacing.Cycle.size_product`, `ZeroSpacing.Cycle.five_sizes`, `ZeroSpacing.Cycle.many_sizes`, `ZeroSpacing.of_size_product`, `ZeroSpacing.spacing_dvd`, `ZeroSpacing.exceptional_apart`, `ZeroSpacing.kept_threshold`, `ZeroSpacing.Cycle.threshold_bound`, `ZeroSpacing.Cycle.threshold_sq`, `ZeroSpacing.Cycle.threshold_product`, `ZeroSpacing.Cycle.threshold_many`, `ZeroSpacing.Cycle.threshold_few`, `ZeroSpacing.Word.coprime`, `ZeroSpacing.Word.apart_next`, `ZeroSpacing.Word.valley`, `ZeroSpacing.Word.double`, `ZeroSpacing.Word.next`, `ZeroSpacing.Word.first`, `ZeroSpacing.Word.comparable_tail`, `ZeroSpacing.Word.down`, `ZeroSpacing.Word.peak`, `ZeroSpacing.Word.short`, `ZeroSpacing.Word.triple`, `ZeroSpacing.Word.grows`, `ZeroSpacing.Cycle.has_triple_or_large`, `ZeroSpacing.Cycle.antichain`, `ZeroSpacing.Cycle.not_two_chains`, `ZeroSpacing.Word.place_gap`, `ZeroSpacing.Word.place_gcd`, `ZeroSpacing.Word.hits_bound`, `ZeroSpacing.Word.income_ge`, `ZeroSpacing.Word.paid_eq`, `ZeroSpacing.Word.one_hit`, `ZeroSpacing.Word.paid_le`, `ZeroSpacing.Word.not_one`, `ZeroSpacing.Word.front`, `ZeroSpacing.Word.paid_split`, `ZeroSpacing.Word.previous_dvd`, `ZeroSpacing.Word.paid_after`, `ZeroSpacing.Word.paid_total`, `ZeroSpacing.Word.paired_bound`, `ZeroSpacing.Word.separated_bound`, `ZeroSpacing.Word.peel`, `ZeroSpacing.Word.bounded_shift`, `ZeroSpacing.Word.count_distance`, `ZeroSpacing.Word.divide_at`, `ZeroSpacing.Word.double_exp`, `ZeroSpacing.Cycle.double_count`, `ZeroSpacing.Cycle.size_upper`, `ZeroSpacing.Power.Weighted.unit`, `ZeroSpacing.Power.Weighted.times`, `ZeroSpacing.Power.Weighted.power`, `ZeroSpacing.Power.auxiliary_prime`, `ZeroSpacing.Power.pattern_tail`, `ZeroSpacing.Power.weighted_exclusion`, `ZeroSpacing.Power.patterned`, `Verify.appendClear`, `Verify.p2243`, `Verify.p2749`, `Verify.p3449`, `Verify.p3499`, `Verify.p3673`, `Verify.p3911`, `Verify.p3917`, `Verify.p4337`, `Verify.p4463`, `Verify.p4637`, `Verify.p5471`, `Verify.p5483`, `Verify.p5503`, `Verify.p5507`, `Verify.p5743`, `Verify.p5857`, `Verify.p6353`, `Verify.p6661`, `Verify.p6899`, `Verify.p6911`, `Verify.p6983`, `Verify.p8263`, `Verify.p8527`, `Verify.p8707`, `Verify.p9643`, `Verify.p9689`, `Verify.p10061`, `Verify.p11171`, `Verify.p12239`, `Verify.p12583`, `Verify.p12973`, `Verify.p13799`, `Verify.p13903`, `Verify.p13967`, `Verify.p13997`, `Verify.p14197`, `Verify.p16061`, `Verify.p16447`, `Verify.p16607`, `Verify.p16921`, `Verify.p17519`, `Verify.p18311`, `Verify.p18617`, `Verify.p19379`, `Verify.p19457`, `Verify.p20123`, `Verify.p20143`, `Verify.p20297`, `Verify.p21673`, `Verify.p22003`, `Verify.p22469`, `Verify.p24061`, `Verify.p24631`, `Verify.p25439`, `Verify.p25951`, `Verify.p26227`, `Verify.p26833`, `Verify.p27739`, `Verify.p27779`, `Verify.p28879`, `Verify.p29363`, `Verify.p30403`, `Verify.p30841`, `Verify.p31741`, `Verify.p32251`, `Verify.p33871`, `Verify.p35083`, `Verify.p35353`, `Verify.p36847`, `Verify.p36923`, `Verify.p37097`, `Verify.p37379`, `Verify.p37747`, `Verify.p39199`, `Verify.p39383`, `Verify.p41357`, `Verify.p42953`, `Verify.p43963`, `Verify.p44519`, `Verify.p44851`, `Verify.p44939`, `Verify.p46747`, `Verify.p46807`, `Verify.p47807`, `Verify.p48079`, `Verify.p49121`, `Verify.p51893`, `Verify.p55829`, `Verify.p55987`, `Verify.p56053`, `Verify.p57859`, `Verify.p57947`, `Verify.p60917`, `Verify.p60961`, `Verify.p62483`, `Verify.p63127`, `Verify.p67447`, `Verify.p67493`, `Verify.p68491`, `Verify.p69341`, `Verify.p69829`, `Verify.p70313`, `Verify.p70753`, `Verify.p72073`, `Verify.p73847`, `Verify.p79873`, `Verify.p89363`, `Verify.p89939`, `Verify.p91541`, `Verify.p93169`, `Verify.p94343`, `Verify.p95311`, `Verify.p97117`, `Verify.p101527`, `Verify.p105913`, `Verify.p107197`, `Verify.p112913`, `Verify.p115201`, `Verify.p119923`, `Verify.p121501`, `Verify.p124181`, `Verify.p126011`, `Verify.p140297`, `Verify.p140333`, `Verify.p142297`, `Verify.p145267`, `Verify.p149861`, `Verify.p158233`, `Verify.p169667`, `Verify.p175853`, `Verify.p198313`, `Verify.p203227`, `Verify.p209267`, `Verify.p209449`, `Verify.p211283`, `Verify.p212701`, `Verify.p214849`, `Verify.p226483`, `Verify.p227489`, `Verify.p231169`, `Verify.p238627`, `Verify.p242873`, `Verify.p245071`, `Verify.p252409`, `Verify.p254213`, `Verify.p293473`, `Verify.p296047`, `Verify.p299723`, `Verify.p312401`, `Verify.p313987`, `Verify.p323093`, `Verify.p340409`, `Verify.p352357`, `Verify.p364213`, `Verify.p386891`, `Verify.p391057`, `Verify.p394489`, `Verify.p396971`, `Verify.p424519`, `Verify.p476087`, `Verify.p479239`, `Verify.p485389`, `Verify.p500693`, `Verify.p517091`, `Verify.p523307`, `Verify.p523403`, `Verify.p541927`, `Verify.p564149`, `Verify.p604651`, `Verify.p616799`, `Verify.p624803`, `Verify.p662339`, `Verify.p689951`, `Verify.p774661`, `Verify.p809737`, `Verify.p903029`, `Verify.p931691`, `Verify.p937627`, `Verify.p972079`, `Verify.p992363`, `Verify.p1001387`, `Verify.p1046807`, `Verify.p1047887`, `Verify.p1053071`, `Verify.p1096831`, `Verify.p1154581`, `Verify.p1212919`, `Verify.p1245689`, `Verify.p1255949`, `Verify.p1274617`, `Verify.p1311173`, `Verify.p1324679`, `Verify.p1329593`, `Verify.p1368439`, `Verify.p1386821`, `Verify.p1388171`, `Verify.p1406077`, `Verify.p1408661`, `Verify.p1458533`, `Verify.p1506803`, `Verify.p1560049`, `Verify.p1567637`, `Verify.p1583843`, `Verify.p1742677`, `Verify.p1887607`, `Verify.p1984727`, `Verify.p2032271`, `Verify.p2064151`, `Verify.p2068061`, `Verify.p2152849`, `Verify.p2262569`, `Verify.p2425729`, `Verify.p2498179`, `Verify.p2729869`, `Verify.p3027293`, `Verify.p3051253`, `Verify.p3197449`, `Verify.p3342071`, `Verify.p3390839`, `Verify.p3454769`, `Verify.p3521677`, `Verify.p3541957`, `Verify.p3660721`, `Verify.p3899981`, `Verify.p3900097`, `Verify.p4217321`, `Verify.p4232519`, `Verify.p4265731`, `Verify.p4393969`, `Verify.p4470407`, `Verify.p4491937`, `Verify.p4573553`, `Verify.p4726679`, `Verify.p4846409`, `Verify.p4922677`, `Verify.p5789981`, `Verify.p5912999`, `Verify.p5920997`, `Verify.p6046511`, `Verify.p6690517`, `Verify.p7039027`, `Verify.p7710739`, `Verify.p8747243`, `Verify.p9020819`, `Verify.p9100513`, `Verify.p9323233`, `Verify.p9376271`, `Verify.p9453359`, `Verify.p9990803`, `Verify.p10794799`, `Verify.p11034689`, `Verify.p11514523`, `Verify.p11980139`, `Verify.p12093023`, `Verify.p12283727`, `Verify.p12695147`, `Verify.p13108747`, `Verify.p14655299`, `Verify.p15700609`, `Verify.p19865501`, `Verify.p22767181`, `Verify.p23091667`, `Verify.p23856611`, `Verify.p24223967`, `Verify.p25151767`, `Verify.p26079601`, `Verify.p26762069`, `Verify.p27786179`, `Verify.p29310599`, `Verify.p31081493`, `Verify.p33990767`, `Verify.p34041101`, `Verify.p37149727`, `Verify.p38411929`, `Verify.p41591327`, `Verify.p45536767`, `Verify.p45650291`, `Verify.p46058093`, `Verify.p51585761`, `Verify.p55784503`, `Verify.p62162987`, `Verify.p67024193`, `Verify.p72248723`, `Verify.p72771871`, `Verify.p78253711`, `Verify.p81297641`, `Verify.p81371489`, `Verify.p100607069`, `Verify.p103640683`, `Verify.p106433983`, `Verify.p138277673`, `Verify.p140399317`, `Verify.p145100299`, `Verify.p163096601`, `Verify.p219848401`, `Verify.p226880617`, `Verify.p238833011`, `Verify.p240756827`, `Verify.p244157107`, `Verify.p269340083`, `Verify.p285189529`, `Verify.p332953883`, `Verify.p341387213`, `Verify.p370552729`, `Verify.p405718561`, `Verify.p417273617`, `Verify.p429418999`, `Verify.p486724709`, `Verify.p496351981`, `Verify.p550751011`, `Verify.p621844099`, `Verify.p669414037`, `Verify.p834351043`, `Verify.p947283107`, `Verify.p966673181`, `Verify.p973449419`, `Verify.p1042934777`, `Verify.p1109456801`, `Verify.p1119298049`, `Verify.p1290659137`, `Verify.p1392233191`, `Verify.p1474573379`, `Verify.p1487031311`, `Verify.p1501330433`, `Verify.p1555660903`, `Verify.p1626563971`, `Verify.p1756931149`, `Verify.p1946898839`, `Verify.p2056010233`, `Verify.p2405516101`, `Verify.p2672162819`, `Verify.p3292680541`, `Verify.p3354037991`, `Verify.p3452356273`, `Verify.p3510799003`, `Verify.p4172267303`, `Verify.p5426168609`, `Verify.p6000653077`, `Verify.p7845160093`, `Verify.p8343478217`, `Verify.p10206090149`, `Verify.p10235984351`, `Verify.p11705549423`, `Verify.p13844234143`, `Verify.p17036706481`, `Verify.p18260815151`, `Verify.p21550419701`, `Verify.p27634267933`, `Verify.p30440909333`, `Verify.p37552593431`, `Verify.p37838467691`, `Verify.p39805913209`, `Verify.p43100839403`, `Verify.p43467608003`, `Verify.p68551102483`, `Verify.p92043487493`, `Verify.p128471829403`, `Verify.p135747025927`, `Verify.p163079599087`, `Verify.p173324625569`, `Verify.p200660924489`, `Verify.p201529282613`, `Verify.p212348763593`, `Verify.p233627438771`, `Verify.p234143673563`, `Verify.p261728905901`, `Verify.p271393350757`, `Verify.p274204409933`, `Verify.p319486069403`, `Verify.p468287347127`, `Verify.p477027781469`, `Verify.p482627060821`, `Verify.p548408819867`, `Verify.p617852523049`, `Verify.p645863140003`, `Verify.p1838894064893`, `Verify.p2305457697001`, `Verify.p2541640612307`, `Verify.p2714155513843`, `Verify.p3186118738459`, `Verify.p3782672439881`, `Verify.p7034993635531`, `Verify.p8137210946861`, `Verify.p8874875631871`, `Verify.p11019609178547`, `Verify.p11340580521799`, `Verify.p11501498498509`, `Verify.p12733882755547`, `Verify.p16766028108689`, `Verify.p16778568781001`, `Verify.p20718363002471`, `Verify.p28375850241139`, `Verify.p33532056217379`, `Verify.p36701091305971`, `Verify.p38965966489277`, `Verify.p49750454210771`, `Verify.p59828266870451`, `Verify.p64591617480167`, `Verify.p108831704867773`, `Verify.p170366337648391`, `Verify.p209021760830797`, `Verify.p239592986639407`, `Verify.p286384755898313`, `Verify.p485213757255919`, `Verify.p548698931886239`, `Verify.p614952375184247`, `Verify.p647744898357289`, `Verify.p678506884720991`, `Verify.p858815250197479`, `Verify.p1344501453800249`, `Verify.p1634797868366809`, `Verify.p1689371970306959`, `Verify.p1794598881241129`, `Verify.p3165747135988951`, `Verify.p4369880937135407`, `Verify.p4435628096370089`, `Verify.p8588152501974791`, `Verify.p14639548480279553`, `Verify.p18688252957873747`, `Verify.p22456589524956751`, `Verify.p27057904508106869`, `Verify.p44903590548677143`, `Verify.p54015769200234811`, `Verify.p103275090282258623`, `Verify.p103447408519304893`, `Verify.p116958703421863903`, `Verify.p148660169079065689`, `Verify.p152454041890345319`, `Verify.p158317054881482243`, `Verify.p171763050039495821`, `Verify.p326047151639861989`, `Verify.p414694270833859459`, `Verify.p419317254757572439`, `Verify.p451436188909954559`, `Verify.p476369302556040191`, `Verify.p490778724292101677`, `Verify.p626143331404278679`, `Verify.p674897690529787763`, `Verify.p1386748007300400887`, `Verify.p1573157137368746521`, `Verify.p2906708562617077793`, `Verify.p4238155752801394033`, `Verify.p4503754094849440159`, `Verify.p5972315505385875917`, `Verify.p7442161878130736389`, `Verify.p8484619494294645589`, `Verify.p9675995041997498327`, `Verify.p10939285771578449447`, `Verify.p13601398911964968817`, `Verify.p15094093980130839241`, `Verify.p16737129743253228623`, `Verify.p18901013847552478189`, `Verify.p34925043172378704029`, `Verify.p45913403820199589351`, `Verify.p84468962400579102601`, `Verify.p108090098276386563817`, `Verify.p110987933723150554207`, `Verify.p177514025639632785463`, `Verify.p183855032599561922987`, `Verify.p191539393225818508531`, `Verify.p467946460450866148537`, `Verify.p1755860758583447519599`, `Verify.p2434606978313964778603`, `Verify.p7245961774720446475727`, `Verify.p18649973054050227951487`, `Verify.p19220664323577605458883`, `Verify.p51803728807204570424047`, `Verify.p53954246905840139866103`, `Verify.p80251029281807412797191`, `Verify.p190922155863953388603097`, `Verify.p1554111864216137112721411`, `Verify.p2026681919104601040124211`, `Verify.p2185316277727511880341431`, `Verify.p3954655606289838031967107`, `Verify.p12493431810325443548273951`, `Verify.p16213455352836808320993689`, `Verify.p26188979973516177941109661`, `Verify.p41564809713342327432113081`, `Verify.p63254647809857388218467087`, `Verify.p67702372069016618364956221`, `Verify.p106406664475418129352333457`, `Verify.p247943839116638939132508457`, `Verify.p471401639523291202939973899`, `Verify.p651108263368105429613589767`, `Verify.p10966338127636022448712576351`, `Verify.p41767166171584264527897163261`, `Verify.p67371902886469210406042431979`, `Verify.p83102195603140646616742500179`, `Verify.p157233506182494479790565960451`, `Verify.p157412595781613568117360340789`, `Verify.p267588653270724295236976962463`, `Verify.p1253014985147527935836914897831`, `Verify.p3144670123649889595811319209021`, `Verify.p10650517374720924751880547138119`, `Verify.p34232259686191197620764638355903`, `Verify.p283829242100860703162121206578367`, `Verify.p3487543355678139951640365638151829`, `Verify.p11338979714415694935530945942609219`, `Verify.p12793928792419967936357716307997889`, `Verify.p14308946987692126033170678592089413`, `Verify.p51175715169679871745430865231991557`, `Verify.p288884270952891235532587664512714697`, `Verify.p1860686831990350144340391527521391957`, `Verify.p3046295990074376893239351282976429219`, `Verify.p4428526056376790010249497896708146817`, `Verify.p4727251261496149616130323752099746119`, `Verify.p14444213547644561776629383225635734851`, `Verify.p808875958668095459491245460635601151657`, `Verify.p71895563452836833868897631143037191910079`, `Verify.p224282359921186265595837213212945704517971`, `Verify.p849002083111800684817572661617847406425343`, `Verify.p1601980585119362228946916667330803116682561`, `Verify.p2127234582460917533302825479605006476486139`, `Verify.p172003648654523148320479172595298762995697703`, `Verify.p47448080609948962623316879354152088708689555017`, `Verify.p1379638707432483017438873933411301279516763674503`, `Verify.p34258343529703720321150913781715958160957098380163`, `Verify.p500514253548258275565468424144242176856780487978741`, `Verify.p6616883967284672681406650866013092191387051550019489467`, `Verify.p151701194826300888561946112443380097781785623670038878331437`, `Verify.p212984100442660893556031719174071935436183143847345077237729`, `Verify.p680908370342896602799385094783483211443751659476095445421643`, `Verify.p968504773894951955801198627973712605156668448848939582755699`, `Verify.p9520815741103665160876983410946400144426818448139964245330663`, `Verify.p11406708775025945519257523361142372531252601465290286810759093`, `Verify.p81656574496631189297510658721719657165969030259351794101298494089`, `Verify.p898222319462943082272617245938916228825534398075325934030207574589`, `Verify.p9880445514092373904998789705328078517080878378828585274332283320229`, `Verify.s1806`, `Verify.s1807`, `Verify.s1808`, `Verify.s1809`, `Verify.s1810`, `Verify.s1811`, `Verify.s1812`, `Verify.s1813`, `Verify.s1814`, `Verify.s1815`, `Verify.s1816`, `Verify.s1817`, `Verify.s1818`, `Verify.s1819`, `Verify.s1820`, `Verify.s1821`, `Verify.s1822`, `Verify.s1823`, `Verify.s1824`, `Verify.s1825`, `Verify.s1826`, `Verify.s1827`, `Verify.s1828`, `Verify.s1829`, `Verify.s1830`, `Verify.s1831`, `Verify.s1832`, `Verify.s1833`, `Verify.s1834`, `Verify.s1835`, `Verify.s1836`, `Verify.s1837`, `Verify.s1838`, `Verify.s1839`, `Verify.s1840`, `Verify.s1841`, `Verify.s1842`, `Verify.s1843`, `Verify.s1844`, `Verify.s1845`, `Verify.s1846`, `Verify.s1847`, `Verify.s1848`, `Verify.s1849`, `Verify.s1850`, `Verify.s1851`, `Verify.s1852`, `Verify.s1853`, `Verify.s1854`, `Verify.s1855`, `Verify.s1856`, `Verify.s1857`, `Verify.s1858`, `Verify.s1859`, `Verify.s1860`, `Verify.s1861`, `Verify.s1862`, `Verify.s1863`, `Verify.s1864`, `Verify.s1865`, `Verify.s1866`, `Verify.s1867`, `Verify.s1868`, `Verify.s1869`, `Verify.s1870`, `Verify.s1871`, `Verify.s1872`, `Verify.s1873`, `Verify.s1874`, `Verify.s1875`, `Verify.s1876`, `Verify.s1877`, `Verify.s1878`, `Verify.s1879`, `Verify.s1880`, `Verify.s1881`, `Verify.s1882`, `Verify.s1883`, `Verify.s1884`, `Verify.s1885`, `Verify.s1886`, `Verify.s1887`, `Verify.s1888`, `Verify.s1889`, `Verify.s1890`, `Verify.s1891`, `Verify.s1892`, `Verify.s1893`, `Verify.s1894`, `Verify.s1895`, `Verify.s1896`, `Verify.s1897`, `Verify.s1898`, `Verify.s1899`, `Verify.s1900`, `Verify.s1901`, `Verify.s1902`, `Verify.s1903`, `Verify.s1904`, `Verify.s1905`, `Verify.s1906`, `Verify.s1907`, `Verify.s1908`, `Verify.s1909`, `Verify.s1910`, `Verify.s1911`, `Verify.s1912`, `Verify.s1913`, `Verify.s1914`, `Verify.s1915`, `Verify.s1916`, `Verify.s1917`, `Verify.s1918`, `Verify.s1919`, `Verify.s1920`, `Verify.s1921`, `Verify.s1922`, `Verify.s1923`, `Verify.s1924`, `Verify.s1925`, `Verify.s1926`, `Verify.s1927`, `Verify.s1928`, `Verify.s1929`, `Verify.s1930`, `Verify.s1931`, `Verify.s1932`, `Verify.s1933`, `Verify.s1934`, `Verify.s1935`, `Verify.s1936`, `Verify.s1937`, `Verify.s1938`, `Verify.s1939`, `Verify.s1940`, `Verify.s1941`, `Verify.s1942`, `Verify.s1943`, `Verify.s1944`, `Verify.s1945`, `Verify.s1946`, `Verify.s1947`, `Verify.s1948`, `Verify.s1949`, `Verify.s1950`, `Verify.s1951`, `Verify.s1952`, `Verify.s1953`, `Verify.s1954`, `Verify.s1955`, `Verify.s1956`, `Verify.s1957`, `Verify.s1958`, `Verify.s1959`, `Verify.s1960`, `Verify.s1961`, `Verify.s1962`, `Verify.s1963`, `Verify.s1964`, `Verify.s1965`, `Verify.s1966`, `Verify.s1967`, `Verify.s1968`, `Verify.s1969`, `Verify.s1970`, `Verify.s1971`, `Verify.s1972`, `Verify.s1973`, `Verify.s1974`, `Verify.s1975`, `Verify.s1976`, `Verify.s1977`, `Verify.s1978`, `Verify.s1979`, `Verify.s1980`, `Verify.s1981`, `Verify.s1982`, `Verify.s1983`, `Verify.s1984`, `Verify.s1985`, `Verify.s1986`, `Verify.s1987`, `Verify.s1988`, `Verify.s1989`, `Verify.s1990`, `Verify.s1991`, `Verify.s1992`, `Verify.s1993`, `Verify.s1994`, `Verify.s1995`, `Verify.s1996`, `Verify.s1997`, `Verify.s1998`, `Verify.s1999`, `Verify.s2000`, `Verify.s2001`, `Verify.s2002`, `Verify.s2003`, `Verify.s2004`, `Verify.s2005`, `Verify.s2006`, `Verify.s2007`, `Verify.s2008`, `Verify.s2009`, `Verify.s2010`, `Verify.s2011`, `Verify.s2012`, `Verify.s2013`, `Verify.s2014`, `Verify.s2015`, `Verify.s2016`, `Verify.s2017`, `Verify.s2018`, `Verify.s2019`, `Verify.s2020`, `Verify.s2021`, `Verify.s2022`, `Verify.s2023`, `Verify.s2024`, `Verify.s2025`, `Verify.s2026`, `Verify.s2027`, `Verify.s2028`, `Verify.s2029`, `Verify.s2030`, `Verify.s2031`, `Verify.s2032`, `Verify.s2033`, `Verify.s2034`, `Verify.s2035`, `Verify.s2036`, `Verify.s2037`, `Verify.s2038`, `Verify.s2039`, `Verify.s2040`, `Verify.s2041`, `Verify.s2042`, `Verify.s2043`, `Verify.verified64`, `Verify.reached64`, `ZeroSpacing.sum_pow`, `ZeroSpacing.Block.power`, `ZeroSpacing.price_sum`, `ZeroSpacing.Bounded.grow`, `ZeroSpacing.Block.iterate`, `ZeroSpacing.Scalable.start`, `ZeroSpacing.Scalable.next`, `ZeroSpacing.Scalable.steps`, `ZeroSpacing.Scalable.finish`, `ZeroSpacing.Scalable.advance`, `ZeroSpacing.Cycle.at_scale`, `ZeroSpacing.mark_lt`, `ZeroSpacing.silent.eq`, `ZeroSpacing.covered.lt`, `ZeroSpacing.Cycle.digit_step`, `ZeroSpacing.Cycle.through_marks`, `ZeroSpacing.Cycle.marks`, `ZeroSpacing.Cycle.marks_last`, `ZeroSpacing.times_le_pow`, `ZeroSpacing.product_powers`, `ZeroSpacing.Cycle.scale_reset`, `ZeroSpacing.Cycle.scale_duration`, `ZeroSpacing.Cycle.cover_small`, `ZeroSpacing.rapid_growth`, `ZeroSpacing.rapid_large`, `ZeroSpacing.Cycle.rapid_prime`, `ZeroSpacing.Word.fits_of_dvd`, `ZeroSpacing.Word.passes`, `ZeroSpacing.Word.pruned`, `ZeroSpacing.short_alpha`, `ZeroSpacing.in_alpha`, `ZeroSpacing.Word.short_smooth`, `ZeroSpacing.few.decomp`, `ZeroSpacing.few.small`, `ZeroSpacing.Cycle.word_between`, `ZeroSpacing.Cycle.interval_short`, `ZeroSpacing.Cycle.elapsed`, `ZeroSpacing.Cycle.first_out`, `ZeroSpacing.Cycle.too_close`, `ZeroSpacing.Cycle.short_few`, `ZeroSpacing.Cycle.has_prime`, `ZeroSpacing.bases_prime`, `ZeroSpacing.period_pos`, `ZeroSpacing.period_coprime`, `ZeroSpacing.singled_card`, `ZeroSpacing.retained_dvd`, `ZeroSpacing.Cycle.support_mass`, `ZeroSpacing.Cycle.support_product`, `ZeroSpacing.Cycle.time_spans`, `ZeroSpacing.Cycle.support_size`, `ZeroSpacing.Cycle.support_alt`, `ZeroSpacing.Cycle.eight_bases`, `ZeroSpacing.mem_bucket`, `ZeroSpacing.mono_ignored`, `ZeroSpacing.mono_kept`, `ZeroSpacing.Cycle.bucket_grow`, `ZeroSpacing.Cycle.bucket_total`, `ZeroSpacing.Cycle.bucket_inside`, `ZeroSpacing.Cycle.bucket_divide`, `ZeroSpacing.Cycle.bucket_half`, `ZeroSpacing.Cycle.bucket_top`, `ZeroSpacing.Cycle.bucket_quadratic`, `ZeroSpacing.Cycle.duration_at`, `ZeroSpacing.Cycle.drop_time`, `ZeroSpacing.Cycle.drop_bound`, `ZeroSpacing.Cycle.drop_necessary`, `ZeroSpacing.card_events`, `ZeroSpacing.thin.large`, `ZeroSpacing.thin.band`, `ZeroSpacing.thin.decompose`, `ZeroSpacing.thin.mass`, `ZeroSpacing.Cycle.narrow`, `ZeroSpacing.Cycle.narrow_bad`, `ZeroSpacing.Cycle.starts_after`, `ZeroSpacing.Cycle.wide`, `ZeroSpacing.Cycle.width68`, `ZeroSpacing.Cycle.width78`, `ZeroSpacing.Cycle.prime_of_thin`, `ZeroSpacing.shortRuns.bound`, `ZeroSpacing.choose_jumps`, `ZeroSpacing.Cycle.local_slots`, `ZeroSpacing.Cycle.finite_runs`, `ZeroSpacing.Cycle.sparse_factors`, `ZeroSpacing.Cycle.sparse_three`, `ZeroSpacing.Cycle.extend_runs`, `ZeroSpacing.Cycle.repeat_rate`, `ZeroSpacing.Cycle.weighted_rate`, `ZeroSpacing.Cycle.rate_sum`, `ZeroSpacing.Cycle.rate_bound`, `ZeroSpacing.options_complete`, `ZeroSpacing.quick_valid`, `ZeroSpacing.combine_checks`, `ZeroSpacing.checks_0`, `ZeroSpacing.checks_1`, `ZeroSpacing.checks_2`, `ZeroSpacing.checks_3`, `ZeroSpacing.checks_4`, `ZeroSpacing.checks_5`, `ZeroSpacing.checks_6`, `ZeroSpacing.checks_7`, `ZeroSpacing.checks_8`, `ZeroSpacing.checks_9`, `ZeroSpacing.checks_10`, `ZeroSpacing.checks_11`, `ZeroSpacing.checks_12`, `ZeroSpacing.checks_13`, `ZeroSpacing.checks_14`, `ZeroSpacing.checks_15`, `ZeroSpacing.checks_16`, `ZeroSpacing.checks_17`, `ZeroSpacing.more_short`, `ZeroSpacing.more_mem`, `ZeroSpacing.four.decompose`, `ZeroSpacing.four.small`, `ZeroSpacing.Cycle.four_bound`, `ZeroSpacing.Cycle.prime_large_factor`, `ZeroSpacing.Cycle.prime_of_rate`, `ZeroSpacing.restrictions_of_bad`, `ZeroSpacing.of_restrictions`, `ZeroSpacing.clock_mono`, `ZeroSpacing.clock_add`, `ZeroSpacing.Cycle.clock_time`, `ZeroSpacing.Cycle.clock_repeat`, `ZeroSpacing.Cycle.block_time`, `ZeroSpacing.Cycle.block_bound`, `ZeroSpacing.jump_coords`, `ZeroSpacing.Cycle.shift_candidate`, `ZeroSpacing.Cycle.from_left`, `ZeroSpacing.Cycle.from_right`, `ZeroSpacing.distance_nil`, `ZeroSpacing.distance_cons`, `ZeroSpacing.windowBound.self`, `ZeroSpacing.windowBound.strict`, `ZeroSpacing.windowBound.limit`, `ZeroSpacing.Logbook.idle`, `ZeroSpacing.Cycle.shift_single`, `ZeroSpacing.Cycle.record`, `ZeroSpacing.Cycle.record_word`, `ZeroSpacing.Cycle.gap_checks`, `ZeroSpacing.Cycle.passes_timing`, `ZeroSpacing.Logbook.take`, `ZeroSpacing.Logbook.mem`, `ZeroSpacing.Word.passes_both`, `ZeroSpacing.Cycle.timed_runs`, `ZeroSpacing.combine_tchecks`, `ZeroSpacing.tchecks_0`, `ZeroSpacing.tchecks_1`, `ZeroSpacing.tchecks_2`, `ZeroSpacing.tchecks_3`, `ZeroSpacing.tchecks_4`, `ZeroSpacing.tchecks_5`, `ZeroSpacing.tchecks_6`, `ZeroSpacing.tchecks_7`, `ZeroSpacing.tchecks_8`, `ZeroSpacing.tchecks_9`, `ZeroSpacing.tchecks_10`, `ZeroSpacing.tchecks_11`, `ZeroSpacing.tchecks_12`, `ZeroSpacing.tchecks_13`, `ZeroSpacing.tchecks_14`, `ZeroSpacing.tchecks_15`, `ZeroSpacing.tchecks_16`, `ZeroSpacing.tchecks_17`, `ZeroSpacing.timed_short`, `ZeroSpacing.Cycle.many_slots`, `ZeroSpacing.Cycle.extend_many`, `ZeroSpacing.Cycle.four_improved`, `ZeroSpacing.clip_step`, `ZeroSpacing.clip_limit`, `ZeroSpacing.pivot_count`, `ZeroSpacing.enough_middle`, `ZeroSpacing.area_split`, `ZeroSpacing.area_top`, `ZeroSpacing.weightAt.count`, `ZeroSpacing.between_exact`, `ZeroSpacing.between_split`, `ZeroSpacing.middle_spread`, `ZeroSpacing.bound_mass`, `ZeroSpacing.Cycle.inside_mass`, `ZeroSpacing.Cycle.inner_square`, `ZeroSpacing.Cycle.square_cost`, `ZeroSpacing.Fine.clip_step`, `ZeroSpacing.Fine.estimate_middle`, `ZeroSpacing.Fine.estimate_root`, `ZeroSpacing.Fine.clip_down`, `ZeroSpacing.Fine.clip_poly`, `ZeroSpacing.Fine.clip_estimate`, `ZeroSpacing.Fine.pivot_count`, `ZeroSpacing.Fine.enough_middle`, `ZeroSpacing.Fine.area_split`, `ZeroSpacing.Fine.area_top`, `ZeroSpacing.Fine.eligible.coarse`, `ZeroSpacing.Fine.ratio_mono`, `ZeroSpacing.Fine.ratio_small`, `ZeroSpacing.Fine.bound_mass`, `ZeroSpacing.Fine.full_mass`, `ZeroSpacing.Cycle.fine_inside`, `ZeroSpacing.Cycle.fine_inner_square`, `ZeroSpacing.Cycle.fine_square_cost`, `ZeroSpacing.root_card`, `ZeroSpacing.root_kept`, `ZeroSpacing.Cycle.fine_number`, `ZeroSpacing.Cycle.fine_heavy`, `ZeroSpacing.Cycle.fine_width`, `ZeroSpacing.Cycle.jumps387`, `ZeroSpacing.Cycle.above376`, `ZeroSpacing.Cycle.incomparable327`, `ZeroSpacing.Cycle.above301`, `ZeroSpacing.Cycle.incomparable196`, `ZeroSpacing.Cycle.above234`, `ZeroSpacing.Cycle.incomparable98`, `ZeroSpacing.Cycle.fine_thin`, `ZeroSpacing.Cycle.width177`, `ZeroSpacing.Cycle.width237`, `ZeroSpacing.refined_base`, `ZeroSpacing.log_from_power`, `ZeroSpacing.sqrt_envelope`, `ZeroSpacing.Cycle.precise_drop`, `ZeroSpacing.Cycle.precise_time`, `ZeroSpacing.Cycle.precise_large`, `ZeroSpacing.square_le_exp`, `ZeroSpacing.Cycle.log_lower`, `ZeroSpacing.Cycle.count_log`, `ZeroSpacing.Cycle.large_log`, `ZeroSpacing.of_fine_growth`, `ZeroSpacing.Prior.prime_to_ten`, `ZeroSpacing.Prior.next_coprime`, `ZeroSpacing.Prior.project`, `ZeroSpacing.Prior.mod_three`, `ZeroSpacing.CleanThree.of_pow`, `ZeroSpacing.CleanThree.of_prime`, `ZeroSpacing.CleanThree.mul`, `ZeroSpacing.BlockedSlope.forbid`, `ZeroSpacing.Cycle.no_slope`, `ZeroSpacing.slope17_1`, `ZeroSpacing.slope41_1`, `ZeroSpacing.slope59_1`, `ZeroSpacing.slope119_1`, `ZeroSpacing.slope137_1`, `ZeroSpacing.slope179_1`, `ZeroSpacing.slope209_1`, `ZeroSpacing.slope41_25`, `ZeroSpacing.slope161_25`, `ZeroSpacing.slope233_25`, `ZeroSpacing.slope239_25`, `ZeroSpacing.slope257_25`, `ZeroSpacing.slope353_25`, `ZeroSpacing.slope359_25`, `ZeroSpacing.slope419_25`, `ZeroSpacing.Seven.small`, `ZeroSpacing.Seven.middle`, `ZeroSpacing.Seven.forced`, `ZeroSpacing.Seven.six_cases`, `ZeroSpacing.Seven.no_three`, `ZeroSpacing.Seven.excluded`, `ZeroSpacing.Seven.arbitrarily_large`, `ZeroSpacing.bit_floor`, `ZeroSpacing.volume_lower`, `ZeroSpacing.bit_root`, `ZeroSpacing.cube_exp`, `ZeroSpacing.cube_fraction`, `ZeroSpacing.Cycle.cubic_weight`, `ZeroSpacing.layers`, `ZeroSpacing.count_layer`, `ZeroSpacing.count_overlap`, `ZeroSpacing.common_product`, `ZeroSpacing.diagonal`, `ZeroSpacing.pack_common`, `ZeroSpacing.pack_jumps`, `ZeroSpacing.shared_factor`, `ZeroSpacing.kept_cap`, `ZeroSpacing.Cycle.packed_bound`, `ZeroSpacing.Cycle.pack_exponent`, `ZeroSpacing.Cycle.pack_log`, `ZeroSpacing.Cycle.common_lower`, `ZeroSpacing.Cycle.outside_lower`, `ZeroSpacing.Word.offset_congr`, `ZeroSpacing.Word.offsets_card`, `ZeroSpacing.Word.hits_scale`, `ZeroSpacing.Word.pay_offsets`, `ZeroSpacing.Word.efficient_paid`, `ZeroSpacing.Word.linear_separation`, `ZeroSpacing.Word.linear_peel`, `ZeroSpacing.Word.small_shift`, `ZeroSpacing.Word.size_sharp`, `ZeroSpacing.Cycle.count_sharp`, `ZeroSpacing.gapPos`, `ZeroSpacing.gapProd_pos`, `ZeroSpacing.Cycle.gap_window`, `ZeroSpacing.Cycle.gap_control`, `ZeroSpacing.Cycle.fast_jump`, `ZeroSpacing.Cycle.fast_product`, `ZeroSpacing.Cycle.fast_log`, `ZeroSpacing.ratio_scale`, `ZeroSpacing.ratio_power`, `ZeroSpacing.Cycle.ratio_lower`, `ZeroSpacing.Cycle.cubic_ratio`, `ZeroSpacing.Cycle.ratio_twenty`, `ZeroSpacing.Cycle.ratio_twenty'`, `ZeroSpacing.of_ratio`, `ZeroSpacing.reached_step`, `ZeroSpacing.charges_step`, `ZeroSpacing.Cycle.level_cost`, `ZeroSpacing.Cycle.crossing_cost`, `ZeroSpacing.Cycle.no_cross_prime`, `ZeroSpacing.smallSet_mem`, `ZeroSpacing.survivors_mem`, `ZeroSpacing.Cycle.crossing_sieve`, `ZeroSpacing.progression_residue`, `ZeroSpacing.residueLen_iff`, `ZeroSpacing.residueLen_error`, `ZeroSpacing.survivors_residue`, `ZeroSpacing.survivors_insert`, `ZeroSpacing.sieve_le`, `ZeroSpacing.accuracy_step`, `ZeroSpacing.sieve_accuracy`, `ZeroSpacing.smallSet_data`, `ZeroSpacing.sieve_charge`, `ZeroSpacing.Cycle.time_sieve`, `ZeroSpacing.smallSet_next`, `ZeroSpacing.smallSet_even`, `ZeroSpacing.smallSet_one`, `ZeroSpacing.sieve_square`, `ZeroSpacing.sieve_general_ratio`, `ZeroSpacing.Cycle.half_time`, `ZeroSpacing.sieve_sqrt_bound`, `ZeroSpacing.half_time_eventually`, `ZeroSpacing.cutPrime_ok`, `ZeroSpacing.sieveVec_correct`, `ZeroSpacing.cutTest_ok`, `ZeroSpacing.cut_small`, `ZeroSpacing.cut_large`, `ZeroSpacing.cut_charge`, `ZeroSpacing.cut_sum`, `ZeroSpacing.small_dvd_level`, `ZeroSpacing.cut_bound`, `ZeroSpacing.two_cuts`, `ZeroSpacing.Cycle.time_cut`, `ZeroSpacing.Cycle.time501`, `ZeroSpacing.Cycle.output601`, `ZeroSpacing.gap_telescopes`, `ZeroSpacing.kept_waits`, `ZeroSpacing.Cycle.filtered_ratio`, `ZeroSpacing.Cycle.high_count`, `ZeroSpacing.Cycle.time_of_four`, `ZeroSpacing.ratio_bernoulli`, `ZeroSpacing.ratio_double`, `ZeroSpacing.ratio_block`, `ZeroSpacing.Cycle.loose_card`, `ZeroSpacing.Cycle.close_prime`, `ZeroSpacing.shortIndex.bound`, `ZeroSpacing.Cycle.no_stretch`, `ZeroSpacing.cubic_ceiling`, `ZeroSpacing.sqrt_log_cap`, `ZeroSpacing.Cycle.few_if_no_stretch`, `ZeroSpacing.Cycle.must_stretch`, `ZeroSpacing.stretch_scale`, `ZeroSpacing.Cycle.prime_stretch`, `ZeroSpacing.of_prime_stretch`, `ZeroSpacing.Word.segmentOf.self`, `ZeroSpacing.Word.segmentOf.left`, `ZeroSpacing.Word.segmentOf.right`, `ZeroSpacing.Word.segmentOf.trans`, `ZeroSpacing.Word.segmentOf.subset`, `ZeroSpacing.Word.smallOffsets.inside`, `ZeroSpacing.Word.first_large`, `ZeroSpacing.Word.segment_after`, `ZeroSpacing.Word.segment_total`, `ZeroSpacing.Word.segment_separation`, `ZeroSpacing.Word.shortSmall.inside`, `ZeroSpacing.Word.threshold`, `ZeroSpacing.Word.distance_size`, `ZeroSpacing.Word.guarded_shift`, `ZeroSpacing.Word.divide_small`, `ZeroSpacing.Word.guarded_count`, `ZeroSpacing.Records.le`, `ZeroSpacing.Records.size`, `ZeroSpacing.Records.cut`, `ZeroSpacing.Records.block`, `ZeroSpacing.Records.mem`, `ZeroSpacing.Cycle.full_record`, `ZeroSpacing.Cycle.idle_level`, `ZeroSpacing.Cycle.exact_level`, `ZeroSpacing.Cycle.exact_cover`, `ZeroSpacing.sieve_coarse`, `ZeroSpacing.covered_length`, `ZeroSpacing.Records.contains`, `ZeroSpacing.closePrime.exact`, `ZeroSpacing.Records.primes`, `ZeroSpacing.Cycle.short_exact`, `ZeroSpacing.base_pos`, `ZeroSpacing.alphabet_mono`, `ZeroSpacing.Cycle.diverse`, `ZeroSpacing.Cycle.diverse_count`, `ZeroSpacing.farSet_next`, `ZeroSpacing.farVec_ok`, `ZeroSpacing.core_data`, `ZeroSpacing.far_data`, `ZeroSpacing.far_weight_bound`, `ZeroSpacing.core_class_bound`, `ZeroSpacing.no_full_cover`, `ZeroSpacing.Cycle.bounded_close_gen`, `ZeroSpacing.Cycle.cuts1024`, `ZeroSpacing.Cycle.time_four_stronger`, `ZeroSpacing.Cycle.count_four`, `ZeroSpacing.Cycle.many_big`, `ZeroSpacing.Cycle.two_million`, `ZeroSpacing.Cycle.cuts_tight`, `ZeroSpacing.Cycle.tight_count`, `ZeroSpacing.Cycle.correction_ratio`, `ZeroSpacing.Cycle.adjusted`, `ZeroSpacing.of_adjusted`, `ZeroSpacing.Cycle.level_at_jump`, `ZeroSpacing.Cycle.level_balance`, `ZeroSpacing.Cycle.repeated_balance`, `ZeroSpacing.Cycle.repeat_congr`, `ZeroSpacing.loss_cap`, `ZeroSpacing.Cycle.return_level`, `ZeroSpacing.Cycle.return_max`, `ZeroSpacing.x_coprime`, `ZeroSpacing.x_time_mod`, `ZeroSpacing.drift_even`, `ZeroSpacing.drift_card`, `ZeroSpacing.Cycle.return_pair`, `ZeroSpacing.Cycle.many_near`, `ZeroSpacing.Cycle.million_near`, `ZeroSpacing.narrow_cycle`, `ZeroSpacing.narrow_of_bad`, `ZeroSpacing.of_narrow_adjusted`, `ZeroSpacing.of_narrow`, `ZeroSpacing.Cycle.time_rare`, `ZeroSpacing.Cycle.count_rare`, `ZeroSpacing.Cycle.fifty`, `ZeroSpacing.restricted_lower`, `ZeroSpacing.Cycle.rare_lower`, `ZeroSpacing.Cycle.no_rare`, `ZeroSpacing.joint_obstruction`, `ZeroSpacing.of_rare`, `ZeroSpacing.of_fifty`, `ZeroSpacing.slope_link`, `ZeroSpacing.Cycle.neighbors_coprime`, `ZeroSpacing.Cycle.link_determinant`, `ZeroSpacing.Cycle.linked_high`, `ZeroSpacing.chord_link`, `ZeroSpacing.Cycle.chord_bound`, `ZeroSpacing.denom_eq`, `ZeroSpacing.g_positive`, `ZeroSpacing.denom_strict`, `ZeroSpacing.Cycle.reset_weight`, `ZeroSpacing.Cycle.start_coordinates`, `ZeroSpacing.Cycle.post_eq`, `ZeroSpacing.Cycle.pre_eq`, `ZeroSpacing.Cycle.candidate_pre`, `ZeroSpacing.Cycle.candidate_post`, `ZeroSpacing.Cycle.previous_candidate`, `ZeroSpacing.Cycle.gap_equations`, `ZeroSpacing.Cycle.neighbor_equations`, `ZeroSpacing.Cycle.first_ratio`, `ZeroSpacing.Cycle.high_det`, `ZeroSpacing.denom_clean`, `ZeroSpacing.height_clean`, `ZeroSpacing.height_before_clean`, `ZeroSpacing.pre_coprime`, `ZeroSpacing.height_factor`, `ZeroSpacing.det_common`, `ZeroSpacing.common_ten`, `ZeroSpacing.Cycle.neighbor_product`, `ZeroSpacing.Cycle.neighbor_factors`, `ZeroSpacing.Cycle.height_before_reduced`, `ZeroSpacing.Cycle.det_heights`, `ZeroSpacing.numerator_div`, `ZeroSpacing.time_div`, `ZeroSpacing.Cycle.det_time`, `ZeroSpacing.Cycle.det_ten`, `ZeroSpacing.span_pos`, `ZeroSpacing.span_reset`, `ZeroSpacing.span_idle`, `ZeroSpacing.span_accum`, `ZeroSpacing.span_sum`, `ZeroSpacing.Cycle.selected_det`, `ZeroSpacing.Cycle.spanDen_pos`, `ZeroSpacing.Cycle.span_product`, `ZeroSpacing.Cycle.span_product_strict`, `ZeroSpacing.Cycle.rare_of_split`, `ZeroSpacing.of_split_bound`, `ZeroSpacing.Cycle.previous_value`, `ZeroSpacing.Cycle.final_post`, `ZeroSpacing.Cycle.cross_exists`, `ZeroSpacing.Cycle.crossing_data`, `ZeroSpacing.Cycle.wait_minFac`, `ZeroSpacing.Cycle.prime_or_small`, `ZeroSpacing.Cycle.crossing_run`, `ZeroSpacing.denom_mod_two`, `ZeroSpacing.Cycle.half_cross`, `ZeroSpacing.Cycle.half_cases`, `ZeroSpacing.Cycle.height_wait`, `ZeroSpacing.Cycle.half_thirds`, `ZeroSpacing.Cycle.half_direct`, `ZeroSpacing.size_X`, `ZeroSpacing.size_value`, `ZeroSpacing.size_clean`, `ZeroSpacing.size_time`, `ZeroSpacing.Cycle.mirror_left`, `ZeroSpacing.Cycle.mirror_right`, `ZeroSpacing.Cycle.mirror_pair`, `ZeroSpacing.Cycle.mirror_immediate`, `ZeroSpacing.value_parity`, `ZeroSpacing.center_mod`, `ZeroSpacing.mirror_common`, `ZeroSpacing.Cycle.prev_drift`, `ZeroSpacing.Cycle.balanced_common`, `ZeroSpacing.Cycle.balanced_fork`, `ZeroSpacing.AtLimit.time`, `ZeroSpacing.AtLimit.abscissa`, `ZeroSpacing.AtLimit.size_prime`, `ZeroSpacing.AtLimit.clean`, `ZeroSpacing.AtLimit.shifted_value`, `ZeroSpacing.AtLimit.size_denom`, `ZeroSpacing.AtLimit.factor`, `ZeroSpacing.AtLimit.large`, `ZeroSpacing.AtLimit.equal_factor`, `ZeroSpacing.AtLimit.step_two`, `ZeroSpacing.AtLimit.five`, `ZeroSpacing.Word.round_sum`, `ZeroSpacing.Word.round_exact`, `ZeroSpacing.Word.slope_sum`, `ZeroSpacing.Word.grid_cost`, `ZeroSpacing.Word.between`, `ZeroSpacing.Word.distance_cap`, `ZeroSpacing.Word.grid_spacing`, `ZeroSpacing.Word.GridCover.restrict`, `ZeroSpacing.Word.GridCover.min_letter`, `ZeroSpacing.Word.GridCover.tail_free`, `ZeroSpacing.Word.GridCover.short_word`, `ZeroSpacing.Word.GridCover.length_bound`, `ZeroSpacing.Word.grid_bin`, `ZeroSpacing.Word.grid_dirichlet`, `ZeroSpacing.Word.size_grid`, `ZeroSpacing.nonOne_large`, `ZeroSpacing.nonOne_nine`, `ZeroSpacing.Cycle.residue_step`, `ZeroSpacing.Cycle.third_cost`, `ZeroSpacing.Cycle.interval_residues`, `ZeroSpacing.Cycle.residue_run`, `ZeroSpacing.Cycle.third_pow`, `ZeroSpacing.Cycle.third_card`, `ZeroSpacing.Profile.scale_pos`, `ZeroSpacing.Profile.scale_next`, `ZeroSpacing.Profile.price_drop`, `ZeroSpacing.Profile.price_anti`, `ZeroSpacing.Profile.cap_pos`, `ZeroSpacing.Profile.ceiling_start`, `ZeroSpacing.Profile.ceiling_next`, `ZeroSpacing.Profile.ceiling_end`, `ZeroSpacing.Profile.deposit_step`, `ZeroSpacing.Profile.deposit_end`, `ZeroSpacing.Profile.deposit_le`, `ZeroSpacing.Profile.scaled_sum`, `ZeroSpacing.Profile.first_rank`, `ZeroSpacing.Profile.append_rank`, `ZeroSpacing.Profile.rank_sum`, `ZeroSpacing.Profile.rank_dues`, `ZeroSpacing.Profile.rank_arith`, `ZeroSpacing.Profile.rank_initial`, `ZeroSpacing.Profile.rank_pair`, `ZeroSpacing.Profile.core_bound`, `ZeroSpacing.Profile.eligible_scaled`, `ZeroSpacing.Profile.low_label`, `ZeroSpacing.Profile.label_exists`, `ZeroSpacing.Profile.large_sum`, `ZeroSpacing.Profile.tail_step`, `ZeroSpacing.Profile.tail_scale`, `ZeroSpacing.Profile.tail_card`, `ZeroSpacing.Profile.small_sum`, `ZeroSpacing.Profile.impossible`, `ZeroSpacing.Cycle.weighted_count`, `ZeroSpacing.Cycle.profile_number`, `ZeroSpacing.Cycle.profile_heavy`, `ZeroSpacing.Cycle.profile_width`, `ZeroSpacing.Cycle.jumps429`, `ZeroSpacing.Cycle.above418`, `ZeroSpacing.Cycle.above335`, `ZeroSpacing.Cycle.incomparable364`, `ZeroSpacing.giant_subset`, `ZeroSpacing.giant_count`, `ZeroSpacing.event_interval`, `ZeroSpacing.waits_full`, `ZeroSpacing.kept_complement`, `ZeroSpacing.giant_kept`, `ZeroSpacing.Cycle.many_units_scale`, `ZeroSpacing.Cycle.wait_product`, `ZeroSpacing.Cycle.wait_scaled`, `ZeroSpacing.Cycle.time_feedback`, `ZeroSpacing.Cycle.expense_feedback`, `ZeroSpacing.Cycle.feedback`, `ZeroSpacing.Cycle.jumps467`, `ZeroSpacing.fast_decr`, `ZeroSpacing.fastTotal_step`, `ZeroSpacing.exponent_one`, `ZeroSpacing.exponent_step`, `ZeroSpacing.Cycle.fast_subprod`, `ZeroSpacing.Cycle.fast_total_prod`, `ZeroSpacing.cubic_step`, `ZeroSpacing.cubic_mono`, `ZeroSpacing.Cycle.fast_square`, `ZeroSpacing.Cycle.fast_cubic`, `ZeroSpacing.Cycle.exponent_lower`, `ZeroSpacing.strongGap_pos`, `ZeroSpacing.Cycle.strong_le`, `ZeroSpacing.Cycle.strong_product`, `ZeroSpacing.cubic_enough`, `ZeroSpacing.strong_multiplier`, `ZeroSpacing.Cycle.strong_split`, `ZeroSpacing.Cycle.no_strong`, `ZeroSpacing.diagonal_any`, `ZeroSpacing.pack_many`, `ZeroSpacing.span_gcd`, `ZeroSpacing.period_limit`, `ZeroSpacing.span_power`, `ZeroSpacing.span_bound`, `ZeroSpacing.above_kept`, `ZeroSpacing.short_power_check`, `ZeroSpacing.short_support_math`, `ZeroSpacing.Cycle.support33`, `ZeroSpacing.occurrences_span`, `ZeroSpacing.count_by_span`, `ZeroSpacing.exponent_cover`, `ZeroSpacing.span_size`, `ZeroSpacing.count_pow_span`, `ZeroSpacing.Cycle.span_drop`, `ZeroSpacing.span_remove`, `ZeroSpacing.Cycle.span_ceiling`, `ZeroSpacing.Cycle.prime_recurrence`, `ZeroSpacing.regular_power`, `ZeroSpacing.base_small`, `ZeroSpacing.digit_order`, `ZeroSpacing.digit_dvd`, `ZeroSpacing.vector_card`, `ZeroSpacing.digit_large_count`, `ZeroSpacing.same_factors`, `ZeroSpacing.size_kinds`, `ZeroSpacing.common_span`, `ZeroSpacing.weighted_span`, `ZeroSpacing.small_size_span`, `ZeroSpacing.digit_counts`, `ZeroSpacing.Cycle.wait_root`, `ZeroSpacing.Cycle.span_wait`, `ZeroSpacing.Cycle.time_by_span`, `ZeroSpacing.Cycle.digit_drop`, `ZeroSpacing.span_factor_pos`, `ZeroSpacing.span_main_term`, `ZeroSpacing.no_root`, `ZeroSpacing.choose_cap`, `ZeroSpacing.Cycle.exponent_limit`, `ZeroSpacing.Cycle.support_span`, `ZeroSpacing.Word.first_odd`, `ZeroSpacing.Word.congruent_two`, `ZeroSpacing.Word.clock_three`, `ZeroSpacing.Word.skip_gap`, `ZeroSpacing.Word.small_dvd`, `ZeroSpacing.Word.clock_next`, `ZeroSpacing.Word.one_side`, `ZeroSpacing.Word.no_seven`, `ZeroSpacing.Word.six`, `ZeroSpacing.Word.erase_middle`, `ZeroSpacing.Word.small_alphabet`, `ZeroSpacing.Word.two_comparable`, `ZeroSpacing.Cycle.two_primes`, `ZeroSpacing.Trio.Frame.power_info`, `ZeroSpacing.Trio.Frame.limited_dvd`, `ZeroSpacing.Trio.Frame.mass_info`, `ZeroSpacing.Trio.Frame.low_bound`, `ZeroSpacing.Trio.Frame.other`, `ZeroSpacing.Trio.Frame.code_count`, `ZeroSpacing.Trio.Frame.separation`, `ZeroSpacing.Trio.distance_cat`, `ZeroSpacing.Trio.timely_after`, `ZeroSpacing.Trio.Frame.stamp_length`, `ZeroSpacing.Trio.enough_part`, `ZeroSpacing.Trio.timely_part`, `ZeroSpacing.Trio.first_cut`, `ZeroSpacing.Trio.near_cut`, `ZeroSpacing.Trio.no_r`, `ZeroSpacing.Trio.Frame.find_r`, `ZeroSpacing.Trio.nearby`, `ZeroSpacing.Trio.Frame.pure`, `ZeroSpacing.Trio.Frame.small_step`, `ZeroSpacing.Trio.Frame.offset`, `ZeroSpacing.Trio.Frame.large_letter`, `ZeroSpacing.Trio.incoming`, `ZeroSpacing.Trio.Frame.mark`, `ZeroSpacing.Trio.Frame.fourteen`, `ZeroSpacing.Trio.Frame.rule`, `ZeroSpacing.Trio.Frame.capped`, `ZeroSpacing.Trio.Frame.high_near`, `ZeroSpacing.Trio.Frame.large_aux`, `ZeroSpacing.Trio.Frame.large_unique`, `ZeroSpacing.Trio.Frame.high_center`, `ZeroSpacing.Trio.unsnoc`, `ZeroSpacing.Trio.Frame.center`, `ZeroSpacing.Trio.centerOk.after`, `ZeroSpacing.Trio.Frame.recurrence`, `ZeroSpacing.Trio.Frame.center_length`, `ZeroSpacing.Trio.Frame.within_length`, `ZeroSpacing.Trio.Frame.within_runs`, `ZeroSpacing.Trio.removed_count`, `ZeroSpacing.Trio.removed_size`, `ZeroSpacing.Trio.remain`, `ZeroSpacing.Trio.three_runs`, `ZeroSpacing.small_period`, `ZeroSpacing.digit_dvd_part`, `ZeroSpacing.order_outside`, `ZeroSpacing.fewer_count`, `ZeroSpacing.uses_bases`, `ZeroSpacing.Cycle.omit_large`, `ZeroSpacing.Cycle.fewer_nonfirst`, `ZeroSpacing.cutoff_nine`, `ZeroSpacing.cost_nine`, `ZeroSpacing.Cycle.few_failure`, `ZeroSpacing.Cycle.root112`, `ZeroSpacing.Cycle.support_four`, `ZeroSpacing.Cycle.all_bases`, `ZeroSpacing.Cycle.support_three`, `ZeroSpacing.Cycle.three_small`, `ZeroSpacing.soft_bernoulli`, `ZeroSpacing.soft_double`, `ZeroSpacing.soft_min`, `ZeroSpacing.softLimit.mass`, `ZeroSpacing.softLimit.weight`, `ZeroSpacing.capped_below`, `ZeroSpacing.layer_cost`, `ZeroSpacing.softLimit.layers`, `ZeroSpacing.Cycle.soft_time`, `ZeroSpacing.Cycle.soft_expense`, `ZeroSpacing.sqTotal_step`, `ZeroSpacing.sqTotal_mono`, `ZeroSpacing.layer_sum_bound`, `ZeroSpacing.soft_size_math`, `ZeroSpacing.Cycle.soft_impossible`, `ZeroSpacing.soft_exists`, `ZeroSpacing.softIndex_bound`, `ZeroSpacing.softBits_bound`, `ZeroSpacing.softExp_bound`, `ZeroSpacing.scale_cap`, `ZeroSpacing.scale_root`, `ZeroSpacing.Cycle.no_soft`, `ZeroSpacing.of_soft`, `ZeroSpacing.size_kinds_all`, `ZeroSpacing.Cycle.tail_three`, `ZeroSpacing.trio_cubic`, `ZeroSpacing.trio_expense`, `ZeroSpacing.Cycle.three_drift`, `ZeroSpacing.tenth_pow`, `ZeroSpacing.tenth_root`, `ZeroSpacing.tenth_control`, `ZeroSpacing.tenth_far`, `ZeroSpacing.Cycle.speed_support`, `ZeroSpacing.Cycle.three_counts`, `ZeroSpacing.Cycle.three_huge`, `ZeroSpacing.Cycle.rate_dvd`, `ZeroSpacing.Cycle.rate_move`, `ZeroSpacing.Cycle.rate_start`, `ZeroSpacing.Cycle.rate_run`, `ZeroSpacing.rate_small`, `ZeroSpacing.rate_pair_order`, `ZeroSpacing.rate_shape`, `ZeroSpacing.rate_pair_arith`, `ZeroSpacing.Cycle.first_bend`, `ZeroSpacing.prime_cube_word`, `ZeroSpacing.Cycle.rate_three`, `ZeroSpacing.form_det`, `ZeroSpacing.Cycle.rate_factor`, `ZeroSpacing.Cycle.rate_turn`, `ZeroSpacing.Cycle.rate_post`, `ZeroSpacing.Cycle.rate_pre`, `ZeroSpacing.Cycle.rate_return`, `ZeroSpacing.Cycle.rate_return_prime`, `ZeroSpacing.tight_obstruction`, `ZeroSpacing.of_strong`, `ZeroSpacing.of_tight`, `ZeroSpacing.Cycle.rate_quotient`, `ZeroSpacing.candidate_clean`, `ZeroSpacing.detect_right`, `ZeroSpacing.windowBound.forbid`, `ZeroSpacing.Cycle.rate_identity`, `ZeroSpacing.Cycle.detect_left`, `ZeroSpacing.Cycle.detect_value`, `ZeroSpacing.Cycle.detect_coprime`, `ZeroSpacing.rate_plus`, `ZeroSpacing.divisor_linear`, `ZeroSpacing.Cycle.detect_wait`, `ZeroSpacing.Cycle.detect_least`, `ZeroSpacing.Cycle.previous_clean`, `ZeroSpacing.Cycle.detect_factor`, `ZeroSpacing.Cycle.detect_extra`, `ZeroSpacing.rate_odd_divisor`, `ZeroSpacing.Cycle.detect_prime`, `ZeroSpacing.Cycle.detect_square`, `ZeroSpacing.Cycle.natural_min`, `ZeroSpacing.factor_scale`, `ZeroSpacing.Cycle.comp_scale`, `ZeroSpacing.Word.stride_dvd`, `ZeroSpacing.Word.stride_between`, `ZeroSpacing.Word.stride_first`, `ZeroSpacing.Word.stride_count`, `ZeroSpacing.Word.stride_sum`, `ZeroSpacing.Word.stride_charge`, `ZeroSpacing.Word.stride_mass`, `ZeroSpacing.Word.stride_max`, `ZeroSpacing.Word.stride_len`, `ZeroSpacing.Word.can_pay`, `ZeroSpacing.Word.gap_pay`, `ZeroSpacing.Word.gap_chain`, `ZeroSpacing.Word.barrier`, `ZeroSpacing.Word.barrier_lcm`, `ZeroSpacing.Word.barrier_reduced`, `ZeroSpacing.Word.segment_word`, `ZeroSpacing.Word.letter_info`, `ZeroSpacing.Word.only_one`, `ZeroSpacing.Word.omit_smallest`, `ZeroSpacing.Word.omit_prime`, `ZeroSpacing.Word.two_small`, `ZeroSpacing.Word.omit_two`, `ZeroSpacing.Word.pair_distance`, `ZeroSpacing.Word.single_eleven`, `ZeroSpacing.Word.three_distance`, `ZeroSpacing.Word.three_bound`, `ZeroSpacing.Word.three_blocked`, `ZeroSpacing.Word.three_front`, `ZeroSpacing.Word.jump_residues`, `ZeroSpacing.Word.safe_jump`, `ZeroSpacing.Word.safe_residue`, `ZeroSpacing.Word.safe_pay`, `ZeroSpacing.Word.safe_continue`, `ZeroSpacing.Word.barrier_eleven`, `ZeroSpacing.Word.pair_unique`, `ZeroSpacing.Word.single_choice`, `ZeroSpacing.Word.pair_choice`, `ZeroSpacing.Word.pair_bound`, `ZeroSpacing.Word.forbidden_count`, `ZeroSpacing.Word.forbidden_of_eq`, `ZeroSpacing.Word.pair_forbidden`, `ZeroSpacing.Word.skip_holes`, `ZeroSpacing.Word.BarrierPlan.choose`, `ZeroSpacing.Word.BarrierPlan.pay`, `ZeroSpacing.Word.plan_front`, `ZeroSpacing.Word.BarrierPlan.chain`, `ZeroSpacing.Word.BarrierPlan.bound`, `ZeroSpacing.Word.pair_plan`, `ZeroSpacing.Word.prime_lcm`, `ZeroSpacing.Word.lcm_pair`, `ZeroSpacing.Word.pair_13`, `ZeroSpacing.Word.pair_13_easy`, `ZeroSpacing.Word.letter_shape`, `ZeroSpacing.Word.odd_difference`, `ZeroSpacing.Word.tiny_with_three`, `ZeroSpacing.Word.small_head`, `ZeroSpacing.Word.prime_barrier`, `ZeroSpacing.Records.displacement`, `ZeroSpacing.rate_one_even`, `ZeroSpacing.Cycle.one_prime_word`, `ZeroSpacing.Cycle.one_drift`, `ZeroSpacing.Cycle.budget_drift`, `ZeroSpacing.Cycle.outside_one`, `ZeroSpacing.prime_tiny10`, `ZeroSpacing.loss_cancel`, `ZeroSpacing.loss_six`, `ZeroSpacing.loss_table`, `ZeroSpacing.loss_classify`, `ZeroSpacing.loss_mod`, `ZeroSpacing.Cycle.loss_valid`, `ZeroSpacing.Cycle.loss_move`, `ZeroSpacing.Cycle.loss_reset`, `ZeroSpacing.Cycle.loss_double`, `ZeroSpacing.Cycle.loss_triple`, `ZeroSpacing.Nearest.indices`, `ZeroSpacing.Nearest.times`, `ZeroSpacing.Nearest.intermediate`, `ZeroSpacing.Nearest.aligned`, `ZeroSpacing.Nearest.change_loss`, `ZeroSpacing.Nearest.clean_pair`, `ZeroSpacing.Nearest.mod_last`, `ZeroSpacing.Nearest.mod_middle`, `ZeroSpacing.Nearest.outer_cap`, `ZeroSpacing.Nearest.straight`, `ZeroSpacing.Nearest.straight_post`, `ZeroSpacing.divided_height`, `ZeroSpacing.Nearest.straight_height`, `ZeroSpacing.Nearest.equal_shortfall`, `ZeroSpacing.short_add`, `ZeroSpacing.Cycle.shift_def`, `ZeroSpacing.Cycle.shift_scale`, `ZeroSpacing.Cycle.shift_step`, `ZeroSpacing.Cycle.shift_divisor`, `ZeroSpacing.Cycle.short_size`, `ZeroSpacing.Cycle.reset_clean`, `ZeroSpacing.Cycle.below_reset`, `ZeroSpacing.Cycle.level_three`, `ZeroSpacing.Cycle.past_shift`, `ZeroSpacing.Cycle.lifting_start`, `ZeroSpacing.Cycle.lifting_more`, `ZeroSpacing.Cycle.lift_known`, `ZeroSpacing.Cycle.lift_back`, `ZeroSpacing.six_congr`, `ZeroSpacing.Cycle.lift_six`, `ZeroSpacing.Density.pairs_card`, `ZeroSpacing.Density.pair_product`, `ZeroSpacing.Density.own_power`, `ZeroSpacing.Density.single_power`, `ZeroSpacing.Density.cover`, `ZeroSpacing.Density.mass_cons`, `ZeroSpacing.Density.bill_cons`, `ZeroSpacing.Density.charge_future`, `ZeroSpacing.Density.charge_span`, `ZeroSpacing.Density.billed`, `ZeroSpacing.Density.mass_span`, `ZeroSpacing.Density.Frame.power_info`, `ZeroSpacing.Density.Frame.other`, `ZeroSpacing.Density.Frame.regular_count`, `ZeroSpacing.Density.Frame.code_count`, `ZeroSpacing.Density.Frame.code_info`, `ZeroSpacing.Density.Frame.separation`, `ZeroSpacing.Density.Frame.stamp_length`, `ZeroSpacing.Density.Frame.find_r`, `ZeroSpacing.Density.Frame.pure`, `ZeroSpacing.Density.Frame.small_step`, `ZeroSpacing.Density.Frame.offset`, `ZeroSpacing.Density.Frame.large_letter`, `ZeroSpacing.Density.Frame.pure_big`, `ZeroSpacing.Density.Frame.mark`, `ZeroSpacing.Density.Frame.fourteen`, `ZeroSpacing.Density.Frame.rule`, `ZeroSpacing.Density.Frame.enough_distance`, `ZeroSpacing.Density.mass_cut`, `ZeroSpacing.Density.distance_min`, `ZeroSpacing.Density.Frame.block_mass`, `ZeroSpacing.Density.Frame.blocks`, `ZeroSpacing.Density.Frame.sparse`, `ZeroSpacing.Cycle.prefix_clock`, `ZeroSpacing.Cycle.three_max`, `ZeroSpacing.dense_far`, `ZeroSpacing.Cycle.three_many`, `ZeroSpacing.Cycle.three_long`, `ZeroSpacing.Word.marked_head`, `ZeroSpacing.Word.mark_gap`, `ZeroSpacing.Word.step_even`, `ZeroSpacing.Word.from_anchor`, `ZeroSpacing.Word.mark_sum`, `ZeroSpacing.Word.lower_charge`, `ZeroSpacing.Word.mark_charge`, `ZeroSpacing.Word.mark_single`, `ZeroSpacing.Word.load_pos`, `ZeroSpacing.Word.register_cons`, `ZeroSpacing.Word.paid_cons`, `ZeroSpacing.Word.offers.tail`, `ZeroSpacing.Word.paid_distance`, `ZeroSpacing.Word.registered`, `ZeroSpacing.Word.register_upper`, `ZeroSpacing.Word.paid_upper`, `ZeroSpacing.Word.edge_scaling`, `ZeroSpacing.Word.edge_distance`, `ZeroSpacing.Word.edge_count`, `ZeroSpacing.Word.edge_length`, `ZeroSpacing.Word.even_size`, `ZeroSpacing.Word.twice_odd`, `ZeroSpacing.Word.gap_exact`, `ZeroSpacing.Word.gap_shift`, `ZeroSpacing.Word.crossed_impossible`, `ZeroSpacing.Word.one_shape`, `ZeroSpacing.Word.peak_forms`, `ZeroSpacing.Word.same_gap`, `ZeroSpacing.Word.no_three_peaks`, `ZeroSpacing.Word.peak_twice`, `ZeroSpacing.Word.three_length`, `ZeroSpacing.Word.via_windows`, `ZeroSpacing.Word.four_length`, `ZeroSpacing.Word.gap_displacement`, `ZeroSpacing.Word.gap_offsets`, `ZeroSpacing.Word.take_min`, `ZeroSpacing.Word.force_min`, `ZeroSpacing.Word.next_cap`, `ZeroSpacing.Word.five_floor`, `ZeroSpacing.Word.five_shift`, `ZeroSpacing.Word.five_length`, `ZeroSpacing.Cycle.sizes_product`, `ZeroSpacing.Cycle.six_sizes`, `ZeroSpacing.Word.spot_space`, `ZeroSpacing.Word.visits_scale`, `ZeroSpacing.Word.credit20_ge`, `ZeroSpacing.Word.budget20_eq`, `ZeroSpacing.Word.budget20_split`, `ZeroSpacing.Word.payment20`, `ZeroSpacing.Word.efficient_budget20`, `ZeroSpacing.Word.cover20`, `ZeroSpacing.Word.total20`, `ZeroSpacing.Word.tight20`, `ZeroSpacing.Word.max_once`, `ZeroSpacing.Word.top_multiplicity`, `ZeroSpacing.Word.light_cut`, `ZeroSpacing.Word.short_omit`, `ZeroSpacing.Word.ladder_length`, `ZeroSpacing.Word.short_by_count`, `ZeroSpacing.Word.peel_grid`, `ZeroSpacing.Word.six_floor`, `ZeroSpacing.Word.six_product`, `ZeroSpacing.Word.five_parity`, `ZeroSpacing.Word.six_span`, `ZeroSpacing.Cycle.word_total`, `ZeroSpacing.Cycle.large_displacement`, `ZeroSpacing.Cycle.seven_sizes`, `ZeroSpacing.Word.letters_cost`, `ZeroSpacing.Word.low_mod`, `ZeroSpacing.Word.small_twice`, `ZeroSpacing.Word.modulus_length`, `ZeroSpacing.Word.modulus_dichotomy`, `ZeroSpacing.Word.start_part`, `ZeroSpacing.Word.grow_part`, `ZeroSpacing.Word.plus_two_pow`, `ZeroSpacing.Word.guard_high`, `ZeroSpacing.Word.wide_high`, `ZeroSpacing.Word.guard_below`, `ZeroSpacing.Word.wide_below`, `ZeroSpacing.Word.guard_one`, `ZeroSpacing.Word.guard_two`, `ZeroSpacing.Word.wide_three`, `ZeroSpacing.Word.wide_four`, `ZeroSpacing.Word.stock_scale`, `ZeroSpacing.Word.scale_lower`, `ZeroSpacing.Word.five_part`, `ZeroSpacing.Word.boundedPart.product`, `ZeroSpacing.Word.span_dichotomy`, `ZeroSpacing.Cycle.square_clock`, `ZeroSpacing.Cycle.size_ceiling`, `ZeroSpacing.Fine.eligible.high`, `ZeroSpacing.Cycle.third_unique`, `ZeroSpacing.Cycle.third_forced`, `ZeroSpacing.Plateau.cap_pos`, `ZeroSpacing.Plateau.ceiling_at_cut`, `ZeroSpacing.Plateau.ceiling_next`, `ZeroSpacing.Plateau.ceiling_end`, `ZeroSpacing.Plateau.deposit_le`, `ZeroSpacing.Plateau.below_cut`, `ZeroSpacing.Plateau.scaled_sum`, `ZeroSpacing.Plateau.rank_dues`, `ZeroSpacing.Plateau.rank_arith`, `ZeroSpacing.Plateau.rank_initial`, `ZeroSpacing.Plateau.rank_pair`, `ZeroSpacing.Plateau.few_early`, `ZeroSpacing.Plateau.core_bound`, `ZeroSpacing.Plateau.low_label`, `ZeroSpacing.Plateau.large_sum`, `ZeroSpacing.Plateau.tail_step`, `ZeroSpacing.Plateau.tail_scale`, `ZeroSpacing.Plateau.tail_card`, `ZeroSpacing.Plateau.small_sum`, `ZeroSpacing.Plateau.impossible`, `ZeroSpacing.Cycle.weighted_sharp`, `ZeroSpacing.Cycle.sharp_number`, `ZeroSpacing.Cycle.sharp_heavy`, `ZeroSpacing.Cycle.sharp_width`, `ZeroSpacing.Cycle.feedback_sharp`, `ZeroSpacing.high_bound`, `ZeroSpacing.high_kept`, `ZeroSpacing.Cycle.dual_wait`, `ZeroSpacing.Cycle.dual_clock`, `ZeroSpacing.Cycle.dual_step`, `ZeroSpacing.Cycle.jumps533`, `ZeroSpacing.Cycle.next_square`, `ZeroSpacing.Cycle.fast_kept`, `ZeroSpacing.Cycle.fast_expense`, `ZeroSpacing.Cycle.fast_cost`, `ZeroSpacing.Cycle.fast_card_sharp`, `ZeroSpacing.Cycle.fast_to_high`, `ZeroSpacing.Cycle.sixtyfour60`, `ZeroSpacing.Cycle.sixtyfour28`, `ZeroSpacing.Cycle.ratios372`, `ZeroSpacing.swift_multiplier`, `ZeroSpacing.Cycle.swift_split`, `ZeroSpacing.Cycle.no_swift`, `ZeroSpacing.Cycle.root_thirty`, `ZeroSpacing.Cycle.eight_mass`, `ZeroSpacing.trim_mass`, `ZeroSpacing.trim_lower`, `ZeroSpacing.trunc_few`, `ZeroSpacing.truncScale_pos`, `ZeroSpacing.Cycle.no_truncLimit`, `ZeroSpacing.Cycle.no_trunc`, `ZeroSpacing.cap_card`, `ZeroSpacing.Cycle.cap_info`, `ZeroSpacing.Cycle.cap_quadratic`, `ZeroSpacing.Cycle.cap_sharp`, `ZeroSpacing.Cycle.cap_number`, `ZeroSpacing.Cycle.cap480`, `ZeroSpacing.Cycle.cap406`, `ZeroSpacing.Cycle.cap380`, `ZeroSpacing.constrained_obstruction`, `ZeroSpacing.of_swift`, `ZeroSpacing.of_constrained`, `ZeroSpacing.Cycle.first_above`, `ZeroSpacing.Cycle.small_before`, `ZeroSpacing.inc_eq`, `ZeroSpacing.hQuot_eq`, `ZeroSpacing.inc_pos`, `ZeroSpacing.Cycle.hQuot_pos`, `ZeroSpacing.Cycle.hQuot_denom`, `ZeroSpacing.Cycle.slack_eq`, `ZeroSpacing.Cycle.gap_slack`, `ZeroSpacing.Cycle.hQuot_step`, `ZeroSpacing.Cycle.det_hQuot`, `ZeroSpacing.Cycle.det_slack`, `ZeroSpacing.Passage.eliminate`, `ZeroSpacing.Passage.coarse`, `ZeroSpacing.Passage.estimate`, `ZeroSpacing.Passage.clock_sign`, `ZeroSpacing.Cycle.third_order`, `ZeroSpacing.Cycle.turn_congruence`, `ZeroSpacing.Cycle.turn_bound`, `ZeroSpacing.Cycle.neighbor_slack`, `ZeroSpacing.Cycle.neighbor_sign`, `ZeroSpacing.Passage.term_bound`, `ZeroSpacing.Passage.tail_bound`, `ZeroSpacing.Passage.factor_bound`, `ZeroSpacing.Cycle.turn_diff`, `ZeroSpacing.Cycle.turn_scaled`, `ZeroSpacing.Cycle.turn_cubic`, `ZeroSpacing.Cycle.forced_balance`, `ZeroSpacing.Cycle.neighbor_increase`, `ZeroSpacing.Passage.deficit_formula`, `ZeroSpacing.Passage.deficit_sum`, `ZeroSpacing.Passage.solve`, `ZeroSpacing.Cycle.hQuot_coprime`, `ZeroSpacing.Cycle.det_hgcd`, `ZeroSpacing.Cycle.balance_formula`, `ZeroSpacing.fraction_content`, `ZeroSpacing.Cycle.balance_content`, `ZeroSpacing.Cycle.balance_cap`, `ZeroSpacing.Cycle.double_balance`, `ZeroSpacing.eventMass_sum`, `ZeroSpacing.eventMass_mono`, `ZeroSpacing.eventMass_next`, `ZeroSpacing.eventMass_nil`, `ZeroSpacing.Cycle.mass_identity`, `ZeroSpacing.Cycle.mass_half`, `ZeroSpacing.Cycle.early_exists`, `ZeroSpacing.Cycle.event_time`, `ZeroSpacing.Cycle.event_height`, `ZeroSpacing.Cycle.event_height_kept`, `ZeroSpacing.Cycle.early_low`, `ZeroSpacing.Cycle.early_omit`, `ZeroSpacing.Cycle.early_ranges`, `ZeroSpacing.Cycle.early_quotient`, `ZeroSpacing.Cycle.prefix_inside`, `ZeroSpacing.Cycle.prefix_inner`, `ZeroSpacing.top_flexible`, `ZeroSpacing.Cycle.prefix_square`, `ZeroSpacing.Cycle.early_square`, `ZeroSpacing.Cycle.early_number`, `ZeroSpacing.Cycle.event_duration`, `ZeroSpacing.Cycle.early_large`, `ZeroSpacing.Cycle.early147`, `ZeroSpacing.Cycle.early139`, `ZeroSpacing.Cycle.early111`, `ZeroSpacing.Cycle.early86`, `ZeroSpacing.Cycle.toInside`, `ZeroSpacing.nested_events`, `ZeroSpacing.nested_prev`, `ZeroSpacing.Inside.wait_minFac`, `ZeroSpacing.Inside.shift_single`, `ZeroSpacing.Inside.shift_candidate`, `ZeroSpacing.Inside.neighbors_coprime`, `ZeroSpacing.Inside.two_primes`, `ZeroSpacing.Inside.full_record`, `ZeroSpacing.Inside.word_between`, `ZeroSpacing.Inside.previous_candidate`, `ZeroSpacing.Nearest.interval`, `ZeroSpacing.Cycle.three_duration`, `ZeroSpacing.inside_trio`, `ZeroSpacing.as_trio`, `ZeroSpacing.TrioCycle.few`, `ZeroSpacing.TrioCycle.max_lt`, `ZeroSpacing.TrioCycle.duration`, `ZeroSpacing.TrioCycle.primes`, `ZeroSpacing.TrioCycle.letter`, `ZeroSpacing.TrioCycle.least`, `ZeroSpacing.TrioCycle.short_wait`, `ZeroSpacing.Inside.prev_time`, `ZeroSpacing.TrioCycle.away`, `ZeroSpacing.TrioCycle.away_span`, `ZeroSpacing.Cycle.prev_time`, `ZeroSpacing.slot_separation`, `ZeroSpacing.Inside.first_from`, `ZeroSpacing.TrioCycle.forced`, `ZeroSpacing.TrioCycle.interior`, `ZeroSpacing.TrioCycle.interior_span`, `ZeroSpacing.Cycle.first_from`, `ZeroSpacing.Inside.return_drift`, `ZeroSpacing.X_add_multiple`, `ZeroSpacing.TrioCycle.obstruction`, `ZeroSpacing.Cycle.return_drift`, `ZeroSpacing.unique_barred`, `ZeroSpacing.barred_card`, `ZeroSpacing.no_square`, `ZeroSpacing.aligned_power`, `ZeroSpacing.aligned_clear`, `ZeroSpacing.X_root`, `ZeroSpacing.aligned_options`, `ZeroSpacing.aligned_pair`, `ZeroSpacing.TrioCycle.order`, `ZeroSpacing.TrioCycle.coprimes`, `ZeroSpacing.TrioCycle.slot_divisor`, `ZeroSpacing.TrioCycle.against_pair`, `ZeroSpacing.higher_dvd`, `ZeroSpacing.higher_gt`, `ZeroSpacing.higher_le`, `ZeroSpacing.TrioCycle.ratio_small`, `ZeroSpacing.peg_count`, `ZeroSpacing.peg_of_dvd`, `ZeroSpacing.slot_diff`, `ZeroSpacing.exact_offset`, `ZeroSpacing.unique_shadow`, `ZeroSpacing.shadow_count`, `ZeroSpacing.TrioCycle.previous_peg`, `ZeroSpacing.TrioCycle.peg_position`, `ZeroSpacing.TrioCycle.pick`, `ZeroSpacing.TrioCycle.choose_wide`, `ZeroSpacing.TrioCycle.choose_slot`, `ZeroSpacing.TrioCycle.fill`, `ZeroSpacing.TrioCycle.wide_word`, `ZeroSpacing.TrioCycle.reduced`, `ZeroSpacing.no_product`, `ZeroSpacing.TrioCycle.distinct_free`, `ZeroSpacing.TrioCycle.ratio_large`, `ZeroSpacing.TrioCycle.ratio`, `ZeroSpacing.TrioCycle.baseline`, `ZeroSpacing.TrioCycle.least_small`, `ZeroSpacing.Stripe.Center.flip`, `ZeroSpacing.Stripe.small_multiple`, `ZeroSpacing.Stripe.no_pure`, `ZeroSpacing.Stripe.no_mixed`, `ZeroSpacing.Stripe.no_mixed_other`, `ZeroSpacing.Stripe.no_four`, `ZeroSpacing.Stripe.Regular.flip`, `ZeroSpacing.Stripe.Coeff.mult`, `ZeroSpacing.Stripe.separate`, `ZeroSpacing.Stripe.begin_big`, `ZeroSpacing.Stripe.AtBig.step`, `ZeroSpacing.Stripe.center_of`, `ZeroSpacing.Stripe.AtBig.short`, `ZeroSpacing.Stripe.short`, `ZeroSpacing.power_coeff`, `ZeroSpacing.TrioCycle.regular`, `ZeroSpacing.TrioCycle.separation`, `ZeroSpacing.TrioCycle.medium`, `ZeroSpacing.TrioCycle.middle_bound`, `ZeroSpacing.TrioCycle.compact`, `ZeroSpacing.sole_peg`, `ZeroSpacing.TrioCycle.solo_peg`, `ZeroSpacing.TrioCycle.solo_select`, `ZeroSpacing.TrioCycle.solo`, `ZeroSpacing.TrioCycle.no_mix_start`, `ZeroSpacing.TrioCycle.solo_size`, `ZeroSpacing.TrioCycle.tiny_power`, `ZeroSpacing.TrioCycle.ratio_tight`, `ZeroSpacing.TrioCycle.ratio_seven`, `ZeroSpacing.waitSum_nil`, `ZeroSpacing.waitSum_cons`, `ZeroSpacing.prev_restrict`, `ZeroSpacing.Inside.wait_sum`, `ZeroSpacing.TrioCycle.timed_word`, `ZeroSpacing.Cycle.wait_sum`, `ZeroSpacing.Word.peak_once`, `ZeroSpacing.Word.wait_peaks`, `ZeroSpacing.Word.peak_total`, `ZeroSpacing.TrioCycle.peak_conflict`, `ZeroSpacing.TrioCycle.first_bound`, `ZeroSpacing.Inside.after_event`, `ZeroSpacing.Inside.linked`, `ZeroSpacing.TrioCycle.small_power`, `ZeroSpacing.TrioCycle.outside_bound`, `ZeroSpacing.Cycle.after_event`, `ZeroSpacing.Cycle.linked`, `ZeroSpacing.firstTwo_mem`, `ZeroSpacing.early_card`, `ZeroSpacing.guard_of_shadow`, `ZeroSpacing.Guarded.clear`, `ZeroSpacing.TrioCycle.twins`, `ZeroSpacing.TrioCycle.guarded_fire`, `ZeroSpacing.TrioCycle.twin_letter`, `ZeroSpacing.Word.light_one`, `ZeroSpacing.Word.light_total`, `ZeroSpacing.TrioCycle.twin_bound`, `ZeroSpacing.TrioCycle.dichotomy`, `ZeroSpacing.TrioCycle.nearby`, `ZeroSpacing.TrioCycle.distance_small`, `ZeroSpacing.Stripe.Plain.flip`, `ZeroSpacing.Stripe.Plain.tail`, `ZeroSpacing.Stripe.Fixed.big`, `ZeroSpacing.Stripe.Fixed.step`, `ZeroSpacing.Stripe.Fixed.bound`, `ZeroSpacing.Stripe.plain_bound`, `ZeroSpacing.TrioCycle.plain_limit`, `ZeroSpacing.TrioCycle.regular_limit`, `ZeroSpacing.TrioCycle.prime_options`, `ZeroSpacing.TrioCycle.middle_tight`, `ZeroSpacing.TrioCycle.finite_box`, `ZeroSpacing.Route.member`, `ZeroSpacing.Route.covered`, `ZeroSpacing.Route.agree_step`, `ZeroSpacing.Route.compatible`, `ZeroSpacing.synchronized_all`, `ZeroSpacing.TrioCycle.sync_dvd`, `ZeroSpacing.TrioCycle.advance_slot`, `ZeroSpacing.Inside.push_word`, `ZeroSpacing.TrioCycle.actual`, `ZeroSpacing.TrioCycle.exists_path`, `ZeroSpacing.Cycle.push_word`, `ZeroSpacing.TrioCycle.limits`, `ZeroSpacing.TrioCycle.not_pass`, `ZeroSpacing.Density.Frame.cut_blocks`, `ZeroSpacing.Inside.subrun`, `ZeroSpacing.Inside.need_three`, `ZeroSpacing.Inside.middle_clock`, `ZeroSpacing.Inside.high_forbidden`, `ZeroSpacing.Inside.low_max`, `ZeroSpacing.Route.pass3`, `ZeroSpacing.Route.pass7`, `ZeroSpacing.Route.pass11`, `ZeroSpacing.Route.pass13`, `ZeroSpacing.Route.pass17`, `ZeroSpacing.Route.pass19`, `ZeroSpacing.Route.pass23`, `ZeroSpacing.TrioCycle.impossible`, `ZeroSpacing.Cycle.four_factors`, `ZeroSpacing.Cycle.prime_of_three`, `ZeroSpacing.bases_sub`, `ZeroSpacing.lower_anchor`, `ZeroSpacing.Cycle.local_end`, `ZeroSpacing.Cycle.last_pay`, `ZeroSpacing.K_prev`, `ZeroSpacing.Inside.trio_window`, `ZeroSpacing.Inside.three_ceiling`, `ZeroSpacing.Cycle.no_three_run`, `ZeroSpacing.Cycle.time_piece`, `ZeroSpacing.Cycle.duration_outside`, `ZeroSpacing.prev_after`, `ZeroSpacing.prev_unique`, `ZeroSpacing.follower_count`, `ZeroSpacing.high_count`, `ZeroSpacing.omissions_card`, `ZeroSpacing.Cycle.paid_pair`, `ZeroSpacing.span_all`, `ZeroSpacing.Cycle.paid_large`, `ZeroSpacing.Cycle.paid_low`, `ZeroSpacing.Cycle.paid_expense`, `ZeroSpacing.Cycle.paid_drop`, `ZeroSpacing.half_powers`, `ZeroSpacing.half_root`, `ZeroSpacing.nine_duration`, `ZeroSpacing.scale_nine`, `ZeroSpacing.paid_base`, `ZeroSpacing.covered_uses`, `ZeroSpacing.Cycle.exceptions`, `ZeroSpacing.Cycle.nine_missing`, `ZeroSpacing.Cycle.three_plus_eight`, `ZeroSpacing.Cycle.missed_duration`, `ZeroSpacing.Cycle.missed_count`, `ZeroSpacing.covered_inter`, `ZeroSpacing.covered_regular`, `ZeroSpacing.restricted_kinds`, `ZeroSpacing.outer_card`, `ZeroSpacing.inner_card`, `ZeroSpacing.outer_omit_card`, `ZeroSpacing.outer_kept`, `ZeroSpacing.Cycle.outer_drop`, `ZeroSpacing.side_eq`, `ZeroSpacing.side_two`, `ZeroSpacing.side_sqrt`, `ZeroSpacing.side_amount`, `ZeroSpacing.outer_number`, `ZeroSpacing.Cycle.duration_one`, `ZeroSpacing.Cycle.outer_first`, `ZeroSpacing.Cycle.outer_wait`, `ZeroSpacing.side_reduce`, `ZeroSpacing.Cycle.outer_square`, `ZeroSpacing.Cycle.outer_linear`, `ZeroSpacing.fixed_cover`, `ZeroSpacing.kept_drift`, `ZeroSpacing.Cycle.covered_gap`, `ZeroSpacing.Cycle.covered_prefix`, `ZeroSpacing.Cycle.covered_kept`, `ZeroSpacing.kept_split`, `ZeroSpacing.panel_fits`, `ZeroSpacing.Cycle.cut_expense`, `ZeroSpacing.Cycle.cut_cost`, `ZeroSpacing.Cycle.cut_count`, `ZeroSpacing.Cycle.cut_split`, `ZeroSpacing.Cycle.no_panel`, `ZeroSpacing.expensive_inside`, `ZeroSpacing.deleted_cap`, `ZeroSpacing.Cycle.delete_wait`, `ZeroSpacing.Cycle.delete_clock`, `ZeroSpacing.Cycle.delete_step`, `ZeroSpacing.Cycle.after532`, `ZeroSpacing.Cycle.cuts533`, `ZeroSpacing.Cycle.outside533`, `ZeroSpacing.large_carry`, `ZeroSpacing.middle_small`, `ZeroSpacing.choose_half`, `ZeroSpacing.power_cover`, `ZeroSpacing.Cycle.power_many`, `ZeroSpacing.Cycle.growing_power`, `ZeroSpacing.prime_period_dvd`, `ZeroSpacing.Cycle.power78`, `ZeroSpacing.Cycle.power_mass`, `ZeroSpacing.remove_heaviest`, `ZeroSpacing.overlap_cost`, `ZeroSpacing.overlap_divides`, `ZeroSpacing.overlap_pos`, `ZeroSpacing.Cycle.overlap_time`, `ZeroSpacing.cut_rest`, `ZeroSpacing.Cycle.nine_cuts`, `ZeroSpacing.cut_product`, `ZeroSpacing.cut_nine_factors`, `ZeroSpacing.Cycle.cut_nine_time`, `ZeroSpacing.Cycle.nine_prime`, `ZeroSpacing.nine_root`, `ZeroSpacing.nine_scale`, `ZeroSpacing.Cycle.nine_limit`, `ZeroSpacing.Cycle.prime_nines`, `ZeroSpacing.Cycle.modulus_limit`, `ZeroSpacing.nine_cheap`, `ZeroSpacing.Cycle.nine_needed`, `ZeroSpacing.cube_le_exp`, `ZeroSpacing.sum_cuts_product`, `ZeroSpacing.heavy_cuts`, `ZeroSpacing.cut_contains`, `ZeroSpacing.fast_product`, `ZeroSpacing.Cycle.cut_cubic`, `ZeroSpacing.Cycle.cut_power112`, `ZeroSpacing.Cycle.cheap_product`, `ZeroSpacing.Cycle.inside_cover`, `ZeroSpacing.Cycle.prefix_cut_cost`, `ZeroSpacing.pre_sqrt`, `ZeroSpacing.pre_expense`, `ZeroSpacing.pre_count`, `ZeroSpacing.Cycle.prefix_heavy`, `ZeroSpacing.Cycle.prefix_product`, `ZeroSpacing.ConstrainedCycle.cross_product`, `ZeroSpacing.of_prefix_cut`, `ZeroSpacing.restricted_failure`, `ZeroSpacing.of_restricted`, `ZeroSpacing.of_cut_products`

**Closeness (self-estimate).** 39/100

**Recorded Lean result.** No error in the checked auxiliary declarations. A remaining sufficient Lean goal is ∀ b j, ZeroSpacing.CrossingPrefix b j → ZeroSpacing.prefixCheap b j in ZeroSpacing.of_prefix_cut. The unconditional implication from a n = 0 to (10*n+9).Prime for all positive n has not been derived.

**Dead-end summary.**

DEAD END: No upper estimate for the minimum product of cuts on an unrestricted cycle.

Let b<n be consecutive positive zeros. Write X(t)=10t+9, P=X(b),
B=⌊√(11P+10)⌋ and g(i)=gcd(a(i),X(i)). The events are the indices
b<i<n with g(i)>1. Between zeros, each step subtracts g(i).
The candidate C(i)=X(i)+10a(i) decreases by 10(g(i)−1).

Verify.verified64 proves the target for all positive indices through

    988044551409237390499878970532807851708087837882858527433228332022.

At the first possible failure P is prime and L=⌊log₂P⌋≥222.
ZeroSpacing.restricted_failure gives the full list of necessary
conditions. In particular a composite output needs at least four
different prime divisors among the jumps. Every set of at most three
primes misses at least nine events. At least 533 events have a prime
power divisor larger than max(78,⌊(L−27)/4⌋).

For a cut set E remove the events in E. Require the sizes in each
remaining consecutive stretch to have a positive common multiple
at most B. Different stretches may use different multiples. Write
Q(E)=∏_{i∈E} g(i). The empty product is 1. An interval whose sizes
divide m has total displacement ∑(g−1)<m by the residue estimate.
This controls the contribution between cuts.

Put u=⌊L/12⌋. ZeroSpacing.Cycle.cut_cubic proves that a composite
output forces Q(E)²>P^((u−3)²) for every such E. In particular
Q(E)>P^112. To invoke ZeroSpacing.of_cut_products it would suffice
to prove that a set E with Q(E)≤P^112 exists on every ConstrainedCycle.
There are also two alternative hypotheses in that reduction.

The obstruction already arises before the first event j where the
cumulative sum of nonunit g reaches P/16. ZeroSpacing.Cycle.prefix_product
gives Q(E)>P^⌊u²/10⌋ for cuts strictly before j. The corresponding
missing Lean implication for ZeroSpacing.of_prefix_cut is

    ∀ b j, ZeroSpacing.CrossingPrefix b j → ZeroSpacing.prefixCheap b j

This would rule out such prefixes entirely. The prefix estimate is
valid whether or not the eventual output is prime. In particular,
the observed small products on completed cycles do not prove the
implication.

For a list of sizes x₁,…,xᵣ let D(0)=1. The minimum product D(t)
is 1 if the lcm of x₁,…,xₜ is at most B. Otherwise take the minimum
of D(i−1)xᵢ over 1≤i≤t for which lcm(xᵢ₊₁,…,xₜ)≤B. This follows
by choosing the last cut. The lcm of an empty list is 1. In the
verified data the largest ratio log D(r)/log P is about 1.00455,
at P=43213789 with D(r)=46806747. No induction on this minimum
was obtained. Each new event may force a cut, and bounding the
cost on one stretch does not bound the number or cost of the cuts.
The waiting time and gcd separation estimates give no adequate
control over changes of prime support. No contradiction for this
case and no counterexample to the stated sequence were found.

An obstacle to a sharper guess is the artificial prime restart
P=19388389 with B=14603. There are 42 nonunit jumps and the output
212505109 is prime. The minimum product, computed both by the last
cut recursion above and by its first cut version, is

    24642775205585066589452868472803 > 19388389^4.

This refutes the tentative bound P^4 for arbitrary prime restarts.
It is not a counterexample to the sequence or to the P^112 bound.

**Logged details.**

- 2026-12-13T10:27:10Z · checkpoint · round 1 · closeness 15 · new-lemmas 7308 · continue 1 · stall 0 · 119m
- 2026-12-13T12:26:31Z · checkpoint · round 2 · closeness 21 · new-lemmas 1024 · continue 1 · stall 0 · 238m
- 2026-12-13T14:25:45Z · checkpoint · round 3 · closeness 27 · new-lemmas 314 · continue 1 · stall 0 · 357m
- 2026-12-13T16:24:26Z · checkpoint · round 4 · closeness 32 · new-lemmas 336 · continue 1 · stall 0 · 476m
- 2026-12-13T18:23:47Z · checkpoint · round 5 · closeness 35 · new-lemmas 319 · continue 1 · stall 0 · 595m
- 2026-12-13T20:20:49Z · released · 712m

**Lean files.** [`ApproxPair.lean`](lean/unverified/ApproxPair.lean), [`ApproxPairtest.lean`](lean/unverified/ApproxPairtest.lean), [`Area.lean`](lean/unverified/Area.lean), [`Areatest.lean`](lean/unverified/Areatest.lean), [`Asym.lean`](lean/unverified/Asym.lean), [`Asymtest.lean`](lean/unverified/Asymtest.lean), [`AtLevel.lean`](lean/unverified/AtLevel.lean), [`AtLeveltest.lean`](lean/unverified/AtLeveltest.lean), [`AvoidEleven.lean`](lean/unverified/AvoidEleven.lean), [`AvoidEleventest.lean`](lean/unverified/AvoidEleventest.lean), [`AvoidSquare.lean`](lean/unverified/AvoidSquare.lean), [`AvoidSquaretest.lean`](lean/unverified/AvoidSquaretest.lean), [`BalanceLimits.lean`](lean/unverified/BalanceLimits.lean), [`BalanceLimitstest.lean`](lean/unverified/BalanceLimitstest.lean), [`BalanceLink.lean`](lean/unverified/BalanceLink.lean), [`BalanceLinktest.lean`](lean/unverified/BalanceLinktest.lean), [`Balanced.lean`](lean/unverified/Balanced.lean), [`BalancedPass.lean`](lean/unverified/BalancedPass.lean), [`BalancedPasstest.lean`](lean/unverified/BalancedPasstest.lean), [`Balancedtest.lean`](lean/unverified/Balancedtest.lean), [`BarrierPlan.lean`](lean/unverified/BarrierPlan.lean), [`BarrierPlantest.lean`](lean/unverified/BarrierPlantest.lean), [`BetterCount.lean`](lean/unverified/BetterCount.lean), [`BetterCounttest.lean`](lean/unverified/BetterCounttest.lean), [`BlockEleven.lean`](lean/unverified/BlockEleven.lean), [`BlockEleventest.lean`](lean/unverified/BlockEleventest.lean), [`Bounds.lean`](lean/unverified/Bounds.lean), [`Boundstest.lean`](lean/unverified/Boundstest.lean), [`CapLower.lean`](lean/unverified/CapLower.lean), [`CapLowertest.lean`](lean/unverified/CapLowertest.lean), [`CapMass.lean`](lean/unverified/CapMass.lean), [`CapMasstest.lean`](lean/unverified/CapMasstest.lean), [`CapPairs.lean`](lean/unverified/CapPairs.lean), [`CapPairstest.lean`](lean/unverified/CapPairstest.lean), [`Carries.lean`](lean/unverified/Carries.lean), [`Carriestest.lean`](lean/unverified/Carriestest.lean), [`Cells.lean`](lean/unverified/Cells.lean), [`Cellstest.lean`](lean/unverified/Cellstest.lean), [`CenterChain.lean`](lean/unverified/CenterChain.lean), [`CenterChaintest.lean`](lean/unverified/CenterChaintest.lean), [`Centers.lean`](lean/unverified/Centers.lean), [`Centerstest.lean`](lean/unverified/Centerstest.lean), [`CheckFind.lean`](lean/unverified/CheckFind.lean), [`CheckFindtest.lean`](lean/unverified/CheckFindtest.lean), [`CheckPaths.lean`](lean/unverified/CheckPaths.lean), [`Chord.lean`](lean/unverified/Chord.lean), [`ChordAudit.lean`](lean/unverified/ChordAudit.lean), [`Clip.lean`](lean/unverified/Clip.lean), [`Cliptest.lean`](lean/unverified/Cliptest.lean), [`ClockSlot.lean`](lean/unverified/ClockSlot.lean), [`ClockSlottest.lean`](lean/unverified/ClockSlottest.lean), [`ClockTriple.lean`](lean/unverified/ClockTriple.lean), [`ClockTripletest.lean`](lean/unverified/ClockTripletest.lean), [`Common.lean`](lean/unverified/Common.lean), [`Commontest.lean`](lean/unverified/Commontest.lean), [`Concentration.lean`](lean/unverified/Concentration.lean), [`Concentrationtest.lean`](lean/unverified/Concentrationtest.lean), [`Coordinates.lean`](lean/unverified/Coordinates.lean), [`Coordinatestest.lean`](lean/unverified/Coordinatestest.lean), [`Counts4.lean`](lean/unverified/Counts4.lean), [`Counts4test.lean`](lean/unverified/Counts4test.lean), [`CrossProduct.lean`](lean/unverified/CrossProduct.lean), [`CrossProducttest.lean`](lean/unverified/CrossProducttest.lean), [`Crossing.lean`](lean/unverified/Crossing.lean), [`Crossingtest.lean`](lean/unverified/Crossingtest.lean), [`Cut.lean`](lean/unverified/Cut.lean), [`CutCover.lean`](lean/unverified/CutCover.lean), [`CutCovertest.lean`](lean/unverified/CutCovertest.lean), [`CutCubic.lean`](lean/unverified/CutCubic.lean), [`CutCubictest.lean`](lean/unverified/CutCubictest.lean), [`CutEnd.lean`](lean/unverified/CutEnd.lean), [`CutEndtest.lean`](lean/unverified/CutEndtest.lean), [`CutExpense.lean`](lean/unverified/CutExpense.lean), [`CutExpensetest.lean`](lean/unverified/CutExpensetest.lean), [`CutMin.lean`](lean/unverified/CutMin.lean), [`CutMintest.lean`](lean/unverified/CutMintest.lean), [`CutTest.lean`](lean/unverified/CutTest.lean), [`CutTesttest.lean`](lean/unverified/CutTesttest.lean), [`Cuttest.lean`](lean/unverified/Cuttest.lean), [`DeleteCap.lean`](lean/unverified/DeleteCap.lean), [`DeleteCaptest.lean`](lean/unverified/DeleteCaptest.lean), [`DeleteClock.lean`](lean/unverified/DeleteClock.lean), [`DeleteClocktest.lean`](lean/unverified/DeleteClocktest.lean), [`DeleteMany.lean`](lean/unverified/DeleteMany.lean), [`DeleteManytest.lean`](lean/unverified/DeleteManytest.lean), [`DeleteStep.lean`](lean/unverified/DeleteStep.lean), [`DeleteSteptest.lean`](lean/unverified/DeleteSteptest.lean), [`DenseBlocks.lean`](lean/unverified/DenseBlocks.lean), [`DenseBlockstest.lean`](lean/unverified/DenseBlockstest.lean), [`DenseCodes.lean`](lean/unverified/DenseCodes.lean), [`DenseCodestest.lean`](lean/unverified/DenseCodestest.lean), [`DenseCount.lean`](lean/unverified/DenseCount.lean), [`DenseCounttest.lean`](lean/unverified/DenseCounttest.lean), [`DenseMark.lean`](lean/unverified/DenseMark.lean), [`DenseMarktest.lean`](lean/unverified/DenseMarktest.lean), [`DenseMax.lean`](lean/unverified/DenseMax.lean), [`DenseMaxtest.lean`](lean/unverified/DenseMaxtest.lean), [`DenseOffset.lean`](lean/unverified/DenseOffset.lean), [`DenseOffsettest.lean`](lean/unverified/DenseOffsettest.lean), [`Density.lean`](lean/unverified/Density.lean), [`Densitytest.lean`](lean/unverified/Densitytest.lean), [`DetectA.lean`](lean/unverified/DetectA.lean), [`DetectAtest.lean`](lean/unverified/DetectAtest.lean), [`DetectComposite.lean`](lean/unverified/DetectComposite.lean), [`DetectCompositetest.lean`](lean/unverified/DetectCompositetest.lean), [`DetectMin.lean`](lean/unverified/DetectMin.lean), [`DetectMintest.lean`](lean/unverified/DetectMintest.lean), [`DetectPrime.lean`](lean/unverified/DetectPrime.lean), [`DetectPrimetest.lean`](lean/unverified/DetectPrimetest.lean), [`Detector.lean`](lean/unverified/Detector.lean), [`Detectortest.lean`](lean/unverified/Detectortest.lean), [`DigitBound.lean`](lean/unverified/DigitBound.lean), [`DigitBoundtest.lean`](lean/unverified/DigitBoundtest.lean), [`DigitCount.lean`](lean/unverified/DigitCount.lean), [`DigitCounttest.lean`](lean/unverified/DigitCounttest.lean), [`DigitSpan.lean`](lean/unverified/DigitSpan.lean), [`DigitSpantest.lean`](lean/unverified/DigitSpantest.lean), [`Digits.lean`](lean/unverified/Digits.lean), [`Digitstest.lean`](lean/unverified/Digitstest.lean), [`Double.lean`](lean/unverified/Double.lean), [`Doubletest.lean`](lean/unverified/Doubletest.lean), [`Doubling.lean`](lean/unverified/Doubling.lean), [`Doublingtest.lean`](lean/unverified/Doublingtest.lean), [`Drop.lean`](lean/unverified/Drop.lean), [`Droptest.lean`](lean/unverified/Droptest.lean), [`DualFeed.lean`](lean/unverified/DualFeed.lean), [`DualFeedtest.lean`](lean/unverified/DualFeedtest.lean), [`DualWindow.lean`](lean/unverified/DualWindow.lean), [`DualWindowtest.lean`](lean/unverified/DualWindowtest.lean), [`EarlyCount.lean`](lean/unverified/EarlyCount.lean), [`EarlyCounttest.lean`](lean/unverified/EarlyCounttest.lean), [`EarlyCover.lean`](lean/unverified/EarlyCover.lean), [`EarlyCovertest.lean`](lean/unverified/EarlyCovertest.lean), [`EarlyCutCost.lean`](lean/unverified/EarlyCutCost.lean), [`EarlyCutCosttest.lean`](lean/unverified/EarlyCutCosttest.lean), [`EarlyExpo.lean`](lean/unverified/EarlyExpo.lean), [`EarlyExpotest.lean`](lean/unverified/EarlyExpotest.lean), [`EarlyHeight.lean`](lean/unverified/EarlyHeight.lean), [`EarlyHeighttest.lean`](lean/unverified/EarlyHeighttest.lean), [`EarlyMass.lean`](lean/unverified/EarlyMass.lean), [`EarlyMasstest.lean`](lean/unverified/EarlyMasstest.lean), [`EarlySlots.lean`](lean/unverified/EarlySlots.lean), [`EarlySlotstest.lean`](lean/unverified/EarlySlotstest.lean), [`EdgeBound.lean`](lean/unverified/EdgeBound.lean), [`EdgeBoundtest.lean`](lean/unverified/EdgeBoundtest.lean), [`EdgeMass.lean`](lean/unverified/EdgeMass.lean), [`EdgeMasstest.lean`](lean/unverified/EdgeMasstest.lean), [`EdgeReturn.lean`](lean/unverified/EdgeReturn.lean), [`EdgeReturntest.lean`](lean/unverified/EdgeReturntest.lean), [`Efficient.lean`](lean/unverified/Efficient.lean), [`Exact.lean`](lean/unverified/Exact.lean), [`ExactGap.lean`](lean/unverified/ExactGap.lean), [`ExactGaptest.lean`](lean/unverified/ExactGaptest.lean), [`Exacttest.lean`](lean/unverified/Exacttest.lean), [`Explicit.lean`](lean/unverified/Explicit.lean), [`Explicittest.lean`](lean/unverified/Explicittest.lean), [`ExtraAudit.lean`](lean/unverified/ExtraAudit.lean), [`Far.lean`](lean/unverified/Far.lean), [`Fartest.lean`](lean/unverified/Fartest.lean), [`Fast.lean`](lean/unverified/Fast.lean), [`FastCubic.lean`](lean/unverified/FastCubic.lean), [`FastCubictest.lean`](lean/unverified/FastCubictest.lean), [`FastSharper.lean`](lean/unverified/FastSharper.lean), [`FastSharpertest.lean`](lean/unverified/FastSharpertest.lean), [`FastTest.lean`](lean/unverified/FastTest.lean), [`FastTesttest.lean`](lean/unverified/FastTesttest.lean), [`Fasttest.lean`](lean/unverified/Fasttest.lean), [`Feedback4.lean`](lean/unverified/Feedback4.lean), [`Feedback4test.lean`](lean/unverified/Feedback4test.lean), [`FineArea.lean`](lean/unverified/FineArea.lean), [`FineClip.lean`](lean/unverified/FineClip.lean), [`FineCliptest.lean`](lean/unverified/FineCliptest.lean), [`FineCount.lean`](lean/unverified/FineCount.lean), [`FineCounttest.lean`](lean/unverified/FineCounttest.lean), [`FineInside.lean`](lean/unverified/FineInside.lean), [`FineInsidetest.lean`](lean/unverified/FineInsidetest.lean), [`FineLog.lean`](lean/unverified/FineLog.lean), [`FineLogtest.lean`](lean/unverified/FineLogtest.lean), [`FineMass.lean`](lean/unverified/FineMass.lean), [`FineMasstest.lean`](lean/unverified/FineMasstest.lean), [`FineSquare.lean`](lean/unverified/FineSquare.lean), [`FineSquaretest.lean`](lean/unverified/FineSquaretest.lean), [`FineWidth.lean`](lean/unverified/FineWidth.lean), [`FineWidthtest.lean`](lean/unverified/FineWidthtest.lean), [`FiniteTrio.lean`](lean/unverified/FiniteTrio.lean), [`FiniteTriotest.lean`](lean/unverified/FiniteTriotest.lean), [`FirstAbove.lean`](lean/unverified/FirstAbove.lean), [`FirstAbovetest.lean`](lean/unverified/FirstAbovetest.lean), [`FirstBound.lean`](lean/unverified/FirstBound.lean), [`FirstBoundtest.lean`](lean/unverified/FirstBoundtest.lean), [`FivePeel.lean`](lean/unverified/FivePeel.lean), [`FivePeeltest.lean`](lean/unverified/FivePeeltest.lean), [`FiveShift.lean`](lean/unverified/FiveShift.lean), [`FiveShifttest.lean`](lean/unverified/FiveShifttest.lean), [`FiveStep.lean`](lean/unverified/FiveStep.lean), [`FiveSteptest.lean`](lean/unverified/FiveSteptest.lean), [`Four.lean`](lean/unverified/Four.lean), [`FourPower.lean`](lean/unverified/FourPower.lean), [`FourTested.lean`](lean/unverified/FourTested.lean), [`Fourtest.lean`](lean/unverified/Fourtest.lean), [`FreeSpan.lean`](lean/unverified/FreeSpan.lean), [`FreeSpantest.lean`](lean/unverified/FreeSpantest.lean), [`Funds.lean`](lean/unverified/Funds.lean), [`Fundstest.lean`](lean/unverified/Fundstest.lean), [`GapEleven.lean`](lean/unverified/GapEleven.lean), [`GapEleventest.lean`](lean/unverified/GapEleventest.lean), [`GapLength.lean`](lean/unverified/GapLength.lean), [`GapLengthtest.lean`](lean/unverified/GapLengthtest.lean), [`GapMass.lean`](lean/unverified/GapMass.lean), [`GapMasstest.lean`](lean/unverified/GapMasstest.lean), [`GapPair.lean`](lean/unverified/GapPair.lean), [`GapPairtest.lean`](lean/unverified/GapPairtest.lean), [`GapTower.lean`](lean/unverified/GapTower.lean), [`GapTowertest.lean`](lean/unverified/GapTowertest.lean), [`Giant4.lean`](lean/unverified/Giant4.lean), [`GoUp.lean`](lean/unverified/GoUp.lean), [`GoUptest.lean`](lean/unverified/GoUptest.lean), [`GridBuild.lean`](lean/unverified/GridBuild.lean), [`GridBuildtest.lean`](lean/unverified/GridBuildtest.lean), [`GridCut.lean`](lean/unverified/GridCut.lean), [`GridCuttest.lean`](lean/unverified/GridCuttest.lean), [`GridHits.lean`](lean/unverified/GridHits.lean), [`GridHitstest.lean`](lean/unverified/GridHitstest.lean), [`GridLower.lean`](lean/unverified/GridLower.lean), [`GridLowertest.lean`](lean/unverified/GridLowertest.lean), [`GridPeel.lean`](lean/unverified/GridPeel.lean), [`GridPeeltest.lean`](lean/unverified/GridPeeltest.lean), [`GridUpper.lean`](lean/unverified/GridUpper.lean), [`GridUppertest.lean`](lean/unverified/GridUppertest.lean), [`GroupCuts.lean`](lean/unverified/GroupCuts.lean), [`GuardSlots.lean`](lean/unverified/GuardSlots.lean), [`GuardSlotstest.lean`](lean/unverified/GuardSlotstest.lean), [`HalfCross.lean`](lean/unverified/HalfCross.lean), [`HalfCrosstest.lean`](lean/unverified/HalfCrosstest.lean), [`Height.lean`](lean/unverified/Height.lean), [`Heighttest.lean`](lean/unverified/Heighttest.lean), [`HighRoot.lean`](lean/unverified/HighRoot.lean), [`HighRoottest.lean`](lean/unverified/HighRoottest.lean), [`Inside.lean`](lean/unverified/Inside.lean), [`Insidetest.lean`](lean/unverified/Insidetest.lean), [`Intervals.lean`](lean/unverified/Intervals.lean), [`Intervalstest.lean`](lean/unverified/Intervalstest.lean), [`Joint.lean`](lean/unverified/Joint.lean), [`JointFive.lean`](lean/unverified/JointFive.lean), [`JointFivetest.lean`](lean/unverified/JointFivetest.lean), [`JointFour.lean`](lean/unverified/JointFour.lean), [`JointFourtest.lean`](lean/unverified/JointFourtest.lean), [`JointSix.lean`](lean/unverified/JointSix.lean), [`JointSixtest.lean`](lean/unverified/JointSixtest.lean), [`JointThree.lean`](lean/unverified/JointThree.lean), [`JointThreetest.lean`](lean/unverified/JointThreetest.lean), [`Jointtest.lean`](lean/unverified/Jointtest.lean), [`JumpLimit.lean`](lean/unverified/JumpLimit.lean), [`JumpLimittest.lean`](lean/unverified/JumpLimittest.lean), [`Labels4.lean`](lean/unverified/Labels4.lean), [`Labels4test.lean`](lean/unverified/Labels4test.lean), [`LargePrime.lean`](lean/unverified/LargePrime.lean), [`LargePrimetest.lean`](lean/unverified/LargePrimetest.lean), [`Layers4.lean`](lean/unverified/Layers4.lean), [`Layers4test.lean`](lean/unverified/Layers4test.lean), [`Letters.lean`](lean/unverified/Letters.lean), [`Letterstest.lean`](lean/unverified/Letterstest.lean), [`Levels.lean`](lean/unverified/Levels.lean), [`Levelstest.lean`](lean/unverified/Levelstest.lean), [`Lift.lean`](lean/unverified/Lift.lean), [`Lifttest.lean`](lean/unverified/Lifttest.lean), [`LightMod.lean`](lean/unverified/LightMod.lean), [`LightModtest.lean`](lean/unverified/LightModtest.lean), [`Link.lean`](lean/unverified/Link.lean), [`LinkAudit.lean`](lean/unverified/LinkAudit.lean), [`Linktest.lean`](lean/unverified/Linktest.lean), [`Local.lean`](lean/unverified/Local.lean), [`LocalChecks.lean`](lean/unverified/LocalChecks.lean), [`LocalExpense.lean`](lean/unverified/LocalExpense.lean), [`LocalExpensetest.lean`](lean/unverified/LocalExpensetest.lean), [`LocalPack.lean`](lean/unverified/LocalPack.lean), [`LocalPacktest.lean`](lean/unverified/LocalPacktest.lean), [`LocalProof.lean`](lean/unverified/LocalProof.lean), [`LocalShort.lean`](lean/unverified/LocalShort.lean), [`LocalSize.lean`](lean/unverified/LocalSize.lean), [`LocalSizetest.lean`](lean/unverified/LocalSizetest.lean), [`Loose.lean`](lean/unverified/Loose.lean), [`Loosetest.lean`](lean/unverified/Loosetest.lean), [`LossCases.lean`](lean/unverified/LossCases.lean), [`LossCasestest.lean`](lean/unverified/LossCasestest.lean), [`LossLink.lean`](lean/unverified/LossLink.lean), [`LossLinktest.lean`](lean/unverified/LossLinktest.lean), [`LossStart.lean`](lean/unverified/LossStart.lean), [`LossStarttest.lean`](lean/unverified/LossStarttest.lean), [`LossTurn.lean`](lean/unverified/LossTurn.lean), [`LossTurntest.lean`](lean/unverified/LossTurntest.lean), [`Mirror.lean`](lean/unverified/Mirror.lean), [`Mirrortest.lean`](lean/unverified/Mirrortest.lean), [`MorePrune.lean`](lean/unverified/MorePrune.lean), [`NarrowRatio.lean`](lean/unverified/NarrowRatio.lean), [`NarrowRatiotest.lean`](lean/unverified/NarrowRatiotest.lean), [`Neighbor.lean`](lean/unverified/Neighbor.lean), [`Neighbortest.lean`](lean/unverified/Neighbortest.lean), [`NineArithmetic.lean`](lean/unverified/NineArithmetic.lean), [`NineArithmetictest.lean`](lean/unverified/NineArithmetictest.lean), [`NineCuts.lean`](lean/unverified/NineCuts.lean), [`NineCutstest.lean`](lean/unverified/NineCutstest.lean), [`NineLCM.lean`](lean/unverified/NineLCM.lean), [`NineLCMtest.lean`](lean/unverified/NineLCMtest.lean), [`NineMissed.lean`](lean/unverified/NineMissed.lean), [`NineMissedtest.lean`](lean/unverified/NineMissedtest.lean), [`NineProduct.lean`](lean/unverified/NineProduct.lean), [`NineProducttest.lean`](lean/unverified/NineProducttest.lean), [`NineRoot.lean`](lean/unverified/NineRoot.lean), [`NineRoottest.lean`](lean/unverified/NineRoottest.lean), [`NineScale.lean`](lean/unverified/NineScale.lean), [`NineScaletest.lean`](lean/unverified/NineScaletest.lean), [`NoTrio.lean`](lean/unverified/NoTrio.lean), [`Omit4.lean`](lean/unverified/Omit4.lean), [`Omit4test.lean`](lean/unverified/Omit4test.lean), [`OmitPrime.lean`](lean/unverified/OmitPrime.lean), [`OmitPrimetest.lean`](lean/unverified/OmitPrimetest.lean), [`OneThird.lean`](lean/unverified/OneThird.lean), [`OneThirdtest.lean`](lean/unverified/OneThirdtest.lean), [`OuterBounds.lean`](lean/unverified/OuterBounds.lean), [`OuterBoundstest.lean`](lean/unverified/OuterBoundstest.lean), [`OuterDigits.lean`](lean/unverified/OuterDigits.lean), [`OuterDigitstest.lean`](lean/unverified/OuterDigitstest.lean), [`OuterDrop.lean`](lean/unverified/OuterDrop.lean), [`OuterDroptest.lean`](lean/unverified/OuterDroptest.lean), [`OuterGrowth.lean`](lean/unverified/OuterGrowth.lean), [`OuterGrowthtest.lean`](lean/unverified/OuterGrowthtest.lean), [`OuterOmit.lean`](lean/unverified/OuterOmit.lean), [`OuterOmittest.lean`](lean/unverified/OuterOmittest.lean), [`OuterTime.lean`](lean/unverified/OuterTime.lean), [`OuterTimetest.lean`](lean/unverified/OuterTimetest.lean), [`OverlapProduct.lean`](lean/unverified/OverlapProduct.lean), [`OverlapProducttest.lean`](lean/unverified/OverlapProducttest.lean), [`Pack.lean`](lean/unverified/Pack.lean), [`PackLog.lean`](lean/unverified/PackLog.lean), [`PackLogtest.lean`](lean/unverified/PackLogtest.lean), [`PackMany.lean`](lean/unverified/PackMany.lean), [`PackQ.lean`](lean/unverified/PackQ.lean), [`PackQtest.lean`](lean/unverified/PackQtest.lean), [`Packtest.lean`](lean/unverified/Packtest.lean), [`PaidExpense.lean`](lean/unverified/PaidExpense.lean), [`PaidExpensetest.lean`](lean/unverified/PaidExpensetest.lean), [`Pair4.lean`](lean/unverified/Pair4.lean), [`Pair4test.lean`](lean/unverified/Pair4test.lean), [`PairAnchor.lean`](lean/unverified/PairAnchor.lean), [`PairAnchortest.lean`](lean/unverified/PairAnchortest.lean), [`PairSum.lean`](lean/unverified/PairSum.lean), [`PairSumtest.lean`](lean/unverified/PairSumtest.lean), [`Pairs.lean`](lean/unverified/Pairs.lean), [`Pairstest.lean`](lean/unverified/Pairstest.lean), [`PassLimits.lean`](lean/unverified/PassLimits.lean), [`PassLimitstest.lean`](lean/unverified/PassLimitstest.lean), [`Passage.lean`](lean/unverified/Passage.lean), [`PassageBound.lean`](lean/unverified/PassageBound.lean), [`PassageBoundtest.lean`](lean/unverified/PassageBoundtest.lean), [`PassageCube.lean`](lean/unverified/PassageCube.lean), [`PassageCubetest.lean`](lean/unverified/PassageCubetest.lean), [`Passagetest.lean`](lean/unverified/Passagetest.lean), [`Pattern.lean`](lean/unverified/Pattern.lean), [`Patterntest.lean`](lean/unverified/Patterntest.lean), [`PayLarge.lean`](lean/unverified/PayLarge.lean), [`PayLargetest.lean`](lean/unverified/PayLargetest.lean), [`PayNext.lean`](lean/unverified/PayNext.lean), [`PayNexttest.lean`](lean/unverified/PayNexttest.lean), [`PeakGap.lean`](lean/unverified/PeakGap.lean), [`PeakGaptest.lean`](lean/unverified/PeakGaptest.lean), [`PeakLength.lean`](lean/unverified/PeakLength.lean), [`PeakLengthtest.lean`](lean/unverified/PeakLengthtest.lean), [`PeakShape.lean`](lean/unverified/PeakShape.lean), [`PeakShapetest.lean`](lean/unverified/PeakShapetest.lean), [`PeakTime.lean`](lean/unverified/PeakTime.lean), [`PeakTimetest.lean`](lean/unverified/PeakTimetest.lean), [`Peel.lean`](lean/unverified/Peel.lean), [`Peeltest.lean`](lean/unverified/Peeltest.lean), [`PegSlot.lean`](lean/unverified/PegSlot.lean), [`PegSlottest.lean`](lean/unverified/PegSlottest.lean), [`Penalty.lean`](lean/unverified/Penalty.lean), [`Penaltytest.lean`](lean/unverified/Penaltytest.lean), [`Pivot.lean`](lean/unverified/Pivot.lean), [`Pivottest.lean`](lean/unverified/Pivottest.lean), [`PlateauCap.lean`](lean/unverified/PlateauCap.lean), [`PlateauCaptest.lean`](lean/unverified/PlateauCaptest.lean), [`PlateauRank.lean`](lean/unverified/PlateauRank.lean), [`PlateauRanktest.lean`](lean/unverified/PlateauRanktest.lean), [`PlateauTotal.lean`](lean/unverified/PlateauTotal.lean), [`PlateauTotaltest.lean`](lean/unverified/PlateauTotaltest.lean), [`PowerCover.lean`](lean/unverified/PowerCover.lean), [`PowerCovertest.lean`](lean/unverified/PowerCovertest.lean), [`PowerSized.lean`](lean/unverified/PowerSized.lean), [`PowerSizedtest.lean`](lean/unverified/PowerSizedtest.lean), [`PowerSlots.lean`](lean/unverified/PowerSlots.lean), [`PowerSlotstest.lean`](lean/unverified/PowerSlotstest.lean), [`PrefixInner.lean`](lean/unverified/PrefixInner.lean), [`PrefixInside.lean`](lean/unverified/PrefixInside.lean), [`PrefixMore.lean`](lean/unverified/PrefixMore.lean), [`PrefixNext.lean`](lean/unverified/PrefixNext.lean), [`PrefixSquare.lean`](lean/unverified/PrefixSquare.lean), [`PrefixSquaretest.lean`](lean/unverified/PrefixSquaretest.lean), [`PrefixTop.lean`](lean/unverified/PrefixTop.lean), [`PrimeCases.lean`](lean/unverified/PrimeCases.lean), [`PrimeCasestest.lean`](lean/unverified/PrimeCasestest.lean), [`PrimeCenters.lean`](lean/unverified/PrimeCenters.lean), [`PrimeCenterstest.lean`](lean/unverified/PrimeCenterstest.lean), [`PrimePair.lean`](lean/unverified/PrimePair.lean), [`PrimePairtest.lean`](lean/unverified/PrimePairtest.lean), [`PrimeProbe6.lean`](lean/unverified/PrimeProbe6.lean), [`PrimeProbe6test.lean`](lean/unverified/PrimeProbe6test.lean), [`Projection.lean`](lean/unverified/Projection.lean), [`Projectiontest.lean`](lean/unverified/Projectiontest.lean), [`Prune.lean`](lean/unverified/Prune.lean), [`Prunetest.lean`](lean/unverified/Prunetest.lean), [`QuickCheck.lean`](lean/unverified/QuickCheck.lean), [`QuickChecktest.lean`](lean/unverified/QuickChecktest.lean), [`QuickEnd.lean`](lean/unverified/QuickEnd.lean), [`QuickLast.lean`](lean/unverified/QuickLast.lean), [`QuickProof.lean`](lean/unverified/QuickProof.lean), [`RankLine.lean`](lean/unverified/RankLine.lean), [`RankLinetest.lean`](lean/unverified/RankLinetest.lean), [`RankSpace.lean`](lean/unverified/RankSpace.lean), [`RankSpacetest.lean`](lean/unverified/RankSpacetest.lean), [`RankSum.lean`](lean/unverified/RankSum.lean), [`RankSumtest.lean`](lean/unverified/RankSumtest.lean), [`RankWeights.lean`](lean/unverified/RankWeights.lean), [`RankWeightstest.lean`](lean/unverified/RankWeightstest.lean), [`Ranks.lean`](lean/unverified/Ranks.lean), [`Rankstest.lean`](lean/unverified/Rankstest.lean), [`Rare.lean`](lean/unverified/Rare.lean), [`Raretest.lean`](lean/unverified/Raretest.lean), [`RateCube.lean`](lean/unverified/RateCube.lean), [`RateCubetest.lean`](lean/unverified/RateCubetest.lean), [`RateLevel.lean`](lean/unverified/RateLevel.lean), [`RateLeveltest.lean`](lean/unverified/RateLeveltest.lean), [`RateMass.lean`](lean/unverified/RateMass.lean), [`RateMasstest.lean`](lean/unverified/RateMasstest.lean), [`RateOne.lean`](lean/unverified/RateOne.lean), [`RateOnetest.lean`](lean/unverified/RateOnetest.lean), [`RateQuot.lean`](lean/unverified/RateQuot.lean), [`RateQuottest.lean`](lean/unverified/RateQuottest.lean), [`RateReturn.lean`](lean/unverified/RateReturn.lean), [`RateReturntest.lean`](lean/unverified/RateReturntest.lean), [`RateSpacing.lean`](lean/unverified/RateSpacing.lean), [`RateSpacingtest.lean`](lean/unverified/RateSpacingtest.lean), [`RateStart.lean`](lean/unverified/RateStart.lean), [`RateStarttest.lean`](lean/unverified/RateStarttest.lean), [`RateTurn.lean`](lean/unverified/RateTurn.lean), [`RateTurntest.lean`](lean/unverified/RateTurntest.lean), [`Rates.lean`](lean/unverified/Rates.lean), [`Ratestest.lean`](lean/unverified/Ratestest.lean), [`Ratio.lean`](lean/unverified/Ratio.lean), [`RatioSharp.lean`](lean/unverified/RatioSharp.lean), [`RatioSharptest.lean`](lean/unverified/RatioSharptest.lean), [`Ratiotest.lean`](lean/unverified/Ratiotest.lean), [`RealRoute.lean`](lean/unverified/RealRoute.lean), [`RealRoutetest.lean`](lean/unverified/RealRoutetest.lean), [`RecordList.lean`](lean/unverified/RecordList.lean), [`RecordListtest.lean`](lean/unverified/RecordListtest.lean), [`Repeat.lean`](lean/unverified/Repeat.lean), [`Repeattest.lean`](lean/unverified/Repeattest.lean), [`Residues.lean`](lean/unverified/Residues.lean), [`Residuestest.lean`](lean/unverified/Residuestest.lean), [`Return.lean`](lean/unverified/Return.lean), [`ReturnSlot.lean`](lean/unverified/ReturnSlot.lean), [`ReturnSlottest.lean`](lean/unverified/ReturnSlottest.lean), [`Returntest.lean`](lean/unverified/Returntest.lean), [`RoundTwo.lean`](lean/unverified/RoundTwo.lean), [`Rounded.lean`](lean/unverified/Rounded.lean), [`Roundedtest.lean`](lean/unverified/Roundedtest.lean), [`Rtwo.lean`](lean/unverified/Rtwo.lean), [`Rtwotest.lean`](lean/unverified/Rtwotest.lean), [`SearchSound.lean`](lean/unverified/SearchSound.lean), [`SearchSoundtest.lean`](lean/unverified/SearchSoundtest.lean), [`SearchThree.lean`](lean/unverified/SearchThree.lean), [`SearchThreetest.lean`](lean/unverified/SearchThreetest.lean), [`Segments.lean`](lean/unverified/Segments.lean), [`Segmentstest.lean`](lean/unverified/Segmentstest.lean), [`Seven.lean`](lean/unverified/Seven.lean), [`Seven4.lean`](lean/unverified/Seven4.lean), [`Seven4test.lean`](lean/unverified/Seven4test.lean), [`SevenSizes.lean`](lean/unverified/SevenSizes.lean), [`SevenSizestest.lean`](lean/unverified/SevenSizestest.lean), [`Seventest.lean`](lean/unverified/Seventest.lean), [`Shade.lean`](lean/unverified/Shade.lean), [`Shadetest.lean`](lean/unverified/Shadetest.lean), [`Shadow.lean`](lean/unverified/Shadow.lean), [`ShadowAudit.lean`](lean/unverified/ShadowAudit.lean), [`Shadowtest.lean`](lean/unverified/Shadowtest.lean), [`ShortBranch.lean`](lean/unverified/ShortBranch.lean), [`ShortBranchtest.lean`](lean/unverified/ShortBranchtest.lean), [`ShortM.lean`](lean/unverified/ShortM.lean), [`ShortMtest.lean`](lean/unverified/ShortMtest.lean), [`ShortPrime.lean`](lean/unverified/ShortPrime.lean), [`ShortPrimetest.lean`](lean/unverified/ShortPrimetest.lean), [`Sieve.lean`](lean/unverified/Sieve.lean), [`Sievetest.lean`](lean/unverified/Sievetest.lean), [`SingleDigit.lean`](lean/unverified/SingleDigit.lean), [`SingleDigittest.lean`](lean/unverified/SingleDigittest.lean), [`SixProduct.lean`](lean/unverified/SixProduct.lean), [`SixProducttest.lean`](lean/unverified/SixProducttest.lean), [`SixSizes.lean`](lean/unverified/SixSizes.lean), [`SixSizestest.lean`](lean/unverified/SixSizestest.lean), [`SixSpan.lean`](lean/unverified/SixSpan.lean), [`SixSpantest.lean`](lean/unverified/SixSpantest.lean), [`SixUp.lean`](lean/unverified/SixUp.lean), [`SixUptest.lean`](lean/unverified/SixUptest.lean), [`SizeCeiling.lean`](lean/unverified/SizeCeiling.lean), [`SizeCeilingtest.lean`](lean/unverified/SizeCeilingtest.lean), [`SliceMass.lean`](lean/unverified/SliceMass.lean), [`SliceMasstest.lean`](lean/unverified/SliceMasstest.lean), [`Slopes.lean`](lean/unverified/Slopes.lean), [`SlotChoice.lean`](lean/unverified/SlotChoice.lean), [`SlotChoicetest.lean`](lean/unverified/SlotChoicetest.lean), [`SlotWidth.lean`](lean/unverified/SlotWidth.lean), [`SlotWidthtest.lean`](lean/unverified/SlotWidthtest.lean), [`Slots.lean`](lean/unverified/Slots.lean), [`Slotstest.lean`](lean/unverified/Slotstest.lean), [`SmallAlphabet.lean`](lean/unverified/SmallAlphabet.lean), [`SmallAlphabettest.lean`](lean/unverified/SmallAlphabettest.lean), [`SmallBarrier.lean`](lean/unverified/SmallBarrier.lean), [`SmallBarriertest.lean`](lean/unverified/SmallBarriertest.lean), [`SmallBase.lean`](lean/unverified/SmallBase.lean), [`SmallBasetest.lean`](lean/unverified/SmallBasetest.lean), [`SmallPool.lean`](lean/unverified/SmallPool.lean), [`SmallPooltest.lean`](lean/unverified/SmallPooltest.lean), [`SmallWindow.lean`](lean/unverified/SmallWindow.lean), [`SoftBase.lean`](lean/unverified/SoftBase.lean), [`SoftBasetest.lean`](lean/unverified/SoftBasetest.lean), [`SoftDrop.lean`](lean/unverified/SoftDrop.lean), [`SoftDroptest.lean`](lean/unverified/SoftDroptest.lean), [`SoftLayers.lean`](lean/unverified/SoftLayers.lean), [`SoftLayerstest.lean`](lean/unverified/SoftLayerstest.lean), [`SoftScale.lean`](lean/unverified/SoftScale.lean), [`SoftScaletest.lean`](lean/unverified/SoftScaletest.lean), [`SoloInterval.lean`](lean/unverified/SoloInterval.lean), [`SoloIntervaltest.lean`](lean/unverified/SoloIntervaltest.lean), [`SoloShift.lean`](lean/unverified/SoloShift.lean), [`SoloShifttest.lean`](lean/unverified/SoloShifttest.lean), [`SpanAsym.lean`](lean/unverified/SpanAsym.lean), [`SpanAsymtest.lean`](lean/unverified/SpanAsymtest.lean), [`SpanCap.lean`](lean/unverified/SpanCap.lean), [`SpanCaptest.lean`](lean/unverified/SpanCaptest.lean), [`SpanProduct.lean`](lean/unverified/SpanProduct.lean), [`SpanProducttest.lean`](lean/unverified/SpanProducttest.lean), [`SpanSum.lean`](lean/unverified/SpanSum.lean), [`SpanSumtest.lean`](lean/unverified/SpanSumtest.lean), [`SpanSupport.lean`](lean/unverified/SpanSupport.lean), [`SpanSupporttest.lean`](lean/unverified/SpanSupporttest.lean), [`SpanTime.lean`](lean/unverified/SpanTime.lean), [`SpanTimetest.lean`](lean/unverified/SpanTimetest.lean), [`Sparse.lean`](lean/unverified/Sparse.lean), [`Sparsetest.lean`](lean/unverified/Sparsetest.lean), [`Spectrum.lean`](lean/unverified/Spectrum.lean), [`Spectrumtest.lean`](lean/unverified/Spectrumtest.lean), [`Square.lean`](lean/unverified/Square.lean), [`Squaretest.lean`](lean/unverified/Squaretest.lean), [`Stamps.lean`](lean/unverified/Stamps.lean), [`Stampstest.lean`](lean/unverified/Stampstest.lean), [`StockFive.lean`](lean/unverified/StockFive.lean), [`StockFivetest.lean`](lean/unverified/StockFivetest.lean), [`StockScale.lean`](lean/unverified/StockScale.lean), [`StockScaletest.lean`](lean/unverified/StockScaletest.lean), [`StockSpan.lean`](lean/unverified/StockSpan.lean), [`StockSpantest.lean`](lean/unverified/StockSpantest.lean), [`StockStep.lean`](lean/unverified/StockStep.lean), [`StockSteptest.lean`](lean/unverified/StockSteptest.lean), [`Stretch.lean`](lean/unverified/Stretch.lean), [`StretchLog.lean`](lean/unverified/StretchLog.lean), [`StretchLogtest.lean`](lean/unverified/StretchLogtest.lean), [`Stretchtest.lean`](lean/unverified/Stretchtest.lean), [`StripeLength.lean`](lean/unverified/StripeLength.lean), [`StripeLengthtest.lean`](lean/unverified/StripeLengthtest.lean), [`StripeStep.lean`](lean/unverified/StripeStep.lean), [`StripeSteptest.lean`](lean/unverified/StripeSteptest.lean), [`SumWait.lean`](lean/unverified/SumWait.lean), [`SumWaittest.lean`](lean/unverified/SumWaittest.lean), [`Support.lean`](lean/unverified/Support.lean), [`Support4.lean`](lean/unverified/Support4.lean), [`Support4test.lean`](lean/unverified/Support4test.lean), [`Supporttest.lean`](lean/unverified/Supporttest.lean), [`Swift.lean`](lean/unverified/Swift.lean), [`Swifttest.lean`](lean/unverified/Swifttest.lean), [`TCheck.lean`](lean/unverified/TCheck.lean), [`Tail4.lean`](lean/unverified/Tail4.lean), [`Tail4test.lean`](lean/unverified/Tail4test.lean), [`TailLog.lean`](lean/unverified/TailLog.lean), [`TailLogtest.lean`](lean/unverified/TailLogtest.lean), [`ThirdOrder.lean`](lean/unverified/ThirdOrder.lean), [`ThirdOrdertest.lean`](lean/unverified/ThirdOrdertest.lean), [`ThreeClock.lean`](lean/unverified/ThreeClock.lean), [`ThreeClocktest.lean`](lean/unverified/ThreeClocktest.lean), [`ThreePass.lean`](lean/unverified/ThreePass.lean), [`ThreePasstest.lean`](lean/unverified/ThreePasstest.lean), [`TrioBase.lean`](lean/unverified/TrioBase.lean), [`TrioBasetest.lean`](lean/unverified/TrioBasetest.lean), [`TrioBoth.lean`](lean/unverified/TrioBoth.lean), [`TrioBothtest.lean`](lean/unverified/TrioBothtest.lean), [`TrioBound.lean`](lean/unverified/TrioBound.lean), [`TrioBoundtest.lean`](lean/unverified/TrioBoundtest.lean), [`TrioCount.lean`](lean/unverified/TrioCount.lean), [`TrioCounttest.lean`](lean/unverified/TrioCounttest.lean), [`TrioCut.lean`](lean/unverified/TrioCut.lean), [`TrioCuttest.lean`](lean/unverified/TrioCuttest.lean), [`TrioEnd.lean`](lean/unverified/TrioEnd.lean), [`TrioEndtest.lean`](lean/unverified/TrioEndtest.lean), [`TrioGrid.lean`](lean/unverified/TrioGrid.lean), [`TrioGridtest.lean`](lean/unverified/TrioGridtest.lean), [`TrioHigh.lean`](lean/unverified/TrioHigh.lean), [`TrioHightest.lean`](lean/unverified/TrioHightest.lean), [`TrioLift.lean`](lean/unverified/TrioLift.lean), [`TrioLifttest.lean`](lean/unverified/TrioLifttest.lean), [`TrioMark.lean`](lean/unverified/TrioMark.lean), [`TrioMarktest.lean`](lean/unverified/TrioMarktest.lean), [`TrioMass.lean`](lean/unverified/TrioMass.lean), [`TrioMasstest.lean`](lean/unverified/TrioMasstest.lean), [`TrioOffsets.lean`](lean/unverified/TrioOffsets.lean), [`TrioOffsetstest.lean`](lean/unverified/TrioOffsetstest.lean), [`TrioRatio.lean`](lean/unverified/TrioRatio.lean), [`TrioRatiotest.lean`](lean/unverified/TrioRatiotest.lean), [`TrioScale.lean`](lean/unverified/TrioScale.lean), [`TrioScaletest.lean`](lean/unverified/TrioScaletest.lean), [`TruncScale.lean`](lean/unverified/TruncScale.lean), [`TruncScaletest.lean`](lean/unverified/TruncScaletest.lean), [`TurnMod.lean`](lean/unverified/TurnMod.lean), [`TurnModtest.lean`](lean/unverified/TurnModtest.lean), [`TurnOuter.lean`](lean/unverified/TurnOuter.lean), [`TurnOutertest.lean`](lean/unverified/TurnOutertest.lean), [`TurnStraight.lean`](lean/unverified/TurnStraight.lean), [`TurnStraighttest.lean`](lean/unverified/TurnStraighttest.lean), [`TwinGuard.lean`](lean/unverified/TwinGuard.lean), [`TwinGuardtest.lean`](lean/unverified/TwinGuardtest.lean), [`TwinLetters.lean`](lean/unverified/TwinLetters.lean), [`TwinLetterstest.lean`](lean/unverified/TwinLetterstest.lean), [`ValProbe.lean`](lean/unverified/ValProbe.lean), [`ValProbetest.lean`](lean/unverified/ValProbetest.lean), [`Vec.lean`](lean/unverified/Vec.lean), [`VecProof.lean`](lean/unverified/VecProof.lean), [`VecProoftest.lean`](lean/unverified/VecProoftest.lean), [`Vectest.lean`](lean/unverified/Vectest.lean), [`Volume.lean`](lean/unverified/Volume.lean), [`Volumetest.lean`](lean/unverified/Volumetest.lean), [`Waits.lean`](lean/unverified/Waits.lean), [`Waitstest.lean`](lean/unverified/Waitstest.lean), [`WeightPairs.lean`](lean/unverified/WeightPairs.lean), [`WeightPairstest.lean`](lean/unverified/WeightPairstest.lean), [`Weighted.lean`](lean/unverified/Weighted.lean), [`WeightedAudit.lean`](lean/unverified/WeightedAudit.lean), [`WeightedCore.lean`](lean/unverified/WeightedCore.lean), [`WeightedCoreInitial.lean`](lean/unverified/WeightedCoreInitial.lean), [`WeightedCoretest.lean`](lean/unverified/WeightedCoretest.lean), [`Weightedtest.lean`](lean/unverified/Weightedtest.lean), [`Width.lean`](lean/unverified/Width.lean), [`Widthtest.lean`](lean/unverified/Widthtest.lean), [`WindowBound.lean`](lean/unverified/WindowBound.lean), [`WindowBoundtest.lean`](lean/unverified/WindowBoundtest.lean), [`Words.lean`](lean/unverified/Words.lean), [`Wordstest.lean`](lean/unverified/Wordstest.lean), [`all.lean`](lean/all.lean), [`anal.lean`](lean/unverified/anal.lean), [`analhead.lean`](lean/analhead.lean), [`analtest.lean`](lean/analtest.lean), [`back.lean`](lean/unverified/back.lean), [`backhead.lean`](lean/backhead.lean), [`backtest.lean`](lean/backtest.lean), [`band.lean`](lean/unverified/band.lean), [`bandhead.lean`](lean/bandhead.lean), [`bandtest.lean`](lean/bandtest.lean), [`bar.lean`](lean/unverified/bar.lean), [`blocks.lean`](lean/unverified/blocks.lean), [`body.lean`](lean/unverified/body.lean), [`btest.lean`](lean/btest.lean), [`cert.lean`](lean/unverified/cert.lean), [`certlift.lean`](lean/unverified/certlift.lean), [`checkedcore.lean`](lean/unverified/checkedcore.lean), [`checkmore.lean`](lean/checkmore.lean), [`chunk.lean`](lean/unverified/chunk.lean), [`chunkhead.lean`](lean/chunkhead.lean), [`chunktest.lean`](lean/chunktest.lean), [`combined.lean`](lean/combined.lean), [`combo.lean`](lean/unverified/combo.lean), [`connect.lean`](lean/unverified/connect.lean), [`ctest.lean`](lean/ctest.lean), [`dense.lean`](lean/unverified/dense.lean), [`densehead.lean`](lean/densehead.lean), [`densetest.lean`](lean/densetest.lean), [`endtest.lean`](lean/unverified/endtest.lean), [`extra.lean`](lean/unverified/extra.lean), [`extraend.lean`](lean/unverified/extraend.lean), [`finaltest.lean`](lean/unverified/finaltest.lean), [`gap.lean`](lean/unverified/gap.lean), [`gaphead.lean`](lean/gaphead.lean), [`gaptest.lean`](lean/gaptest.lean), [`giant.lean`](lean/unverified/giant.lean), [`gtest.lean`](lean/gtest.lean), [`head.lean`](lean/head.lean), [`heavyend.lean`](lean/unverified/heavyend.lean), [`heavyfinal.lean`](lean/unverified/heavyfinal.lean), [`heavytest.lean`](lean/heavytest.lean), [`keyaudit.lean`](lean/unverified/keyaudit.lean), [`latest.lean`](lean/unverified/latest.lean), [`lifttest.lean`](lean/lifttest.lean), [`local.lean`](lean/unverified/local.lean), [`localtest.lean`](lean/localtest.lean), [`long.lean`](lean/unverified/long.lean), [`longtest.lean`](lean/unverified/longtest.lean), [`lq.lean`](lean/unverified/lq.lean), [`m2.lean`](lean/unverified/m2.lean), [`mass.lean`](lean/unverified/mass.lean), [`mbtest.lean`](lean/mbtest.lean), [`more.lean`](lean/unverified/more.lean), [`original.lean`](lean/unverified/original.lean), [`pairlast.lean`](lean/unverified/pairlast.lean), [`part2.lean`](lean/unverified/part2.lean), [`part2pre.lean`](lean/unverified/part2pre.lean), [`part3.lean`](lean/unverified/part3.lean), [`part3a.lean`](lean/unverified/part3a.lean), [`part3b.lean`](lean/unverified/part3b.lean), [`part3c.lean`](lean/unverified/part3c.lean), [`part3d.lean`](lean/unverified/part3d.lean), [`part3e.lean`](lean/unverified/part3e.lean), [`part3f.lean`](lean/unverified/part3f.lean), [`part4.lean`](lean/unverified/part4.lean), [`part5.lean`](lean/unverified/part5.lean), [`part6.lean`](lean/unverified/part6.lean), [`part6a.lean`](lean/unverified/part6a.lean), [`pl.lean`](lean/unverified/pl.lean), [`powers.lean`](lean/unverified/powers.lean), [`powerstest.lean`](lean/powerstest.lean), [`pratt.lean`](lean/unverified/pratt.lean), [`ptest.lean`](lean/ptest.lean), [`qcheck.lean`](lean/unverified/qcheck.lean), [`query.lean`](lean/unverified/query.lean), [`query2.lean`](lean/unverified/query2.lean), [`rem.lean`](lean/unverified/rem.lean), [`remhead.lean`](lean/remhead.lean), [`remtest.lean`](lean/remtest.lean), [`robust.lean`](lean/unverified/robust.lean), [`robusttest.lean`](lean/unverified/robusttest.lean), [`root.lean`](lean/unverified/root.lean), [`roothead.lean`](lean/roothead.lean), [`roottest.lean`](lean/roottest.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`salvage1.lean`](lean/unverified/salvage1.lean), [`salvage2.lean`](lean/unverified/salvage2.lean), [`salvage3.lean`](lean/unverified/salvage3.lean), [`salvage4.lean`](lean/unverified/salvage4.lean), [`salvage5.lean`](lean/unverified/salvage5.lean), [`sample.lean`](lean/unverified/sample.lean), [`sampletest.lean`](lean/sampletest.lean), [`suffix.lean`](lean/unverified/suffix.lean), [`test.lean`](lean/test.lean), [`traceend.lean`](lean/unverified/traceend.lean), [`tree.lean`](lean/unverified/tree.lean), [`tri.lean`](lean/unverified/tri.lean), [`trial.lean`](lean/trial.lean), [`trihead.lean`](lean/trihead.lean), [`trim.lean`](lean/unverified/trim.lean), [`trimhead.lean`](lean/trimhead.lean), [`trimtest.lean`](lean/trimtest.lean), [`tritest.lean`](lean/tritest.lean), [`ttest.lean`](lean/ttest.lean), [`two.lean`](lean/unverified/two.lean), [`twoTest.lean`](lean/twoTest.lean), [`verified36.lean`](lean/verified36.lean), [`verified49.lean`](lean/verified49.lean), [`verified53.lean`](lean/unverified/verified53.lean), [`verified58.lean`](lean/verified58.lean), [`verified58b.lean`](lean/verified58b.lean), [`verified61.lean`](lean/unverified/verified61.lean)

## Lemma index

### [`ApproxPair.lean`](lean/unverified/ApproxPair.lean)

**unverified (not standalone, imports `TwinLetters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwinLetters'

- `twin_bound` · line 10 · unverified · axioms unavailable

```lean
theorem twin_bound (hl : p ≤ p^k) (hk : 6 ≤ p^k) (ha : p^k ≤ q) :
    r ≤ q+2*p^k
```

- `dichotomy` · line 33 · unverified · axioms unavailable

```lean
theorem dichotomy : p=3 ∨ 7 ≤ p
```

- `nearby` · line 40 · unverified · axioms unavailable

```lean
theorem nearby (hp : 7 ≤ p) : r ≤ q+2*p
```

- `distance_small` · line 43 · unverified · axioms unavailable

```lean
theorem distance_small (hq : 9 ≤ q) : r ≤ q+2*max p 9
```

### [`ApproxPairtest.lean`](lean/unverified/ApproxPairtest.lean)

**unverified (not standalone, imports `TwinLetters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwinLetters'

- `twin_bound` · line 10 · unverified · axioms unavailable

```lean
theorem twin_bound (hl : p ≤ p^k) (hk : 6 ≤ p^k) (ha : p^k ≤ q) :
    r ≤ q+2*p^k
```

- `dichotomy` · line 33 · unverified · axioms unavailable

```lean
theorem dichotomy : p=3 ∨ 7 ≤ p
```

- `nearby` · line 40 · unverified · axioms unavailable

```lean
theorem nearby (hp : 7 ≤ p) : r ≤ q+2*p
```

- `distance_small` · line 43 · unverified · axioms unavailable

```lean
theorem distance_small (hq : 9 ≤ q) : r ≤ q+2*max p 9
```

### [`Area.lean`](lean/unverified/Area.lean)

**unverified (not standalone, imports `Slots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slots'

- `enough_middle` · line 5 · unverified · axioms unavailable

```lean
theorem enough_middle {x y k t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y) (hk : t*(t+3) ≤ 4*k) :
    t*(x+y+t) ≤ k*x*y
```

- `area_split` · line 19 · unverified · axioms unavailable

```lean
theorem area_split {M x y k l r s t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y
```

- `area_top` · line 36 · unverified · axioms unavailable

```lean
theorem area_top {M k l s t : ℕ} (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (2+(4+t))^2+5*l*2*(4+t))
    (hs : k*(M+(4+t)^2) ≤ 5*s*(4+t)^2) : M ≤ 40*(l+s+1)
```

### [`Areatest.lean`](lean/unverified/Areatest.lean)

**unverified (not standalone, imports `Slots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slots'

- `enough_middle` · line 5 · unverified · axioms unavailable

```lean
theorem enough_middle {x y k t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y) (hk : t*(t+3) ≤ 4*k) :
    t*(x+y+t) ≤ k*x*y
```

- `area_split` · line 19 · unverified · axioms unavailable

```lean
theorem area_split {M x y k l r s t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y
```

- `area_top` · line 36 · unverified · axioms unavailable

```lean
theorem area_top {M k l s t : ℕ} (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (2+(4+t))^2+5*l*2*(4+t))
    (hs : k*(M+(4+t)^2) ≤ 5*s*(4+t)^2) : M ≤ 40*(l+s+1)
```

### [`Asym.lean`](lean/unverified/Asym.lean)

**unverified (not standalone, imports `Density.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Density'

- `smallSet_next` · line 5 · unverified · axioms unavailable

```lean
theorem smallSet_next (n : ℕ) :
    smallSet (n+1) = if (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (smallSet n) else smallSet n
```

- `smallSet_even` · line 29 · unverified · axioms unavailable

```lean
theorem smallSet_even (n : ℕ) : smallSet (2*n+2) = smallSet (2*n+1)
```

- `smallSet_one` · line 35 · unverified · axioms unavailable

```lean
theorem smallSet_one : smallSet 1 = ∅
```

- `sieve_square` · line 42 · unverified · axioms unavailable

```lean
theorem sieve_square (n : ℕ) :
    sieveD (smallSet (2*n+1)) ^ 2 ≤ (2*n+1)*sieveA (smallSet (2*n+1)) ^ 2
```

- `sieve_general_ratio` · line 59 · unverified · axioms unavailable

```lean
theorem sieve_general_ratio (R : ℕ) :
    R * sieveD (smallSet (2*R^2+1)) ≤ (2*R^2+1)*sieveA (smallSet (2*R^2+1))
```

- `Cycle.half_time` · line 67 · unverified · axioms unavailable

```lean
theorem Cycle.half_time {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (R : ℕ) :
    (2*R+1)*T b n+(2*R^2+1) ≤ (R+1)*X b + R*B b +
      (2*R^2+1)*2^(smallSet (2*R^2+1)).card
```

- `sieve_sqrt_bound` · line 73 · unverified · axioms unavailable

```lean
theorem sieve_sqrt_bound {b R : ℕ} (hp : 13*R^2 ≤ X b) : R*B b ≤ X b
```

- `half_time_eventually` · line 83 · unverified · axioms unavailable

```lean
theorem half_time_eventually (L : ℕ) : ∃ P : ℕ, ∀ b n, P ≤ X b →
    Cycle b n → ¬(X n).Prime → 2*L*T b n ≤ (L+1)*X b
```

### [`Asymtest.lean`](lean/unverified/Asymtest.lean)

**unverified (not standalone, imports `Density.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Density'

- `smallSet_next` · line 5 · unverified · axioms unavailable

```lean
theorem smallSet_next (n : ℕ) :
    smallSet (n+1) = if (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (smallSet n) else smallSet n
```

- `smallSet_even` · line 29 · unverified · axioms unavailable

```lean
theorem smallSet_even (n : ℕ) : smallSet (2*n+2) = smallSet (2*n+1)
```

- `smallSet_one` · line 35 · unverified · axioms unavailable

```lean
theorem smallSet_one : smallSet 1 = ∅
```

- `sieve_square` · line 42 · unverified · axioms unavailable

```lean
theorem sieve_square (n : ℕ) :
    sieveD (smallSet (2*n+1)) ^ 2 ≤ (2*n+1)*sieveA (smallSet (2*n+1)) ^ 2
```

- `sieve_general_ratio` · line 59 · unverified · axioms unavailable

```lean
theorem sieve_general_ratio (R : ℕ) :
    R * sieveD (smallSet (2*R^2+1)) ≤ (2*R^2+1)*sieveA (smallSet (2*R^2+1))
```

- `Cycle.half_time` · line 67 · unverified · axioms unavailable

```lean
theorem Cycle.half_time {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (R : ℕ) :
    (2*R+1)*T b n+(2*R^2+1) ≤ (R+1)*X b + R*B b +
      (2*R^2+1)*2^(smallSet (2*R^2+1)).card
```

- `sieve_sqrt_bound` · line 73 · unverified · axioms unavailable

```lean
theorem sieve_sqrt_bound {b R : ℕ} (hp : 13*R^2 ≤ X b) : R*B b ≤ X b
```

- `half_time_eventually` · line 83 · unverified · axioms unavailable

```lean
theorem half_time_eventually (L : ℕ) : ∃ P : ℕ, ∀ b n, P ≤ X b →
    Cycle b n → ¬(X n).Prime → 2*L*T b n ≤ (L+1)*X b
```

### [`AtLevel.lean`](lean/unverified/AtLevel.lean)

**unverified (not standalone, imports `ShortBranch.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortBranch'

- `below_reset` · line 15 · unverified · axioms unavailable

```lean
theorem below_reset (hj : j ∈ events b n) : g j < X b
```

- `level_three` · line 30 · unverified · axioms unavailable

```lean
theorem level_three (hp : (X b).Prime) (hj : j ∈ events b n)
    (he : jumpLevel j=6*X b) : g j=3
```

- `past_shift` · line 42 · unverified · axioms unavailable

```lean
theorem past_shift (hi : b ≤ i) (hn : i < n)
    (ht : i=b+t) (he : jumpLevel i=6*X b+5*u) :
    postShift i+u=12*t
```

- `lifting_start` · line 48 · unverified · axioms unavailable

```lean
theorem lifting_start (w : LiftStep b n b j) :
    j=b+2 ∧ g j=3 ∧ jumpLevel j=6*X b ∧ X b%3=1
```

### [`AtLeveltest.lean`](lean/unverified/AtLeveltest.lean)

**unverified (not standalone, imports `ShortBranch.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortBranch'

- `below_reset` · line 15 · unverified · axioms unavailable

```lean
theorem below_reset (hj : j ∈ events b n) : g j < X b
```

- `level_three` · line 30 · unverified · axioms unavailable

```lean
theorem level_three (hp : (X b).Prime) (hj : j ∈ events b n)
    (he : jumpLevel j=6*X b) : g j=3
```

- `past_shift` · line 42 · unverified · axioms unavailable

```lean
theorem past_shift (hi : b ≤ i) (hn : i < n)
    (ht : i=b+t) (he : jumpLevel i=6*X b+5*u) :
    postShift i+u=12*t
```

- `lifting_start` · line 48 · unverified · axioms unavailable

```lean
theorem lifting_start (w : LiftStep b n b j) :
    j=b+2 ∧ g j=3 ∧ jumpLevel j=6*X b ∧ X b%3=1
```

### [`AvoidEleven.lean`](lean/unverified/AvoidEleven.lean)

**unverified (not standalone, imports `GapEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapEleven'

- `jump_residues` · line 13 · unverified · axioms unavailable

```lean
theorem jump_residues : ∀ a t : Fin 11, t.val ≠ 0 →
    ∃ k : Fin 5, ¬ blocked (a.val+t.val*k.val)
```

- `safe_jump` · line 16 · unverified · axioms unavailable

```lean
theorem safe_jump (ht : t%11 ≠ 0) (a : ℕ) :
    ∃ k < 5, ¬blocked (a+t*k)
```

- `safe_residue` · line 26 · unverified · axioms unavailable

```lean
theorem safe_residue (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) (c : ℕ) :
    ∃ z<5*M, M ∣ c+10*z ∧ ¬blocked (c+10*z)
```

- `safe_pay` · line 38 · unverified · axioms unavailable

```lean
theorem safe_pay (h : Word c u) (hl : ∀ r ∈ u, smallThree r)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : keptLarge M t)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance u ≤ z
```

### [`AvoidEleventest.lean`](lean/unverified/AvoidEleventest.lean)

**unverified (not standalone, imports `GapEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapEleven'

- `jump_residues` · line 13 · unverified · axioms unavailable

```lean
theorem jump_residues : ∀ a t : Fin 11, t.val ≠ 0 →
    ∃ k : Fin 5, ¬ blocked (a.val+t.val*k.val)
```

- `safe_jump` · line 16 · unverified · axioms unavailable

```lean
theorem safe_jump (ht : t%11 ≠ 0) (a : ℕ) :
    ∃ k < 5, ¬blocked (a+t*k)
```

- `safe_residue` · line 26 · unverified · axioms unavailable

```lean
theorem safe_residue (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) (c : ℕ) :
    ∃ z<5*M, M ∣ c+10*z ∧ ¬blocked (c+10*z)
```

- `safe_pay` · line 38 · unverified · axioms unavailable

```lean
theorem safe_pay (h : Word c u) (hl : ∀ r ∈ u, smallThree r)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : keptLarge M t)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance u ≤ z
```

### [`AvoidSquare.lean`](lean/unverified/AvoidSquare.lean)

**unverified (not standalone, imports `ReturnSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ReturnSlot'

- `unique_barred` · line 11 · unverified · axioms unavailable

```lean
theorem unique_barred (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hi : i < a) (hk : k < a)
    (h1 : a^2 ∣ X (t+M*i+a*j)) (h2 : a^2 ∣ X (t+M*k+a*j)) : i=k
```

- `barred_card` · line 28 · unverified · axioms unavailable

```lean
theorem barred_card (t F : ℕ) (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hn : N ≤ a) : (barred t M a N F).card ≤ F
```

- `no_square` · line 44 · unverified · axioms unavailable

```lean
theorem no_square (hc : a.Coprime 10) (ht : a ∣ X (t+M*i))
    (hi : i < N) (he : i ∉ barred t M a N F) (hs : t+M*i < s) (hb : s ≤ t+M*i+F*a) :
    ¬ a^2 ∣ X s
```

### [`AvoidSquaretest.lean`](lean/unverified/AvoidSquaretest.lean)

**unverified (not standalone, imports `ReturnSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ReturnSlot'

- `unique_barred` · line 11 · unverified · axioms unavailable

```lean
theorem unique_barred (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hi : i < a) (hk : k < a)
    (h1 : a^2 ∣ X (t+M*i+a*j)) (h2 : a^2 ∣ X (t+M*k+a*j)) : i=k
```

- `barred_card` · line 28 · unverified · axioms unavailable

```lean
theorem barred_card (t F : ℕ) (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hn : N ≤ a) : (barred t M a N F).card ≤ F
```

- `no_square` · line 44 · unverified · axioms unavailable

```lean
theorem no_square (hc : a.Coprime 10) (ht : a ∣ X (t+M*i))
    (hi : i < N) (he : i ∉ barred t M a N F) (hs : t+M*i < s) (hb : s ≤ t+M*i+F*a) :
    ¬ a^2 ∣ X s
```

### [`BalanceLimits.lean`](lean/unverified/BalanceLimits.lean)

**unverified (not standalone, imports `BalanceLink.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalanceLink'

- `fraction_content` · line 8 · unverified · axioms unavailable

```lean
theorem fraction_content {x y : ℕ} (h : x*d=y*w) :
    x*(w.gcd d) = w*(x.gcd y)
```

- `balance_content` · line 16 · unverified · axioms unavailable

```lean
theorem balance_content (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A
```

- `balance_cap` · line 35 · unverified · axioms unavailable

```lean
theorem balance_cap (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    hQuot k ≤ hSlack i j*Passage.span (hQuot j) (j-i) (k-j)*hSlack j k
```

- `double_balance` · line 50 · unverified · axioms unavailable

```lean
theorem double_balance (hi : b < i) (hw : Nearest b n i j k) (hv : Nearest b n j k l)
    (he : turnLeft i j k=turnRight i j k) (hf : turnLeft j k l=turnRight j k l) :
    hQuot j*hQuot k*Passage.deficit (hQuot j) (j-i) (k-j)*hSlack k l*
      Passage.span (hQuot k) (k-j) (l-k) =
    (hQuot j+1)*(hQuot k+1)*Passage.deficit (hQuot k) (k-j) (l-k)*hSlack i j*
      Passage.span (hQuot j) (j-i) (k-j)
```

### [`BalanceLimitstest.lean`](lean/unverified/BalanceLimitstest.lean)

**unverified (not standalone, imports `BalanceLink.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalanceLink'

- `fraction_content` · line 8 · unverified · axioms unavailable

```lean
theorem fraction_content {x y : ℕ} (h : x*d=y*w) :
    x*(w.gcd d) = w*(x.gcd y)
```

- `balance_content` · line 16 · unverified · axioms unavailable

```lean
theorem balance_content (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A
```

- `balance_cap` · line 35 · unverified · axioms unavailable

```lean
theorem balance_cap (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    hQuot k ≤ hSlack i j*Passage.span (hQuot j) (j-i) (k-j)*hSlack j k
```

- `double_balance` · line 50 · unverified · axioms unavailable

```lean
theorem double_balance (hi : b < i) (hw : Nearest b n i j k) (hv : Nearest b n j k l)
    (he : turnLeft i j k=turnRight i j k) (hf : turnLeft j k l=turnRight j k l) :
    hQuot j*hQuot k*Passage.deficit (hQuot j) (j-i) (k-j)*hSlack k l*
      Passage.span (hQuot k) (k-j) (l-k) =
    (hQuot j+1)*(hQuot k+1)*Passage.deficit (hQuot k) (k-j) (l-k)*hSlack i j*
      Passage.span (hQuot j) (j-i) (k-j)
```

### [`BalanceLink.lean`](lean/unverified/BalanceLink.lean)

**unverified (not standalone, imports `BalancedPass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalancedPass'

- `hQuot_coprime` · line 11 · unverified · axioms unavailable

```lean
theorem hQuot_coprime (hi : b < i) (hn : i < n) : (hQuot i).Coprime (denom i)
```

- `det_hgcd` · line 20 · unverified · axioms unavailable

```lean
theorem det_hgcd (hi : b < i) (hij : i < j) (hn : j < n) :
    (hQuot j).gcd (detGap i j) = (hQuot j).gcd (hQuot i+1)
```

- `balance_formula` · line 35 · unverified · axioms unavailable

```lean
theorem balance_formula (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A
```

### [`BalanceLinktest.lean`](lean/unverified/BalanceLinktest.lean)

**unverified (not standalone, imports `BalancedPass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalancedPass'

- `hQuot_coprime` · line 11 · unverified · axioms unavailable

```lean
theorem hQuot_coprime (hi : b < i) (hn : i < n) : (hQuot i).Coprime (denom i)
```

- `det_hgcd` · line 20 · unverified · axioms unavailable

```lean
theorem det_hgcd (hi : b < i) (hij : i < j) (hn : j < n) :
    (hQuot j).gcd (detGap i j) = (hQuot j).gcd (hQuot i+1)
```

- `balance_formula` · line 35 · unverified · axioms unavailable

```lean
theorem balance_formula (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A
```

### [`Balanced.lean`](lean/unverified/Balanced.lean)

**unverified (not standalone, imports `Mirror.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Mirror'

- `value_parity` · line 5 · unverified · axioms unavailable

```lean
theorem value_parity {t : ℕ} (ht : 1 ≤ t) : a t % 2 = t % 2
```

- `center_mod` · line 16 · unverified · axioms unavailable

```lean
theorem center_mod {j : ℕ} (hj : 1 ≤ j) (hd : 2 * a j = X j + g j) :
    g j % 4 = 3
```

- `mirror_common` · line 21 · unverified · axioms unavailable

```lean
theorem mirror_common {i j k : ℕ} (hl : i < j) (he : j-i=k-j) :
    (g i).gcd (g k) ∣ k-j
```

- `prev_drift` · line 32 · unverified · axioms unavailable

```lean
theorem prev_drift {k : ℕ} (hb : b < k) (hn : k ≤ n) :
    drift (prevJump b n k+1) k = 0
```

- `balanced_common` · line 41 · unverified · axioms unavailable

```lean
theorem balanced_common {i j k : ℕ} (hl : i < j) (hk : k ∈ events b n)
    (hp : prevJump b n k = j) (he : j-i=k-j) (hc : ¬ (g i).Coprime (g k)) :
    (g i).gcd (g k) = k-j ∧ (k-j).Prime ∧ k-j ∣ X j
```

- `balanced_fork` · line 65 · unverified · axioms unavailable

```lean
theorem balanced_fork {i j k : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hi : prevJump b n j = i) (hp : prevJump b n k = j)
    (he : j-i=k-j) (hd : 2 * a j = X j + g j) :
    g i * g k ∣ g j + 12*(k-j) - 2 ∨
      (k-j).Prime ∧ k-j ∣ g j - 2 ∧ k-j ∣ denom j
```

### [`BalancedPass.lean`](lean/unverified/BalancedPass.lean)

**unverified (not standalone, imports `PassageCube.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PassageCube'

- `deficit_formula` · line 12 · unverified · axioms unavailable

```lean
theorem deficit_formula (ha : s+1=11*α) (hb : t+1=11*β) :
    v*α*t + (v*α+β*s) = (v+1)*β*s + v*β
```

- `deficit_sum` · line 16 · unverified · axioms unavailable

```lean
theorem deficit_sum (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D)) :
    0 < deficit v α β ∧ s*t*(w*d+u*D)=10*u*w*deficit v α β
```

- `solve` · line 31 · unverified · axioms unavailable

```lean
theorem solve (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D))
    (hc : v*w*t*d=(v+1)*u*s*D) :
    0 < deficit v α β ∧ t*span v α β*d=10*u*(v+1)*deficit v α β ∧
      s*span v α β*D=10*v*w*deficit v α β
```

### [`BalancedPasstest.lean`](lean/unverified/BalancedPasstest.lean)

**unverified (not standalone, imports `PassageCube.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PassageCube'

- `deficit_formula` · line 12 · unverified · axioms unavailable

```lean
theorem deficit_formula (ha : s+1=11*α) (hb : t+1=11*β) :
    v*α*t + (v*α+β*s) = (v+1)*β*s + v*β
```

- `deficit_sum` · line 16 · unverified · axioms unavailable

```lean
theorem deficit_sum (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D)) :
    0 < deficit v α β ∧ s*t*(w*d+u*D)=10*u*w*deficit v α β
```

- `solve` · line 31 · unverified · axioms unavailable

```lean
theorem solve (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D))
    (hc : v*w*t*d=(v+1)*u*s*D) :
    0 < deficit v α β ∧ t*span v α β*d=10*u*(v+1)*deficit v α β ∧
      s*span v α β*D=10*v*w*deficit v α β
```

### [`Balancedtest.lean`](lean/unverified/Balancedtest.lean)

**unverified (not standalone, imports `Mirror.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Mirror'

- `value_parity` · line 5 · unverified · axioms unavailable

```lean
theorem value_parity {t : ℕ} (ht : 1 ≤ t) : a t % 2 = t % 2
```

- `center_mod` · line 16 · unverified · axioms unavailable

```lean
theorem center_mod {j : ℕ} (hj : 1 ≤ j) (hd : 2 * a j = X j + g j) :
    g j % 4 = 3
```

- `mirror_common` · line 21 · unverified · axioms unavailable

```lean
theorem mirror_common {i j k : ℕ} (hl : i < j) (he : j-i=k-j) :
    (g i).gcd (g k) ∣ k-j
```

- `prev_drift` · line 32 · unverified · axioms unavailable

```lean
theorem prev_drift {k : ℕ} (hb : b < k) (hn : k ≤ n) :
    drift (prevJump b n k+1) k = 0
```

- `balanced_common` · line 41 · unverified · axioms unavailable

```lean
theorem balanced_common {i j k : ℕ} (hl : i < j) (hk : k ∈ events b n)
    (hp : prevJump b n k = j) (he : j-i=k-j) (hc : ¬ (g i).Coprime (g k)) :
    (g i).gcd (g k) = k-j ∧ (k-j).Prime ∧ k-j ∣ X j
```

- `balanced_fork` · line 65 · unverified · axioms unavailable

```lean
theorem balanced_fork {i j k : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hi : prevJump b n j = i) (hp : prevJump b n k = j)
    (he : j-i=k-j) (hd : 2 * a j = X j + g j) :
    g i * g k ∣ g j + 12*(k-j) - 2 ∨
      (k-j).Prime ∧ k-j ∣ g j - 2 ∧ k-j ∣ denom j
```

### [`BarrierPlan.lean`](lean/unverified/BarrierPlan.lean)

**unverified (not standalone, imports `GapPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapPair'

- `skip_holes` · line 8 · unverified · axioms unavailable

```lean
theorem skip_holes (hqt : q.Coprime t) (hk : k ≤ q) (hf : F.card < k) (a : ℕ) :
    ∃ i < k, (a+t*i)%q ∉ F
```

- `BarrierPlan.choose` · line 34 · unverified · axioms unavailable

```lean
theorem BarrierPlan.choose (f : BarrierPlan A q a U W k F) (hm : 0<M) (hp : M.Coprime 10)
    (hn : q.Coprime (10*M)) (c : ℕ) :
    ∃ z<k*M, M ∣ c+10*z ∧ (c+10*z+a)%q ∉ F
```

- `BarrierPlan.pay` · line 48 · unverified · axioms unavailable

```lean
theorem BarrierPlan.pay (f : BarrierPlan A q a U W k F) (h : Word c u)
    (hl : ∀ x ∈ u, A x) (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : U≤t ∧ t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : U≤r ∧ r ∣ M) :
    distance u ≤ z
```

- `plan_front` · line 72 · unverified · axioms unavailable

```lean
theorem plan_front (hl : ∀ r ∈ l, A r ∨ (U≤r ∧ r ∣ M)) :
    (∀ r ∈ l, A r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, A t) ∧ (U≤r ∧ r ∣ M)
```

- `BarrierPlan.chain` · line 93 · unverified · axioms unavailable

```lean
theorem BarrierPlan.chain (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : (U≤r ∧ r ∣ M)) :
    distance l ≤ z+W
```

- `BarrierPlan.bound` · line 116 · unverified · axioms unavailable

```lean
theorem BarrierPlan.bound (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hm : 0<M) (hp : M.Coprime 10) (hn : q.Coprime (10*M)) :
    distance l < k*M+2*W
```

- `pair_plan` · line 138 · unverified · axioms unavailable

```lean
theorem pair_plan (hp : 3≤p) (hq : p<q) (hq' : 5≤q)
    (hu : p≤U) (hw : q+2*p ≤ 2*U+3) :
    BarrierPlan (pairLetters p q) q (10*(p-2)) U (q+2*p-3) (pairTries p)
      (forbiddenPair p q)
```

### [`BarrierPlantest.lean`](lean/unverified/BarrierPlantest.lean)

**unverified (not standalone, imports `GapPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapPair'

- `skip_holes` · line 8 · unverified · axioms unavailable

```lean
theorem skip_holes (hqt : q.Coprime t) (hk : k ≤ q) (hf : F.card < k) (a : ℕ) :
    ∃ i < k, (a+t*i)%q ∉ F
```

- `BarrierPlan.choose` · line 34 · unverified · axioms unavailable

```lean
theorem BarrierPlan.choose (f : BarrierPlan A q a U W k F) (hm : 0<M) (hp : M.Coprime 10)
    (hn : q.Coprime (10*M)) (c : ℕ) :
    ∃ z<k*M, M ∣ c+10*z ∧ (c+10*z+a)%q ∉ F
```

- `BarrierPlan.pay` · line 48 · unverified · axioms unavailable

```lean
theorem BarrierPlan.pay (f : BarrierPlan A q a U W k F) (h : Word c u)
    (hl : ∀ x ∈ u, A x) (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : U≤t ∧ t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : U≤r ∧ r ∣ M) :
    distance u ≤ z
```

- `plan_front` · line 72 · unverified · axioms unavailable

```lean
theorem plan_front (hl : ∀ r ∈ l, A r ∨ (U≤r ∧ r ∣ M)) :
    (∀ r ∈ l, A r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, A t) ∧ (U≤r ∧ r ∣ M)
```

- `BarrierPlan.chain` · line 93 · unverified · axioms unavailable

```lean
theorem BarrierPlan.chain (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : (U≤r ∧ r ∣ M)) :
    distance l ≤ z+W
```

- `BarrierPlan.bound` · line 116 · unverified · axioms unavailable

```lean
theorem BarrierPlan.bound (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hm : 0<M) (hp : M.Coprime 10) (hn : q.Coprime (10*M)) :
    distance l < k*M+2*W
```

- `pair_plan` · line 138 · unverified · axioms unavailable

```lean
theorem pair_plan (hp : 3≤p) (hq : p<q) (hq' : 5≤q)
    (hu : p≤U) (hw : q+2*p ≤ 2*U+3) :
    BarrierPlan (pairLetters p q) q (10*(p-2)) U (q+2*p-3) (pairTries p)
      (forbiddenPair p q)
```

### [`BetterCount.lean`](lean/unverified/BetterCount.lean)

**unverified (not standalone, imports `PlateauTotal.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauTotal'

- `weighted_sharp` · line 4 · unverified · axioms unavailable

```lean
theorem weighted_sharp {b n N : ℕ} (h : Cycle b n) {E : Finset ℕ}
    (hc : 2 * 21^N * expense E b n ≤ 20^N * X b)
    (hl : 1200 ≤ N) : N^2 < 3875 * E.card
```

- `sharp_number` · line 17 · unverified · axioms unavailable

```lean
theorem sharp_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 3875*E.card
```

- `sharp_heavy` · line 39 · unverified · axioms unavailable

```lean
theorem sharp_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*G b n
```

- `sharp_width` · line 55 · unverified · axioms unavailable

```lean
theorem sharp_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(exceptional b n).card
```

- `feedback_sharp` · line 73 · unverified · axioms unavailable

```lean
theorem feedback_sharp {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(giant b n).card
```

### [`BetterCounttest.lean`](lean/unverified/BetterCounttest.lean)

**unverified (not standalone, imports `PlateauTotal.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauTotal'

- `weighted_sharp` · line 4 · unverified · axioms unavailable

```lean
theorem weighted_sharp {b n N : ℕ} (h : Cycle b n) {E : Finset ℕ}
    (hc : 2 * 21^N * expense E b n ≤ 20^N * X b)
    (hl : 1200 ≤ N) : N^2 < 3875 * E.card
```

- `sharp_number` · line 17 · unverified · axioms unavailable

```lean
theorem sharp_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 3875*E.card
```

- `sharp_heavy` · line 39 · unverified · axioms unavailable

```lean
theorem sharp_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*G b n
```

- `sharp_width` · line 55 · unverified · axioms unavailable

```lean
theorem sharp_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(exceptional b n).card
```

- `feedback_sharp` · line 73 · unverified · axioms unavailable

```lean
theorem feedback_sharp {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(giant b n).card
```

### [`BlockEleven.lean`](lean/unverified/BlockEleven.lean)

**unverified (not standalone, imports `AvoidEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AvoidEleven'

- `safe_continue` · line 8 · unverified · axioms unavailable

```lean
theorem safe_continue (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance l ≤ z+26
```

- `barrier_eleven` · line 31 · unverified · axioms unavailable

```lean
theorem barrier_eleven (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) :
    distance l < 5*M+52
```

### [`BlockEleventest.lean`](lean/unverified/BlockEleventest.lean)

**unverified (not standalone, imports `AvoidEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AvoidEleven'

- `safe_continue` · line 8 · unverified · axioms unavailable

```lean
theorem safe_continue (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance l ≤ z+26
```

- `barrier_eleven` · line 31 · unverified · axioms unavailable

```lean
theorem barrier_eleven (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) :
    distance l < 5*M+52
```

### [`Bounds.lean`](lean/unverified/Bounds.lean)

**unverified (not standalone, imports `PrefixNext.lean`, `Ranks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ranks'

- `starts_after` · line 12 · unverified · axioms unavailable

```lean
theorem starts_after (hc : ¬(X n).Prime) : N₂ ≤ b
```

- `wide` · line 19 · unverified · axioms unavailable

```lean
theorem wide {k w j : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j) (hj : j ≤ 2^k)
    (hw : 12*(2^w*(14+2*w*k)*(j+1))^2 < X N₂) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ w < S.card
```

- `width68` · line 30 · unverified · axioms unavailable

```lean
theorem width68 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 67 < S.card
```

- `width78` · line 35 · unverified · axioms unavailable

```lean
theorem width78 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 77 < S.card
```

- `prime_of_thin` · line 40 · unverified · axioms unavailable

```lean
theorem prime_of_thin (hk : K b n ≤ 10^9) (hw : thin b n 67) : (X n).Prime
```

### [`Boundstest.lean`](lean/unverified/Boundstest.lean)

**unverified (not standalone, imports `PrefixNext.lean`, `Ranks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ranks'

- `starts_after` · line 12 · unverified · axioms unavailable

```lean
theorem starts_after (hc : ¬(X n).Prime) : N₂ ≤ b
```

- `wide` · line 19 · unverified · axioms unavailable

```lean
theorem wide {k w j : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j) (hj : j ≤ 2^k)
    (hw : 12*(2^w*(14+2*w*k)*(j+1))^2 < X N₂) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ w < S.card
```

- `width68` · line 30 · unverified · axioms unavailable

```lean
theorem width68 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 67 < S.card
```

- `width78` · line 35 · unverified · axioms unavailable

```lean
theorem width78 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 77 < S.card
```

- `prime_of_thin` · line 40 · unverified · axioms unavailable

```lean
theorem prime_of_thin (hk : K b n ≤ 10^9) (hw : thin b n 67) : (X n).Prime
```

### [`CapLower.lean`](lean/unverified/CapLower.lean)

**unverified (not standalone, imports `TruncScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TruncScale'

- `cap_card` · line 6 · unverified · axioms unavailable

```lean
theorem cap_card (b n w : ℕ) : (aboveSize b n w).card*w ≤ cappedMass b n w
```

- `cap_info` · line 20 · unverified · axioms unavailable

```lean
theorem cap_info (hc : ¬(X n).Prime) (hw : B b ≤ w) (hm : cappedMass b n w < m*w) :
    (aboveSize b n w).card < m ∧ expense (aboveSize b n w) b n ≤ (12*m+12)*w
```

- `cap_quadratic` · line 31 · unverified · axioms unavailable

```lean
theorem cap_quadratic (hc : ¬(X n).Prime) (hw : B b ≤ w) (hu : 3 ≤ u)
    (hp : 2^(5*u+1)*((12*u^2+12)*w) ≤ X b) :
    u^2*w ≤ cappedMass b n w
```

- `cap_sharp` · line 42 · unverified · axioms unavailable

```lean
theorem cap_sharp (hc : ¬(X n).Prime) (hw : B b ≤ w)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 2*21^N*((12*m+12)*w) ≤ 20^N*X b) : m*w ≤ cappedMass b n w
```

- `cap_number` · line 50 · unverified · axioms unavailable

```lean
theorem cap_number (hc : ¬(X n).Prime) (hs : 1 ≤ s)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 12*(2*21^N*((12*m+12)*s))^2 ≤ (20^N)^2*X N₂) :
    m*(s*B b) ≤ cappedMass b n (s*B b)
```

- `cap480` · line 60 · unverified · axioms unavailable

```lean
theorem cap480 (hc : ¬(X n).Prime) : 480*B b ≤ cappedMass b n (B b)
```

- `cap406` · line 64 · unverified · axioms unavailable

```lean
theorem cap406 (hc : ¬(X n).Prime) : 406*(256*B b) ≤ cappedMass b n (256*B b)
```

- `cap380` · line 67 · unverified · axioms unavailable

```lean
theorem cap380 (hc : ¬(X n).Prime) : 380*(2048*B b) ≤ cappedMass b n (2048*B b)
```

### [`CapLowertest.lean`](lean/unverified/CapLowertest.lean)

**unverified (not standalone, imports `TruncScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TruncScale'

- `cap_card` · line 6 · unverified · axioms unavailable

```lean
theorem cap_card (b n w : ℕ) : (aboveSize b n w).card*w ≤ cappedMass b n w
```

- `cap_info` · line 20 · unverified · axioms unavailable

```lean
theorem cap_info (hc : ¬(X n).Prime) (hw : B b ≤ w) (hm : cappedMass b n w < m*w) :
    (aboveSize b n w).card < m ∧ expense (aboveSize b n w) b n ≤ (12*m+12)*w
```

- `cap_quadratic` · line 31 · unverified · axioms unavailable

```lean
theorem cap_quadratic (hc : ¬(X n).Prime) (hw : B b ≤ w) (hu : 3 ≤ u)
    (hp : 2^(5*u+1)*((12*u^2+12)*w) ≤ X b) :
    u^2*w ≤ cappedMass b n w
```

- `cap_sharp` · line 42 · unverified · axioms unavailable

```lean
theorem cap_sharp (hc : ¬(X n).Prime) (hw : B b ≤ w)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 2*21^N*((12*m+12)*w) ≤ 20^N*X b) : m*w ≤ cappedMass b n w
```

- `cap_number` · line 50 · unverified · axioms unavailable

```lean
theorem cap_number (hc : ¬(X n).Prime) (hs : 1 ≤ s)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 12*(2*21^N*((12*m+12)*s))^2 ≤ (20^N)^2*X N₂) :
    m*(s*B b) ≤ cappedMass b n (s*B b)
```

- `cap480` · line 60 · unverified · axioms unavailable

```lean
theorem cap480 (hc : ¬(X n).Prime) : 480*B b ≤ cappedMass b n (B b)
```

- `cap406` · line 64 · unverified · axioms unavailable

```lean
theorem cap406 (hc : ¬(X n).Prime) : 406*(256*B b) ≤ cappedMass b n (256*B b)
```

- `cap380` · line 67 · unverified · axioms unavailable

```lean
theorem cap380 (hc : ¬(X n).Prime) : 380*(2048*B b) ≤ cappedMass b n (2048*B b)
```

### [`CapMass.lean`](lean/unverified/CapMass.lean)

**unverified (not standalone, imports `CapPairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapPairs'

- `mass_cons` · line 13 · unverified · axioms unavailable

```lean
theorem mass_cons : mass v (x::l) = min x v + mass v l
```

- `bill_cons` · line 15 · unverified · axioms unavailable

```lean
theorem bill_cons : bill d v (x::l) = (if d ∣ x then min d v else 0) + bill d v l
```

- `charge_future` · line 18 · unverified · axioms unavailable

```lean
theorem charge_future (hl : Logbook u t l) (hu : u ≤ t) (ht : t ≤ y) (hd : d ∣ g y) :
    u + bill d v l ≤ y
```

- `charge_span` · line 31 · unverified · axioms unavailable

```lean
theorem charge_span (hl : Logbook u t l)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v) :
    bill d v l ≤ 2*v
```

- `billed` · line 45 · unverified · axioms unavailable

```lean
theorem billed (hf : ∀ x ∈ l, ∃ d ∈ A, d ∣ x ∧ min x v ≤ d) :
    mass v l ≤ ∑ d ∈ A, bill d v l
```

- `mass_span` · line 59 · unverified · axioms unavailable

```lean
theorem mass_span (hl : Logbook u t l) (h : Word c l) (hh : 2 ≤ l.length)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v)
    (ha : ∀ x ∈ l, usesPrimes A x) (hc : A.card ≤ 3) (hm : v ≤ 2^m) :
    mass v l ≤ (1+3*(m+1))^2*(2*v)
```

### [`CapMasstest.lean`](lean/unverified/CapMasstest.lean)

**unverified (not standalone, imports `CapPairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapPairs'

- `mass_cons` · line 13 · unverified · axioms unavailable

```lean
theorem mass_cons : mass v (x::l) = min x v + mass v l
```

- `bill_cons` · line 15 · unverified · axioms unavailable

```lean
theorem bill_cons : bill d v (x::l) = (if d ∣ x then min d v else 0) + bill d v l
```

- `charge_future` · line 18 · unverified · axioms unavailable

```lean
theorem charge_future (hl : Logbook u t l) (hu : u ≤ t) (ht : t ≤ y) (hd : d ∣ g y) :
    u + bill d v l ≤ y
```

- `charge_span` · line 31 · unverified · axioms unavailable

```lean
theorem charge_span (hl : Logbook u t l)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v) :
    bill d v l ≤ 2*v
```

- `billed` · line 45 · unverified · axioms unavailable

```lean
theorem billed (hf : ∀ x ∈ l, ∃ d ∈ A, d ∣ x ∧ min x v ≤ d) :
    mass v l ≤ ∑ d ∈ A, bill d v l
```

- `mass_span` · line 59 · unverified · axioms unavailable

```lean
theorem mass_span (hl : Logbook u t l) (h : Word c l) (hh : 2 ≤ l.length)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v)
    (ha : ∀ x ∈ l, usesPrimes A x) (hc : A.card ≤ 3) (hm : v ≤ 2^m) :
    mass v l ≤ (1+3*(m+1))^2*(2*v)
```

### [`CapPairs.lean`](lean/unverified/CapPairs.lean)

**unverified (not standalone, imports `SixUp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixUp'

- `pairs_card` · line 14 · unverified · axioms unavailable

```lean
theorem pairs_card (A : Finset ℕ) (m : ℕ) :
    (pairs A m).card ≤ (1+A.card*(m+1))^2
```

- `pair_product` · line 24 · unverified · axioms unavailable

```lean
theorem pair_product (hx : x ∈ powers A m) (hy : y ∈ powers A m) :
    x*y ∈ pairs A m
```

- `own_power` · line 28 · unverified · axioms unavailable

```lean
theorem own_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ powers A m
```

- `single_power` · line 32 · unverified · axioms unavailable

```lean
theorem single_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ pairs A m
```

- `cover` · line 35 · unverified · axioms unavailable

```lean
theorem cover (hx : 1 < x) (hs : usesPrimes S x) (ha : S ⊆ A)
    (hc : S.card ≤ 2) (ht : t ≤ 2^m) :
    ∃ d ∈ pairs A m, d ∣ x ∧ min x t ≤ d
```

### [`CapPairstest.lean`](lean/unverified/CapPairstest.lean)

**unverified (not standalone, imports `SixUp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixUp'

- `pairs_card` · line 14 · unverified · axioms unavailable

```lean
theorem pairs_card (A : Finset ℕ) (m : ℕ) :
    (pairs A m).card ≤ (1+A.card*(m+1))^2
```

- `pair_product` · line 24 · unverified · axioms unavailable

```lean
theorem pair_product (hx : x ∈ powers A m) (hy : y ∈ powers A m) :
    x*y ∈ pairs A m
```

- `own_power` · line 28 · unverified · axioms unavailable

```lean
theorem own_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ powers A m
```

- `single_power` · line 32 · unverified · axioms unavailable

```lean
theorem single_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ pairs A m
```

- `cover` · line 35 · unverified · axioms unavailable

```lean
theorem cover (hx : 1 < x) (hs : usesPrimes S x) (ha : S ⊆ A)
    (hc : S.card ≤ 2) (ht : t ≤ 2^m) :
    ∃ d ∈ pairs A m, d ∣ x ∧ min x t ≤ d
```

### [`Carries.lean`](lean/unverified/Carries.lean)

**unverified (not standalone, imports `DeleteMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteMany'

- `large_carry` · line 8 · unverified · axioms unavailable

```lean
theorem large_carry (hp : p.Prime) (hm : m ≤ n) (hl : n-m ≤ m)
    (hx : m < p^k) (hy : p^k ≤ n) : p ∣ n.choose m
```

- `middle_small` · line 25 · unverified · axioms unavailable

```lean
theorem middle_small (hm : m ≤ n) (he : n+1=2*m) :
    2*(n.choose m) ≤ 2^n
```

- `choose_half` · line 38 · unverified · axioms unavailable

```lean
theorem choose_half (hn : 2 ≤ n) (hm : m = (n+1)/2) :
    4^m*n.choose m ≤ 4^n
```

### [`Carriestest.lean`](lean/unverified/Carriestest.lean)

**unverified (not standalone, imports `DeleteMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteMany'

- `large_carry` · line 8 · unverified · axioms unavailable

```lean
theorem large_carry (hp : p.Prime) (hm : m ≤ n) (hl : n-m ≤ m)
    (hx : m < p^k) (hy : p^k ≤ n) : p ∣ n.choose m
```

- `middle_small` · line 25 · unverified · axioms unavailable

```lean
theorem middle_small (hm : m ≤ n) (he : n+1=2*m) :
    2*(n.choose m) ≤ 2^n
```

- `choose_half` · line 38 · unverified · axioms unavailable

```lean
theorem choose_half (hn : 2 ≤ n) (hm : m = (n+1)/2) :
    4^m*n.choose m ≤ 4^n
```

### [`Cells.lean`](lean/unverified/Cells.lean)

**unverified (not standalone, imports `Funds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Funds'

- `denom_div` · line 8 · unverified · axioms unavailable

```lean
theorem denom_div {i z L : ℕ} (hd : g i ∣ z) (hl : denom i ∣ L) :
    X i ∣ L*z
```

- `ratio_gap` · line 18 · unverified · axioms unavailable

```lean
theorem ratio_gap {p q u v L : ℕ} (hp : 0 < p) (hpq : p < q) (hu : u ≤ p)
    (hv : 0 < v) (hvu : v ≤ u) (hl : 0 < L) (hu' : p ∣ L*u) (hv' : q ∣ L*v) :
    q ≤ L*((q-p)+(u-v))
```

- `ceiling_le` · line 44 · unverified · axioms unavailable

```lean
theorem ceiling_le {x m d : ℕ} (hm : 0 < m) (h : x ≤ m*d) : ceiling x m ≤ d
```

- `denom_pos` · line 58 · unverified · axioms unavailable

```lean
theorem denom_pos {i : ℕ} (lo : b < i) (hi : i < n) : 0 < denom i
```

- `denom_gap` · line 62 · unverified · axioms unavailable

```lean
theorem denom_gap {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    X j ≤ Nat.lcm (denom i) (denom j) * (H j - (H i + g i))
```

- `toll_bound` · line 78 · unverified · axioms unavailable

```lean
theorem toll_bound {i j : ℕ} (lo : b ≤ i) (ij : i < j) (hi : j < n) :
    toll b i j + endH b i ≤ H j
```

- `previousAt_base` · line 115 · unverified · axioms unavailable

```lean
theorem previousAt_base (E : Finset ℕ) {b t : ℕ} (ht : t ≤ b+1) : previousAt E b t = b
```

- `previousAt_bound` · line 120 · unverified · axioms unavailable

```lean
theorem previousAt_bound (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    b ≤ previousAt E b t ∧ previousAt E b t < t
```

- `bills_succ` · line 127 · unverified · axioms unavailable

```lean
theorem bills_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    bills E b (t+1) = bills E b t + if selectAt E t then toll b (previousAt E b t) t else 0
```

- `fees_succ` · line 132 · unverified · axioms unavailable

```lean
theorem fees_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    fees E b (t+1) = fees E b t + if selectAt E t then min (g t) (C t/g t) else 0
```

- `bills_bound` · line 141 · unverified · axioms unavailable

```lean
theorem bills_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    bills E b t+H t ≤ 10+11*(t-(b+1))+kept E b t+endH b (previousAt E b t)
```

- `bills_total` · line 163 · unverified · axioms unavailable

```lean
theorem bills_total (E : Finset ℕ) : bills E b n ≤ 10+11*(n-(b+1))+kept E b n
```

- `fee_divisor` · line 180 · unverified · axioms unavailable

```lean
theorem fee_divisor {t : ℕ} (ht : b < t) (hi : t < n) (hg : 1 < g t) :
    1 < min (g t) (C t/g t) ∧ min (g t) (C t/g t) ∣ C t ∧
    C t / g t ≤ 11 * denom t
```

- `fees_bound` · line 200 · unverified · axioms unavailable

```lean
theorem fees_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      t-(b+1) + a t % q < kept E b t + fees E b t + q
```

- `fees_total` · line 237 · unverified · axioms unavailable

```lean
theorem fees_total (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    n-(b+1) < kept E b n + fees E b n + B b
```

- `gap_necessary` · line 249 · unverified · axioms unavailable

```lean
theorem gap_necessary (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    bills E b n < 11*B b + 12*kept E b n + 11*fees E b n
```

- `of_gap_bills` · line 257 · unverified · axioms unavailable

```lean
theorem of_gap_bills
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      ∃ E : Finset ℕ, 11*B b + 12*kept E b n + 11*fees E b n ≤ bills E b n ∨
        2^E.card*(10+22*B b+12*kept E b n) < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`Cellstest.lean`](lean/unverified/Cellstest.lean)

**unverified (not standalone, imports `Funds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Funds'

- `denom_div` · line 8 · unverified · axioms unavailable

```lean
theorem denom_div {i z L : ℕ} (hd : g i ∣ z) (hl : denom i ∣ L) :
    X i ∣ L*z
```

- `ratio_gap` · line 18 · unverified · axioms unavailable

```lean
theorem ratio_gap {p q u v L : ℕ} (hp : 0 < p) (hpq : p < q) (hu : u ≤ p)
    (hv : 0 < v) (hvu : v ≤ u) (hl : 0 < L) (hu' : p ∣ L*u) (hv' : q ∣ L*v) :
    q ≤ L*((q-p)+(u-v))
```

- `ceiling_le` · line 44 · unverified · axioms unavailable

```lean
theorem ceiling_le {x m d : ℕ} (hm : 0 < m) (h : x ≤ m*d) : ceiling x m ≤ d
```

- `denom_pos` · line 58 · unverified · axioms unavailable

```lean
theorem denom_pos {i : ℕ} (lo : b < i) (hi : i < n) : 0 < denom i
```

- `denom_gap` · line 62 · unverified · axioms unavailable

```lean
theorem denom_gap {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    X j ≤ Nat.lcm (denom i) (denom j) * (H j - (H i + g i))
```

- `toll_bound` · line 78 · unverified · axioms unavailable

```lean
theorem toll_bound {i j : ℕ} (lo : b ≤ i) (ij : i < j) (hi : j < n) :
    toll b i j + endH b i ≤ H j
```

- `previousAt_base` · line 115 · unverified · axioms unavailable

```lean
theorem previousAt_base (E : Finset ℕ) {b t : ℕ} (ht : t ≤ b+1) : previousAt E b t = b
```

- `previousAt_bound` · line 120 · unverified · axioms unavailable

```lean
theorem previousAt_bound (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    b ≤ previousAt E b t ∧ previousAt E b t < t
```

- `bills_succ` · line 127 · unverified · axioms unavailable

```lean
theorem bills_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    bills E b (t+1) = bills E b t + if selectAt E t then toll b (previousAt E b t) t else 0
```

- `fees_succ` · line 132 · unverified · axioms unavailable

```lean
theorem fees_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    fees E b (t+1) = fees E b t + if selectAt E t then min (g t) (C t/g t) else 0
```

- `bills_bound` · line 141 · unverified · axioms unavailable

```lean
theorem bills_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    bills E b t+H t ≤ 10+11*(t-(b+1))+kept E b t+endH b (previousAt E b t)
```

- `bills_total` · line 163 · unverified · axioms unavailable

```lean
theorem bills_total (E : Finset ℕ) : bills E b n ≤ 10+11*(n-(b+1))+kept E b n
```

- `fee_divisor` · line 180 · unverified · axioms unavailable

```lean
theorem fee_divisor {t : ℕ} (ht : b < t) (hi : t < n) (hg : 1 < g t) :
    1 < min (g t) (C t/g t) ∧ min (g t) (C t/g t) ∣ C t ∧
    C t / g t ≤ 11 * denom t
```

- `fees_bound` · line 200 · unverified · axioms unavailable

```lean
theorem fees_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      t-(b+1) + a t % q < kept E b t + fees E b t + q
```

- `fees_total` · line 237 · unverified · axioms unavailable

```lean
theorem fees_total (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    n-(b+1) < kept E b n + fees E b n + B b
```

- `gap_necessary` · line 249 · unverified · axioms unavailable

```lean
theorem gap_necessary (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    bills E b n < 11*B b + 12*kept E b n + 11*fees E b n
```

- `of_gap_bills` · line 257 · unverified · axioms unavailable

```lean
theorem of_gap_bills
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      ∃ E : Finset ℕ, 11*B b + 12*kept E b n + 11*fees E b n ≤ bills E b n ∨
        2^E.card*(10+22*B b+12*kept E b n) < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`CenterChain.lean`](lean/unverified/CenterChain.lean)

**unverified (not standalone, imports `Centers.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Centers'

- `no_four` · line 7 · unverified · axioms unavailable

```lean
theorem no_four (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A x d e) (I : Center r q A y e f) (J : Center q r A z f h)
    (K : Center r q A w h j) (h1 : x=1 ∨ y=1) (h2 : y=1 ∨ z=1) (_h3 : z=1 ∨ w=1) :
    False
```

- `Regular.flip` · line 28 · unverified · axioms unavailable

```lean
theorem Regular.flip (H : Regular p q r A x) : Regular p r q A x
```

- `Coeff.mult` · line 33 · unverified · axioms unavailable

```lean
theorem Coeff.mult (H : Coeff p A w) (hw : w ≠ 1) (q : ℕ) : p ∣ q*w
```

- `separate` · line 36 · unverified · axioms unavailable

```lean
theorem separate (hp : 1 < p) (h : Word c (x::y::l)) (hx : p ∣ x) (hy : p ∣ y) :
    False
```

- `begin_big` · line 44 · unverified · axioms unavailable

```lean
theorem begin_big (hp : 1 < p) (hw : Word c l) (hlen : 2 ≤ l.length)
    (hf : ∀ y ∈ l, Regular p q r A y) :
    ∃ u x s, l.length ≤ s.length+2 ∧
      (AtBig p q r A u x s ∨ AtBig p r q A u x s)
```

### [`CenterChaintest.lean`](lean/unverified/CenterChaintest.lean)

**unverified (not standalone, imports `Centers.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Centers'

- `no_four` · line 7 · unverified · axioms unavailable

```lean
theorem no_four (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A x d e) (I : Center r q A y e f) (J : Center q r A z f h)
    (K : Center r q A w h j) (h1 : x=1 ∨ y=1) (h2 : y=1 ∨ z=1) (h3 : z=1 ∨ w=1) :
    False
```

- `Regular.flip` · line 28 · unverified · axioms unavailable

```lean
theorem Regular.flip (H : Regular p q r A x) : Regular p r q A x
```

- `Coeff.mult` · line 33 · unverified · axioms unavailable

```lean
theorem Coeff.mult (H : Coeff p A w) (hw : w ≠ 1) (q : ℕ) : p ∣ q*w
```

- `separate` · line 36 · unverified · axioms unavailable

```lean
theorem separate (hp : 1 < p) (h : Word c (x::y::l)) (hx : p ∣ x) (hy : p ∣ y) :
    False
```

- `begin_big` · line 44 · unverified · axioms unavailable

```lean
theorem begin_big (hp : 1 < p) (hw : Word c l) (hlen : 2 ≤ l.length)
    (hf : ∀ y ∈ l, Regular p q r A y) :
    ∃ u x s, l.length ≤ s.length+2 ∧
      (AtBig p q r A u x s ∨ AtBig p r q A u x s)
```

### [`Centers.lean`](lean/unverified/Centers.lean)

**unverified (not standalone, imports `SmallBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallBase'

- `Center.flip` · line 17 · unverified · axioms unavailable

```lean
theorem Center.flip (H : Center q r A w d e) : Center q r A w e d
```

- `small_multiple` · line 21 · unverified · axioms unavailable

```lean
theorem small_multiple (hp : 0 < x) (hd : y ∣ x) (hu : x < 2*y) : x=y
```

- `no_pure` · line 29 · unverified · axioms unavailable

```lean
theorem no_pure (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 d e) (I : Center r q A 1 e f) : False
```

- `no_mixed` · line 41 · unverified · axioms unavailable

```lean
theorem no_mixed (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A w d e) (I : Center r q A 1 e f) (hw : w ≠ 1) (hf : f=0) :
    False
```

- `no_mixed_other` · line 64 · unverified · axioms unavailable

```lean
theorem no_mixed_other (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 e f) (he : e=0) (hf : f=0) : False
```

### [`Centerstest.lean`](lean/unverified/Centerstest.lean)

**unverified (not standalone, imports `SmallBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallBase'

- `Center.flip` · line 17 · unverified · axioms unavailable

```lean
theorem Center.flip (H : Center q r A w d e) : Center q r A w e d
```

- `small_multiple` · line 21 · unverified · axioms unavailable

```lean
theorem small_multiple (hp : 0 < x) (hd : y ∣ x) (hu : x < 2*y) : x=y
```

- `no_pure` · line 29 · unverified · axioms unavailable

```lean
theorem no_pure (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 d e) (I : Center r q A 1 e f) : False
```

- `no_mixed` · line 41 · unverified · axioms unavailable

```lean
theorem no_mixed (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A w d e) (I : Center r q A 1 e f) (hw : w ≠ 1) (hf : f=0) :
    False
```

- `no_mixed_other` · line 64 · unverified · axioms unavailable

```lean
theorem no_mixed_other (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 e f) (he : e=0) (hf : f=0) : False
```

### [`CheckFind.lean`](lean/unverified/CheckFind.lean)

**unverified (not standalone, imports `SmallPool.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallPool'

No named theorems or lemmas found.

### [`CheckFindtest.lean`](lean/unverified/CheckFindtest.lean)

**unverified (not standalone, imports `SmallPool.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallPool'

No named theorems or lemmas found.

### [`CheckPaths.lean`](lean/unverified/CheckPaths.lean)

**unverified (not standalone, imports `SmallPool.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallPool'

- `pass3` · line 8 · unverified · axioms unavailable

```lean
theorem pass3 : pass 3 = true
```

- `pass7` · line 10 · unverified · axioms unavailable

```lean
theorem pass7 : pass 7 = true
```

- `pass11` · line 12 · unverified · axioms unavailable

```lean
theorem pass11 : pass 11 = true
```

- `pass13` · line 14 · unverified · axioms unavailable

```lean
theorem pass13 : pass 13 = true
```

- `pass17` · line 16 · unverified · axioms unavailable

```lean
theorem pass17 : pass 17 = true
```

- `pass19` · line 18 · unverified · axioms unavailable

```lean
theorem pass19 : pass 19 = true
```

- `pass23` · line 20 · unverified · axioms unavailable

```lean
theorem pass23 : pass 23 = true
```

### [`Chord.lean`](lean/unverified/Chord.lean)

**unverified (not standalone, imports `Link.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Link'

- `chord_link` · line 5 · unverified · axioms unavailable

```lean
theorem chord_link {g r k l m s δ u : ℕ} (hs : 0 < s) (hδ : 0 < δ)
    (hx : k*g + 10*δ = l*r) (hv : m*g+1 = s*r+δ+u) :
    0 < m*l-k*s ∧
    (k+10*m)*δ+k*u = k+(m*l-k*s)*r ∧
    (l+10*s)*δ+l*u = l+(m*l-k*s)*g
```

- `Cycle.chord_bound` · line 23 · unverified · axioms unavailable

```lean
theorem Cycle.chord_bound {b n i j k m l s : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i < j)
    (hk : X i = k*g i) (hm : a (i+1) = m*g i)
    (hl : X j = l*g j) (hs : a j = s*g j) :
    0 < m*l-k*s ∧ (m*l-k*s)*g j ≤ (k+10*m)*(j-i+drift (i+1) j)
```

### [`ChordAudit.lean`](lean/unverified/ChordAudit.lean)

**unverified (not standalone, imports `Chord.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chord'

No named theorems or lemmas found.

### [`Clip.lean`](lean/unverified/Clip.lean)

**unverified (not standalone, imports `Slots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slots'

- `clip_step` · line 8 · unverified · axioms unavailable

```lean
theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    2*clip V d f S ≤ clip V (d+1) f S + (level 2 V (d+1) f S).card * V
```

- `clip_limit` · line 19 · unverified · axioms unavailable

```lean
theorem clip_limit {V d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hc : ∀ t, 4*(level 2 V (d+t) f S).card ≤ t^2 + 3*t + 2)
    (t : ℕ) : 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V
```

- `pivot_count` · line 45 · unverified · axioms unavailable

```lean
theorem pivot_count {P d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hs : 14*P < 2^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level 2 (4*P) (d+t) f S).card = k+1 ∧ t*(t+3) ≤ 4*k
```

### [`Cliptest.lean`](lean/unverified/Cliptest.lean)

**unverified (not standalone, imports `Slots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slots'

- `clip_step` · line 8 · unverified · axioms unavailable

```lean
theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    2*clip V d f S ≤ clip V (d+1) f S + (level 2 V (d+1) f S).card * V
```

- `clip_limit` · line 19 · unverified · axioms unavailable

```lean
theorem clip_limit {V d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hc : ∀ t, 4*(level 2 V (d+t) f S).card ≤ t^2 + 3*t + 2)
    (t : ℕ) : 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V
```

- `pivot_count` · line 45 · unverified · axioms unavailable

```lean
theorem pivot_count {P d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hs : 14*P < 2^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level 2 (4*P) (d+t) f S).card = k+1 ∧ t*(t+3) ≤ 4*k
```

### [`ClockSlot.lean`](lean/unverified/ClockSlot.lean)

**unverified (not standalone, imports `FreeSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FreeSpan'

- `slot_separation` · line 6 · unverified · axioms unavailable

```lean
theorem slot_separation (hij : i < j) (hc : d.Coprime 10) (hi : d ∣ X i) (hj : d ∣ X j) :
    i+d ≤ j
```

- `Cycle.first_from` · line 14 · unverified · axioms unavailable

```lean
theorem Cycle.first_from (h : Cycle b n) (ht : b < t) (ht' : t ≤ prevJump b n n) :
    ∃ i ∈ events b n, t ≤ i ∧ prevJump b n i < t
```

- `forced` · line 34 · unverified · axioms unavailable

```lean
theorem forced (hr : 6*q < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n) (hd : r ∣ X t) :
    r ∣ g t
```

- `interior` · line 54 · unverified · axioms unavailable

```lean
theorem interior (hd : r ∣ X t) (hj : t < j) (hj' : j < t+r) : ¬ r ∣ g j
```

- `interior_span` · line 58 · unverified · axioms unavailable

```lean
theorem interior_span (hd : r ∣ X t) (ht : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) : i ≤ t+6*q
```

### [`ClockSlottest.lean`](lean/unverified/ClockSlottest.lean)

**unverified (not standalone, imports `FreeSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FreeSpan'

- `slot_separation` · line 6 · unverified · axioms unavailable

```lean
theorem slot_separation (hij : i < j) (hc : d.Coprime 10) (hi : d ∣ X i) (hj : d ∣ X j) :
    i+d ≤ j
```

- `Cycle.first_from` · line 14 · unverified · axioms unavailable

```lean
theorem Cycle.first_from (h : Cycle b n) (ht : b < t) (ht' : t ≤ prevJump b n n) :
    ∃ i ∈ events b n, t ≤ i ∧ prevJump b n i < t
```

- `forced` · line 34 · unverified · axioms unavailable

```lean
theorem forced (hr : 6*q < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n) (hd : r ∣ X t) :
    r ∣ g t
```

- `interior` · line 54 · unverified · axioms unavailable

```lean
theorem interior (hd : r ∣ X t) (hj : t < j) (hj' : j < t+r) : ¬ r ∣ g j
```

- `interior_span` · line 58 · unverified · axioms unavailable

```lean
theorem interior_span (hd : r ∣ X t) (ht : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) : i ≤ t+6*q
```

### [`ClockTriple.lean`](lean/unverified/ClockTriple.lean)

**unverified (not standalone, imports `SpanAsym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanAsym'

- `first_odd` · line 6 · unverified · axioms unavailable

```lean
theorem first_odd (h : Word c (r::l)) : ¬2 ∣ r
```

- `congruent_two` · line 12 · unverified · axioms unavailable

```lean
theorem congruent_two (h : Word c (r::s::t::l)) (hr : w ∣ r) (ht : w ∣ t) :
    w ∣ s-2
```

- `clock_three` · line 25 · unverified · axioms unavailable

```lean
theorem clock_three (ht : timely w (r::s::t::l) = true) :
    Nat.gcd r t ≤ r.minFac + s.minFac
```

- `skip_gap` · line 37 · unverified · axioms unavailable

```lean
theorem skip_gap {x y z : ℕ} (hx : 1 < x) (hy : x < y) (hz : y < z)
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hzo : ¬2 ∣ z)
    (hd : x ∣ z) (he : x ∣ y-2) : x+y < z
```

- `small_dvd` · line 45 · unverified · axioms unavailable

```lean
theorem small_dvd {x y : ℕ} (hx : 1 < x) (hy : x ≤ y) (hc : x ∣ y ∨ y ∣ x) : x ∣ y
```

- `clock_next` · line 50 · unverified · axioms unavailable

```lean
theorem clock_next (ht : timely w (r::l) = true) : timely r l = true
```

### [`ClockTripletest.lean`](lean/unverified/ClockTripletest.lean)

**unverified (not standalone, imports `SpanAsym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanAsym'

- `first_odd` · line 6 · unverified · axioms unavailable

```lean
theorem first_odd (h : Word c (r::l)) : ¬2 ∣ r
```

- `congruent_two` · line 12 · unverified · axioms unavailable

```lean
theorem congruent_two (h : Word c (r::s::t::l)) (hr : w ∣ r) (ht : w ∣ t) :
    w ∣ s-2
```

- `clock_three` · line 25 · unverified · axioms unavailable

```lean
theorem clock_three (ht : timely w (r::s::t::l) = true) :
    Nat.gcd r t ≤ r.minFac + s.minFac
```

- `skip_gap` · line 37 · unverified · axioms unavailable

```lean
theorem skip_gap {x y z : ℕ} (hx : 1 < x) (hy : x < y) (hz : y < z)
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hzo : ¬2 ∣ z)
    (hd : x ∣ z) (he : x ∣ y-2) : x+y < z
```

- `small_dvd` · line 45 · unverified · axioms unavailable

```lean
theorem small_dvd {x y : ℕ} (hx : 1 < x) (hy : x ≤ y) (hc : x ∣ y ∨ y ∣ x) : x ∣ y
```

- `clock_next` · line 50 · unverified · axioms unavailable

```lean
theorem clock_next (ht : timely w (r::l) = true) : timely r l = true
```

### [`Common.lean`](lean/unverified/Common.lean)

**unverified (not standalone, imports `Height.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Height'

- `numerator_div` · line 5 · unverified · axioms unavailable

```lean
theorem numerator_div {i j p : ℕ} (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ detGap i j
```

- `time_div` · line 9 · unverified · axioms unavailable

```lean
theorem time_div {i j p : ℕ} (hij : i ≤ j) (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ j-i
```

- `det_time` · line 20 · unverified · axioms unavailable

```lean
theorem det_time (hj : j ∈ events b n) :
    let i
```

- `det_ten` · line 38 · unverified · axioms unavailable

```lean
theorem det_ten (hj : j ∈ events b n) :
    let i
```

### [`Commontest.lean`](lean/unverified/Commontest.lean)

**unverified (not standalone, imports `Height.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Height'

- `numerator_div` · line 5 · unverified · axioms unavailable

```lean
theorem numerator_div {i j p : ℕ} (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ detGap i j
```

- `time_div` · line 9 · unverified · axioms unavailable

```lean
theorem time_div {i j p : ℕ} (hij : i ≤ j) (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ j-i
```

- `det_time` · line 20 · unverified · axioms unavailable

```lean
theorem det_time (hj : j ∈ events b n) :
    let i
```

- `det_ten` · line 38 · unverified · axioms unavailable

```lean
theorem det_ten (hj : j ∈ events b n) :
    let i
```

### [`Concentration.lean`](lean/unverified/Concentration.lean)

**unverified (not standalone, imports `Swift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Swift'

- `root_thirty` · line 10 · unverified · axioms unavailable

```lean
theorem root_thirty (hc : ¬(X n).Prime) : 2^30 * B b ≤ X b
```

- `eight_mass` · line 15 · unverified · axioms unavailable

```lean
theorem eight_mass (hc : ¬(X n).Prime) {E : Finset ℕ} (he : E.card ≤ 8) :
    X b < 2^20 * kept E b n
```

- `trim_mass` · line 34 · unverified · axioms unavailable

```lean
theorem trim_mass {E : Finset ℕ} {A : ℕ} (hw : 0 < w)
    (he : ∀ i ∈ events b n \ E, g i ≤ w)
    (hp : trimProd b n w E ≤ 2^A * w^(events b n \ E).card) :
    kept E b n ≤ 2*(A*w)
```

### [`Concentrationtest.lean`](lean/unverified/Concentrationtest.lean)

**unverified (not standalone, imports `Swift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Swift'

- `root_thirty` · line 10 · unverified · axioms unavailable

```lean
theorem root_thirty (hc : ¬(X n).Prime) : 2^30 * B b ≤ X b
```

- `eight_mass` · line 15 · unverified · axioms unavailable

```lean
theorem eight_mass (hc : ¬(X n).Prime) {E : Finset ℕ} (he : E.card ≤ 8) :
    X b < 2^20 * kept E b n
```

- `trim_mass` · line 34 · unverified · axioms unavailable

```lean
theorem trim_mass {E : Finset ℕ} {A : ℕ} (hw : 0 < w)
    (he : ∀ i ∈ events b n \ E, g i ≤ w)
    (hp : trimProd b n w E ≤ 2^A * w^(events b n \ E).card) :
    kept E b n ≤ 2*(A*w)
```

### [`Coordinates.lean`](lean/unverified/Coordinates.lean)

**unverified (not standalone, imports `Chord.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chord'

- `denom_eq` · line 10 · unverified · axioms unavailable

```lean
theorem denom_eq (i : ℕ) : X i = denom i * g i
```

- `g_positive` · line 13 · unverified · axioms unavailable

```lean
theorem g_positive (i : ℕ) : 0 < g i
```

- `denom_strict` · line 16 · unverified · axioms unavailable

```lean
theorem denom_strict (i : ℕ) : 0 < denom i
```

- `reset_weight` · line 26 · unverified · axioms unavailable

```lean
theorem reset_weight : g b = X b
```

- `start_coordinates` · line 28 · unverified · axioms unavailable

```lean
theorem start_coordinates : denom b = 1 ∧ postNum b = 1 ∧ heightAfter b = 11
```

- `post_eq` · line 32 · unverified · axioms unavailable

```lean
theorem post_eq {i : ℕ} (hi : b ≤ i) (hn : i < n) : a (i+1) = postNum i * g i
```

- `pre_eq` · line 39 · unverified · axioms unavailable

```lean
theorem pre_eq {i : ℕ} (hi : b < i) (hn : i < n) : a i = (postNum i+1) * g i
```

- `candidate_pre` · line 42 · unverified · axioms unavailable

```lean
theorem candidate_pre {i : ℕ} (hi : b < i) (hn : i < n) : C i = heightBefore i * g i
```

- `candidate_post` · line 45 · unverified · axioms unavailable

```lean
theorem candidate_post {i : ℕ} (hi : b ≤ i) (hn : i < n) :
    C (i+1) = heightAfter i * g i + 10
```

### [`Coordinatestest.lean`](lean/unverified/Coordinatestest.lean)

**unverified (not standalone, imports `Chord.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chord'

- `denom_eq` · line 10 · unverified · axioms unavailable

```lean
theorem denom_eq (i : ℕ) : X i = denom i * g i
```

- `g_positive` · line 13 · unverified · axioms unavailable

```lean
theorem g_positive (i : ℕ) : 0 < g i
```

- `denom_strict` · line 16 · unverified · axioms unavailable

```lean
theorem denom_strict (i : ℕ) : 0 < denom i
```

- `reset_weight` · line 26 · unverified · axioms unavailable

```lean
theorem reset_weight : g b = X b
```

- `start_coordinates` · line 28 · unverified · axioms unavailable

```lean
theorem start_coordinates : denom b = 1 ∧ postNum b = 1 ∧ heightAfter b = 11
```

- `post_eq` · line 32 · unverified · axioms unavailable

```lean
theorem post_eq {i : ℕ} (hi : b ≤ i) (hn : i < n) : a (i+1) = postNum i * g i
```

- `pre_eq` · line 39 · unverified · axioms unavailable

```lean
theorem pre_eq {i : ℕ} (hi : b < i) (hn : i < n) : a i = (postNum i+1) * g i
```

- `candidate_pre` · line 42 · unverified · axioms unavailable

```lean
theorem candidate_pre {i : ℕ} (hi : b < i) (hn : i < n) : C i = heightBefore i * g i
```

- `candidate_post` · line 45 · unverified · axioms unavailable

```lean
theorem candidate_post {i : ℕ} (hi : b ≤ i) (hn : i < n) :
    C (i+1) = heightAfter i * g i + 10
```

### [`Counts4.lean`](lean/unverified/Counts4.lean)

**unverified (not standalone, imports `Tail4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tail4'

- `profile_number` · line 7 · unverified · axioms unavailable

```lean
theorem profile_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 4350*E.card
```

- `profile_heavy` · line 29 · unverified · axioms unavailable

```lean
theorem profile_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*G b n
```

- `profile_width` · line 45 · unverified · axioms unavailable

```lean
theorem profile_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(exceptional b n).card
```

- `jumps429` · line 63 · unverified · axioms unavailable

```lean
theorem jumps429 (hc : ¬(X n).Prime) : 429 ≤ K b n
```

- `above418` · line 70 · unverified · axioms unavailable

```lean
theorem above418 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 418 ≤ G b n
```

- `above335` · line 74 · unverified · axioms unavailable

```lean
theorem above335 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 335 ≤ G b n
```

- `incomparable364` · line 78 · unverified · axioms unavailable

```lean
theorem incomparable364 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    364 ≤ (exceptional b n).card
```

### [`Counts4test.lean`](lean/unverified/Counts4test.lean)

**unverified (not standalone, imports `Tail4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tail4'

- `profile_number` · line 7 · unverified · axioms unavailable

```lean
theorem profile_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 4350*E.card
```

- `profile_heavy` · line 29 · unverified · axioms unavailable

```lean
theorem profile_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*G b n
```

- `profile_width` · line 45 · unverified · axioms unavailable

```lean
theorem profile_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(exceptional b n).card
```

- `jumps429` · line 63 · unverified · axioms unavailable

```lean
theorem jumps429 (hc : ¬(X n).Prime) : 429 ≤ K b n
```

- `above418` · line 70 · unverified · axioms unavailable

```lean
theorem above418 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 418 ≤ G b n
```

- `above335` · line 74 · unverified · axioms unavailable

```lean
theorem above335 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 335 ≤ G b n
```

- `incomparable364` · line 78 · unverified · axioms unavailable

```lean
theorem incomparable364 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    364 ≤ (exceptional b n).card
```

### [`CrossProduct.lean`](lean/unverified/CrossProduct.lean)

**unverified (not standalone, imports `EarlyCutCost.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCutCost'

- `ConstrainedCycle.cross_product` · line 21 · unverified · axioms unavailable

```lean
theorem ConstrainedCycle.cross_product (hr : ConstrainedCycle b n) (hc : ¬(X n).Prime) :
    ∃ j, CrossingPrefix b j ∧ j < n ∧ ¬prefixCheap b j
```

- `of_prefix_cut` · line 31 · unverified · axioms unavailable

```lean
theorem of_prefix_cut (hf : ∀ b j, CrossingPrefix b j → prefixCheap b j) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`CrossProducttest.lean`](lean/unverified/CrossProducttest.lean)

**unverified (not standalone, imports `EarlyCutCost.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCutCost'

- `ConstrainedCycle.cross_product` · line 21 · unverified · axioms unavailable

```lean
theorem ConstrainedCycle.cross_product (hr : ConstrainedCycle b n) (hc : ¬(X n).Prime) :
    ∃ j, CrossingPrefix b j ∧ j < n ∧ ¬prefixCheap b j
```

- `of_prefix_cut` · line 31 · unverified · axioms unavailable

```lean
theorem of_prefix_cut (hf : ∀ b j, CrossingPrefix b j → prefixCheap b j) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`Crossing.lean`](lean/unverified/Crossing.lean)

**unverified (not standalone, imports `SpanProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanProduct'

- `previous_value` · line 14 · unverified · axioms unavailable

```lean
theorem previous_value {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    a (prevJump b n t+1) + 1 = a t + gapTime b n t
```

- `final_post` · line 22 · unverified · axioms unavailable

```lean
theorem final_post (hc : ¬(X n).Prime) :
    a (prevJump b n n+1) < B b
```

- `cross_exists` · line 36 · unverified · axioms unavailable

```lean
theorem cross_exists (hc : ¬(X n).Prime) {p q : ℕ} (hp : p ≤ q)
    (hq : q * B b < p * X b) : ∃ j, CrossesAt b n p q j
```

- `crossing_data` · line 65 · unverified · axioms unavailable

```lean
theorem crossing_data {p q j : ℕ} (hj : CrossesAt b n p q j) :
    q * postNum j < p * denom j ∧
    p * denom j * g j + q ≤ q * (postNum j + 1) * g j + (q+10*p) * gapTime b n j
```

- `wait_minFac` · line 80 · unverified · axioms unavailable

```lean
theorem wait_minFac {j : ℕ} (hj : j ∈ events b n) : gapTime b n j ≤ (g j).minFac
```

- `prime_or_small` · line 87 · unverified · axioms unavailable

```lean
theorem prime_or_small {j A : ℕ} (hj : j ∈ events b n)
    (ha : g j < A * gapTime b n j) : (g j).Prime ∨ g j < A^2
```

- `crossing_run` · line 102 · unverified · axioms unavailable

```lean
theorem crossing_run {p q j : ℕ} (hj : CrossesAt b n p q j) (hq : 0 < q)
    (hr : q * (postNum j+1) < p * denom j) :
    let u
```

### [`Crossingtest.lean`](lean/unverified/Crossingtest.lean)

**unverified (not standalone, imports `SpanProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanProduct'

- `previous_value` · line 14 · unverified · axioms unavailable

```lean
theorem previous_value {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    a (prevJump b n t+1) + 1 = a t + gapTime b n t
```

- `final_post` · line 22 · unverified · axioms unavailable

```lean
theorem final_post (hc : ¬(X n).Prime) :
    a (prevJump b n n+1) < B b
```

- `cross_exists` · line 36 · unverified · axioms unavailable

```lean
theorem cross_exists (hc : ¬(X n).Prime) {p q : ℕ} (hp : p ≤ q)
    (hq : q * B b < p * X b) : ∃ j, CrossesAt b n p q j
```

- `crossing_data` · line 65 · unverified · axioms unavailable

```lean
theorem crossing_data {p q j : ℕ} (hj : CrossesAt b n p q j) :
    q * postNum j < p * denom j ∧
    p * denom j * g j + q ≤ q * (postNum j + 1) * g j + (q+10*p) * gapTime b n j
```

- `wait_minFac` · line 80 · unverified · axioms unavailable

```lean
theorem wait_minFac {j : ℕ} (hj : j ∈ events b n) : gapTime b n j ≤ (g j).minFac
```

- `prime_or_small` · line 87 · unverified · axioms unavailable

```lean
theorem prime_or_small {j A : ℕ} (hj : j ∈ events b n)
    (ha : g j < A * gapTime b n j) : (g j).Prime ∨ g j < A^2
```

- `crossing_run` · line 102 · unverified · axioms unavailable

```lean
theorem crossing_run {p q j : ℕ} (hj : CrossesAt b n p q j) (hq : 0 < q)
    (hr : q * (postNum j+1) < p * denom j) :
    let u
```

### [`Cut.lean`](lean/unverified/Cut.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

- `cutPrime_ok` · line 9 · unverified · axioms unavailable

```lean
theorem cutPrime_ok (p : ℕ) : cutPrime p = true ↔ p.Prime
```

- `sieveVec_correct` · line 41 · unverified · axioms unavailable

```lean
theorem sieveVec_correct (n : ℕ) :
    sieveVec n = (sieveD (smallSet (2*n+1)),sieveA (smallSet (2*n+1)),(smallSet (2*n+1)).card)
```

- `cutTest_ok` · line 56 · unverified · axioms unavailable

```lean
theorem cutTest_ok {n k r c : ℕ} (h : cutTest n k r c = true) :
    r*sieveD (smallSet (2*n+1)) ≤ k*sieveA (smallSet (2*n+1)) ∧
    (smallSet (2*n+1)).card = c
```

- `cut_small` · line 66 · unverified · axioms unavailable

```lean
theorem cut_small : 82*sieveD (smallSet 343) ≤ 343*sieveA (smallSet 343) ∧
    (smallSet 343).card = 66
```

- `cut_large` · line 72 · unverified · axioms unavailable

```lean
theorem cut_large : 169*sieveD (smallSet 1200) ≤ 857*sieveA (smallSet 1200) ∧
    (smallSet 1200).card = 194
```

### [`CutCover.lean`](lean/unverified/CutCover.lean)

**unverified (not standalone, imports `OuterBounds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterBounds'

- `fixed_cover` · line 12 · unverified · axioms unavailable

```lean
theorem fixed_cover (hp : 0 < m) (hm : m ≤ M)
    (hf : ∀ i ∈ events b n, i ∉ E → g i ∣ m) : CutCover b n E M
```

- `kept_drift` · line 18 · unverified · axioms unavailable

```lean
theorem kept_drift (hu : b < u) (hv : u ≤ v) :
    kept E b v ≤ kept E b u + 2*drift u v
```

- `covered_gap` · line 31 · unverified · axioms unavailable

```lean
theorem covered_gap (hc : CutCover b n E M) (hu : b < u) (hl : u ≤ v) (hv : v ≤ n)
    (he : ∀ i, u ≤ i → i < v → i ∉ E) :
    kept E b v ≤ kept E b u + 2*M
```

- `covered_prefix` · line 44 · unverified · axioms unavailable

```lean
theorem covered_prefix (hc : CutCover b n E M) (ht : b < t) (hn : t ≤ n) :
    kept E b t ≤ (ignored E t+1)*(2*M)
```

- `covered_kept` · line 69 · unverified · axioms unavailable

```lean
theorem covered_kept (hc : CutCover b n E M) : kept E b n ≤ (E.card+1)*(2*M)
```

### [`CutCovertest.lean`](lean/unverified/CutCovertest.lean)

**unverified (not standalone, imports `OuterBounds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterBounds'

- `fixed_cover` · line 12 · unverified · axioms unavailable

```lean
theorem fixed_cover (hp : 0 < m) (hm : m ≤ M)
    (hf : ∀ i ∈ events b n, i ∉ E → g i ∣ m) : CutCover b n E M
```

- `kept_drift` · line 18 · unverified · axioms unavailable

```lean
theorem kept_drift (hu : b < u) (hv : u ≤ v) :
    kept E b v ≤ kept E b u + 2*drift u v
```

- `covered_gap` · line 31 · unverified · axioms unavailable

```lean
theorem covered_gap (hc : CutCover b n E M) (hu : b < u) (hl : u ≤ v) (hv : v ≤ n)
    (he : ∀ i, u ≤ i → i < v → i ∉ E) :
    kept E b v ≤ kept E b u + 2*M
```

- `covered_prefix` · line 44 · unverified · axioms unavailable

```lean
theorem covered_prefix (hc : CutCover b n E M) (ht : b < t) (hn : t ≤ n) :
    kept E b t ≤ (ignored E t+1)*(2*M)
```

- `covered_kept` · line 69 · unverified · axioms unavailable

```lean
theorem covered_kept (hc : CutCover b n E M) : kept E b n ≤ (E.card+1)*(2*M)
```

### [`CutCubic.lean`](lean/unverified/CutCubic.lean)

**unverified (not standalone, imports `NineScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineScale'

- `cube_le_exp` · line 7 · unverified · axioms unavailable

```lean
theorem cube_le_exp (hu : 18 ≤ u) : 12*(u+1)*u^2 ≤ 2^u
```

- `sum_cuts_product` · line 16 · unverified · axioms unavailable

```lean
theorem sum_cuts_product (he : E ⊆ events b n) : 2^E.card ≤ ∏ i ∈ E, g i
```

- `heavy_cuts` · line 20 · unverified · axioms unavailable

```lean
theorem heavy_cuts (he : CutCover b n E (B b)) : fast b n 12 ⊆ E
```

- `cut_contains` · line 30 · unverified · axioms unavailable

```lean
theorem cut_contains (he : CutCover b n E (B b)) : CutCover b n E (panel b 12)
```

- `fast_product` · line 35 · unverified · axioms unavailable

```lean
theorem fast_product (he : CutCover b n E (B b)) (hm : 0 < (fast b n 12).card) :
    X b ^ (fast b n 12).card < (∏ i ∈ E, g i)^2
```

### [`CutCubictest.lean`](lean/unverified/CutCubictest.lean)

**unverified (not standalone, imports `NineScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineScale'

- `cube_le_exp` · line 7 · unverified · axioms unavailable

```lean
theorem cube_le_exp (hu : 18 ≤ u) : 12*(u+1)*u^2 ≤ 2^u
```

- `sum_cuts_product` · line 16 · unverified · axioms unavailable

```lean
theorem sum_cuts_product (he : E ⊆ events b n) : 2^E.card ≤ ∏ i ∈ E, g i
```

- `heavy_cuts` · line 20 · unverified · axioms unavailable

```lean
theorem heavy_cuts (he : CutCover b n E (B b)) : fast b n 12 ⊆ E
```

- `cut_contains` · line 30 · unverified · axioms unavailable

```lean
theorem cut_contains (he : CutCover b n E (B b)) : CutCover b n E (panel b 12)
```

- `fast_product` · line 35 · unverified · axioms unavailable

```lean
theorem fast_product (he : CutCover b n E (B b)) (hm : 0 < (fast b n 12).card) :
    X b ^ (fast b n 12).card < (∏ i ∈ E, g i)^2
```

### [`CutEnd.lean`](lean/unverified/CutEnd.lean)

**unverified (not standalone, imports `QuickCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickCheck'

- `combine_checks` · line 11 · unverified · axioms unavailable

```lean
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true
```

- `more_short` · line 16 · unverified · axioms unavailable

```lean
theorem more_short (hc : checks cuts = true) : prune moreAlpha 13 [] = true
```

### [`CutEndtest.lean`](lean/unverified/CutEndtest.lean)

**unverified (not standalone, imports `QuickCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickCheck'

- `combine_checks` · line 11 · unverified · axioms unavailable

```lean
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true
```

- `more_short` · line 16 · unverified · axioms unavailable

```lean
theorem more_short (hc : checks cuts = true) : prune moreAlpha 13 [] = true
```

### [`CutExpense.lean`](lean/unverified/CutExpense.lean)

**unverified (not standalone, imports `CutCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutCover'

- `kept_split` · line 8 · unverified · axioms unavailable

```lean
theorem kept_split (b n s : ℕ) (E : Finset ℕ) :
    kept (fast b n s) b n ≤ E.card*(2^s*(B b+1))+kept E b n
```

- `panel_fits` · line 27 · unverified · axioms unavailable

```lean
theorem panel_fits (b s : ℕ) (hs : 12 ≤ s) :
    B b < panel b s ∧ 4096*panel b s = 2^s*(B b+1)
```

- `cut_expense` · line 38 · unverified · axioms unavailable

```lean
theorem cut_expense (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s))
    (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1)
```

### [`CutExpensetest.lean`](lean/unverified/CutExpensetest.lean)

**unverified (not standalone, imports `CutCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutCover'

- `kept_split` · line 8 · unverified · axioms unavailable

```lean
theorem kept_split (b n s : ℕ) (E : Finset ℕ) :
    kept (fast b n s) b n ≤ E.card*(2^s*(B b+1))+kept E b n
```

- `panel_fits` · line 27 · unverified · axioms unavailable

```lean
theorem panel_fits (b s : ℕ) (hs : 12 ≤ s) :
    B b < panel b s ∧ 4096*panel b s = 2^s*(B b+1)
```

- `cut_expense` · line 38 · unverified · axioms unavailable

```lean
theorem cut_expense (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s))
    (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1)
```

### [`CutMin.lean`](lean/unverified/CutMin.lean)

**unverified (not standalone, imports `CutCubic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutCubic'

- `cut_cubic` · line 15 · unverified · axioms unavailable

```lean
theorem cut_cubic (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^(cutRank b ^ 2) < (∏ i ∈ E, g i)^2
```

- `cut_power112` · line 38 · unverified · axioms unavailable

```lean
theorem cut_power112 (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^112 < ∏ i ∈ E, g i
```

- `cheap_product` · line 48 · unverified · axioms unavailable

```lean
theorem cheap_product (ht : smallProduct b n) : (X n).Prime
```

### [`CutMintest.lean`](lean/unverified/CutMintest.lean)

**unverified (not standalone, imports `CutCubic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutCubic'

- `cut_cubic` · line 15 · unverified · axioms unavailable

```lean
theorem cut_cubic (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^(cutRank b ^ 2) < (∏ i ∈ E, g i)^2
```

- `cut_power112` · line 38 · unverified · axioms unavailable

```lean
theorem cut_power112 (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^112 < ∏ i ∈ E, g i
```

- `cheap_product` · line 48 · unverified · axioms unavailable

```lean
theorem cheap_product (ht : smallProduct b n) : (X n).Prime
```

### [`CutTest.lean`](lean/unverified/CutTest.lean)

**unverified (not standalone, imports `CutExpense.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutExpense'

- `cut_cost` · line 11 · unverified · axioms unavailable

```lean
theorem cut_cost (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b
```

- `cut_count` · line 39 · unverified · axioms unavailable

```lean
theorem cut_count (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card
```

- `Cycle.cut_split` · line 51 · unverified · axioms unavailable

```lean
theorem Cycle.cut_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    swiftD b * (4*(Nat.log 2 (X b)+1)) ≤ E.card ∨
    X b ^ 4 * strongGap b n (swiftCut b) < strongVol b n (swiftCut b)
```

- `Cycle.no_panel` · line 78 · unverified · axioms unavailable

```lean
theorem Cycle.no_panel {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    ¬panelTest b n E
```

### [`CutTesttest.lean`](lean/unverified/CutTesttest.lean)

**unverified (not standalone, imports `CutExpense.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutExpense'

- `cut_cost` · line 11 · unverified · axioms unavailable

```lean
theorem cut_cost (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b
```

- `cut_count` · line 39 · unverified · axioms unavailable

```lean
theorem cut_count (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card
```

- `Cycle.cut_split` · line 51 · unverified · axioms unavailable

```lean
theorem Cycle.cut_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    swiftD b * (4*(Nat.log 2 (X b)+1)) ≤ E.card ∨
    X b ^ 4 * strongGap b n (swiftCut b) < strongVol b n (swiftCut b)
```

- `Cycle.no_cut` · line 78 · unverified · axioms unavailable

```lean
theorem Cycle.no_cut {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    ¬cutTest b n E
```

### [`Cuttest.lean`](lean/unverified/Cuttest.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

- `cutPrime_ok` · line 9 · unverified · axioms unavailable

```lean
theorem cutPrime_ok (p : ℕ) : cutPrime p = true ↔ p.Prime
```

- `sieveVec_correct` · line 41 · unverified · axioms unavailable

```lean
theorem sieveVec_correct (n : ℕ) :
    sieveVec n = (sieveD (smallSet (2*n+1)),sieveA (smallSet (2*n+1)),(smallSet (2*n+1)).card)
```

- `cutTest_ok` · line 56 · unverified · axioms unavailable

```lean
theorem cutTest_ok {n k r c : ℕ} (h : cutTest n k r c = true) :
    r*sieveD (smallSet (2*n+1)) ≤ k*sieveA (smallSet (2*n+1)) ∧
    (smallSet (2*n+1)).card = c
```

- `cut_small` · line 66 · unverified · axioms unavailable

```lean
theorem cut_small : 82*sieveD (smallSet 343) ≤ 343*sieveA (smallSet 343) ∧
    (smallSet 343).card = 66
```

- `cut_large` · line 72 · unverified · axioms unavailable

```lean
theorem cut_large : 169*sieveD (smallSet 1200) ≤ 857*sieveA (smallSet 1200) ∧
    (smallSet 1200).card = 194
```

### [`DeleteCap.lean`](lean/unverified/DeleteCap.lean)

**unverified (not standalone, imports `CutTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutTest'

- `expensive_inside` · line 7 · unverified · axioms unavailable

```lean
theorem expensive_inside (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    aboveSize b n (t*B b) ⊆ E
```

- `deleted_cap` · line 18 · unverified · axioms unavailable

```lean
theorem deleted_cap (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤
    E.card*(t*B b) + kept E b n
```

### [`DeleteCaptest.lean`](lean/unverified/DeleteCaptest.lean)

**unverified (not standalone, imports `CutTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutTest'

- `expensive_inside` · line 7 · unverified · axioms unavailable

```lean
theorem expensive_inside (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    aboveSize b n (t*B b) ⊆ E
```

- `deleted_cap` · line 18 · unverified · axioms unavailable

```lean
theorem deleted_cap (hr : 24*kept E b n ≤ B b) (ht : 1 ≤ t) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤
    E.card*(t*B b) + kept E b n
```

### [`DeleteClock.lean`](lean/unverified/DeleteClock.lean)

**unverified (not standalone, imports `DeleteCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteCap'

- `delete_wait` · line 10 · unverified · axioms unavailable

```lean
theorem delete_wait (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤
      256 * (if i ∈ E then B b else g i)
```

- `delete_clock` · line 23 · unverified · axioms unavailable

```lean
theorem delete_clock (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*E.card)*B b+256*kept E b n
```

### [`DeleteClocktest.lean`](lean/unverified/DeleteClocktest.lean)

**unverified (not standalone, imports `DeleteCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteCap'

- `delete_wait` · line 10 · unverified · axioms unavailable

```lean
theorem delete_wait (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤
      256 * (if i ∈ E then B b else g i)
```

- `delete_clock` · line 23 · unverified · axioms unavailable

```lean
theorem delete_clock (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*E.card)*B b+256*kept E b n
```

### [`DeleteMany.lean`](lean/unverified/DeleteMany.lean)

**unverified (not standalone, imports `DeleteStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteStep'

- `after532` · line 10 · unverified · axioms unavailable

```lean
theorem after532 (hc : ¬(X n).Prime) (hk : E.card ≤ 532) : B b < 24*kept E b n
```

- `cuts533` · line 56 · unverified · axioms unavailable

```lean
theorem cuts533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (he : CutCover b n E M) :
    533 ≤ E.card
```

- `outside533` · line 63 · unverified · axioms unavailable

```lean
theorem outside533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (hp : 0 < M) :
    533 ≤ ((events b n).filter fun i => ¬ g i ∣ M).card
```

### [`DeleteManytest.lean`](lean/unverified/DeleteManytest.lean)

**unverified (not standalone, imports `DeleteStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteStep'

- `after532` · line 10 · unverified · axioms unavailable

```lean
theorem after532 (hc : ¬(X n).Prime) (hk : E.card ≤ 532) : B b < 24*kept E b n
```

- `cuts533` · line 56 · unverified · axioms unavailable

```lean
theorem cuts533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (he : CutCover b n E M) :
    533 ≤ E.card
```

- `outside533` · line 63 · unverified · axioms unavailable

```lean
theorem outside533 (hc : ¬(X n).Prime) {M : ℕ} (hM : 2^15*M ≤ B b) (hp : 0 < M) :
    533 ≤ ((events b n).filter fun i => ¬ g i ∣ M).card
```

### [`DeleteStep.lean`](lean/unverified/DeleteStep.lean)

**unverified (not standalone, imports `DeleteClock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteClock'

- `delete_step` · line 9 · unverified · axioms unavailable

```lean
theorem delete_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hR : 24*kept E b n ≤ B b) (ht : 1 ≤ t)
    (hk : E.card ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t
```

### [`DeleteSteptest.lean`](lean/unverified/DeleteSteptest.lean)

**unverified (not standalone, imports `DeleteClock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteClock'

- `delete_step` · line 9 · unverified · axioms unavailable

```lean
theorem delete_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hR : 24*kept E b n ≤ B b) (ht : 1 ≤ t)
    (hk : E.card ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t
```

### [`DenseBlocks.lean`](lean/unverified/DenseBlocks.lean)

**unverified (not standalone, imports `DenseMark.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseMark'

- `mass_cut` · line 8 · unverified · axioms unavailable

```lean
theorem mass_cut (l : List ℕ) (u v : ℕ) :
    mass v l = mass v (l.take u) + mass v (l.drop u)
```

- `distance_min` · line 14 · unverified · axioms unavailable

```lean
theorem distance_min (l : List ℕ) (v : ℕ) : min (distance l) v ≤ mass v l
```

- `Frame.block_mass` · line 21 · unverified · axioms unavailable

```lean
theorem Frame.block_mass (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) (hv : U*r ≤ v) : U*r ≤ 10*mass v l
```

- `Frame.blocks` · line 27 · unverified · axioms unavailable

```lean
theorem Frame.blocks (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : m*L ≤ l.length) (hv : U*r ≤ v) :
    m*(U*r) ≤ 10*mass v l
```

- `Frame.sparse` · line 43 · unverified · axioms unavailable

```lean
theorem Frame.sparse (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : N ≤ l.length) :
    610^2*(2*(N*r)) < mass (N*r) l
```

### [`DenseBlockstest.lean`](lean/unverified/DenseBlockstest.lean)

**unverified (not standalone, imports `DenseMark.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseMark'

- `mass_cut` · line 8 · unverified · axioms unavailable

```lean
theorem mass_cut (l : List ℕ) (u v : ℕ) :
    mass v l = mass v (l.take u) + mass v (l.drop u)
```

- `distance_min` · line 14 · unverified · axioms unavailable

```lean
theorem distance_min (l : List ℕ) (v : ℕ) : min (distance l) v ≤ mass v l
```

- `Frame.block_mass` · line 21 · unverified · axioms unavailable

```lean
theorem Frame.block_mass (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) (hv : U*r ≤ v) : U*r ≤ 10*mass v l
```

- `Frame.blocks` · line 27 · unverified · axioms unavailable

```lean
theorem Frame.blocks (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : m*L ≤ l.length) (hv : U*r ≤ v) :
    m*(U*r) ≤ 10*mass v l
```

- `Frame.sparse` · line 43 · unverified · axioms unavailable

```lean
theorem Frame.sparse (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : N ≤ l.length) :
    610^2*(2*(N*r)) < mass (N*r) l
```

### [`DenseCodes.lean`](lean/unverified/DenseCodes.lean)

**unverified (not standalone, imports `CapMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapMass'

- `power_info` · line 21 · unverified · axioms unavailable

```lean
theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d
```

- `other` · line 28 · unverified · axioms unavailable

```lean
theorem other (hs : usesPrimes S x) : ¬r ∣ x
```

- `Frame.regular_count` · line 39 · unverified · axioms unavailable

```lean
theorem Frame.regular_count (f : Frame S r) : (regular S).card ≤ 4*91^2
```

- `Frame.code_count` · line 59 · unverified · axioms unavailable

```lean
theorem Frame.code_count (f : Frame S r) : (codes S r).card ≤ 4*91^2 + 93^2
```

- `Frame.code_info` · line 69 · unverified · axioms unavailable

```lean
theorem Frame.code_info (f : Frame S r) {k : Code} (hk : k ∈ codes S r) :
    U < k.1.1 ∧ Nat.Coprime r k.1.1
```

- `Frame.separation` · line 76 · unverified · axioms unavailable

```lean
theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S r)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x
```

- `Frame.stamp_length` · line 95 · unverified · axioms unavailable

```lean
theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S r, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
    l.length < 14*(E.card+1)
```

### [`DenseCodestest.lean`](lean/unverified/DenseCodestest.lean)

**unverified (not standalone, imports `CapMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapMass'

- `power_info` · line 21 · unverified · axioms unavailable

```lean
theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d
```

- `other` · line 28 · unverified · axioms unavailable

```lean
theorem other (hs : usesPrimes S x) : ¬r ∣ x
```

- `Frame.regular_count` · line 39 · unverified · axioms unavailable

```lean
theorem Frame.regular_count (f : Frame S r) : (regular S).card ≤ 4*91^2
```

- `Frame.code_count` · line 59 · unverified · axioms unavailable

```lean
theorem Frame.code_count (f : Frame S r) : (codes S r).card ≤ 4*91^2 + 93^2
```

- `Frame.code_info` · line 69 · unverified · axioms unavailable

```lean
theorem Frame.code_info (f : Frame S r) {k : Code} (hk : k ∈ codes S r) :
    U < k.1.1 ∧ Nat.Coprime r k.1.1
```

- `Frame.separation` · line 76 · unverified · axioms unavailable

```lean
theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S r)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x
```

- `Frame.stamp_length` · line 95 · unverified · axioms unavailable

```lean
theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S r, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
    l.length < 14*(E.card+1)
```

### [`DenseCount.lean`](lean/unverified/DenseCount.lean)

**unverified (not standalone, imports `DenseMax.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseMax'

- `dense_far` · line 5 · unverified · axioms unavailable

```lean
theorem dense_far (hk : (m+1)*(D+1) ≤ 2^(114+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d
```

- `three_many` · line 37 · unverified · axioms unavailable

```lean
theorem three_many (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(114+9*m) < (m+1)*(K b n+1)
```

- `three_long` · line 48 · unverified · axioms unavailable

```lean
theorem three_long (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^(114+8*tenth b) ≤ K b n
```

### [`DenseCounttest.lean`](lean/unverified/DenseCounttest.lean)

**unverified (not standalone, imports `DenseMax.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseMax'

- `dense_far` · line 5 · unverified · axioms unavailable

```lean
theorem dense_far (hk : (m+1)*(D+1) ≤ 2^(114+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d
```

- `three_many` · line 37 · unverified · axioms unavailable

```lean
theorem three_many (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(114+9*m) < (m+1)*(K b n+1)
```

- `three_long` · line 48 · unverified · axioms unavailable

```lean
theorem three_long (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^(114+8*tenth b) ≤ K b n
```

### [`DenseMark.lean`](lean/unverified/DenseMark.lean)

**unverified (not standalone, imports `DenseOffset.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseOffset'

- `Frame.mark` · line 7 · unverified · axioms unavailable

```lean
theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S r, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x
```

- `Frame.fourteen` · line 56 · unverified · axioms unavailable

```lean
theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x
```

- `Frame.rule` · line 75 · unverified · axioms unavailable

```lean
theorem Frame.rule (f : Frame S r) : stampRule S r
```

- `Frame.enough_distance` · line 81 · unverified · axioms unavailable

```lean
theorem Frame.enough_distance (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) : U*r < 10*distance l
```

### [`DenseMarktest.lean`](lean/unverified/DenseMarktest.lean)

**unverified (not standalone, imports `DenseOffset.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseOffset'

- `Frame.mark` · line 7 · unverified · axioms unavailable

```lean
theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S r, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x
```

- `Frame.fourteen` · line 56 · unverified · axioms unavailable

```lean
theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x
```

- `Frame.rule` · line 75 · unverified · axioms unavailable

```lean
theorem Frame.rule (f : Frame S r) : stampRule S r
```

- `Frame.enough_distance` · line 81 · unverified · axioms unavailable

```lean
theorem Frame.enough_distance (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) : U*r < 10*distance l
```

### [`DenseMax.lean`](lean/unverified/DenseMax.lean)

**unverified (not standalone, imports `DenseBlocks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseBlocks'

- `prefix_clock` · line 11 · unverified · axioms unavailable

```lean
theorem prefix_clock (hf : ∀ p ∈ bases b n, p ≤ r)
    (hv : v ≤ n) (ht : b < v) :
    ∀ i, b+1 ≤ i → i < v → 1 < g i → i ≤ b+1+K b v*r
```

- `three_max` · line 26 · unverified · axioms unavailable

```lean
theorem three_max (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∀ p ∈ bases b n, p < 2^47
```

### [`DenseMaxtest.lean`](lean/unverified/DenseMaxtest.lean)

**unverified (not standalone, imports `DenseBlocks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseBlocks'

- `prefix_clock` · line 11 · unverified · axioms unavailable

```lean
theorem prefix_clock (hf : ∀ p ∈ bases b n, p ≤ r)
    (hv : v ≤ n) (ht : b < v) :
    ∀ i, b+1 ≤ i → i < v → 1 < g i → i ≤ b+1+K b v*r
```

- `three_max` · line 26 · unverified · axioms unavailable

```lean
theorem three_max (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∀ p ∈ bases b n, p < 2^47
```

### [`DenseOffset.lean`](lean/unverified/DenseOffset.lean)

**unverified (not standalone, imports `DenseCodes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseCodes'

- `Frame.find_r` · line 7 · unverified · axioms unavailable

```lean
theorem Frame.find_r (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 7 ≤ l.length) :
    ∃ u x w, l=u++x::w ∧ r ∣ x ∧ u.length ≤ 6 ∧ ∀ y ∈ u, usesPrimes S y
```

- `Frame.pure` · line 19 · unverified · axioms unavailable

```lean
theorem Frame.pure (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hs : usesPrimes S x) (ht : usesPrimes S y) (hc : x.Coprime y) :
    ∃ p ∈ S, ∃ i, x=p^i
```

- `Frame.small_step` · line 30 · unverified · axioms unavailable

```lean
theorem Frame.small_step (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (ha : low S U x) :
    x-1 ∈ smallSteps S
```

- `Frame.offset` · line 47 · unverified · axioms unavailable

```lean
theorem Frame.offset (f : Frame S r) (h : Word c l) (hs : ∀ z ∈ l, usesPrimes S z)
    (hu : u ⊆ l) (hl : u.length < l.length) (hv : u.length ≤ 2)
    (ha : ∀ x ∈ u, low S U x) : distance u ∈ offsets S
```

- `Frame.large_letter` · line 65 · unverified · axioms unavailable

```lean
theorem Frame.large_letter (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ x ∈ l, U < x
```

- `Frame.pure_big` · line 86 · unverified · axioms unavailable

```lean
theorem Frame.pure_big (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (hu : U < x) : ¬ low S U x
```

### [`DenseOffsettest.lean`](lean/unverified/DenseOffsettest.lean)

**unverified (not standalone, imports `DenseCodes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseCodes'

- `Frame.find_r` · line 7 · unverified · axioms unavailable

```lean
theorem Frame.find_r (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 7 ≤ l.length) :
    ∃ u x w, l=u++x::w ∧ r ∣ x ∧ u.length ≤ 6 ∧ ∀ y ∈ u, usesPrimes S y
```

- `Frame.pure` · line 19 · unverified · axioms unavailable

```lean
theorem Frame.pure (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hs : usesPrimes S x) (ht : usesPrimes S y) (hc : x.Coprime y) :
    ∃ p ∈ S, ∃ i, x=p^i
```

- `Frame.small_step` · line 30 · unverified · axioms unavailable

```lean
theorem Frame.small_step (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (ha : low S U x) :
    x-1 ∈ smallSteps S
```

- `Frame.offset` · line 47 · unverified · axioms unavailable

```lean
theorem Frame.offset (f : Frame S r) (h : Word c l) (hs : ∀ z ∈ l, usesPrimes S z)
    (hu : u ⊆ l) (hl : u.length < l.length) (hv : u.length ≤ 2)
    (ha : ∀ x ∈ u, low S U x) : distance u ∈ offsets S
```

- `Frame.large_letter` · line 65 · unverified · axioms unavailable

```lean
theorem Frame.large_letter (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ x ∈ l, U < x
```

- `Frame.pure_big` · line 86 · unverified · axioms unavailable

```lean
theorem Frame.pure_big (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (hu : U < x) : ¬ low S U x
```

### [`Density.lean`](lean/unverified/Density.lean)

**unverified (not standalone, imports `Sieve.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sieve'

- `sieve_le` · line 8 · unverified · axioms unavailable

```lean
theorem sieve_le (S : Finset ℕ) : sieveA S ≤ sieveD S
```

- `accuracy_step` · line 14 · unverified · axioms unavailable

```lean
theorem accuracy_step {D A E p c c' w N M : ℕ} (h0 : A ≤ D) (hp : 0 < p)
    (hc : c'+w=c) (hm : N ≤ p*M+p ∧ p*M ≤ N+p)
    (h1 : Accurate D A E c N) (h2 : Accurate D A E w M) :
    Accurate (p*D) ((p-1)*A) (2*E) c' N
```

- `sieve_accuracy` · line 33 · unverified · axioms unavailable

```lean
theorem sieve_accuracy (S : Finset ℕ) (u d N : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime d) :
    Accurate (sieveD S) (sieveA S) (2^S.card) (survivors S u d N).card N
```

- `smallSet_data` · line 53 · unverified · axioms unavailable

```lean
theorem smallSet_data (H : ℕ) : ∀ p ∈ smallSet H, Nat.Prime p ∧ Nat.Coprime p 5
```

- `sieve_charge` · line 59 · unverified · axioms unavailable

```lean
theorem sieve_charge {R H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    R*N + H ≤ H*(survivors (smallSet H) u 5 N).card + H*2^(smallSet H).card
```

- `Cycle.time_sieve` · line 68 · unverified · axioms unavailable

```lean
theorem Cycle.time_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {R H : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    (2*R+1)*T b n+H ≤ (R+1)*X b + R*B b + H*2^(smallSet H).card
```

### [`Densitytest.lean`](lean/unverified/Densitytest.lean)

**unverified (not standalone, imports `Sieve.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sieve'

- `sieve_le` · line 8 · unverified · axioms unavailable

```lean
theorem sieve_le (S : Finset ℕ) : sieveA S ≤ sieveD S
```

- `accuracy_step` · line 14 · unverified · axioms unavailable

```lean
theorem accuracy_step {D A E p c c' w N M : ℕ} (h0 : A ≤ D) (hp : 0 < p)
    (hc : c'+w=c) (hm : N ≤ p*M+p ∧ p*M ≤ N+p)
    (h1 : Accurate D A E c N) (h2 : Accurate D A E w M) :
    Accurate (p*D) ((p-1)*A) (2*E) c' N
```

- `sieve_accuracy` · line 33 · unverified · axioms unavailable

```lean
theorem sieve_accuracy (S : Finset ℕ) (u d N : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime d) :
    Accurate (sieveD S) (sieveA S) (2^S.card) (survivors S u d N).card N
```

- `smallSet_data` · line 53 · unverified · axioms unavailable

```lean
theorem smallSet_data (H : ℕ) : ∀ p ∈ smallSet H, Nat.Prime p ∧ Nat.Coprime p 5
```

- `sieve_charge` · line 59 · unverified · axioms unavailable

```lean
theorem sieve_charge {R H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    R*N + H ≤ H*(survivors (smallSet H) u 5 N).card + H*2^(smallSet H).card
```

- `Cycle.time_sieve` · line 68 · unverified · axioms unavailable

```lean
theorem Cycle.time_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {R H : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    (2*R+1)*T b n+H ≤ (R+1)*X b + R*B b + H*2^(smallSet H).card
```

### [`DetectA.lean`](lean/unverified/DetectA.lean)

**unverified (not standalone, imports `DetectMin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectMin'

- `previous_clean` · line 10 · unverified · axioms unavailable

```lean
theorem previous_clean (hj : j ∈ events b n) :
    (g (prevJump b n j)).Coprime (C j)
```

- `detect_factor` · line 18 · unverified · axioms unavailable

```lean
theorem detect_factor (hj : j ∈ events b n) {A : ℕ}
    (ha : A*g j = s*denom (prevJump b n j)+t*heightAfter (prevJump b n j)) :
    detector b n s t j = Nat.gcd A (heightBefore j)*g j
```

- `detect_extra` · line 26 · unverified · axioms unavailable

```lean
theorem detect_extra (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (he : detector b n s t j = r*g j) (ht : 0 < t) :
    r ∣ heightBefore j ∧
    (r = 1 ∨ (gapTime b n j ≤ r ∧ ∀ e, r = 1+s*e → g j ≤ r))
```

### [`DetectAtest.lean`](lean/unverified/DetectAtest.lean)

**unverified (not standalone, imports `DetectMin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectMin'

- `previous_clean` · line 10 · unverified · axioms unavailable

```lean
theorem previous_clean (hj : j ∈ events b n) :
    (g (prevJump b n j)).Coprime (C j)
```

- `detect_factor` · line 18 · unverified · axioms unavailable

```lean
theorem detect_factor (hj : j ∈ events b n) {A : ℕ}
    (ha : A*g j = s*denom (prevJump b n j)+t*heightAfter (prevJump b n j)) :
    detector b n s t j = Nat.gcd A (heightBefore j)*g j
```

- `detect_extra` · line 26 · unverified · axioms unavailable

```lean
theorem detect_extra (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (he : detector b n s t j = r*g j) (ht : 0 < t) :
    r ∣ heightBefore j ∧
    (r = 1 ∨ (gapTime b n j ≤ r ∧ ∀ e, r = 1+s*e → g j ≤ r))
```

### [`DetectComposite.lean`](lean/unverified/DetectComposite.lean)

**unverified (not standalone, imports `DetectPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectPrime'

- `factor_scale` · line 6 · unverified · axioms unavailable

```lean
theorem factor_scale {x p k : ℕ} (hx : x=p*k) (hp : p≤k) (ht : t<p)
    (he : t*x ≤ s*p+t) : t^2*x ≤ s^2
```

- `comp_scale` · line 20 · unverified · axioms unavailable

```lean
theorem comp_scale (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hc : s.Coprime t) (hp : ¬(g j).Prime) :
    (g j = s+1 ∧ t = (g j).minFac) ∨ t^2*g j ≤ s^2
```

### [`DetectCompositetest.lean`](lean/unverified/DetectCompositetest.lean)

**unverified (not standalone, imports `DetectPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectPrime'

- `factor_scale` · line 6 · unverified · axioms unavailable

```lean
theorem factor_scale {x p k : ℕ} (hx : x=p*k) (hp : p≤k) (ht : t<p)
    (he : t*x ≤ s*p+t) : t^2*x ≤ s^2
```

- `comp_scale` · line 20 · unverified · axioms unavailable

```lean
theorem comp_scale (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hc : s.Coprime t) (hp : ¬(g j).Prime) :
    (g j = s+1 ∧ t = (g j).minFac) ∨ t^2*g j ≤ s^2
```

### [`DetectMin.lean`](lean/unverified/DetectMin.lean)

**unverified (not standalone, imports `Detector.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Detector'

- `rate_plus` · line 6 · unverified · axioms unavailable

```lean
theorem rate_plus (_hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    s*gapTime b n j+t=t*g j
```

- `divisor_linear` · line 11 · unverified · axioms unavailable

```lean
theorem divisor_linear (hu : q = 1+s*e) : q.Coprime s
```

- `detect_wait` · line 19 · unverified · axioms unavailable

```lean
theorem detect_wait (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hq : 1 < q) (hd : q ∣ detector b n s t j) (hs : q.Coprime s)
    (hw : 0 < w) (he : q ∣ s*w+t) : gapTime b n j ≤ w
```

- `detect_least` · line 32 · unverified · axioms unavailable

```lean
theorem detect_least (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hq : 1 < q) (hd : q ∣ detector b n s t j) (he : q = 1+s*e) :
    g j ≤ q
```

### [`DetectMintest.lean`](lean/unverified/DetectMintest.lean)

**unverified (not standalone, imports `Detector.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Detector'

- `rate_plus` · line 6 · unverified · axioms unavailable

```lean
theorem rate_plus (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    s*gapTime b n j+t=t*g j
```

- `divisor_linear` · line 11 · unverified · axioms unavailable

```lean
theorem divisor_linear (hu : q = 1+s*e) : q.Coprime s
```

- `detect_wait` · line 19 · unverified · axioms unavailable

```lean
theorem detect_wait (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hq : 1 < q) (hd : q ∣ detector b n s t j) (hs : q.Coprime s)
    (hw : 0 < w) (he : q ∣ s*w+t) : gapTime b n j ≤ w
```

- `detect_least` · line 32 · unverified · axioms unavailable

```lean
theorem detect_least (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hq : 1 < q) (hd : q ∣ detector b n s t j) (he : q = 1+s*e) :
    g j ≤ q
```

### [`DetectPrime.lean`](lean/unverified/DetectPrime.lean)

**unverified (not standalone, imports `DetectA.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectA'

- `rate_odd_divisor` · line 6 · unverified · axioms unavailable

```lean
theorem rate_odd_divisor (hs : 0 < s) (hl : s ≤ 2) (hq : 1 < q) (hc : q.Coprime 10) :
    ∃ e, q = 1+s*e
```

- `detect_prime` · line 17 · unverified · axioms unavailable

```lean
theorem detect_prime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    g j = (detector b n s t j).minFac ∧ (g j).Prime
```

- `detect_square` · line 34 · unverified · axioms unavailable

```lean
theorem detect_square (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    detector b n s t j = g j ∨ g j ^ 2 ≤ detector b n s t j
```

- `natural_min` · line 43 · unverified · axioms unavailable

```lean
theorem natural_min (hj : j ∈ events b n) (hr : fixedRate b n 1 1 j) :
    g j = (C j).minFac
```

### [`DetectPrimetest.lean`](lean/unverified/DetectPrimetest.lean)

**unverified (not standalone, imports `DetectA.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectA'

- `rate_odd_divisor` · line 6 · unverified · axioms unavailable

```lean
theorem rate_odd_divisor (hs : 0 < s) (hl : s ≤ 2) (hq : 1 < q) (hc : q.Coprime 10) :
    ∃ e, q = 1+s*e
```

- `detect_prime` · line 17 · unverified · axioms unavailable

```lean
theorem detect_prime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    g j = (detector b n s t j).minFac ∧ (g j).Prime
```

- `detect_square` · line 34 · unverified · axioms unavailable

```lean
theorem detect_square (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    detector b n s t j = g j ∨ g j ^ 2 ≤ detector b n s t j
```

- `natural_min` · line 45 · unverified · axioms unavailable

```lean
theorem natural_min (hj : j ∈ events b n) (hr : fixedRate b n 1 1 j) :
    g j = (C j).minFac
```

### [`Detector.lean`](lean/unverified/Detector.lean)

**unverified (not standalone, imports `RateQuot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateQuot'

- `candidate_clean` · line 8 · unverified · axioms unavailable

```lean
theorem candidate_clean (j : ℕ) : (C j).Coprime 10
```

- `detect_right` · line 12 · unverified · axioms unavailable

```lean
theorem detect_right (b n s t j : ℕ) : detector b n s t j ∣ C j
```

- `windowBound.forbid` · line 15 · unverified · axioms unavailable

```lean
theorem windowBound.forbid (hw : windowBound j d) (hq : 1 < q) (hd : q ∣ C j)
    (hu : 0 < u) (hl : u < d) : ¬q ∣ a j + u
```

- `rate_identity` · line 29 · unverified · axioms unavailable

```lean
theorem rate_identity (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j)+10*(s*a j+t*g j) = (s+t)*C j
```

- `detect_left` · line 35 · unverified · axioms unavailable

```lean
theorem detect_left (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    g j ∣ detector b n s t j
```

- `detect_value` · line 41 · unverified · axioms unavailable

```lean
theorem detect_value (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    detector b n s t j ∣ s*a j+t*g j
```

- `detect_coprime` · line 51 · unverified · axioms unavailable

```lean
theorem detect_coprime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hc : s.Coprime t) : s.Coprime (detector b n s t j)
```

### [`Detectortest.lean`](lean/unverified/Detectortest.lean)

**unverified (not standalone, imports `RateQuot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateQuot'

- `candidate_clean` · line 8 · unverified · axioms unavailable

```lean
theorem candidate_clean (j : ℕ) : (C j).Coprime 10
```

- `detect_right` · line 12 · unverified · axioms unavailable

```lean
theorem detect_right (b n s t j : ℕ) : detector b n s t j ∣ C j
```

- `windowBound.forbid` · line 15 · unverified · axioms unavailable

```lean
theorem windowBound.forbid (hw : windowBound j d) (hq : 1 < q) (hd : q ∣ C j)
    (hu : 0 < u) (hl : u < d) : ¬q ∣ a j + u
```

- `rate_identity` · line 29 · unverified · axioms unavailable

```lean
theorem rate_identity (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j)+10*(s*a j+t*g j) = (s+t)*C j
```

- `detect_left` · line 35 · unverified · axioms unavailable

```lean
theorem detect_left (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    g j ∣ detector b n s t j
```

- `detect_value` · line 41 · unverified · axioms unavailable

```lean
theorem detect_value (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    detector b n s t j ∣ s*a j+t*g j
```

- `detect_coprime` · line 51 · unverified · axioms unavailable

```lean
theorem detect_coprime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hc : s.Coprime t) : s.Coprime (detector b n s t j)
```

### [`DigitBound.lean`](lean/unverified/DigitBound.lean)

**unverified (not standalone, imports `Digits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Digits'

- `times_le_pow` · line 6 · unverified · axioms unavailable

```lean
theorem times_le_pow {t : ℕ} (ht : 1 ≤ t) {a : ℕ} (ha : 2 ≤ a) : t*a ≤ a^t
```

- `product_powers` · line 15 · unverified · axioms unavailable

```lean
theorem product_powers (a b c t : ℕ) (ht : 0 < t) :
    a*(b^t*c^t)^2 ≤ (a*(b*c)^2)^t
```

- `scale_reset` · line 24 · unverified · axioms unavailable

```lean
theorem scale_reset (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n ≤ t*330) :
    X b < (2^308)^t
```

- `scale_duration` · line 39 · unverified · axioms unavailable

```lean
theorem scale_duration (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n+1 ≤ t*512) :
    T b n < (2^320)^t
```

- `cover_small` · line 64 · unverified · axioms unavailable

```lean
theorem cover_small {p : ℕ} {l : List ℕ} (hc : ¬ (X n).Prime) (hk : 316 ≤ K b n)
    (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hu : ∃ i ∈ events b n, p ∣ g i) :
    p < (2^320)^(2^(l.length-8))
```

- `rapid_growth` · line 98 · unverified · axioms unavailable

```lean
theorem rapid_growth {l : List ℕ} (hl : rapid l) (hn : l ≠ []) :
    6^(2^(l.length-1)) ≤ 2*l.prod
```

- `rapid_large` · line 115 · unverified · axioms unavailable

```lean
theorem rapid_large {p : ℕ} {l : List ℕ} (hl : rapid (p::l)) (hh : 8 ≤ l.length) :
    (2^320)^(2^(l.length-8)) ≤ p
```

- `Cycle.rapid_prime` · line 124 · unverified · axioms unavailable

```lean
theorem Cycle.rapid_prime {b n : ℕ} (h : Cycle b n) (hk : 316 ≤ K b n) {l : List ℕ}
    (hl : rapid l) (hf : ∀ i ∈ events b n, covered l (g i)) : (X n).Prime
```

### [`DigitBoundtest.lean`](lean/unverified/DigitBoundtest.lean)

**unverified (not standalone, imports `Digits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Digits'

- `times_le_pow` · line 6 · unverified · axioms unavailable

```lean
theorem times_le_pow {t : ℕ} (ht : 1 ≤ t) {a : ℕ} (ha : 2 ≤ a) : t*a ≤ a^t
```

- `product_powers` · line 15 · unverified · axioms unavailable

```lean
theorem product_powers (a b c t : ℕ) (ht : 0 < t) :
    a*(b^t*c^t)^2 ≤ (a*(b*c)^2)^t
```

- `scale_reset` · line 24 · unverified · axioms unavailable

```lean
theorem scale_reset (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n ≤ t*330) :
    X b < (2^308)^t
```

- `scale_duration` · line 39 · unverified · axioms unavailable

```lean
theorem scale_duration (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n+1 ≤ t*512) :
    T b n < (2^320)^t
```

- `cover_small` · line 64 · unverified · axioms unavailable

```lean
theorem cover_small {p : ℕ} {l : List ℕ} (hc : ¬ (X n).Prime) (hk : 316 ≤ K b n)
    (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hu : ∃ i ∈ events b n, p ∣ g i) :
    p < (2^320)^(2^(l.length-8))
```

- `rapid_growth` · line 98 · unverified · axioms unavailable

```lean
theorem rapid_growth {l : List ℕ} (hl : rapid l) (hn : l ≠ []) :
    6^(2^(l.length-1)) ≤ 2*l.prod
```

- `rapid_large` · line 115 · unverified · axioms unavailable

```lean
theorem rapid_large {p : ℕ} {l : List ℕ} (hl : rapid (p::l)) (hh : 8 ≤ l.length) :
    (2^320)^(2^(l.length-8)) ≤ p
```

- `Cycle.rapid_prime` · line 124 · unverified · axioms unavailable

```lean
theorem Cycle.rapid_prime {b n : ℕ} (h : Cycle b n) (hk : 316 ≤ K b n) {l : List ℕ}
    (hl : rapid l) (hf : ∀ i ∈ events b n, covered l (g i)) : (X n).Prime
```

### [`DigitCount.lean`](lean/unverified/DigitCount.lean)

**unverified (not standalone, imports `DigitSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitSpan'

- `vector_card` · line 5 · unverified · axioms unavailable

```lean
theorem vector_card {S F : Finset ℕ} {m s : ℕ} (hm : 1 ≤ m)
    (hf : F.card ≤ s) (v : ℕ → ℕ → ℕ)
    (hb : ∀ i ∈ S, ∀ p ∈ F, v i p < m)
    (hu : ∀ i ∈ S, ∀ j ∈ S, (∀ p ∈ F, v i p = v j p) → i=j) :
    S.card ≤ m^s
```

- `digit_large_count` · line 22 · unverified · axioms unavailable

```lean
theorem digit_large_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).filter (fun i => D*R^s < g i)).card ≤ H^s
```

- `same_factors` · line 43 · unverified · axioms unavailable

```lean
theorem same_factors {j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (he : ∀ p ∈ bases b n, (g i).factorization p = (g j).factorization p) :
    g i = g j
```

- `size_kinds` · line 55 · unverified · axioms unavailable

```lean
theorem size_kinds (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).image g).card ≤ (H*R)^s
```

### [`DigitCounttest.lean`](lean/unverified/DigitCounttest.lean)

**unverified (not standalone, imports `DigitSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitSpan'

- `vector_card` · line 5 · unverified · axioms unavailable

```lean
theorem vector_card {S F : Finset ℕ} {m s : ℕ} (hm : 1 ≤ m)
    (hf : F.card ≤ s) (v : ℕ → ℕ → ℕ)
    (hb : ∀ i ∈ S, ∀ p ∈ F, v i p < m)
    (hu : ∀ i ∈ S, ∀ j ∈ S, (∀ p ∈ F, v i p = v j p) → i=j) :
    S.card ≤ m^s
```

- `digit_large_count` · line 22 · unverified · axioms unavailable

```lean
theorem digit_large_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).filter (fun i => D*R^s < g i)).card ≤ H^s
```

- `same_factors` · line 43 · unverified · axioms unavailable

```lean
theorem same_factors {j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (he : ∀ p ∈ bases b n, (g i).factorization p = (g j).factorization p) :
    g i = g j
```

- `size_kinds` · line 55 · unverified · axioms unavailable

```lean
theorem size_kinds (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).image g).card ≤ (H*R)^s
```

### [`DigitSpan.lean`](lean/unverified/DigitSpan.lean)

**unverified (not standalone, imports `SpanCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanCap'

- `regular_power` · line 12 · unverified · axioms unavailable

```lean
theorem regular_power (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D) :
    p ^ (g i).factorization p ≤ D
```

- `base_small` · line 22 · unverified · axioms unavailable

```lean
theorem base_small (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D)
    (hh : 0 < H) (hr : D ≤ R^H) : (g i).factorization p < H * radix R p
```

- `digit_order` · line 30 · unverified · axioms unavailable

```lean
theorem digit_order {a c : ℕ} (he : a / radix R p = c / radix R p) :
    a ≤ min a c + Nat.log p R
```

- `digit_dvd` · line 39 · unverified · axioms unavailable

```lean
theorem digit_dvd {j : ℕ} (hi : i ∈ events b n)
    (he : ∀ p ∈ bases b n, blockDigit R p (g i) = blockDigit R p (g j)) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass (bases b n) (fun _ => R)
```

### [`DigitSpantest.lean`](lean/unverified/DigitSpantest.lean)

**unverified (not standalone, imports `SpanCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanCap'

- `regular_power` · line 12 · unverified · axioms unavailable

```lean
theorem regular_power (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D) :
    p ^ (g i).factorization p ≤ D
```

- `base_small` · line 22 · unverified · axioms unavailable

```lean
theorem base_small (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D)
    (hh : 0 < H) (hr : D ≤ R^H) : (g i).factorization p < H * radix R p
```

- `digit_order` · line 30 · unverified · axioms unavailable

```lean
theorem digit_order {a c : ℕ} (he : a / radix R p = c / radix R p) :
    a ≤ min a c + Nat.log p R
```

- `digit_dvd` · line 39 · unverified · axioms unavailable

```lean
theorem digit_dvd {j : ℕ} (hi : i ∈ events b n)
    (he : ∀ p ∈ bases b n, blockDigit R p (g i) = blockDigit R p (g j)) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass (bases b n) (fun _ => R)
```

### [`Digits.lean`](lean/unverified/Digits.lean)

**unverified (not standalone, imports `Lift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Lift'

- `mark_lt` · line 16 · unverified · axioms unavailable

```lean
theorem mark_lt (l : List ℕ) (c : ℕ) : mark l c < 2^l.length
```

- `silent.eq` · line 22 · unverified · axioms unavailable

```lean
theorem silent.eq {l : List ℕ} {r c : ℕ} (h : silent l r) :
    mark l c = mark l (c+10*(r-1))
```

- `covered.lt` · line 31 · unverified · axioms unavailable

```lean
theorem covered.lt {l : List ℕ} {r c : ℕ} (h : covered l r)
    (hr : 0 < r) (hd : r ∣ c+10*(r-1)) (hp : r.Coprime 10) :
    mark l (c+10*(r-1)) < mark l c
```

- `digit_step` · line 57 · unverified · axioms unavailable

```lean
theorem digit_step {i : ℕ} (hi : b < i) (hi' : i < n) (l : List ℕ) :
    (covered l (g i) → mark l (C i) < mark l (C (i+1))) ∧
    (silent l (g i) → mark l (C i) = mark l (C (i+1)))
```

- `through_marks` · line 69 · unverified · axioms unavailable

```lean
theorem through_marks {l : List ℕ} {j : ℕ}
    (hf : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)))
    {t : ℕ} (ht : b < t) (ht' : t ≤ n) :
    K b t ≤ mark l (C t) + if j < t then 1 else 0
```

- `marks` · line 94 · unverified · axioms unavailable

```lean
theorem marks {l : List ℕ} (hf : ∀ i ∈ events b n, covered l (g i)) :
    K b n < 2^l.length
```

- `marks_last` · line 99 · unverified · axioms unavailable

```lean
theorem marks_last {l : List ℕ} {p : ℕ} (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hp : T b n < p) : K b n ≤ 2^l.length
```

### [`Digitstest.lean`](lean/unverified/Digitstest.lean)

**unverified (not standalone, imports `Lift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Lift'

- `mark_lt` · line 16 · unverified · axioms unavailable

```lean
theorem mark_lt (l : List ℕ) (c : ℕ) : mark l c < 2^l.length
```

- `silent.eq` · line 22 · unverified · axioms unavailable

```lean
theorem silent.eq {l : List ℕ} {r c : ℕ} (h : silent l r) :
    mark l c = mark l (c+10*(r-1))
```

- `covered.lt` · line 31 · unverified · axioms unavailable

```lean
theorem covered.lt {l : List ℕ} {r c : ℕ} (h : covered l r)
    (hr : 0 < r) (hd : r ∣ c+10*(r-1)) (hp : r.Coprime 10) :
    mark l (c+10*(r-1)) < mark l c
```

- `digit_step` · line 57 · unverified · axioms unavailable

```lean
theorem digit_step {i : ℕ} (hi : b < i) (hi' : i < n) (l : List ℕ) :
    (covered l (g i) → mark l (C i) < mark l (C (i+1))) ∧
    (silent l (g i) → mark l (C i) = mark l (C (i+1)))
```

- `through_marks` · line 69 · unverified · axioms unavailable

```lean
theorem through_marks {l : List ℕ} {j : ℕ}
    (hf : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)))
    {t : ℕ} (ht : b < t) (ht' : t ≤ n) :
    K b t ≤ mark l (C t) + if j < t then 1 else 0
```

- `marks` · line 94 · unverified · axioms unavailable

```lean
theorem marks {l : List ℕ} (hf : ∀ i ∈ events b n, covered l (g i)) :
    K b n < 2^l.length
```

- `marks_last` · line 99 · unverified · axioms unavailable

```lean
theorem marks_last {l : List ℕ} {p : ℕ} (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hp : T b n < p) : K b n ≤ 2^l.length
```

### [`Double.lean`](lean/unverified/Double.lean)

**unverified (not standalone, imports `Pairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pairs'

- `peel` · line 7 · unverified · axioms unavailable

```lean
theorem peel (hm : 0 < m) (h0 : m ≤ A^(4^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ M ≤ A^(4^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M^2 ≤ r
```

- `bounded_shift` · line 38 · unverified · axioms unavailable

```lean
theorem bounded_shift (h : Word c l) (hp : 0 < R)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(4^S.card+1)*R
```

- `count_distance` · line 61 · unverified · axioms unavailable

```lean
theorem count_distance (l : List ℕ) (r : ℕ) : l.count r*(r-1) ≤ distance l
```

- `divide_at` · line 69 · unverified · axioms unavailable

```lean
theorem divide_at (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B
```

- `double_exp` · line 89 · unverified · axioms unavailable

```lean
theorem double_exp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(4^(S.card+1))
```

- `double_count` · line 140 · unverified · axioms unavailable

```lean
theorem double_count : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(4^((sizes b n).card+1))
```

- `size_upper` · line 151 · unverified · axioms unavailable

```lean
theorem size_upper (hc : ¬(X n).Prime) :
    X b ≤ 1728*(2^(sizes b n).card*(K b n+1))^2
```

### [`Doubletest.lean`](lean/unverified/Doubletest.lean)

**unverified (not standalone, imports `Pairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pairs'

- `peel` · line 7 · unverified · axioms unavailable

```lean
theorem peel (hm : 0 < m) (h0 : m ≤ A^(4^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ M ≤ A^(4^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M^2 ≤ r
```

- `bounded_shift` · line 38 · unverified · axioms unavailable

```lean
theorem bounded_shift (h : Word c l) (hp : 0 < R)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(4^S.card+1)*R
```

- `count_distance` · line 61 · unverified · axioms unavailable

```lean
theorem count_distance (l : List ℕ) (r : ℕ) : l.count r*(r-1) ≤ distance l
```

- `divide_at` · line 69 · unverified · axioms unavailable

```lean
theorem divide_at (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B
```

- `double_exp` · line 89 · unverified · axioms unavailable

```lean
theorem double_exp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(4^(S.card+1))
```

- `double_count` · line 140 · unverified · axioms unavailable

```lean
theorem double_count : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(4^((sizes b n).card+1))
```

- `size_upper` · line 151 · unverified · axioms unavailable

```lean
theorem size_upper (hc : ¬(X n).Prime) :
    X b ≤ 1728*(2^(sizes b n).card*(K b n+1))^2
```

### [`Doubling.lean`](lean/unverified/Doubling.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

- `extend_runs` · line 9 · unverified · axioms unavailable

```lean
theorem extend_runs {A B : ℕ → Prop} {L d r : ℕ} (ha : shortRuns b n A L)
    (hr : d*L < r) (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (hb : ∀ x, B x → A x ∨ r ∣ x) : shortRuns b n B (2*L)
```

### [`Doublingtest.lean`](lean/unverified/Doublingtest.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

- `extend_runs` · line 9 · unverified · axioms unavailable

```lean
theorem extend_runs {A B : ℕ → Prop} {L d r : ℕ} (ha : shortRuns b n A L)
    (hr : d*L < r) (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (hb : ∀ x, B x → A x ∨ r ∣ x) : shortRuns b n B (2*L)
```

### [`Drop.lean`](lean/unverified/Drop.lean)

**unverified (not standalone, imports `Support.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Support'

- `mem_bucket` · line 9 · unverified · axioms unavailable

```lean
theorem mem_bucket {E : Finset ℕ} {i u v : ℕ} :
    i ∈ bucket E u v ↔ (u ≤ i ∧ i < v) ∧ i ∈ E
```

- `mono_ignored` · line 12 · unverified · axioms unavailable

```lean
theorem mono_ignored (E : Finset ℕ) : Monotone (ignored E)
```

- `mono_kept` · line 16 · unverified · axioms unavailable

```lean
theorem mono_kept (E : Finset ℕ) (b : ℕ) : Monotone (kept E b)
```

- `bucket_grow` · line 24 · unverified · axioms unavailable

```lean
theorem bucket_grow (E : Finset ℕ) {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v + kept E b u ≤ H u+11*(v-u)+kept E b v+∑ i ∈ bucket E u v, g i
```

- `bucket_total` · line 52 · unverified · axioms unavailable

```lean
theorem bucket_total (E : Finset ℕ) :
    X b ≤ expense E b n + ∑ i ∈ bucket E (b+1) n, g i
```

- `bucket_inside` · line 61 · unverified · axioms unavailable

```lean
theorem bucket_inside {E : Finset ℕ} {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * expense E b n ≤ X b)
    (hx : selected E b Q x i) (hy : selected E b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ bucket E (i+1) j, g w
```

- `bucket_divide` · line 96 · unverified · axioms unavailable

```lean
theorem bucket_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*expense E b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : selected E b Q x i) (hy : selected E b Q y j) :
    ignored E i + ((triangle M N x y).card+1) ≤ ignored E j
```

- `bucket_half` · line 138 · unverified · axioms unavailable

```lean
theorem bucket_half {i : ℕ} (hi : i ∈ bucket E (b+1) n) : 2*g i ≤ X b + expense E b n
```

- `bucket_top` · line 148 · unverified · axioms unavailable

```lean
theorem bucket_top {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*expense E b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (bucket E (b+1) n)).card
```

- `bucket_quadratic` · line 180 · unverified · axioms unavailable

```lean
theorem bucket_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*expense E b n ≤ X b) :
    M^2 ≤ 4*E.card
```

- `duration_at` · line 208 · unverified · axioms unavailable

```lean
theorem duration_at (E : Finset ℕ) {t q : ℕ} (ht : b < t) (hi : t ≤ n)
    (hq : 1 < q) (hd : q ∣ C t) :
    t-(b+1)+1 ≤ ignored E t*B b + kept E b t+q
```

- `drop_time` · line 238 · unverified · axioms unavailable

```lean
theorem drop_time (hc : ¬(X n).Prime) (E : Finset ℕ) :
    T b n + 1 ≤ (E.card+1)*B b + kept E b n
```

- `drop_bound` · line 253 · unverified · axioms unavailable

```lean
theorem drop_bound (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*expense E b n
```

- `drop_necessary` · line 261 · unverified · axioms unavailable

```lean
theorem drop_necessary (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n)
```

### [`Droptest.lean`](lean/unverified/Droptest.lean)

**unverified (not standalone, imports `Support.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Support'

- `mem_bucket` · line 9 · unverified · axioms unavailable

```lean
theorem mem_bucket {E : Finset ℕ} {i u v : ℕ} :
    i ∈ bucket E u v ↔ (u ≤ i ∧ i < v) ∧ i ∈ E
```

- `mono_ignored` · line 12 · unverified · axioms unavailable

```lean
theorem mono_ignored (E : Finset ℕ) : Monotone (ignored E)
```

- `mono_kept` · line 16 · unverified · axioms unavailable

```lean
theorem mono_kept (E : Finset ℕ) (b : ℕ) : Monotone (kept E b)
```

- `bucket_grow` · line 24 · unverified · axioms unavailable

```lean
theorem bucket_grow (E : Finset ℕ) {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v + kept E b u ≤ H u+11*(v-u)+kept E b v+∑ i ∈ bucket E u v, g i
```

- `bucket_total` · line 52 · unverified · axioms unavailable

```lean
theorem bucket_total (E : Finset ℕ) :
    X b ≤ expense E b n + ∑ i ∈ bucket E (b+1) n, g i
```

- `bucket_inside` · line 61 · unverified · axioms unavailable

```lean
theorem bucket_inside {E : Finset ℕ} {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * expense E b n ≤ X b)
    (hx : selected E b Q x i) (hy : selected E b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ bucket E (i+1) j, g w
```

- `bucket_divide` · line 96 · unverified · axioms unavailable

```lean
theorem bucket_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*expense E b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : selected E b Q x i) (hy : selected E b Q y j) :
    ignored E i + ((triangle M N x y).card+1) ≤ ignored E j
```

- `bucket_half` · line 138 · unverified · axioms unavailable

```lean
theorem bucket_half {i : ℕ} (hi : i ∈ bucket E (b+1) n) : 2*g i ≤ X b + expense E b n
```

- `bucket_top` · line 148 · unverified · axioms unavailable

```lean
theorem bucket_top {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*expense E b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (bucket E (b+1) n)).card
```

- `bucket_quadratic` · line 180 · unverified · axioms unavailable

```lean
theorem bucket_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*expense E b n ≤ X b) :
    M^2 ≤ 4*E.card
```

- `duration_at` · line 208 · unverified · axioms unavailable

```lean
theorem duration_at (E : Finset ℕ) {t q : ℕ} (ht : b < t) (hi : t ≤ n)
    (hq : 1 < q) (hd : q ∣ C t) :
    t-(b+1)+1 ≤ ignored E t*B b + kept E b t+q
```

- `drop_time` · line 240 · unverified · axioms unavailable

```lean
theorem drop_time (hc : ¬(X n).Prime) (E : Finset ℕ) :
    T b n + 1 ≤ (E.card+1)*B b + kept E b n
```

- `drop_bound` · line 255 · unverified · axioms unavailable

```lean
theorem drop_bound (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*expense E b n
```

- `drop_necessary` · line 263 · unverified · axioms unavailable

```lean
theorem drop_necessary (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n)
```

### [`DualFeed.lean`](lean/unverified/DualFeed.lean)

**unverified (not standalone, imports `DualWindow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DualWindow'

- `dual_step` · line 10 · unverified · axioms unavailable

```lean
theorem dual_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hk : K b n ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t
```

### [`DualFeedtest.lean`](lean/unverified/DualFeedtest.lean)

**unverified (not standalone, imports `DualWindow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DualWindow'

- `dual_step` · line 10 · unverified · axioms unavailable

```lean
theorem dual_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hk : K b n ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t
```

### [`DualWindow.lean`](lean/unverified/DualWindow.lean)

**unverified (not standalone, imports `BetterCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BetterCount'

- `high_bound` · line 8 · unverified · axioms unavailable

```lean
theorem high_bound (hl : b < n) (t : ℕ) : highCount b n t ≤ K b n
```

- `high_kept` · line 11 · unverified · axioms unavailable

```lean
theorem high_kept (hl : b < n) (t : ℕ) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤ K b n*(t*B b)
```

- `dual_wait` · line 28 · unverified · axioms unavailable

```lean
theorem dual_wait (hc : ¬(X n).Prime) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤ 256 * B b
```

- `dual_clock` · line 48 · unverified · axioms unavailable

```lean
theorem dual_clock (hc : ¬(X n).Prime) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*K b n)*B b
```

### [`DualWindowtest.lean`](lean/unverified/DualWindowtest.lean)

**unverified (not standalone, imports `BetterCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BetterCount'

- `high_bound` · line 8 · unverified · axioms unavailable

```lean
theorem high_bound (hl : b < n) (t : ℕ) : highCount b n t ≤ K b n
```

- `high_kept` · line 11 · unverified · axioms unavailable

```lean
theorem high_kept (hl : b < n) (t : ℕ) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤ K b n*(t*B b)
```

- `dual_wait` · line 28 · unverified · axioms unavailable

```lean
theorem dual_wait (hc : ¬(X n).Prime) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤ 256 * B b
```

- `dual_clock` · line 48 · unverified · axioms unavailable

```lean
theorem dual_clock (hc : ¬(X n).Prime) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*K b n)*B b
```

### [`EarlyCount.lean`](lean/unverified/EarlyCount.lean)

**unverified (not standalone, imports `PrefixSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixSquare'

- `early_number` · line 9 · unverified · axioms unavailable

```lean
theorem early_number (cut : EarlyCut b n j) {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b j ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 18496+12995*E.card
```

- `event_duration` · line 32 · unverified · axioms unavailable

```lean
theorem event_duration (hi : i ∈ events b n) : i-b ≤ (K b i+1)*B b
```

- `early_large` · line 48 · unverified · axioms unavailable

```lean
theorem early_large (hc : ¬(X n).Prime) (hk : K b j ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 18496+12995*G b j
```

- `early147` · line 62 · unverified · axioms unavailable

```lean
theorem early147 (hc : ¬(X n).Prime) : 147 ≤ K b j
```

- `early139` · line 76 · unverified · axioms unavailable

```lean
theorem early139 (hc : ¬(X n).Prime) (hk : K b j ≤ 1000) : 139 ≤ G b j
```

- `early111` · line 80 · unverified · axioms unavailable

```lean
theorem early111 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^6) : 111 ≤ G b j
```

- `early86` · line 84 · unverified · axioms unavailable

```lean
theorem early86 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^9) : 86 ≤ G b j
```

### [`EarlyCounttest.lean`](lean/unverified/EarlyCounttest.lean)

**unverified (not standalone, imports `PrefixSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixSquare'

- `early_number` · line 9 · unverified · axioms unavailable

```lean
theorem early_number (cut : EarlyCut b n j) {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b j ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 18496+12995*E.card
```

- `event_duration` · line 32 · unverified · axioms unavailable

```lean
theorem event_duration (hi : i ∈ events b n) : i-b ≤ (K b i+1)*B b
```

- `early_large` · line 48 · unverified · axioms unavailable

```lean
theorem early_large (hc : ¬(X n).Prime) (hk : K b j ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 18496+12995*G b j
```

- `early147` · line 62 · unverified · axioms unavailable

```lean
theorem early147 (hc : ¬(X n).Prime) : 147 ≤ K b j
```

- `early139` · line 76 · unverified · axioms unavailable

```lean
theorem early139 (hc : ¬(X n).Prime) (hk : K b j ≤ 1000) : 139 ≤ G b j
```

- `early111` · line 80 · unverified · axioms unavailable

```lean
theorem early111 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^6) : 111 ≤ G b j
```

- `early86` · line 84 · unverified · axioms unavailable

```lean
theorem early86 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^9) : 86 ≤ G b j
```

### [`EarlyCover.lean`](lean/unverified/EarlyCover.lean)

**unverified (not standalone, imports `CutMin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutMin'

- `inside_cover` · line 10 · unverified · axioms unavailable

```lean
theorem inside_cover (hj : j ≤ n) (hb : b < j) (he : CutCover b j E (B b)) :
    kept E b j ≤ (E.card+1)*(2*B b)
```

- `prefix_cut_cost` · line 41 · unverified · axioms unavailable

```lean
theorem prefix_cut_cost (hi : j ∈ events b n) (he : CutCover b j E (B b)) :
    expense (fast b j 12) b j ≤ 2^14*(E.card+1)*B b
```

### [`EarlyCovertest.lean`](lean/unverified/EarlyCovertest.lean)

**unverified (not standalone, imports `CutMin.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutMin'

- `inside_cover` · line 10 · unverified · axioms unavailable

```lean
theorem inside_cover (hj : j ≤ n) (hb : b < j) (he : CutCover b j E (B b)) :
    kept E b j ≤ (E.card+1)*(2*B b)
```

- `prefix_cut_cost` · line 41 · unverified · axioms unavailable

```lean
theorem prefix_cut_cost (hi : j ∈ events b n) (he : CutCover b j E (B b)) :
    expense (fast b j 12) b j ≤ 2^14*(E.card+1)*B b
```

### [`EarlyCutCost.lean`](lean/unverified/EarlyCutCost.lean)

**unverified (not standalone, imports `EarlyExpo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyExpo'

- `prefix_heavy` · line 12 · unverified · axioms unavailable

```lean
theorem prefix_heavy (cut : EarlyCut b n j) (hu : 18 ≤ u) (hl : 12*u ≤ Nat.log 2 (X b))
    (he : CutCover b j E (B b)) (hk : E.card+1 ≤ 2^u) :
    2*(u^2/10) ≤ (fast b j 12).card
```

- `prefix_product` · line 26 · unverified · axioms unavailable

```lean
theorem prefix_product (cut : EarlyCut b n j) (hl : 222 ≤ Nat.log 2 (X b))
    (hs : E ⊆ events b j) (he : CutCover b j E (B b)) :
    X b ^ prefixRank b < ∏ i ∈ E, g i
```

### [`EarlyCutCosttest.lean`](lean/unverified/EarlyCutCosttest.lean)

**unverified (not standalone, imports `EarlyExpo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyExpo'

- `prefix_heavy` · line 12 · unverified · axioms unavailable

```lean
theorem prefix_heavy (cut : EarlyCut b n j) (hu : 18 ≤ u) (hl : 12*u ≤ Nat.log 2 (X b))
    (he : CutCover b j E (B b)) (hk : E.card+1 ≤ 2^u) :
    2*(u^2/10) ≤ (fast b j 12).card
```

- `prefix_product` · line 26 · unverified · axioms unavailable

```lean
theorem prefix_product (cut : EarlyCut b n j) (hl : 222 ≤ Nat.log 2 (X b))
    (hs : E ⊆ events b j) (he : CutCover b j E (B b)) :
    X b ^ prefixRank b < ∏ i ∈ E, g i
```

### [`EarlyExpo.lean`](lean/unverified/EarlyExpo.lean)

**unverified (not standalone, imports `EarlyCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCover'

- `pre_sqrt` · line 8 · unverified · axioms unavailable

```lean
theorem pre_sqrt (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P) :
    2^(15+5*u)*Y ≤ P
```

- `pre_expense` · line 22 · unverified · axioms unavailable

```lean
theorem pre_expense (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P)
    (he : A ≤ 2^14*2^u*Y) :
    2*21^(56*u)*A ≤ 20^(56*u)*P
```

- `pre_count` · line 32 · unverified · axioms unavailable

```lean
theorem pre_count (hu : 18 ≤ u) (hh : (56*u)^2 ≤ 18496+12995*A) :
    2*(u^2/10) ≤ A
```

### [`EarlyExpotest.lean`](lean/unverified/EarlyExpotest.lean)

**unverified (not standalone, imports `EarlyCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCover'

- `pre_sqrt` · line 8 · unverified · axioms unavailable

```lean
theorem pre_sqrt (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P) :
    2^(15+5*u)*Y ≤ P
```

- `pre_expense` · line 22 · unverified · axioms unavailable

```lean
theorem pre_expense (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P)
    (he : A ≤ 2^14*2^u*Y) :
    2*21^(56*u)*A ≤ 20^(56*u)*P
```

- `pre_count` · line 32 · unverified · axioms unavailable

```lean
theorem pre_count (hu : 18 ≤ u) (hh : (56*u)^2 ≤ 18496+12995*A) :
    2*(u^2/10) ≤ A
```

### [`EarlyHeight.lean`](lean/unverified/EarlyHeight.lean)

**unverified (not standalone, imports `EarlyMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyMass'

- `event_height` · line 10 · unverified · axioms unavailable

```lean
theorem event_height (hi : i ∈ events b n) :
    eventMass b i ≤ H i ∧ H i ≤ 10+12*eventMass b i+11*B b
```

- `event_height_kept` · line 18 · unverified · axioms unavailable

```lean
theorem event_height_kept (hi : i ∈ events b n) (E : Finset ℕ) :
    H i ≤ 2^E.card*(10+22*B b+12*kept E b i)
```

- `early_low` · line 34 · unverified · axioms unavailable

```lean
theorem early_low (hc : ¬(X n).Prime) : X b < 209*eventMass b j
```

- `early_omit` · line 43 · unverified · axioms unavailable

```lean
theorem early_omit (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 209*(2^E.card*(10+22*B b+12*kept E b j))
```

- `early_ranges` · line 48 · unverified · axioms unavailable

```lean
theorem early_ranges (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    17*X b < 20*a i ∧ 3*X i < 5*X b ∧ X i < 2*a i
```

- `early_quotient` · line 58 · unverified · axioms unavailable

```lean
theorem early_quotient (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    2*hQuot i < denom i
```

### [`EarlyHeighttest.lean`](lean/unverified/EarlyHeighttest.lean)

**unverified (not standalone, imports `EarlyMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyMass'

- `event_height` · line 10 · unverified · axioms unavailable

```lean
theorem event_height (hi : i ∈ events b n) :
    eventMass b i ≤ H i ∧ H i ≤ 10+12*eventMass b i+11*B b
```

- `event_height_kept` · line 18 · unverified · axioms unavailable

```lean
theorem event_height_kept (hi : i ∈ events b n) (E : Finset ℕ) :
    H i ≤ 2^E.card*(10+22*B b+12*kept E b i)
```

- `early_low` · line 34 · unverified · axioms unavailable

```lean
theorem early_low (hc : ¬(X n).Prime) : X b < 209*eventMass b j
```

- `early_omit` · line 43 · unverified · axioms unavailable

```lean
theorem early_omit (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 209*(2^E.card*(10+22*B b+12*kept E b j))
```

- `early_ranges` · line 48 · unverified · axioms unavailable

```lean
theorem early_ranges (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    17*X b < 20*a i ∧ 3*X i < 5*X b ∧ X i < 2*a i
```

- `early_quotient` · line 58 · unverified · axioms unavailable

```lean
theorem early_quotient (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    2*hQuot i < denom i
```

### [`EarlyMass.lean`](lean/unverified/EarlyMass.lean)

**unverified (not standalone, imports `BalanceLimits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalanceLimits'

- `eventMass_sum` · line 8 · unverified · axioms unavailable

```lean
theorem eventMass_sum (b t : ℕ) : eventMass b t = ∑ i ∈ events b t, g i
```

- `eventMass_mono` · line 11 · unverified · axioms unavailable

```lean
theorem eventMass_mono (b : ℕ) : Monotone (eventMass b)
```

- `eventMass_next` · line 13 · unverified · axioms unavailable

```lean
theorem eventMass_next (ht : b < t) :
    eventMass b (t+1) = eventMass b t + if 1 < g t then g t else 0
```

- `eventMass_nil` · line 17 · unverified · axioms unavailable

```lean
theorem eventMass_nil (b : ℕ) : eventMass b (b+1) = 0
```

- `mass_identity` · line 29 · unverified · axioms unavailable

```lean
theorem mass_identity (ht : b < t) (hn : t ≤ n) :
    a t + eventMass b t ≤ X b ∧ X b ≤ a t+eventMass b t+(t-(b+1))
```

- `mass_half` · line 41 · unverified · axioms unavailable

```lean
theorem mass_half (hc : ¬(X n).Prime) : 499*X b < 1000*eventMass b n
```

- `early_exists` · line 48 · unverified · axioms unavailable

```lean
theorem early_exists (hc : ¬(X n).Prime) : ∃ j, EarlyCut b n j
```

- `event_time` · line 67 · unverified · axioms unavailable

```lean
theorem event_time (hi : i ∈ events b n) : i-b ≤ eventMass b i+B b
```

### [`EarlyMasstest.lean`](lean/unverified/EarlyMasstest.lean)

**unverified (not standalone, imports `BalanceLimits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BalanceLimits'

- `eventMass_sum` · line 8 · unverified · axioms unavailable

```lean
theorem eventMass_sum (b t : ℕ) : eventMass b t = ∑ i ∈ events b t, g i
```

- `eventMass_mono` · line 11 · unverified · axioms unavailable

```lean
theorem eventMass_mono (b : ℕ) : Monotone (eventMass b)
```

- `eventMass_next` · line 13 · unverified · axioms unavailable

```lean
theorem eventMass_next (ht : b < t) :
    eventMass b (t+1) = eventMass b t + if 1 < g t then g t else 0
```

- `eventMass_nil` · line 17 · unverified · axioms unavailable

```lean
theorem eventMass_nil (b : ℕ) : eventMass b (b+1) = 0
```

- `mass_identity` · line 29 · unverified · axioms unavailable

```lean
theorem mass_identity (ht : b < t) (hn : t ≤ n) :
    a t + eventMass b t ≤ X b ∧ X b ≤ a t+eventMass b t+(t-(b+1))
```

- `mass_half` · line 41 · unverified · axioms unavailable

```lean
theorem mass_half (hc : ¬(X n).Prime) : 499*X b < 1000*eventMass b n
```

- `early_exists` · line 48 · unverified · axioms unavailable

```lean
theorem early_exists (hc : ¬(X n).Prime) : ∃ j, EarlyCut b n j
```

- `event_time` · line 67 · unverified · axioms unavailable

```lean
theorem event_time (hi : i ∈ events b n) : i-b ≤ eventMass b i+B b
```

### [`EarlySlots.lean`](lean/unverified/EarlySlots.lean)

**unverified (not standalone, imports `FirstBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstBound'

- `Cycle.after_event` · line 11 · unverified · axioms unavailable

```lean
theorem Cycle.after_event {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n)
    (hp : a.Prime) (ha : a ∣ g i) : i ≤ prevJump b n i+a
```

- `Cycle.linked` · line 17 · unverified · axioms unavailable

```lean
theorem Cycle.linked {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n) (hs : b ≤ s)
    (hj : s < prevJump b n i) (hp : a.Prime) (ha : a ∣ g i) :
    prevJump b n i ∈ events b n ∧ prevJump b n i < i ∧ ¬a ∣ g (prevJump b n i)
```

- `small_power` · line 30 · unverified · axioms unavailable

```lean
theorem small_power (hi : i ∈ events b n) (hq : ¬q ∣ g i) (hr : ¬r ∣ g i)
    (hp : ¬p*p^k ∣ X i) : g i ≤ p^k
```

- `outside_bound` · line 47 · unverified · axioms unavailable

```lean
theorem outside_bound (hs : b ≤ s) (hclear : PreClear s p q (p^k)) (ha : p^k ≤ q)
    (hi : i ∈ events b n) (hsi : s < i)
    (hf : ∀ j, s < j → j ≤ i → ¬ r ∣ g j) :
    (q ∣ g i → i ≤ s+p+q) ∧ (p ∣ g i → i ≤ s+2*p+q)
```

### [`EarlySlotstest.lean`](lean/unverified/EarlySlotstest.lean)

**unverified (not standalone, imports `FirstBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstBound'

- `Cycle.after_event` · line 11 · unverified · axioms unavailable

```lean
theorem Cycle.after_event {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n)
    (hp : a.Prime) (ha : a ∣ g i) : i ≤ prevJump b n i+a
```

- `Cycle.linked` · line 17 · unverified · axioms unavailable

```lean
theorem Cycle.linked {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n) (hs : b ≤ s)
    (hj : s < prevJump b n i) (hp : a.Prime) (ha : a ∣ g i) :
    prevJump b n i ∈ events b n ∧ prevJump b n i < i ∧ ¬a ∣ g (prevJump b n i)
```

- `small_power` · line 30 · unverified · axioms unavailable

```lean
theorem small_power (hi : i ∈ events b n) (hq : ¬q ∣ g i) (hr : ¬r ∣ g i)
    (hp : ¬p*p^k ∣ X i) : g i ≤ p^k
```

- `outside_bound` · line 47 · unverified · axioms unavailable

```lean
theorem outside_bound (hs : b ≤ s) (hclear : PreClear s p q (p^k)) (ha : p^k ≤ q)
    (hi : i ∈ events b n) (hsi : s < i)
    (hf : ∀ j, s < j → j ≤ i → ¬ r ∣ g j) :
    (q ∣ g i → i ≤ s+p+q) ∧ (p ∣ g i → i ≤ s+2*p+q)
```

### [`EdgeBound.lean`](lean/unverified/EdgeBound.lean)

**unverified (not standalone, imports `EdgeMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeMass'

- `edge_scaling` · line 6 · unverified · axioms unavailable

```lean
theorem edge_scaling {D H : ℕ} (hs : m+1 ≤ P) (hr : 0<R) (hh : H ≤ (m+1)*R)
    (hd : 2*P*D ≤ m*D + 2*P*H) : D < 2*P*R
```

- `edge_distance` · line 18 · unverified · axioms unavailable

```lean
theorem edge_distance (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l < 2*P*R
```

- `edge_count` · line 33 · unverified · axioms unavailable

```lean
theorem edge_count (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    l.count R ≤ A.card+1
```

- `edge_length` · line 43 · unverified · axioms unavailable

```lean
theorem edge_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : ∀ x ∈ S, ∃ p ∈ A, p ∣ x) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hb : ∀ x ∈ S, 0 < x) :
    l.length+1 ≤ (A.card+2)^S.card
```

### [`EdgeBoundtest.lean`](lean/unverified/EdgeBoundtest.lean)

**unverified (not standalone, imports `EdgeMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeMass'

- `edge_scaling` · line 6 · unverified · axioms unavailable

```lean
theorem edge_scaling {D H : ℕ} (hs : m+1 ≤ P) (hr : 0<R) (hh : H ≤ (m+1)*R)
    (hd : 2*P*D ≤ m*D + 2*P*H) : D < 2*P*R
```

- `edge_distance` · line 18 · unverified · axioms unavailable

```lean
theorem edge_distance (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l < 2*P*R
```

- `edge_count` · line 33 · unverified · axioms unavailable

```lean
theorem edge_count (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    l.count R ≤ A.card+1
```

- `edge_length` · line 43 · unverified · axioms unavailable

```lean
theorem edge_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : ∀ x ∈ S, ∃ p ∈ A, p ∣ x) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hb : ∀ x ∈ S, 0 < x) :
    l.length+1 ≤ (A.card+2)^S.card
```

### [`EdgeMass.lean`](lean/unverified/EdgeMass.lean)

**unverified (not standalone, imports `EdgeReturn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeReturn'

- `load_pos` · line 15 · unverified · axioms unavailable

```lean
theorem load_pos (h : Word c (x::y::l)) (ha : offers A (x::y::l)) :
    1 ≤ loadAt A x c
```

- `register_cons` · line 22 · unverified · axioms unavailable

```lean
theorem register_cons (A : Finset ℕ) (r x c : ℕ) (l : List ℕ) :
    register A r c (x::l) = loadAt A r c + register A r (c+10*(x-1)) l
```

- `paid_cons` · line 26 · unverified · axioms unavailable

```lean
theorem paid_cons (h : Word c (x::y::l)) (ha : offers A (x::y::l)) (hx : x ∈ S) :
    x-1 + edgePaid S A (c+10*(x-1)) (y::l) ≤ edgePaid S A c (x::y::l)
```

- `offers.tail` · line 33 · unverified · axioms unavailable

```lean
theorem offers.tail (ha : offers A (x::l)) : offers A l
```

- `paid_distance` · line 36 · unverified · axioms unavailable

```lean
theorem paid_distance (h : Word c l) (ha : offers A l)
    (hs : ∀ x ∈ l, x ∈ S) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ edgePaid S A c l+R
```

- `registered` · line 49 · unverified · axioms unavailable

```lean
theorem registered (h : Word c l) (ha : offers A l) (x : ℕ) :
    l.count x ≤ register A x c l+1
```

- `register_upper` · line 66 · unverified · axioms unavailable

```lean
theorem register_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (x : ℕ) :
    2*P*((x-1)*register A x c l) ≤ A.card*(distance l+2*P*(x-1))
```

- `paid_upper` · line 71 · unverified · axioms unavailable

```lean
theorem paid_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (S : Finset ℕ) :
    2*P*edgePaid S A c l ≤ S.card*A.card*distance l+2*P*(A.card*∑ x ∈ S, (x-1))
```

### [`EdgeMasstest.lean`](lean/unverified/EdgeMasstest.lean)

**unverified (not standalone, imports `EdgeReturn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeReturn'

- `load_pos` · line 15 · unverified · axioms unavailable

```lean
theorem load_pos (h : Word c (x::y::l)) (ha : offers A (x::y::l)) :
    1 ≤ loadAt A x c
```

- `register_cons` · line 22 · unverified · axioms unavailable

```lean
theorem register_cons (A : Finset ℕ) (r x c : ℕ) (l : List ℕ) :
    register A r c (x::l) = loadAt A r c + register A r (c+10*(x-1)) l
```

- `paid_cons` · line 26 · unverified · axioms unavailable

```lean
theorem paid_cons (h : Word c (x::y::l)) (ha : offers A (x::y::l)) (hx : x ∈ S) :
    x-1 + edgePaid S A (c+10*(x-1)) (y::l) ≤ edgePaid S A c (x::y::l)
```

- `offers.tail` · line 33 · unverified · axioms unavailable

```lean
theorem offers.tail (ha : offers A (x::l)) : offers A l
```

- `paid_distance` · line 36 · unverified · axioms unavailable

```lean
theorem paid_distance (h : Word c l) (ha : offers A l)
    (hs : ∀ x ∈ l, x ∈ S) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ edgePaid S A c l+R
```

- `registered` · line 49 · unverified · axioms unavailable

```lean
theorem registered (h : Word c l) (ha : offers A l) (x : ℕ) :
    l.count x ≤ register A x c l+1
```

- `register_upper` · line 66 · unverified · axioms unavailable

```lean
theorem register_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (x : ℕ) :
    2*P*((x-1)*register A x c l) ≤ A.card*(distance l+2*P*(x-1))
```

- `paid_upper` · line 71 · unverified · axioms unavailable

```lean
theorem paid_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (S : Finset ℕ) :
    2*P*edgePaid S A c l ≤ S.card*A.card*distance l+2*P*(A.card*∑ x ∈ S, (x-1))
```

### [`EdgeReturn.lean`](lean/unverified/EdgeReturn.lean)

**unverified (not standalone, imports `DenseCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseCount'

- `marked_head` · line 11 · unverified · axioms unavailable

```lean
theorem marked_head (h : Word c (x::y::l)) (hp : p ∣ y) : marked x p c
```

- `mark_gap` · line 19 · unverified · axioms unavailable

```lean
theorem mark_gap (h : marked x p c) (h' : marked x p (c+10*d))
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p) ≤ d
```

- `step_even` · line 33 · unverified · axioms unavailable

```lean
theorem step_even (h : Word c (z::l)) : 2 ∣ z-1
```

- `from_anchor` · line 37 · unverified · axioms unavailable

```lean
theorem from_anchor (h : Word c l) (hm : marked x p r) (hc : c=r+10*d)
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p)*visits x p c l ≤ d+distance l
```

- `mark_sum` · line 55 · unverified · axioms unavailable

```lean
theorem mark_sum (h : Word c l) (x p : ℕ) :
    2*(x*p)*visits x p c l ≤ distance l+2*(x*p)
```

- `lower_charge` · line 71 · unverified · axioms unavailable

```lean
theorem lower_charge {a b j k : ℕ} (hab : a ≤ b) (hj : b*j ≤ k+b) :
    a*j ≤ k+a
```

- `mark_charge` · line 80 · unverified · axioms unavailable

```lean
theorem mark_charge (h : Word c l) (x : ℕ) (hp : P ≤ p) :
    2*P*((x-1)*visits x p c l) ≤ distance l+2*P*(x-1)
```

- `mark_single` · line 87 · unverified · axioms unavailable

```lean
theorem mark_single (h : Word c l) (hp : P ≤ p) (hd : distance l < 2*P*x) :
    visits x p c l ≤ 1
```

### [`EdgeReturntest.lean`](lean/unverified/EdgeReturntest.lean)

**unverified (not standalone, imports `DenseCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseCount'

- `marked_head` · line 11 · unverified · axioms unavailable

```lean
theorem marked_head (h : Word c (x::y::l)) (hp : p ∣ y) : marked x p c
```

- `mark_gap` · line 19 · unverified · axioms unavailable

```lean
theorem mark_gap (h : marked x p c) (h' : marked x p (c+10*d))
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p) ≤ d
```

- `step_even` · line 33 · unverified · axioms unavailable

```lean
theorem step_even (h : Word c (z::l)) : 2 ∣ z-1
```

- `from_anchor` · line 37 · unverified · axioms unavailable

```lean
theorem from_anchor (h : Word c l) (hm : marked x p r) (hc : c=r+10*d)
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p)*visits x p c l ≤ d+distance l
```

- `mark_sum` · line 55 · unverified · axioms unavailable

```lean
theorem mark_sum (h : Word c l) (x p : ℕ) :
    2*(x*p)*visits x p c l ≤ distance l+2*(x*p)
```

- `lower_charge` · line 70 · unverified · axioms unavailable

```lean
theorem lower_charge {a b j k : ℕ} (hab : a ≤ b) (hj : b*j ≤ k+b) :
    a*j ≤ k+a
```

- `mark_charge` · line 79 · unverified · axioms unavailable

```lean
theorem mark_charge (h : Word c l) (x : ℕ) (hp : P ≤ p) :
    2*P*((x-1)*visits x p c l) ≤ distance l+2*P*(x-1)
```

- `mark_single` · line 86 · unverified · axioms unavailable

```lean
theorem mark_single (h : Word c l) (hp : P ≤ p) (hd : distance l < 2*P*x) :
    visits x p c l ≤ 1
```

### [`Efficient.lean`](lean/unverified/Efficient.lean)

**unverified (not standalone, imports `QuickCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickCheck'

- `combine_checks` · line 11 · unverified · axioms unavailable

```lean
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true
```

- `checks_0` · line 17 · unverified · axioms unavailable

```lean
theorem checks_0 : checks [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] = true
```

- `checks_1` · line 19 · unverified · axioms unavailable

```lean
theorem checks_1 : checks [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] = true
```

- `checks_2` · line 21 · unverified · axioms unavailable

```lean
theorem checks_2 : checks [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] = true
```

- `checks_3` · line 23 · unverified · axioms unavailable

```lean
theorem checks_3 : checks [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] = true
```

- `checks_4` · line 25 · unverified · axioms unavailable

```lean
theorem checks_4 : checks [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] = true
```

- `checks_5` · line 27 · unverified · axioms unavailable

```lean
theorem checks_5 : checks [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] = true
```

- `checks_6` · line 29 · unverified · axioms unavailable

```lean
theorem checks_6 : checks [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] = true
```

- `checks_7` · line 31 · unverified · axioms unavailable

```lean
theorem checks_7 : checks [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] = true
```

- `checks_8` · line 33 · unverified · axioms unavailable

```lean
theorem checks_8 : checks [121, 539, 13689, 5577, 42471, 552123, 351351] = true
```

- `checks_9` · line 35 · unverified · axioms unavailable

```lean
theorem checks_9 : checks [169, 567, 20449, 5733, 43659, 670761, 429429] = true
```

- `checks_10` · line 37 · unverified · axioms unavailable

```lean
theorem checks_10 : checks [21, 637, 231, 6237, 50193, 1002001, 567567] = true
```

- `checks_11` · line 39 · unverified · axioms unavailable

```lean
theorem checks_11 : checks [33, 847, 273, 7007, 51597, 1656369, 693693] = true
```

- `checks_12` · line 41 · unverified · axioms unavailable

```lean
theorem checks_12 : checks [39, 891, 429, 7371, 53361, 3003, 819819] = true
```

- `checks_13` · line 43 · unverified · axioms unavailable

```lean
theorem checks_13 : checks [63, 1053, 693, 7623, 61347, 9009, 891891] = true
```

- `checks_14` · line 45 · unverified · axioms unavailable

```lean
theorem checks_14 : checks [77, 1089, 819, 10647, 68607, 21021, 1054053] = true
```

- `checks_15` · line 47 · unverified · axioms unavailable

```lean
theorem checks_15 : checks [91, 1183, 1001, 11011, 74529, 27027, 1288287] = true
```

- `checks_16` · line 49 · unverified · axioms unavailable

```lean
theorem checks_16 : checks [99, 1323, 1287, 11583, 77077, 33033, 2081079] = true
```

- `checks_17` · line 51 · unverified · axioms unavailable

```lean
theorem checks_17 : checks [117, 1521, 1617, 13013, 91091, 39039, 2459457] = true
```

- `more_short` · line 53 · unverified · axioms unavailable

```lean
theorem more_short : prune moreAlpha 13 [] = true
```

### [`Exact.lean`](lean/unverified/Exact.lean)

**unverified (not standalone, imports `RecordList.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RecordList'

- `Cycle.idle_level` · line 7 · unverified · axioms unavailable

```lean
theorem Cycle.idle_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n) (hg : g t = 1) :
    nextLevel b n (t+1) = nextLevel b n t
```

- `Cycle.exact_level` · line 16 · unverified · axioms unavailable

```lean
theorem Cycle.exact_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n)
    (hg : 1 < g t) (hd : gapTime b n t = g t) :
    nextLevel b n (t+1) = nextLevel b n t + 5 ∧ g t ∣ nextLevel b n t
```

- `Cycle.exact_cover` · line 31 · unverified · axioms unavailable

```lean
theorem Cycle.exact_cover {b n u t : ℕ} {l : List ℕ} (h : Cycle b n) (hrec : Records u t l)
    (hu : b < u) (ht : t ≤ n)
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → gapTime b n i = g i) :
    nextLevel b n t = nextLevel b n u + 5*l.length ∧
    ∀ j < l.length, ∃ p ∈ l, p ∣ nextLevel b n u + 5*j
```

- `sieve_coarse` · line 54 · unverified · axioms unavailable

```lean
theorem sieve_coarse {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5) :
    sieveD S ≤ 2^S.card * sieveA S
```

- `covered_length` · line 64 · unverified · axioms unavailable

```lean
theorem covered_length {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5)
    {u N : ℕ} (hc : ∀ j < N, ∃ p ∈ S, p ∣ u+5*j) : N < 4^S.card
```

### [`ExactGap.lean`](lean/unverified/ExactGap.lean)

**unverified (not standalone, imports `Balanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Balanced'

- `time` · line 14 · unverified · axioms unavailable

```lean
theorem time : b ≤ i ∧ i < j ∧ j < n ∧ j-i = g j
```

- `abscissa` · line 23 · unverified · axioms unavailable

```lean
theorem abscissa : X j = X i + 10 * g j
```

- `size_prime` · line 26 · unverified · axioms unavailable

```lean
theorem size_prime (h : Cycle b n) : (g j).Prime
```

- `clean` · line 33 · unverified · axioms unavailable

```lean
theorem clean (h : Cycle b n) : (g i).Coprime (g j)
```

- `shifted_value` · line 39 · unverified · axioms unavailable

```lean
theorem shifted_value (h : Cycle b n) : g j ∣ a (i+1) + 1
```

- `size_denom` · line 46 · unverified · axioms unavailable

```lean
theorem size_denom (h : Cycle b n) : g j ∣ denom i
```

- `factor` · line 53 · unverified · axioms unavailable

```lean
theorem factor (h : Cycle b n) :
    ∃ u, 0 < u ∧ u.Coprime 10 ∧ X i = u * (g i * g j) ∧ denom j = u * g i + 10
```

- `large` · line 64 · unverified · axioms unavailable

```lean
theorem large (h : Cycle b n) (hh : X i < 3 * (g i * g j)) : X i = g i * g j
```

- `equal_factor` · line 74 · unverified · axioms unavailable

```lean
theorem equal_factor {k u : ℕ} (hx : X i=u*(g i*g j))
    (hy : X j=u*(g j*g k)) : u = 1 ∧ g k = g i+10
```

- `step_two` · line 89 · unverified · axioms unavailable

```lean
theorem step_two (h : Cycle b n) {k : ℕ} (hjk : AtLimit b n j k)
    (ha : X i < 3*(g i*g j)) (hb : X j < 3*(g j*g k)) :
    g k = g i + 10
```

- `five` · line 95 · unverified · axioms unavailable

```lean
theorem five (h : Cycle b n) {k l m : ℕ} (hjk : AtLimit b n j k)
    (hkl : AtLimit b n k l) (hlm : AtLimit b n l m) (ha : ¬ 3 ∣ g i) :
    3*(g i*g j) ≤ X i ∨ 3*(g j*g k) ≤ X j ∨ 3*(g k*g l) ≤ X k ∨ 3*(g l*g m) ≤ X l
```

### [`ExactGaptest.lean`](lean/unverified/ExactGaptest.lean)

**unverified (not standalone, imports `Balanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Balanced'

- `time` · line 14 · unverified · axioms unavailable

```lean
theorem time : b ≤ i ∧ i < j ∧ j < n ∧ j-i = g j
```

- `abscissa` · line 23 · unverified · axioms unavailable

```lean
theorem abscissa : X j = X i + 10 * g j
```

- `size_prime` · line 26 · unverified · axioms unavailable

```lean
theorem size_prime (h : Cycle b n) : (g j).Prime
```

- `clean` · line 33 · unverified · axioms unavailable

```lean
theorem clean (h : Cycle b n) : (g i).Coprime (g j)
```

- `shifted_value` · line 39 · unverified · axioms unavailable

```lean
theorem shifted_value (h : Cycle b n) : g j ∣ a (i+1) + 1
```

- `size_denom` · line 46 · unverified · axioms unavailable

```lean
theorem size_denom (h : Cycle b n) : g j ∣ denom i
```

- `factor` · line 53 · unverified · axioms unavailable

```lean
theorem factor (h : Cycle b n) :
    ∃ u, 0 < u ∧ u.Coprime 10 ∧ X i = u * (g i * g j) ∧ denom j = u * g i + 10
```

- `large` · line 64 · unverified · axioms unavailable

```lean
theorem large (h : Cycle b n) (hh : X i < 3 * (g i * g j)) : X i = g i * g j
```

- `equal_factor` · line 74 · unverified · axioms unavailable

```lean
theorem equal_factor {k u : ℕ} (hx : X i=u*(g i*g j))
    (hy : X j=u*(g j*g k)) : u = 1 ∧ g k = g i+10
```

- `step_two` · line 89 · unverified · axioms unavailable

```lean
theorem step_two (h : Cycle b n) {k : ℕ} (hjk : AtLimit b n j k)
    (ha : X i < 3*(g i*g j)) (hb : X j < 3*(g j*g k)) :
    g k = g i + 10
```

- `five` · line 95 · unverified · axioms unavailable

```lean
theorem five (h : Cycle b n) {k l m : ℕ} (hjk : AtLimit b n j k)
    (hkl : AtLimit b n k l) (hlm : AtLimit b n l m) (ha : ¬ 3 ∣ g i) :
    3*(g i*g j) ≤ X i ∨ 3*(g j*g k) ≤ X j ∨ 3*(g k*g l) ≤ X k ∨ 3*(g l*g m) ≤ X l
```

### [`Exacttest.lean`](lean/unverified/Exacttest.lean)

**unverified (not standalone, imports `RecordList.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RecordList'

- `Cycle.idle_level` · line 7 · unverified · axioms unavailable

```lean
theorem Cycle.idle_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n) (hg : g t = 1) :
    nextLevel b n (t+1) = nextLevel b n t
```

- `Cycle.exact_level` · line 16 · unverified · axioms unavailable

```lean
theorem Cycle.exact_level {b n t : ℕ} (h : Cycle b n) (ht : b < t) (hn : t < n)
    (hg : 1 < g t) (hd : gapTime b n t = g t) :
    nextLevel b n (t+1) = nextLevel b n t + 5 ∧ g t ∣ nextLevel b n t
```

- `Cycle.exact_cover` · line 31 · unverified · axioms unavailable

```lean
theorem Cycle.exact_cover {b n u t : ℕ} {l : List ℕ} (h : Cycle b n) (hrec : Records u t l)
    (hu : b < u) (ht : t ≤ n)
    (hc : ∀ i, u ≤ i → i < t → 1 < g i → gapTime b n i = g i) :
    nextLevel b n t = nextLevel b n u + 5*l.length ∧
    ∀ j < l.length, ∃ p ∈ l, p ∣ nextLevel b n u + 5*j
```

- `sieve_coarse` · line 54 · unverified · axioms unavailable

```lean
theorem sieve_coarse {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5) :
    sieveD S ≤ 2^S.card * sieveA S
```

- `covered_length` · line 64 · unverified · axioms unavailable

```lean
theorem covered_length {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime 5)
    {u N : ℕ} (hc : ∀ j < N, ∃ p ∈ S, p ∣ u+5*j) : N < 4^S.card
```

### [`Explicit.lean`](lean/unverified/Explicit.lean)

**unverified (not standalone, imports `Cut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cut'

- `cut_charge` · line 4 · unverified · axioms unavailable

```lean
theorem cut_charge {R k H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ k*sieveA (smallSet H)) :
    R*N + k ≤ k*(survivors (smallSet H) u 5 N).card + k*2^(smallSet H).card
```

- `cut_sum` · line 17 · unverified · axioms unavailable

```lean
theorem cut_sum (u H k N : ℕ) : ∑ j ∈ range N, cutPay u H k j =
    k * (survivors (smallSet H) u 5 N).card
```

- `small_dvd_level` · line 22 · unverified · axioms unavailable

```lean
theorem small_dvd_level {b j r H : ℕ} (hr : 1 < r) (hc : r.Coprime 10)
    (hd : r ∣ crossLevel b j) (hle : r ≤ H) (k : ℕ) : cutPay (6*X b+5) H k j = 0
```

- `cut_bound` · line 34 · unverified · axioms unavailable

```lean
theorem cut_bound (u H k j : ℕ) : cutPay u H k j ≤ k
```

- `two_cuts` · line 38 · unverified · axioms unavailable

```lean
theorem two_cuts (b N : ℕ) : Charges b (range N)
    (fun j => cutPay (6*X b+5) 343 343 j + cutPay (6*X b+5) 1200 857 j)
```

- `time_cut` · line 57 · unverified · axioms unavailable

```lean
theorem time_cut (hc : ¬(X n).Prime) :
    503*T b n+1200 ≤ 252*X b + 251*B b + 343*2^66 + 857*2^194
```

- `time501` · line 68 · unverified · axioms unavailable

```lean
theorem time501 (hc : ¬(X n).Prime) : 1000*T b n < 501*X b
```

- `output601` · line 76 · unverified · axioms unavailable

```lean
theorem output601 (hc : ¬(X n).Prime) : 100*X n < 601*X b
```

### [`Explicittest.lean`](lean/unverified/Explicittest.lean)

**unverified (not standalone, imports `Cut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cut'

- `cut_charge` · line 4 · unverified · axioms unavailable

```lean
theorem cut_charge {R k H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ k*sieveA (smallSet H)) :
    R*N + k ≤ k*(survivors (smallSet H) u 5 N).card + k*2^(smallSet H).card
```

- `cut_sum` · line 17 · unverified · axioms unavailable

```lean
theorem cut_sum (u H k N : ℕ) : ∑ j ∈ range N, cutPay u H k j =
    k * (survivors (smallSet H) u 5 N).card
```

- `small_dvd_level` · line 22 · unverified · axioms unavailable

```lean
theorem small_dvd_level {b j r H : ℕ} (hr : 1 < r) (hc : r.Coprime 10)
    (hd : r ∣ crossLevel b j) (hle : r ≤ H) (k : ℕ) : cutPay (6*X b+5) H k j = 0
```

- `cut_bound` · line 34 · unverified · axioms unavailable

```lean
theorem cut_bound (u H k j : ℕ) : cutPay u H k j ≤ k
```

- `two_cuts` · line 38 · unverified · axioms unavailable

```lean
theorem two_cuts (b N : ℕ) : Charges b (range N)
    (fun j => cutPay (6*X b+5) 343 343 j + cutPay (6*X b+5) 1200 857 j)
```

- `time_cut` · line 57 · unverified · axioms unavailable

```lean
theorem time_cut (hc : ¬(X n).Prime) :
    503*T b n+1200 ≤ 252*X b + 251*B b + 343*2^66 + 857*2^194
```

- `time501` · line 68 · unverified · axioms unavailable

```lean
theorem time501 (hc : ¬(X n).Prime) : 1000*T b n < 501*X b
```

- `output601` · line 76 · unverified · axioms unavailable

```lean
theorem output601 (hc : ¬(X n).Prime) : 100*X n < 601*X b
```

### [`ExtraAudit.lean`](lean/unverified/ExtraAudit.lean)

**unverified (not standalone, imports `RoundTwo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RoundTwo'

No named theorems or lemmas found.

### [`Far.lean`](lean/unverified/Far.lean)

**unverified (not standalone, imports `Spectrum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Spectrum'

- `farSet_next` · line 8 · unverified · axioms unavailable

```lean
theorem farSet_next (n : ℕ) :
    farSet (n+1) = if 11 < n+1 ∧ (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (farSet n) else farSet n
```

- `farVec_ok` · line 29 · unverified · axioms unavailable

```lean
theorem farVec_ok (n : ℕ) :
    farVec n = ((farSet (2*n+1)).card,∑ p ∈ farSet (2*n+1), farWeight p)
```

- `core_data` · line 43 · unverified · axioms unavailable

```lean
theorem core_data : sieveD (smallSet 11) = 231 ∧ sieveA (smallSet 11) = 120 ∧
    (smallSet 11).card = 3
```

- `far_data` · line 50 · unverified · axioms unavailable

```lean
theorem far_data : (farSet 1024).card = 167 ∧ (∑ p ∈ farSet 1024, farWeight p) = 93574
```

### [`Fartest.lean`](lean/unverified/Fartest.lean)

**unverified (not standalone, imports `Spectrum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Spectrum'

- `farSet_next` · line 8 · unverified · axioms unavailable

```lean
theorem farSet_next (n : ℕ) :
    farSet (n+1) = if 11 < n+1 ∧ (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (farSet n) else farSet n
```

- `farVec_ok` · line 27 · unverified · axioms unavailable

```lean
theorem farVec_ok (n : ℕ) :
    farVec n = ((farSet (2*n+1)).card,∑ p ∈ farSet (2*n+1), farWeight p)
```

- `core_data` · line 41 · unverified · axioms unavailable

```lean
theorem core_data : sieveD (smallSet 11) = 231 ∧ sieveA (smallSet 11) = 120 ∧
    (smallSet 11).card = 3
```

- `far_data` · line 48 · unverified · axioms unavailable

```lean
theorem far_data : (farSet 1024).card = 167 ∧ (∑ p ∈ farSet 1024, farWeight p) = 93574
```

### [`Fast.lean`](lean/unverified/Fast.lean)

**unverified (not standalone, imports `Peel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Peel'

- `gapPos` · line 9 · unverified · axioms unavailable

```lean
theorem gapPos {b n i : ℕ} (hi : i ∈ events b n) : 0 < gapTime b n i
```

- `gapProd_pos` · line 12 · unverified · axioms unavailable

```lean
theorem gapProd_pos (b n : ℕ) : 0 < gapProd b n
```

- `gap_window` · line 18 · unverified · axioms unavailable

```lean
theorem gap_window {i : ℕ} (hi : b < i) (hn : i ≤ n) : windowBound i (gapTime b n i)
```

- `gap_control` · line 52 · unverified · axioms unavailable

```lean
theorem gap_control {i : ℕ} (hi : i ∈ events b n) :
    gapTime b n i ≤ g i ∧ gapTime b n i*g i ≤ C i
```

- `fast_jump` · line 73 · unverified · axioms unavailable

```lean
theorem fast_jump {i s : ℕ} (hi : i ∈ fast b n s) :
    2^(2*s)*gapTime b n i < g i
```

- `fast_product` · line 88 · unverified · axioms unavailable

```lean
theorem fast_product (s : ℕ) :
    2^(2*s*(fast b n s).card)*gapProd b n ≤ volume b n
```

- `fast_log` · line 101 · unverified · axioms unavailable

```lean
theorem fast_log {k : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k) (s : ℕ) :
    Nat.log 2 (X b) < 10*max (fast b n s).card.sqrt 2+24+2*k+2*s
```

### [`FastCubic.lean`](lean/unverified/FastCubic.lean)

**unverified (not standalone, imports `Layers4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Layers4'

- `cubic_step` · line 7 · unverified · axioms unavailable

```lean
theorem cubic_step (v : ℕ) : cubicMass (v+2) = cubicMass v + 6*(v+2)^2
```

- `cubic_mono` · line 10 · unverified · axioms unavailable

```lean
theorem cubic_mono : Monotone cubicMass
```

- `fast_square` · line 18 · unverified · axioms unavailable

```lean
theorem fast_square {k u s : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (hu : 20 ≤ u) :
    u^2 < 100 * (fast b n s).card
```

- `fast_cubic` · line 27 · unverified · axioms unavailable

```lean
theorem fast_cubic {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) :
    cubicMass u ≤ 300 * fastTotal b n s t + cubicMass 19
```

- `exponent_lower` · line 42 · unverified · axioms unavailable

```lean
theorem exponent_lower {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) (hu : 20 ≤ u) (hs : 2 ≤ s) :
    cubicMass u + 6*(s-1)*u^2 < 300 * exponentSum b n s t + cubicMass 19
```

### [`FastCubictest.lean`](lean/unverified/FastCubictest.lean)

**unverified (not standalone, imports `Layers4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Layers4'

- `cubic_step` · line 7 · unverified · axioms unavailable

```lean
theorem cubic_step (v : ℕ) : cubicMass (v+2) = cubicMass v + 6*(v+2)^2
```

- `cubic_mono` · line 10 · unverified · axioms unavailable

```lean
theorem cubic_mono : Monotone cubicMass
```

- `fast_square` · line 18 · unverified · axioms unavailable

```lean
theorem fast_square {k u s : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (hu : 20 ≤ u) :
    u^2 < 100 * (fast b n s).card
```

- `fast_cubic` · line 27 · unverified · axioms unavailable

```lean
theorem fast_cubic {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) :
    cubicMass u ≤ 300 * fastTotal b n s t + cubicMass 19
```

- `exponent_lower` · line 42 · unverified · axioms unavailable

```lean
theorem exponent_lower {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) (hu : 20 ≤ u) (hs : 2 ≤ s) :
    cubicMass u + 6*(s-1)*u^2 < 300 * exponentSum b n s t + cubicMass 19
```

### [`FastSharper.lean`](lean/unverified/FastSharper.lean)

**unverified (not standalone, imports `JumpLimit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JumpLimit'

- `next_square` · line 11 · unverified · axioms unavailable

```lean
theorem next_square (hc : ¬(X n).Prime) : (B b+1)^2 ≤ 12*X b
```

- `fast_kept` · line 16 · unverified · axioms unavailable

```lean
theorem fast_kept (s : ℕ) : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1))
```

- `fast_expense` · line 22 · unverified · axioms unavailable

```lean
theorem fast_expense (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1)
```

- `fast_cost` · line 35 · unverified · axioms unavailable

```lean
theorem fast_cost (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b
```

- `fast_card_sharp` · line 63 · unverified · axioms unavailable

```lean
theorem fast_card_sharp (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card
```

### [`FastSharpertest.lean`](lean/unverified/FastSharpertest.lean)

**unverified (not standalone, imports `JumpLimit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JumpLimit'

- `next_square` · line 11 · unverified · axioms unavailable

```lean
theorem next_square (hc : ¬(X n).Prime) : (B b+1)^2 ≤ 12*X b
```

- `fast_kept` · line 16 · unverified · axioms unavailable

```lean
theorem fast_kept (s : ℕ) : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1))
```

- `fast_expense` · line 22 · unverified · axioms unavailable

```lean
theorem fast_expense (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1)
```

- `fast_cost` · line 35 · unverified · axioms unavailable

```lean
theorem fast_cost (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b
```

- `fast_card_sharp` · line 63 · unverified · axioms unavailable

```lean
theorem fast_card_sharp (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card
```

### [`FastTest.lean`](lean/unverified/FastTest.lean)

**unverified (not standalone, imports `FastCubic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastCubic'

- `strongGap_pos` · line 8 · unverified · axioms unavailable

```lean
theorem strongGap_pos (b n s : ℕ) : 0 < strongGap b n s
```

- `Cycle.strong_le` · line 11 · unverified · axioms unavailable

```lean
theorem Cycle.strong_le {b n : ℕ} (h : Cycle b n) (s : ℕ) :
    strongGap b n s ≤ strongVol b n s
```

- `Cycle.strong_product` · line 15 · unverified · axioms unavailable

```lean
theorem Cycle.strong_product {b n k u s a : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hk : K b n+1 ≤ 2^k) (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b))
    (hu : 20 ≤ u) (hs : 2 ≤ s)
    (ha : 300*(a*(Nat.log 2 (X b)+1)) + cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2) :
    X b ^ a * strongGap b n s < strongVol b n s
```

- `cubic_enough` · line 35 · unverified · axioms unavailable

```lean
theorem cubic_enough {u s L : ℕ} (hu : 48 ≤ u) (hs : 14 ≤ s)
    (hl : L ≤ 6*(u-48)+227) :
    300*(4*(L+1))+cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2
```

- `strong_multiplier` · line 45 · unverified · axioms unavailable

```lean
theorem strong_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(51+(L-222)/4) * (4*(L+1)) ≤ 2^(61+(L-222)/3)
```

- `Cycle.strong_split` · line 55 · unverified · axioms unavailable

```lean
theorem Cycle.strong_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    strongD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (strongCut b) < strongVol b n (strongCut b)
```

- `Cycle.no_strong` · line 71 · unverified · axioms unavailable

```lean
theorem Cycle.no_strong {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬strongBound b n
```

### [`FastTesttest.lean`](lean/unverified/FastTesttest.lean)

**unverified (not standalone, imports `FastCubic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastCubic'

- `strongGap_pos` · line 8 · unverified · axioms unavailable

```lean
theorem strongGap_pos (b n s : ℕ) : 0 < strongGap b n s
```

- `Cycle.strong_le` · line 11 · unverified · axioms unavailable

```lean
theorem Cycle.strong_le {b n : ℕ} (h : Cycle b n) (s : ℕ) :
    strongGap b n s ≤ strongVol b n s
```

- `Cycle.strong_product` · line 15 · unverified · axioms unavailable

```lean
theorem Cycle.strong_product {b n k u s a : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hk : K b n+1 ≤ 2^k) (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b))
    (hu : 20 ≤ u) (hs : 2 ≤ s)
    (ha : 300*(a*(Nat.log 2 (X b)+1)) + cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2) :
    X b ^ a * strongGap b n s < strongVol b n s
```

- `cubic_enough` · line 35 · unverified · axioms unavailable

```lean
theorem cubic_enough {u s L : ℕ} (hu : 48 ≤ u) (hs : 14 ≤ s)
    (hl : L ≤ 6*(u-48)+227) :
    300*(4*(L+1))+cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2
```

- `strong_multiplier` · line 45 · unverified · axioms unavailable

```lean
theorem strong_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(51+(L-222)/4) * (4*(L+1)) ≤ 2^(61+(L-222)/3)
```

- `Cycle.strong_split` · line 55 · unverified · axioms unavailable

```lean
theorem Cycle.strong_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    strongD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (strongCut b) < strongVol b n (strongCut b)
```

- `Cycle.no_strong` · line 71 · unverified · axioms unavailable

```lean
theorem Cycle.no_strong {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬strongBound b n
```

### [`Fasttest.lean`](lean/unverified/Fasttest.lean)

**unverified (not standalone, imports `Peel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Peel'

- `gapPos` · line 9 · unverified · axioms unavailable

```lean
theorem gapPos {b n i : ℕ} (hi : i ∈ events b n) : 0 < gapTime b n i
```

- `gapProd_pos` · line 12 · unverified · axioms unavailable

```lean
theorem gapProd_pos (b n : ℕ) : 0 < gapProd b n
```

- `gap_window` · line 18 · unverified · axioms unavailable

```lean
theorem gap_window {i : ℕ} (hi : b < i) (hn : i ≤ n) : windowBound i (gapTime b n i)
```

- `gap_control` · line 52 · unverified · axioms unavailable

```lean
theorem gap_control {i : ℕ} (hi : i ∈ events b n) :
    gapTime b n i ≤ g i ∧ gapTime b n i*g i ≤ C i
```

- `fast_jump` · line 73 · unverified · axioms unavailable

```lean
theorem fast_jump {i s : ℕ} (hi : i ∈ fast b n s) :
    2^(2*s)*gapTime b n i < g i
```

- `fast_product` · line 88 · unverified · axioms unavailable

```lean
theorem fast_product (s : ℕ) :
    2^(2*s*(fast b n s).card)*gapProd b n ≤ volume b n
```

- `fast_log` · line 101 · unverified · axioms unavailable

```lean
theorem fast_log {k : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k) (s : ℕ) :
    Nat.log 2 (X b) < 10*max (fast b n s).card.sqrt 2+24+2*k+2*s
```

### [`Feedback4.lean`](lean/unverified/Feedback4.lean)

**unverified (not standalone, imports `Counts4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Counts4'

- `giant_subset` · line 7 · unverified · axioms unavailable

```lean
theorem giant_subset (b n : ℕ) : giant b n ⊆ events b n
```

- `giant_count` · line 8 · unverified · axioms unavailable

```lean
theorem giant_count (b n : ℕ) (hl : b < n) : (giant b n).card ≤ K b n
```

- `event_interval` · line 11 · unverified · axioms unavailable

```lean
theorem event_interval (b n : ℕ) : events b n ⊆ Ico (b+1) n
```

- `waits_full` · line 14 · unverified · axioms unavailable

```lean
theorem waits_full {b n : ℕ} (hl : b < n) :
    (∑ i ∈ events b n, gapTime b n i) + gapTime b n n + b = n
```

- `kept_complement` · line 21 · unverified · axioms unavailable

```lean
theorem kept_complement (b n : ℕ) (E : Finset ℕ) :
    kept E b n = ∑ i ∈ events b n \ E, g i
```

- `giant_kept` · line 30 · unverified · axioms unavailable

```lean
theorem giant_kept {b n : ℕ} (hl : b < n) :
    kept (giant b n) b n + (giant b n).card*(25*B b) ≤ K b n*(25*B b)
```

- `many_units_scale` · line 47 · unverified · axioms unavailable

```lean
theorem many_units_scale (hc : ¬(X n).Prime) : 100 ≤ B b
```

- `wait_product` · line 54 · unverified · axioms unavailable

```lean
theorem wait_product {i : ℕ} (hi : i ∈ events b n) : gapTime b n i * g i < (B b+1)^2
```

- `wait_scaled` · line 59 · unverified · axioms unavailable

```lean
theorem wait_scaled (hc : ¬(X n).Prime) {i : ℕ} (hi : i ∈ events b n) :
    24 * gapTime b n i + (if 25 * B b < g i then 23 * B b else 0) ≤ 24 * B b
```

- `time_feedback` · line 75 · unverified · axioms unavailable

```lean
theorem time_feedback (hc : ¬(X n).Prime) :
    24*T b n + 23*(giant b n).card*B b ≤ (24+24*K b n)*B b
```

- `expense_feedback` · line 89 · unverified · axioms unavailable

```lean
theorem expense_feedback (hc : ¬(X n).Prime) :
    24*expense (giant b n) b n + 853*(giant b n).card*B b ≤ (288+864*K b n)*B b
```

- `feedback` · line 98 · unverified · axioms unavailable

```lean
theorem feedback {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(giant b n).card
```

### [`Feedback4test.lean`](lean/unverified/Feedback4test.lean)

**unverified (not standalone, imports `Counts4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Counts4'

- `giant_subset` · line 7 · unverified · axioms unavailable

```lean
theorem giant_subset (b n : ℕ) : giant b n ⊆ events b n
```

- `giant_count` · line 8 · unverified · axioms unavailable

```lean
theorem giant_count (b n : ℕ) (hl : b < n) : (giant b n).card ≤ K b n
```

- `event_interval` · line 11 · unverified · axioms unavailable

```lean
theorem event_interval (b n : ℕ) : events b n ⊆ Ico (b+1) n
```

- `waits_full` · line 14 · unverified · axioms unavailable

```lean
theorem waits_full {b n : ℕ} (hl : b < n) :
    (∑ i ∈ events b n, gapTime b n i) + gapTime b n n + b = n
```

- `kept_complement` · line 21 · unverified · axioms unavailable

```lean
theorem kept_complement (b n : ℕ) (E : Finset ℕ) :
    kept E b n = ∑ i ∈ events b n \ E, g i
```

- `giant_kept` · line 30 · unverified · axioms unavailable

```lean
theorem giant_kept {b n : ℕ} (hl : b < n) :
    kept (giant b n) b n + (giant b n).card*(25*B b) ≤ K b n*(25*B b)
```

- `many_units_scale` · line 47 · unverified · axioms unavailable

```lean
theorem many_units_scale (hc : ¬(X n).Prime) : 100 ≤ B b
```

- `wait_product` · line 54 · unverified · axioms unavailable

```lean
theorem wait_product {i : ℕ} (hi : i ∈ events b n) : gapTime b n i * g i < (B b+1)^2
```

- `wait_scaled` · line 59 · unverified · axioms unavailable

```lean
theorem wait_scaled (hc : ¬(X n).Prime) {i : ℕ} (hi : i ∈ events b n) :
    24 * gapTime b n i + (if 25 * B b < g i then 23 * B b else 0) ≤ 24 * B b
```

- `time_feedback` · line 75 · unverified · axioms unavailable

```lean
theorem time_feedback (hc : ¬(X n).Prime) :
    24*T b n + 23*(giant b n).card*B b ≤ (24+24*K b n)*B b
```

- `expense_feedback` · line 89 · unverified · axioms unavailable

```lean
theorem expense_feedback (hc : ¬(X n).Prime) :
    24*expense (giant b n) b n + 853*(giant b n).card*B b ≤ (288+864*K b n)*B b
```

- `feedback` · line 98 · unverified · axioms unavailable

```lean
theorem feedback {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(giant b n).card
```

### [`FineArea.lean`](lean/unverified/FineArea.lean)

**unverified (not standalone, imports `FineClip.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineClip'

- `enough_middle` · line 5 · unverified · axioms unavailable

```lean
theorem enough_middle {x y k t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y) (hk : t*(t+65) ≤ 966*k) :
    t*(x+y+t) ≤ k*x*y
```

- `area_split` · line 16 · unverified · axioms unavailable

```lean
theorem area_split {M x y k l r s t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y)
    (hk : t*(t+65) ≤ 966*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y
```

- `area_top` · line 33 · unverified · axioms unavailable

```lean
theorem area_top {M k l s t : ℕ} (hk : t*(t+42) ≤ 966*k)
    (hl : M ≤ (23+(42+t))^2+5*l*23*(42+t))
    (hs : k*(M+(42+t)^2) ≤ 5*s*(42+t)^2) : M ≤ 4830*(l+s+1)
```

### [`FineClip.lean`](lean/unverified/FineClip.lean)

**unverified (not standalone, imports `Square.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Square'

- `clip_step` · line 11 · unverified · axioms unavailable

```lean
theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    21*clip V d f S ≤ clip V (d+1) f S + (level V (d+1) f S).card * (20^d*V)
```

- `estimate_middle` · line 30 · unverified · axioms unavailable

```lean
theorem estimate_middle : estimate 65 60 0 = 2783
```

- `estimate_root` · line 31 · unverified · axioms unavailable

```lean
theorem estimate_root : estimate 42 60 0 = 2342
```

- `clip_down` · line 34 · unverified · axioms unavailable

```lean
theorem clip_down {t A B : ℕ} (hh : (level V (d+(t+1)) f S).card ≤ ceiling a (t+1))
    (hi : 966*clip V (d+(t+1)) f S ≤ B*(20^(d+(t+1))*V))
    (ha : 20*B+966*ceiling a (t+1) ≤ 21*A) :
    966*clip V (d+t) f S ≤ A*(20^(d+t)*V)
```

- `clip_poly` · line 45 · unverified · axioms unavailable

```lean
theorem clip_poly (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (t : ℕ) : 966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V)
```

- `clip_estimate` · line 67 · unverified · axioms unavailable

```lean
theorem clip_estimate (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (k t : ℕ) : 966*clip V (d+t) f S ≤ estimate a k t*(20^(d+t)*V)
```

- `pivot_count` · line 76 · unverified · axioms unavailable

```lean
theorem pivot_count (hs : estimate a 60 0 * (20^d*V) < 966*21^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level V (d+t) f S).card = k+1 ∧ t*(t+a) ≤ 966*k
```

### [`FineCliptest.lean`](lean/unverified/FineCliptest.lean)

**unverified (not standalone, imports `Square.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Square'

- `clip_step` · line 11 · unverified · axioms unavailable

```lean
theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    21*clip V d f S ≤ clip V (d+1) f S + (level V (d+1) f S).card * (20^d*V)
```

- `estimate_middle` · line 30 · unverified · axioms unavailable

```lean
theorem estimate_middle : estimate 65 60 0 = 2783
```

- `estimate_root` · line 31 · unverified · axioms unavailable

```lean
theorem estimate_root : estimate 42 60 0 = 2342
```

- `clip_down` · line 34 · unverified · axioms unavailable

```lean
theorem clip_down {t A B : ℕ} (hh : (level V (d+(t+1)) f S).card ≤ ceiling a (t+1))
    (hi : 966*clip V (d+(t+1)) f S ≤ B*(20^(d+(t+1))*V))
    (ha : 20*B+966*ceiling a (t+1) ≤ 21*A) :
    966*clip V (d+t) f S ≤ A*(20^(d+t)*V)
```

- `clip_poly` · line 45 · unverified · axioms unavailable

```lean
theorem clip_poly (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (t : ℕ) : 966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V)
```

- `clip_estimate` · line 67 · unverified · axioms unavailable

```lean
theorem clip_estimate (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (k t : ℕ) : 966*clip V (d+t) f S ≤ estimate a k t*(20^(d+t)*V)
```

- `pivot_count` · line 76 · unverified · axioms unavailable

```lean
theorem pivot_count (hs : estimate a 60 0 * (20^d*V) < 966*21^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level V (d+t) f S).card = k+1 ∧ t*(t+a) ≤ 966*k
```

### [`FineCount.lean`](lean/unverified/FineCount.lean)

**unverified (not standalone, imports `FineSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineSquare'

- `root_card` · line 7 · unverified · axioms unavailable

```lean
theorem root_card {b t : ℕ} (ht : b < t) : (overRoot b t).card = G b t
```

- `root_kept` · line 27 · unverified · axioms unavailable

```lean
theorem root_kept {b t n : ℕ} (ht : b < t) (hn : t ≤ n) :
    kept (overRoot b n) b t ≤ K b t * B b
```

- `fine_number` · line 52 · unverified · axioms unavailable

```lean
theorem fine_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 4830*(E.card+1)
```

- `fine_heavy` · line 74 · unverified · axioms unavailable

```lean
theorem fine_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*(G b n+1)
```

- `fine_width` · line 90 · unverified · axioms unavailable

```lean
theorem fine_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*((exceptional b n).card+1)
```

- `jumps387` · line 107 · unverified · axioms unavailable

```lean
theorem jumps387 (hc : ¬(X n).Prime) : 387 ≤ K b n
```

- `above376` · line 115 · unverified · axioms unavailable

```lean
theorem above376 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 376 ≤ G b n
```

- `incomparable327` · line 119 · unverified · axioms unavailable

```lean
theorem incomparable327 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    327 ≤ (exceptional b n).card
```

- `above301` · line 124 · unverified · axioms unavailable

```lean
theorem above301 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 301 ≤ G b n
```

- `incomparable196` · line 128 · unverified · axioms unavailable

```lean
theorem incomparable196 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    196 ≤ (exceptional b n).card
```

- `above234` · line 133 · unverified · axioms unavailable

```lean
theorem above234 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : 234 ≤ G b n
```

- `incomparable98` · line 137 · unverified · axioms unavailable

```lean
theorem incomparable98 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    98 ≤ (exceptional b n).card
```

### [`FineCounttest.lean`](lean/unverified/FineCounttest.lean)

**unverified (not standalone, imports `FineSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineSquare'

- `root_card` · line 7 · unverified · axioms unavailable

```lean
theorem root_card {b t : ℕ} (ht : b < t) : (overRoot b t).card = G b t
```

- `root_kept` · line 27 · unverified · axioms unavailable

```lean
theorem root_kept {b t n : ℕ} (ht : b < t) (hn : t ≤ n) :
    kept (overRoot b n) b t ≤ K b t * B b
```

- `fine_number` · line 52 · unverified · axioms unavailable

```lean
theorem fine_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 4830*(E.card+1)
```

- `fine_heavy` · line 74 · unverified · axioms unavailable

```lean
theorem fine_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*(G b n+1)
```

- `fine_width` · line 90 · unverified · axioms unavailable

```lean
theorem fine_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*((exceptional b n).card+1)
```

- `jumps387` · line 107 · unverified · axioms unavailable

```lean
theorem jumps387 (hc : ¬(X n).Prime) : 387 ≤ K b n
```

- `above376` · line 115 · unverified · axioms unavailable

```lean
theorem above376 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 376 ≤ G b n
```

- `incomparable327` · line 119 · unverified · axioms unavailable

```lean
theorem incomparable327 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    327 ≤ (exceptional b n).card
```

- `above301` · line 124 · unverified · axioms unavailable

```lean
theorem above301 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 301 ≤ G b n
```

- `incomparable196` · line 128 · unverified · axioms unavailable

```lean
theorem incomparable196 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    196 ≤ (exceptional b n).card
```

- `above234` · line 133 · unverified · axioms unavailable

```lean
theorem above234 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : 234 ≤ G b n
```

- `incomparable98` · line 137 · unverified · axioms unavailable

```lean
theorem incomparable98 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    98 ≤ (exceptional b n).card
```

### [`FineInside.lean`](lean/unverified/FineInside.lean)

**unverified (not standalone, imports `FineMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineMass'

- `fine_inside` · line 8 · unverified · axioms unavailable

```lean
theorem fine_inside {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (_hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hxy : x+y ≤ N)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    Fine.estimate 65 60 0 * (20^(x+y)*(21^23*X b)) <
    966*21^(x+y) * ∑ w ∈ bucket E (i+1) j, 20^23*g w
```

### [`FineInsidetest.lean`](lean/unverified/FineInsidetest.lean)

**unverified (not standalone, imports `FineMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineMass'

- `fine_inside` · line 8 · unverified · axioms unavailable

```lean
theorem fine_inside {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hxy : x+y ≤ N)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    Fine.estimate 65 60 0 * (20^(x+y)*(21^23*X b)) <
    966*21^(x+y) * ∑ w ∈ bucket E (i+1) j, 20^23*g w
```

### [`FineLog.lean`](lean/unverified/FineLog.lean)

**unverified (not standalone, imports `FineWidth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineWidth'

- `refined_base` · line 5 · unverified · axioms unavailable

```lean
theorem refined_base (r : ℕ) : 21^(70*(r+1)) ≤ 20^(70*(r+1))*2^(5*(r+1))
```

- `log_from_power` · line 9 · unverified · axioms unavailable

```lean
theorem log_from_power {p d : ℕ} (hp : 0 < p) (hh : p < 2^d) : Nat.log 2 p < d
```

- `sqrt_envelope` · line 13 · unverified · axioms unavailable

```lean
theorem sqrt_envelope (t : ℕ) :
    20+11*t ≤ 2^(2*t.sqrt+6)
```

- `precise_drop` · line 24 · unverified · axioms unavailable

```lean
theorem precise_drop (E : Finset ℕ) :
    X b < 2^(5*(max E.card.sqrt 2+1)+1) * expense E b n
```

- `precise_time` · line 40 · unverified · axioms unavailable

```lean
theorem precise_time :
    Nat.log 2 (X b) < 7*max (T b n).sqrt 2 + 12
```

- `precise_large` · line 56 · unverified · axioms unavailable

```lean
theorem precise_large (hc : ¬(X n).Prime) :
    X b < 2^(10*max (G b n).sqrt 2+24)*(K b n+1)^2
```

### [`FineLogtest.lean`](lean/unverified/FineLogtest.lean)

**unverified (not standalone, imports `FineWidth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineWidth'

- `refined_base` · line 5 · unverified · axioms unavailable

```lean
theorem refined_base (r : ℕ) : 21^(70*(r+1)) ≤ 20^(70*(r+1))*2^(5*(r+1))
```

- `log_from_power` · line 9 · unverified · axioms unavailable

```lean
theorem log_from_power {p d : ℕ} (hp : 0 < p) (hh : p < 2^d) : Nat.log 2 p < d
```

- `sqrt_envelope` · line 13 · unverified · axioms unavailable

```lean
theorem sqrt_envelope (t : ℕ) :
    20+11*t ≤ 2^(2*t.sqrt+6)
```

- `precise_drop` · line 24 · unverified · axioms unavailable

```lean
theorem precise_drop (E : Finset ℕ) :
    X b < 2^(5*(max E.card.sqrt 2+1)+1) * expense E b n
```

- `precise_time` · line 40 · unverified · axioms unavailable

```lean
theorem precise_time :
    Nat.log 2 (X b) < 7*max (T b n).sqrt 2 + 12
```

- `precise_large` · line 56 · unverified · axioms unavailable

```lean
theorem precise_large (hc : ¬(X n).Prime) :
    X b < 2^(10*max (G b n).sqrt 2+24)*(K b n+1)^2
```

### [`FineMass.lean`](lean/unverified/FineMass.lean)

**unverified (not standalone, imports `FineArea.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineArea'

- `eligible.coarse` · line 8 · unverified · axioms unavailable

```lean
theorem eligible.coarse {E : Finset ℕ} {b x i : ℕ} (he : eligible E b x i) :
    weightAt E b (4*X b) i
```

- `ratio_mono` · line 15 · unverified · axioms unavailable

```lean
theorem ratio_mono {D P d N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hd : d ≤ N) :
    2*21^d*D ≤ 20^d*P
```

- `ratio_small` · line 25 · unverified · axioms unavailable

```lean
theorem ratio_small {D P N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hn : 160 ≤ N) :
    1000*D ≤ P
```

- `bound_mass` · line 34 · unverified · axioms unavailable

```lean
theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P)
    (hs : (20^d*21^46)*P^2 ≤ (21^d*20^46)*((P+D)*(D+S))) :
    2783*(20^d*(21^23*P)) < 966*21^d * (20^23*S)
```

- `full_mass` · line 48 · unverified · axioms unavailable

```lean
theorem full_mass {P D S N : ℕ} (hp : 0 < P) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P) (hs : P ≤ D+S) :
    2342*(20^42*(21^23*P)) < 966*21^42 * (20^23*S)
```

### [`FineMasstest.lean`](lean/unverified/FineMasstest.lean)

**unverified (not standalone, imports `FineArea.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineArea'

- `eligible.coarse` · line 8 · unverified · axioms unavailable

```lean
theorem eligible.coarse {E : Finset ℕ} {b x i : ℕ} (he : eligible E b x i) :
    weightAt E b (4*X b) i
```

- `ratio_mono` · line 15 · unverified · axioms unavailable

```lean
theorem ratio_mono {D P d N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hd : d ≤ N) :
    2*21^d*D ≤ 20^d*P
```

- `ratio_small` · line 25 · unverified · axioms unavailable

```lean
theorem ratio_small {D P N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hn : 160 ≤ N) :
    1000*D ≤ P
```

- `bound_mass` · line 34 · unverified · axioms unavailable

```lean
theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P)
    (hs : (20^d*21^46)*P^2 ≤ (21^d*20^46)*((P+D)*(D+S))) :
    2783*(20^d*(21^23*P)) < 966*21^d * (20^23*S)
```

- `full_mass` · line 48 · unverified · axioms unavailable

```lean
theorem full_mass {P D S N : ℕ} (hp : 0 < P) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P) (hs : P ≤ D+S) :
    2342*(20^42*(21^23*P)) < 966*21^42 * (20^23*S)
```

### [`FineSquare.lean`](lean/unverified/FineSquare.lean)

**unverified (not standalone, imports `FineInside.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineInside'

- `fine_inner_square` · line 8 · unverified · axioms unavailable

```lean
theorem fine_inner_square {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y
```

- `fine_square_cost` · line 40 · unverified · axioms unavailable

```lean
theorem fine_square_cost {E : Finset ℕ} {N : ℕ} (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N) :
    N^2 ≤ 4830*(E.card+1)
```

### [`FineSquaretest.lean`](lean/unverified/FineSquaretest.lean)

**unverified (not standalone, imports `FineInside.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineInside'

- `fine_inner_square` · line 8 · unverified · axioms unavailable

```lean
theorem fine_inner_square {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y
```

- `fine_square_cost` · line 40 · unverified · axioms unavailable

```lean
theorem fine_square_cost {E : Finset ℕ} {N : ℕ} (hc : 2*21^N * expense E b n ≤ 20^N * X b) (hN : 160 ≤ N) :
    N^2 ≤ 4830*(E.card+1)
```

### [`FineWidth.lean`](lean/unverified/FineWidth.lean)

**unverified (not standalone, imports `FineCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineCount'

- `fine_thin` · line 8 · unverified · axioms unavailable

```lean
theorem fine_thin {N k j w : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j)
    (hj : j ≤ 2^k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((14+2*w*k)*(j+1)))^2 ≤ (20^N)^2*X N₂)
    (hw : thin b n w) : N^2 ≤ 4830*(w+1)
```

- `width177` · line 27 · unverified · axioms unavailable

```lean
theorem width177 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : ¬ thin b n 176
```

- `width237` · line 33 · unverified · axioms unavailable

```lean
theorem width237 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : ¬ thin b n 236
```

### [`FineWidthtest.lean`](lean/unverified/FineWidthtest.lean)

**unverified (not standalone, imports `FineCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineCount'

- `fine_thin` · line 8 · unverified · axioms unavailable

```lean
theorem fine_thin {N k j w : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j)
    (hj : j ≤ 2^k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((14+2*w*k)*(j+1)))^2 ≤ (20^N)^2*X N₂)
    (hw : thin b n w) : N^2 ≤ 4830*(w+1)
```

- `width177` · line 27 · unverified · axioms unavailable

```lean
theorem width177 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : ¬ thin b n 176
```

- `width237` · line 33 · unverified · axioms unavailable

```lean
theorem width237 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : ¬ thin b n 236
```

### [`FiniteTrio.lean`](lean/unverified/FiniteTrio.lean)

**unverified (not standalone, imports `ShortPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortPrime'

- `plain_limit` · line 12 · unverified · axioms unavailable

```lean
theorem plain_limit (hf : F+F+2 ≤ p) (hu : 4*r+4*p ≤ (F+1)*q) (hq : 4*p+10 < q) :
    False
```

- `regular_limit` · line 28 · unverified · axioms unavailable

```lean
theorem regular_limit (ha : 26 ≤ p^k) (hq : 4*p^k+10 < q) (hr : 12*r ≤ 14*q) :
    False
```

- `prime_options` · line 41 · unverified · axioms unavailable

```lean
theorem prime_options : p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23
```

- `middle_tight` · line 46 · unverified · axioms unavailable

```lean
theorem middle_tight : q ≤ 206 ∧ (p=3 → q ≤ 118) ∧ (p=11 → q ≤ 132) ∧
    (13 ≤ p → q ≤ 6*p)
```

- `finite_box` · line 72 · unverified · axioms unavailable

```lean
theorem finite_box : p ≤ 23 ∧ q ≤ 206 ∧ r ≤ q+46
```

### [`FiniteTriotest.lean`](lean/unverified/FiniteTriotest.lean)

**unverified (not standalone, imports `ShortPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortPrime'

- `plain_limit` · line 12 · unverified · axioms unavailable

```lean
theorem plain_limit (hf : F+F+2 ≤ p) (hu : 4*r+4*p ≤ (F+1)*q) (hq : 4*p+10 < q) :
    False
```

- `regular_limit` · line 28 · unverified · axioms unavailable

```lean
theorem regular_limit (ha : 26 ≤ p^k) (hq : 4*p^k+10 < q) (hr : 12*r ≤ 14*q) :
    False
```

- `prime_options` · line 41 · unverified · axioms unavailable

```lean
theorem prime_options : p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23
```

- `middle_tight` · line 46 · unverified · axioms unavailable

```lean
theorem middle_tight : q ≤ 206 ∧ (p=3 → q ≤ 118) ∧ (p=11 → q ≤ 132) ∧
    (13 ≤ p → q ≤ 6*p)
```

- `finite_box` · line 72 · unverified · axioms unavailable

```lean
theorem finite_box : p ≤ 23 ∧ q ≤ 206 ∧ r ≤ q+46
```

### [`FirstAbove.lean`](lean/unverified/FirstAbove.lean)

**unverified (not standalone, imports `JointFive.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointFive'

- `first_above` · line 10 · unverified · axioms unavailable

```lean
theorem first_above (he : (aboveSize b n w).Nonempty) :
    ∃ j ∈ aboveSize b n w, ignored (aboveSize b n w) j = 0 ∧
      g j ≤ 10+11*B b+12*kept (aboveSize b n w) b j
```

- `small_before` · line 33 · unverified · axioms unavailable

```lean
theorem small_before (hc : ¬(X n).Prime) (hw : w < X b) :
    w < 10+22*B b+12*kept (aboveSize b n w) b n
```

### [`FirstAbovetest.lean`](lean/unverified/FirstAbovetest.lean)

**unverified (not standalone, imports `JointFive.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointFive'

- `first_above` · line 10 · unverified · axioms unavailable

```lean
theorem first_above (he : (aboveSize b n w).Nonempty) :
    ∃ j ∈ aboveSize b n w, ignored (aboveSize b n w) j = 0 ∧
      g j ≤ 10+11*B b+12*kept (aboveSize b n w) b j
```

- `small_before` · line 33 · unverified · axioms unavailable

```lean
theorem small_before (hc : ¬(X n).Prime) (hw : w < X b) :
    w < 10+22*B b+12*kept (aboveSize b n w) b n
```

### [`FirstBound.lean`](lean/unverified/FirstBound.lean)

**unverified (not standalone, imports `PeakTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakTime'

- `peak_conflict` · line 12 · unverified · axioms unavailable

```lean
theorem peak_conflict (hF : F+G+2 ≤ p) (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r)
    (hd : D < p*q) (hD : 3*r+9*q ≤ D ∨ (3*q < r ∧ 2*r+6*q ≤ D)) : False
```

- `first_bound` · line 33 · unverified · axioms unavailable

```lean
theorem first_bound : p < 25
```

### [`FirstBoundtest.lean`](lean/unverified/FirstBoundtest.lean)

**unverified (not standalone, imports `PeakTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakTime'

- `peak_conflict` · line 12 · unverified · axioms unavailable

```lean
theorem peak_conflict (hF : F+G+2 ≤ p) (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r)
    (hd : D < p*q) (hD : 3*r+9*q ≤ D ∨ (3*q < r ∧ 2*r+6*q ≤ D)) : False
```

- `first_bound` · line 33 · unverified · axioms unavailable

```lean
theorem first_bound : p < 25
```

### [`FivePeel.lean`](lean/unverified/FivePeel.lean)

**unverified (not standalone, imports `FiveStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveStep'

- `next_cap` · line 6 · unverified · axioms unavailable

```lean
theorem next_cap {k H : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : 2^78*R < distance l) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R)
    (ha : A ⊆ S) (hc : A.card=m+1) (hm : m+1 ≤ 5)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) (hu : k*H ≤ 2^32)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 40*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 40*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a
```

- `five_floor` · line 27 · unverified · axioms unavailable

```lean
theorem five_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 25 ∧ B.card=4 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 25) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a
```

### [`FivePeeltest.lean`](lean/unverified/FivePeeltest.lean)

**unverified (not standalone, imports `FiveStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveStep'

- `next_cap` · line 6 · unverified · axioms unavailable

```lean
theorem next_cap {k H : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : 2^78*R < distance l) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R)
    (ha : A ⊆ S) (hc : A.card=m+1) (hm : m+1 ≤ 5)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) (hu : k*H ≤ 2^32)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 40*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 40*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a
```

- `five_floor` · line 27 · unverified · axioms unavailable

```lean
theorem five_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 25 ∧ B.card=4 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 25) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a
```

### [`FiveShift.lean`](lean/unverified/FiveShift.lean)

**unverified (not standalone, imports `FivePeel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FivePeel'

- `five_shift` · line 6 · unverified · axioms unavailable

```lean
theorem five_shift (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ 2^78*R
```

### [`FiveShifttest.lean`](lean/unverified/FiveShifttest.lean)

**unverified (not standalone, imports `FivePeel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FivePeel'

- `five_shift` · line 6 · unverified · axioms unavailable

```lean
theorem five_shift (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ 2^78*R
```

### [`FiveStep.lean`](lean/unverified/FiveStep.lean)

**unverified (not standalone, imports `PeakLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakLength'

- `gap_displacement` · line 6 · unverified · axioms unavailable

```lean
theorem gap_displacement (hu : ∀ x ∈ u, x ≤ R) : distance u ≤ u.length*(R-1)
```

- `gap_offsets` · line 14 · unverified · axioms unavailable

```lean
theorem gap_offsets {k : ℕ} (h : Word c l) (hk : 0<k) (hr : 0<R)
    (hu : ∀ x ∈ l, x ∉ A → x ∈ S) (hs : ∀ x ∈ S, x ≤ R)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    smallOffsets A (k*R) l
```

- `take_min` · line 25 · unverified · axioms unavailable

```lean
theorem take_min (hc : A.card=m+1) :
    ∃ x B, x ∈ A ∧ B.card=m ∧ B=A.erase x ∧ (∀ z ∈ A, x ≤ z)
```

- `force_min` · line 32 · unverified · axioms unavailable

```lean
theorem force_min (h : Word c l) (hd : 2^78*R < distance l) (hr : 0<R)
    (ho : smallOffsets A m l) (hp : 0 < m) (hm : m ≤ 2^32)
    (hc : 0 < A.card) (ha : A.card ≤ 5)
    (hu : ∀ x ∈ A, p ≤ x) (hb : ∀ x ∈ A, x ≤ R) :
    p ≤ 40*A.card^2*m
```

### [`FiveSteptest.lean`](lean/unverified/FiveSteptest.lean)

**unverified (not standalone, imports `PeakLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakLength'

- `gap_displacement` · line 6 · unverified · axioms unavailable

```lean
theorem gap_displacement (hu : ∀ x ∈ u, x ≤ R) : distance u ≤ u.length*(R-1)
```

- `gap_offsets` · line 14 · unverified · axioms unavailable

```lean
theorem gap_offsets {k : ℕ} (h : Word c l) (hk : 0<k) (hr : 0<R)
    (hu : ∀ x ∈ l, x ∉ A → x ∈ S) (hs : ∀ x ∈ S, x ≤ R)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    smallOffsets A (k*R) l
```

- `take_min` · line 25 · unverified · axioms unavailable

```lean
theorem take_min (hc : A.card=m+1) :
    ∃ x B, x ∈ A ∧ B.card=m ∧ B=A.erase x ∧ (∀ z ∈ A, x ≤ z)
```

- `force_min` · line 32 · unverified · axioms unavailable

```lean
theorem force_min (h : Word c l) (hd : 2^78*R < distance l) (hr : 0<R)
    (ho : smallOffsets A m l) (hp : 0 < m) (hm : m ≤ 2^32)
    (hc : 0 < A.card) (ha : A.card ≤ 5)
    (hu : ∀ x ∈ A, p ≤ x) (hb : ∀ x ∈ A, x ≤ R) :
    p ≤ 40*A.card^2*m
```

### [`Four.lean`](lean/unverified/Four.lean)

**unverified (not standalone, imports `Doubling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

- `more_mem` · line 9 · unverified · axioms unavailable

```lean
theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha
```

- `four.decompose` · line 27 · unverified · axioms unavailable

```lean
theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r
```

- `four.small` · line 54 · unverified · axioms unavailable

```lean
theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r
```

- `four_bound` · line 65 · unverified · axioms unavailable

```lean
theorem four_bound (hs : prune moreAlpha 13 [] = true) : shortRuns b n four 208
```

- `prime_large_factor` · line 94 · unverified · axioms unavailable

```lean
theorem prime_large_factor (hs : prune moreAlpha 13 [] = true)
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
```

### [`FourPower.lean`](lean/unverified/FourPower.lean)

**unverified (not standalone, imports `Doubling.lean`, `QuickLast.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

- `more_mem` · line 6 · unverified · axioms unavailable

```lean
theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha
```

- `four.decompose` · line 24 · unverified · axioms unavailable

```lean
theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r
```

- `four.small` · line 51 · unverified · axioms unavailable

```lean
theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r
```

- `four_bound` · line 62 · unverified · axioms unavailable

```lean
theorem four_bound : shortRuns b n four 208
```

- `prime_large_factor` · line 90 · unverified · axioms unavailable

```lean
theorem prime_large_factor
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
```

### [`FourTested.lean`](lean/unverified/FourTested.lean)

**unverified (not standalone, imports `Doubling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

- `more_mem` · line 9 · unverified · axioms unavailable

```lean
theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha
```

- `four.decompose` · line 27 · unverified · axioms unavailable

```lean
theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r
```

- `four.small` · line 54 · unverified · axioms unavailable

```lean
theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r
```

- `four_bound` · line 65 · unverified · axioms unavailable

```lean
theorem four_bound (hs : prune moreAlpha 13 [] = true) : shortRuns b n four 208
```

- `prime_large_factor` · line 94 · unverified · axioms unavailable

```lean
theorem prime_large_factor (hs : prune moreAlpha 13 [] = true)
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
```

### [`Fourtest.lean`](lean/unverified/Fourtest.lean)

**unverified (not standalone, imports `Doubling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

- `more_mem` · line 9 · unverified · axioms unavailable

```lean
theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha
```

- `four.decompose` · line 27 · unverified · axioms unavailable

```lean
theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r
```

- `four.small` · line 54 · unverified · axioms unavailable

```lean
theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r
```

- `four_bound` · line 65 · unverified · axioms unavailable

```lean
theorem four_bound (hs : prune moreAlpha 13 [] = true) : shortRuns b n four 208
```

- `prime_large_factor` · line 94 · unverified · axioms unavailable

```lean
theorem prime_large_factor (hs : prune moreAlpha 13 [] = true)
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
```

### [`FreeSpan.lean`](lean/unverified/FreeSpan.lean)

**unverified (not standalone, imports `ThreeClock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThreeClock'

- `Cycle.prev_time` · line 6 · unverified · axioms unavailable

```lean
theorem Cycle.prev_time (h : Cycle b n) (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → (g j).minFac ≤ q) :
    i-u ≤ (J (i+1)-J (u+1))*q
```

- `away` · line 31 · unverified · axioms unavailable

```lean
theorem away (hu : b ≤ u) (hut : u < t) (ht : t ≤ n)
    (hf : ∀ j, u < j → j < t → 1 < g j → ¬ r ∣ g j) :
    J t < J (u+1)+7
```

- `away_span` · line 42 · unverified · axioms unavailable

```lean
theorem away_span (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → ¬ r ∣ g j) :
    i ≤ u+6*q
```

### [`FreeSpantest.lean`](lean/unverified/FreeSpantest.lean)

**unverified (not standalone, imports `ThreeClock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThreeClock'

- `Cycle.prev_time` · line 6 · unverified · axioms unavailable

```lean
theorem Cycle.prev_time (h : Cycle b n) (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → (g j).minFac ≤ q) :
    i-u ≤ (J (i+1)-J (u+1))*q
```

- `away` · line 31 · unverified · axioms unavailable

```lean
theorem away (hu : b ≤ u) (hut : u < t) (ht : t ≤ n)
    (hf : ∀ j, u < j → j < t → 1 < g j → ¬ r ∣ g j) :
    J t < J (u+1)+7
```

- `away_span` · line 42 · unverified · axioms unavailable

```lean
theorem away_span (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → ¬ r ∣ g j) :
    i ≤ u+6*q
```

### [`Funds.lean`](lean/unverified/Funds.lean)

**unverified (not standalone, imports `Rtwo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rtwo'

- `negative_residue` · line 5 · unverified · axioms unavailable

```lean
theorem negative_residue {M : ℕ} (hm : 0 < M) (hc : M.Coprime 10) (c : ℕ) :
    ∃ z < M, M ∣ 10*z+c
```

- `Prior.pay` · line 14 · unverified · axioms unavailable

```lean
theorem Prior.pay {c v r d M z : ℕ} (hr : Prior c v r d)
    (hc : M.Coprime 10) (hd : r ∣ M) (hz : M ∣ 10*z+c) :
    r ≤ z+1 ∧ M ∣ 10*(z+1-r)+(c+10*(r-1))
```

- `TopTwo.cap` · line 25 · unverified · axioms unavailable

```lean
theorem TopTwo.cap {q c v m s : ℕ} (h : TopTwo q c v m s) (ho : q%2 = 1) :
    c ≤ 11*q
```

- `TopTwo.composite` · line 31 · unverified · axioms unavailable

```lean
theorem TopTwo.composite {q c v m s : ℕ} (h : TopTwo q c v m s) (hn : ¬ q.Prime) :
    ¬ c.Prime
```

- `TopTwo.prime_bound` · line 37 · unverified · axioms unavailable

```lean
theorem TopTwo.prime_bound {q c v m s : ℕ} (h : TopTwo q c v m s)
    (ho : q%2=1) (hn : ¬ q.Prime) :
    c.minFac ≤ (11*q).sqrt
```

- `Prior.run_bound` · line 44 · unverified · axioms unavailable

```lean
theorem Prior.run_bound {c v r d : ℕ} (hr : Prior c v r d) :
    d < c.minFac ∧ (c+10*(r-1)).minFac ≤ r
```

- `top` · line 67 · unverified · axioms unavailable

```lean
theorem top (h : Fund q c v m s e S F M z) : TopTwo q c v m s
```

- `bounds` · line 73 · unverified · axioms unavailable

```lean
theorem bounds (h : Fund q c v m s e S F M z) :
    e ≤ 2 ∧ (e = 0 → S = 0) ∧ (e = 1 → S ≤ m) ∧ S ≤ m+s ∧
    M.Coprime 10 ∧ M ∣ 10*z+c
```

- `budget` · line 86 · unverified · axioms unavailable

```lean
theorem budget (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime) :
    2*v+2*c.minFac+5*z ≤ 2*S+5*F+2*(e+1)*(11*q).sqrt
```

- `necessary` · line 112 · unverified · axioms unavailable

```lean
theorem necessary (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime)
    (hx : c ≤ 12*v) : q ≤ 250*F+300*(11*q).sqrt+2000
```

- `of_budget` · line 124 · unverified · axioms unavailable

```lean
theorem of_budget
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s →
        ∃ e S F M z, Fund (X n) c v m s e S F M z ∧
          250*F+300*(11*X n).sqrt+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`Fundstest.lean`](lean/unverified/Fundstest.lean)

**unverified (not standalone, imports `Rtwo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rtwo'

- `negative_residue` · line 5 · unverified · axioms unavailable

```lean
theorem negative_residue {M : ℕ} (hm : 0 < M) (hc : M.Coprime 10) (c : ℕ) :
    ∃ z < M, M ∣ 10*z+c
```

- `Prior.pay` · line 14 · unverified · axioms unavailable

```lean
theorem Prior.pay {c v r d M z : ℕ} (hr : Prior c v r d)
    (hc : M.Coprime 10) (hd : r ∣ M) (hz : M ∣ 10*z+c) :
    r ≤ z+1 ∧ M ∣ 10*(z+1-r)+(c+10*(r-1))
```

- `TopTwo.cap` · line 25 · unverified · axioms unavailable

```lean
theorem TopTwo.cap {q c v m s : ℕ} (h : TopTwo q c v m s) (ho : q%2 = 1) :
    c ≤ 11*q
```

- `TopTwo.composite` · line 31 · unverified · axioms unavailable

```lean
theorem TopTwo.composite {q c v m s : ℕ} (h : TopTwo q c v m s) (hn : ¬ q.Prime) :
    ¬ c.Prime
```

- `TopTwo.prime_bound` · line 37 · unverified · axioms unavailable

```lean
theorem TopTwo.prime_bound {q c v m s : ℕ} (h : TopTwo q c v m s)
    (ho : q%2=1) (hn : ¬ q.Prime) :
    c.minFac ≤ (11*q).sqrt
```

- `Prior.run_bound` · line 44 · unverified · axioms unavailable

```lean
theorem Prior.run_bound {c v r d : ℕ} (hr : Prior c v r d) :
    d < c.minFac ∧ (c+10*(r-1)).minFac ≤ r
```

- `top` · line 67 · unverified · axioms unavailable

```lean
theorem top (h : Fund q c v m s e S F M z) : TopTwo q c v m s
```

- `bounds` · line 73 · unverified · axioms unavailable

```lean
theorem bounds (h : Fund q c v m s e S F M z) :
    e ≤ 2 ∧ (e = 0 → S = 0) ∧ (e = 1 → S ≤ m) ∧ S ≤ m+s ∧
    M.Coprime 10 ∧ M ∣ 10*z+c
```

- `budget` · line 86 · unverified · axioms unavailable

```lean
theorem budget (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime) :
    2*v+2*c.minFac+5*z ≤ 2*S+5*F+2*(e+1)*(11*q).sqrt
```

- `necessary` · line 112 · unverified · axioms unavailable

```lean
theorem necessary (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime)
    (hx : c ≤ 12*v) : q ≤ 250*F+300*(11*q).sqrt+2000
```

- `of_budget` · line 124 · unverified · axioms unavailable

```lean
theorem of_budget
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s →
        ∃ e S F M z, Fund (X n) c v m s e S F M z ∧
          250*F+300*(11*X n).sqrt+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`GapEleven.lean`](lean/unverified/GapEleven.lean)

**unverified (not standalone, imports `OmitPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OmitPrime'

- `pair_distance` · line 10 · unverified · axioms unavailable

```lean
theorem pair_distance (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) :
    shortPair (distance l)
```

- `single_eleven` · line 26 · unverified · axioms unavailable

```lean
theorem single_eleven (h : Word c (11::l)) (hl : ∀ r ∈ l, smallThree r) :
    11 ∉ l
```

- `three_distance` · line 39 · unverified · axioms unavailable

```lean
theorem three_distance (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 8 ∨ ∃ x y, shortPair x ∧ shortPair y ∧
      distance l=x+10+y ∧ c%11=(x+10)%11
```

- `three_bound` · line 73 · unverified · axioms unavailable

```lean
theorem three_bound (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 26
```

- `three_blocked` · line 79 · unverified · axioms unavailable

```lean
theorem three_blocked (h : Word c l) (hl : ∀ r ∈ l, smallThree r)
    (hd : 14 ≤ distance l) (hz : z=0 ∨ z+1=distance l) :
    blocked (c+10*z)
```

- `three_front` · line 94 · unverified · axioms unavailable

```lean
theorem three_front (hl : ∀ r ∈ l, smallThree r ∨ keptLarge M r) :
    (∀ r ∈ l, smallThree r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, smallThree t) ∧ keptLarge M r
```

### [`GapEleventest.lean`](lean/unverified/GapEleventest.lean)

**unverified (not standalone, imports `OmitPrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OmitPrime'

- `pair_distance` · line 10 · unverified · axioms unavailable

```lean
theorem pair_distance (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) :
    shortPair (distance l)
```

- `single_eleven` · line 26 · unverified · axioms unavailable

```lean
theorem single_eleven (h : Word c (11::l)) (hl : ∀ r ∈ l, smallThree r) :
    11 ∉ l
```

- `three_distance` · line 39 · unverified · axioms unavailable

```lean
theorem three_distance (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 8 ∨ ∃ x y, shortPair x ∧ shortPair y ∧
      distance l=x+10+y ∧ c%11=(x+10)%11
```

- `three_bound` · line 73 · unverified · axioms unavailable

```lean
theorem three_bound (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 26
```

- `three_blocked` · line 79 · unverified · axioms unavailable

```lean
theorem three_blocked (h : Word c l) (hl : ∀ r ∈ l, smallThree r)
    (hd : 14 ≤ distance l) (hz : z=0 ∨ z+1=distance l) :
    blocked (c+10*z)
```

- `three_front` · line 94 · unverified · axioms unavailable

```lean
theorem three_front (hl : ∀ r ∈ l, smallThree r ∨ keptLarge M r) :
    (∀ r ∈ l, smallThree r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, smallThree t) ∧ keptLarge M r
```

### [`GapLength.lean`](lean/unverified/GapLength.lean)

**unverified (not standalone, imports `GridLower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridLower'

- `max_once` · line 9 · unverified · axioms unavailable

```lean
theorem max_once {L : ℕ} (h : Word c l) (hh : shortLight S m L)
    (hl : ∀ x ∈ l, x=R ∨ x ∈ S) (hr : m ≤ R) : l.count R ≤ 1
```

- `top_multiplicity` · line 25 · unverified · axioms unavailable

```lean
theorem top_multiplicity (h : Word c l) (hr : R ∈ A) (hh : smallOffsets A m l)
    (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) (hb : ∀ x ∈ A, x ≤ R) (hm : 0 < m) :
    l.count R+1 ≤ 10*A.card^2*m
```

- `light_cut` · line 43 · unverified · axioms unavailable

```lean
theorem light_cut {B : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S ∨ x ∈ A.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B
```

### [`GapLengthtest.lean`](lean/unverified/GapLengthtest.lean)

**unverified (not standalone, imports `GridLower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridLower'

- `max_once` · line 9 · unverified · axioms unavailable

```lean
theorem max_once {L : ℕ} (h : Word c l) (hh : shortLight S m L)
    (hl : ∀ x ∈ l, x=R ∨ x ∈ S) (hr : m ≤ R) : l.count R ≤ 1
```

- `top_multiplicity` · line 25 · unverified · axioms unavailable

```lean
theorem top_multiplicity (h : Word c l) (hr : R ∈ A) (hh : smallOffsets A m l)
    (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) (hb : ∀ x ∈ A, x ≤ R) (hm : 0 < m) :
    l.count R+1 ≤ 10*A.card^2*m
```

- `light_cut` · line 43 · unverified · axioms unavailable

```lean
theorem light_cut {B : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S ∨ x ∈ A.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B
```

### [`GapMass.lean`](lean/unverified/GapMass.lean)

**unverified (not standalone, imports `Explicit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Explicit'

- `gap_telescopes` · line 5 · unverified · axioms unavailable

```lean
theorem gap_telescopes {b n t : ℕ} (ht : b < t) :
    (∑ i ∈ Ico (b+1) t, if i ∈ events b n then gapTime b n i else 0) + b =
       previousAt (events b n) b t
```

- `kept_waits` · line 22 · unverified · axioms unavailable

```lean
theorem kept_waits {b n : ℕ} (hn : b < n) (s : ℕ) :
    kept (highRatio b n s) b n ≤ 2^s * T b n
```

- `Cycle.filtered_ratio` · line 43 · unverified · axioms unavailable

```lean
theorem Cycle.filtered_ratio {b n : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (p : ℕ → Prop) [DecidablePred p] {A D : ℕ}
    (hp : ∀ i ∈ events b n, p i → A*gapTime b n i ≤ D*g i) :
    A^((events b n).filter p).card ≤ (X b)^4 * D^((events b n).filter p).card
```

- `Cycle.high_count` · line 60 · unverified · axioms unavailable

```lean
theorem Cycle.high_count {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 0 < m) (hl : Nat.log 2 (X b) < m^3) :
    (highRatio b n (4*m)).card ≤ m^2
```

- `Cycle.time_of_four` · line 76 · unverified · axioms unavailable

```lean
theorem Cycle.time_of_four {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 2 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+11) * (T b n + 1)
```

### [`GapMasstest.lean`](lean/unverified/GapMasstest.lean)

**unverified (not standalone, imports `Explicit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Explicit'

- `gap_telescopes` · line 5 · unverified · axioms unavailable

```lean
theorem gap_telescopes {b n t : ℕ} (ht : b < t) :
    (∑ i ∈ Ico (b+1) t, if i ∈ events b n then gapTime b n i else 0) + b =
       previousAt (events b n) b t
```

- `kept_waits` · line 22 · unverified · axioms unavailable

```lean
theorem kept_waits {b n : ℕ} (hn : b < n) (s : ℕ) :
    kept (highRatio b n s) b n ≤ 2^s * T b n
```

- `Cycle.filtered_ratio` · line 43 · unverified · axioms unavailable

```lean
theorem Cycle.filtered_ratio {b n : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (p : ℕ → Prop) [DecidablePred p] {A D : ℕ}
    (hp : ∀ i ∈ events b n, p i → A*gapTime b n i ≤ D*g i) :
    A^((events b n).filter p).card ≤ (X b)^4 * D^((events b n).filter p).card
```

- `Cycle.high_count` · line 60 · unverified · axioms unavailable

```lean
theorem Cycle.high_count {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 0 < m) (hl : Nat.log 2 (X b) < m^3) :
    (highRatio b n (4*m)).card ≤ m^2
```

- `Cycle.time_of_four` · line 76 · unverified · axioms unavailable

```lean
theorem Cycle.time_of_four {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 2 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+11) * (T b n + 1)
```

### [`GapPair.lean`](lean/unverified/GapPair.lean)

**unverified (not standalone, imports `BlockEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BlockEleven'

- `pair_unique` · line 8 · unverified · axioms unavailable

```lean
theorem pair_unique (h : Word c (q::l)) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : q ∉ l
```

- `single_choice` · line 24 · unverified · axioms unavailable

```lean
theorem single_choice (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    distance l = 0 ∨ distance l=p-1
```

- `pair_choice` · line 34 · unverified · axioms unavailable

```lean
theorem pair_choice (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) :
    distance l < p ∨ ∃ x y, (x=0 ∨ x=p-1) ∧ (y=0 ∨ y=p-1) ∧
        distance l=x+(q-1)+y ∧ q ∣ c+10*x-10 ∧ 10 ≤ c+10*x
```

- `pair_bound` · line 54 · unverified · axioms unavailable

```lean
theorem pair_bound (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : distance l+3 ≤ q+2*p
```

- `forbidden_count` · line 62 · unverified · axioms unavailable

```lean
theorem forbidden_count (p q : ℕ) : (forbiddenPair p q).card ≤ if p=3 then 2 else 4
```

- `forbidden_of_eq` · line 75 · unverified · axioms unavailable

```lean
theorem forbidden_of_eq {f B : ℕ} (he : B=f+(c+10*x-10)+q*e) (hd : q ∣ c+10*x-10) :
    B%q=f%q
```

- `pair_forbidden` · line 81 · unverified · axioms unavailable

```lean
theorem pair_forbidden (h : Word c l) (hp : 3≤p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) (hd : p≤distance l) (hz : z=0 ∨ z+1=distance l) :
    (c+10*z+10*(p-2))%q ∈ forbiddenPair p q
```

### [`GapPairtest.lean`](lean/unverified/GapPairtest.lean)

**unverified (not standalone, imports `BlockEleven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BlockEleven'

- `pair_unique` · line 8 · unverified · axioms unavailable

```lean
theorem pair_unique (h : Word c (q::l)) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : q ∉ l
```

- `single_choice` · line 24 · unverified · axioms unavailable

```lean
theorem single_choice (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    distance l = 0 ∨ distance l=p-1
```

- `pair_choice` · line 34 · unverified · axioms unavailable

```lean
theorem pair_choice (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) :
    distance l < p ∨ ∃ x y, (x=0 ∨ x=p-1) ∧ (y=0 ∨ y=p-1) ∧
        distance l=x+(q-1)+y ∧ q ∣ c+10*x-10 ∧ 10 ≤ c+10*x
```

- `pair_bound` · line 54 · unverified · axioms unavailable

```lean
theorem pair_bound (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : distance l+3 ≤ q+2*p
```

- `forbidden_count` · line 62 · unverified · axioms unavailable

```lean
theorem forbidden_count (p q : ℕ) : (forbiddenPair p q).card ≤ if p=3 then 2 else 4
```

- `forbidden_of_eq` · line 75 · unverified · axioms unavailable

```lean
theorem forbidden_of_eq {f B : ℕ} (he : B=f+(c+10*x-10)+q*e) (hd : q ∣ c+10*x-10) :
    B%q=f%q
```

- `pair_forbidden` · line 81 · unverified · axioms unavailable

```lean
theorem pair_forbidden (h : Word c l) (hp : 3≤p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) (hd : p≤distance l) (hz : z=0 ∨ z+1=distance l) :
    (c+10*z+10*(p-2))%q ∈ forbiddenPair p q
```

### [`GapTower.lean`](lean/unverified/GapTower.lean)

**unverified (not standalone, imports `GapLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapLength'

- `short_omit` · line 6 · unverified · axioms unavailable

```lean
theorem short_omit {L : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) : smallOffsets A m l
```

- `ladder_length` · line 13 · unverified · axioms unavailable

```lean
theorem ladder_length {L n : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) (hm : 0 < m)
    (hc : A.card=n+1) (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) :
    l.length+1 ≤ (10*A.card^2*m)^n*(2*L)
```

- `short_by_count` · line 44 · unverified · axioms unavailable

```lean
theorem short_by_count {k H : ℕ} (hk : 0<k) (hh : 0<H)
    (hs : ∀ x ∈ S, x ≤ H)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    shortLight S (k*H) (k+1)
```

### [`GapTowertest.lean`](lean/unverified/GapTowertest.lean)

**unverified (not standalone, imports `GapLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapLength'

- `short_omit` · line 6 · unverified · axioms unavailable

```lean
theorem short_omit {L : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) : smallOffsets A m l
```

- `ladder_length` · line 13 · unverified · axioms unavailable

```lean
theorem ladder_length {L n : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) (hm : 0 < m)
    (hc : A.card=n+1) (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) :
    l.length+1 ≤ (10*A.card^2*m)^n*(2*L)
```

- `short_by_count` · line 44 · unverified · axioms unavailable

```lean
theorem short_by_count {k H : ℕ} (hk : 0<k) (hh : 0<H)
    (hs : ∀ x ∈ S, x ≤ H)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    shortLight S (k*H) (k+1)
```

### [`Giant4.lean`](lean/unverified/Giant4.lean)

**unverified (not standalone, imports `Feedback4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Feedback4'

- `jumps467` · line 6 · unverified · axioms unavailable

```lean
theorem jumps467 {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) : 467 ≤ K b n
```

### [`GoUp.lean`](lean/unverified/GoUp.lean)

**unverified (not standalone, imports `AtLevel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AtLevel'

- `lifting_more` · line 10 · unverified · axioms unavailable

```lean
theorem lifting_more (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) :
    j=i+g j ∧ jumpLevel j=6*X b+5 ∧ g j ∣ 12*(i-b)-1 ∧ (g j).Prime
```

- `lift_known` · line 41 · unverified · axioms unavailable

```lean
theorem lift_known (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) (ht : i=b+t)
    (hq : q.Prime) (hd : 12*t-1 ∣ q*10) :
    j=b+(t+q) ∧ g j=q ∧ jumpLevel j=6*X b+5
```

- `lift_back` · line 52 · unverified · axioms unavailable

```lean
theorem lift_back (w : LiftStep b n i j) (hi : i ∈ events b n)
    (he : jumpLevel i=6*X b+5) (ht : i=b+t) (ht' : t%3=1) (hp : X b%3=1) :
    j=b+(t+1) ∧ g j=3 ∧ jumpLevel j=6*X b
```

### [`GoUptest.lean`](lean/unverified/GoUptest.lean)

**unverified (not standalone, imports `AtLevel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AtLevel'

- `lifting_more` · line 10 · unverified · axioms unavailable

```lean
theorem lifting_more (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) :
    j=i+g j ∧ jumpLevel j=6*X b+5 ∧ g j ∣ 12*(i-b)-1 ∧ (g j).Prime
```

- `lift_known` · line 41 · unverified · axioms unavailable

```lean
theorem lift_known (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) (ht : i=b+t)
    (hq : q.Prime) (hd : 12*t-1 ∣ q*10) :
    j=b+(t+q) ∧ g j=q ∧ jumpLevel j=6*X b+5
```

- `lift_back` · line 52 · unverified · axioms unavailable

```lean
theorem lift_back (w : LiftStep b n i j) (hi : i ∈ events b n)
    (he : jumpLevel i=6*X b+5) (ht : i=b+t) (ht' : t%3=1) (hp : X b%3=1) :
    j=b+(t+1) ∧ g j=3 ∧ jumpLevel j=6*X b
```

### [`GridBuild.lean`](lean/unverified/GridBuild.lean)

**unverified (not standalone, imports `GridCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridCut'

- `grid_bin` · line 8 · unverified · axioms unavailable

```lean
theorem grid_bin (he : 0 < E) (s : ℕ)
    (hb : i*s % L / E = j*s % L / E) :
    Grid L E (j-i) (fun x => j*x/L - i*x/L) s
```

- `grid_dirichlet` · line 23 · unverified · axioms unavailable

```lean
theorem grid_dirichlet (S : Finset ℕ) (hb : 0 < B) (hE : E = B^S.card) :
    ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s
```

- `size_grid` · line 43 · unverified · axioms unavailable

```lean
theorem size_grid {A c : ℕ} {l : List ℕ} (h : Word c l)
    (S : Finset ℕ) (ha : ∀ s ∈ l, s ∈ S)
    (hm : ∀ r ∈ S, gridSize S.card A < r)
    (hr : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r) : l.length < 2^S.card
```

### [`GridBuildtest.lean`](lean/unverified/GridBuildtest.lean)

**unverified (not standalone, imports `GridCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridCut'

- `grid_bin` · line 8 · unverified · axioms unavailable

```lean
theorem grid_bin (he : 0 < E) (s : ℕ)
    (hb : i*s % L / E = j*s % L / E) :
    Grid L E (j-i) (fun x => j*x/L - i*x/L) s
```

- `grid_dirichlet` · line 23 · unverified · axioms unavailable

```lean
theorem grid_dirichlet (S : Finset ℕ) (hb : 0 < B) (hE : E = B^S.card) :
    ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s
```

- `size_grid` · line 43 · unverified · axioms unavailable

```lean
theorem size_grid {A c : ℕ} {l : List ℕ} (h : Word c l)
    (S : Finset ℕ) (ha : ∀ s ∈ l, s ∈ S)
    (hm : ∀ r ∈ S, gridSize S.card A < r)
    (hr : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r) : l.length < 2^S.card
```

### [`GridCut.lean`](lean/unverified/GridCut.lean)

**unverified (not standalone, imports `Rounded.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rounded'

- `restrict` · line 17 · unverified · axioms unavailable

```lean
theorem restrict (r : ℕ) : GridCover (S.erase r) A N L E M y
```

- `min_letter` · line 22 · unverified · axioms unavailable

```lean
theorem min_letter (hne : S.Nonempty) : ∃ r ∈ S, ∀ s ∈ S, y r * s ≤ y s * r
```

- `tail_free` · line 29 · unverified · axioms unavailable

```lean
theorem tail_free (h : Word c (r::u)) (ha : ∀ s ∈ r::u, s ∈ S) (hn : (r::u).length ≤ N)
    (hy : ∀ s ∈ S, y r*s ≤ y s*r) : r ∉ u
```

- `short_word` · line 45 · unverified · axioms unavailable

```lean
theorem short_word (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : l.length ≤ N)
    {d : ℕ} (hd : S.card = d) : l.length < 2^d
```

- `length_bound` · line 89 · unverified · axioms unavailable

```lean
theorem length_bound (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : 2^S.card ≤ N) :
    l.length < 2^S.card
```

### [`GridCuttest.lean`](lean/unverified/GridCuttest.lean)

**unverified (not standalone, imports `Rounded.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rounded'

- `restrict` · line 17 · unverified · axioms unavailable

```lean
theorem restrict (r : ℕ) : GridCover (S.erase r) A N L E y
```

- `min_letter` · line 22 · unverified · axioms unavailable

```lean
theorem min_letter (hne : S.Nonempty) : ∃ r ∈ S, ∀ s ∈ S, y r * s ≤ y s * r
```

- `tail_free` · line 29 · unverified · axioms unavailable

```lean
theorem tail_free (h : Word c (r::u)) (ha : ∀ s ∈ r::u, s ∈ S) (hn : (r::u).length ≤ N)
    (hy : ∀ s ∈ S, y r*s ≤ y s*r) : r ∉ u
```

- `short_word` · line 45 · unverified · axioms unavailable

```lean
theorem short_word (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : l.length ≤ N)
    {d : ℕ} (hd : S.card = d) : l.length < 2^d
```

- `length_bound` · line 89 · unverified · axioms unavailable

```lean
theorem length_bound (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : 2^S.card ≤ N) :
    l.length < 2^S.card
```

### [`GridHits.lean`](lean/unverified/GridHits.lean)

**unverified (not standalone, imports `SixSizes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixSizes'

- `spot_space` · line 12 · unverified · axioms unavailable

```lean
theorem spot_space (h : spot b r t d x) (hh : spot b r t d y) (hxy : x < y) :
    x + 20*(r.lcm t) ≤ y
```

- `visits_scale` · line 26 · unverified · axioms unavailable

```lean
theorem visits_scale (b c D r t d : ℕ) :
    2*((visits20 b c D r t d).card-1)*(r*t) ≤ D*r.gcd t
```

- `credit20_ge` · line 49 · unverified · axioms unavailable

```lean
theorem credit20_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : spot b r t d x) :
    2*t ≤ credit20 b S m x
```

- `budget20_eq` · line 57 · unverified · axioms unavailable

```lean
theorem budget20_eq (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :
    budget20 b S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)
```

- `budget20_split` · line 72 · unverified · axioms unavailable

```lean
theorem budget20_split (b : ℕ) (S : Finset ℕ) (m c d D : ℕ) :
    budget20 b S m c (d+D) = budget20 b S m c d + budget20 b S m (c+10*d) D
```

### [`GridHitstest.lean`](lean/unverified/GridHitstest.lean)

**unverified (not standalone, imports `SixSizes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixSizes'

- `spot_space` · line 12 · unverified · axioms unavailable

```lean
theorem spot_space (h : spot b r t d x) (hh : spot b r t d y) (hxy : x < y) :
    x + 20*(r.lcm t) ≤ y
```

- `visits_scale` · line 26 · unverified · axioms unavailable

```lean
theorem visits_scale (b c D r t d : ℕ) :
    2*((visits20 b c D r t d).card-1)*(r*t) ≤ D*r.gcd t
```

- `credit20_ge` · line 49 · unverified · axioms unavailable

```lean
theorem credit20_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : spot b r t d x) :
    2*t ≤ credit20 b S m x
```

- `budget20_eq` · line 57 · unverified · axioms unavailable

```lean
theorem budget20_eq (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :
    budget20 b S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)
```

- `budget20_split` · line 72 · unverified · axioms unavailable

```lean
theorem budget20_split (b : ℕ) (S : Finset ℕ) (m c d D : ℕ) :
    budget20 b S m c (d+D) = budget20 b S m c d + budget20 b S m (c+10*d) D
```

### [`GridLower.lean`](lean/unverified/GridLower.lean)

**unverified (not standalone, imports `GridUpper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridUpper'

- `cover20` · line 5 · unverified · axioms unavailable

```lean
theorem cover20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + budget20 b S m c (distance l)
```

- `total20` · line 27 · unverified · axioms unavailable

```lean
theorem total20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+budget20 b S m c (distance l)
```

- `tight20` · line 41 · unverified · axioms unavailable

```lean
theorem tight20 (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 2*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R)
```

### [`GridLowertest.lean`](lean/unverified/GridLowertest.lean)

**unverified (not standalone, imports `GridUpper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridUpper'

- `cover20` · line 5 · unverified · axioms unavailable

```lean
theorem cover20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + budget20 b S m c (distance l)
```

- `total20` · line 27 · unverified · axioms unavailable

```lean
theorem total20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+budget20 b S m c (distance l)
```

- `tight20` · line 41 · unverified · axioms unavailable

```lean
theorem tight20 (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 2*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R)
```

### [`GridPeel.lean`](lean/unverified/GridPeel.lean)

**unverified (not standalone, imports `GapTower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapTower'

- `peel_grid` · line 6 · unverified · axioms unavailable

```lean
theorem peel_grid {k H N : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : N < l.length+1)
    (ha : A ⊆ S) (hc : A.card=m+1)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) 
    (hu : (10*(m+1)^2*(k*H))^m*(2*(k+1)) ≤ N)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 2*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 2*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a
```

- `six_floor` · line 35 · unverified · axioms unavailable

```lean
theorem six_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hh : 8^6 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 36 ∧ B.card=5 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 36) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a
```

### [`GridPeeltest.lean`](lean/unverified/GridPeeltest.lean)

**unverified (not standalone, imports `GapTower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapTower'

- `peel_grid` · line 6 · unverified · axioms unavailable

```lean
theorem peel_grid {k H N : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : N < l.length+1)
    (ha : A ⊆ S) (hc : A.card=m+1)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) 
    (hu : (10*(m+1)^2*(k*H))^m*(2*(k+1)) ≤ N)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 2*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 2*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a
```

- `six_floor` · line 35 · unverified · axioms unavailable

```lean
theorem six_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hh : 8^6 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 36 ∧ B.card=5 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 36) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a
```

### [`GridUpper.lean`](lean/unverified/GridUpper.lean)

**unverified (not standalone, imports `GridHits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridHits'

- `payment20` · line 5 · unverified · axioms unavailable

```lean
theorem payment20 (b m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)) ≤ m*(2*U*R+D)
```

- `efficient_budget20` · line 38 · unverified · axioms unavailable

```lean
theorem efficient_budget20 (b m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*budget20 b S m c D ≤ S.card^2*m*(2*U*R+D)
```

### [`GridUppertest.lean`](lean/unverified/GridUppertest.lean)

**unverified (not standalone, imports `GridHits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridHits'

- `payment20` · line 5 · unverified · axioms unavailable

```lean
theorem payment20 (b m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)) ≤ m*(2*U*R+D)
```

- `efficient_budget20` · line 38 · unverified · axioms unavailable

```lean
theorem efficient_budget20 (b m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*budget20 b S m c D ≤ S.card^2*m*(2*U*R+D)
```

### [`GroupCuts.lean`](lean/unverified/GroupCuts.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

- `combine_checks` · line 11 · unverified · axioms unavailable

```lean
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true
```

- `checks_0` · line 17 · unverified · axioms unavailable

```lean
theorem checks_0 : checks [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] = true
```

- `checks_1` · line 19 · unverified · axioms unavailable

```lean
theorem checks_1 : checks [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] = true
```

- `checks_2` · line 21 · unverified · axioms unavailable

```lean
theorem checks_2 : checks [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] = true
```

- `checks_3` · line 23 · unverified · axioms unavailable

```lean
theorem checks_3 : checks [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] = true
```

- `checks_4` · line 25 · unverified · axioms unavailable

```lean
theorem checks_4 : checks [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] = true
```

- `checks_5` · line 27 · unverified · axioms unavailable

```lean
theorem checks_5 : checks [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] = true
```

- `checks_6` · line 29 · unverified · axioms unavailable

```lean
theorem checks_6 : checks [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] = true
```

- `checks_7` · line 31 · unverified · axioms unavailable

```lean
theorem checks_7 : checks [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] = true
```

- `checks_8` · line 33 · unverified · axioms unavailable

```lean
theorem checks_8 : checks [121, 539, 13689, 5577, 42471, 552123, 351351] = true
```

- `checks_9` · line 35 · unverified · axioms unavailable

```lean
theorem checks_9 : checks [169, 567, 20449, 5733, 43659, 670761, 429429] = true
```

- `checks_10` · line 37 · unverified · axioms unavailable

```lean
theorem checks_10 : checks [21, 637, 231, 6237, 50193, 1002001, 567567] = true
```

- `checks_11` · line 39 · unverified · axioms unavailable

```lean
theorem checks_11 : checks [33, 847, 273, 7007, 51597, 1656369, 693693] = true
```

- `checks_12` · line 41 · unverified · axioms unavailable

```lean
theorem checks_12 : checks [39, 891, 429, 7371, 53361, 3003, 819819] = true
```

- `checks_13` · line 43 · unverified · axioms unavailable

```lean
theorem checks_13 : checks [63, 1053, 693, 7623, 61347, 9009, 891891] = true
```

- `checks_14` · line 45 · unverified · axioms unavailable

```lean
theorem checks_14 : checks [77, 1089, 819, 10647, 68607, 21021, 1054053] = true
```

- `checks_15` · line 47 · unverified · axioms unavailable

```lean
theorem checks_15 : checks [91, 1183, 1001, 11011, 74529, 27027, 1288287] = true
```

- `checks_16` · line 49 · unverified · axioms unavailable

```lean
theorem checks_16 : checks [99, 1323, 1287, 11583, 77077, 33033, 2081079] = true
```

- `checks_17` · line 51 · unverified · axioms unavailable

```lean
theorem checks_17 : checks [117, 1521, 1617, 13013, 91091, 39039, 2459457] = true
```

- `more_short` · line 52 · unverified · axioms unavailable

```lean
theorem more_short : prune moreAlpha 13 [] = true
```

### [`GuardSlots.lean`](lean/unverified/GuardSlots.lean)

**unverified (not standalone, imports `EarlySlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlySlots'

- `firstTwo_mem` · line 10 · unverified · axioms unavailable

```lean
theorem firstTwo_mem (h : p < q) (hi : d < i) (hj : i ≤ d+p+q) (hd : q ∣ i) :
    i ∈ firstTwo d q
```

- `early_card` · line 22 · unverified · axioms unavailable

```lean
theorem early_card (M q r : ℕ) : (earlyPegs M q r).card ≤ 5
```

- `guard_of_shadow` · line 31 · unverified · axioms unavailable

```lean
theorem guard_of_shadow (hp : 0 < p) (hc : p.Coprime 10) (hu : p ∣ X (u+M*i))
    (hi : i < 6) (he : i ∉ shadowSlots u M p A 6 (earlyPegs M q r)) :
    Guarded (u+M*i) M p q r A
```

- `Guarded.clear` · line 41 · unverified · axioms unavailable

```lean
theorem Guarded.clear {w : ℕ} (hg : Guarded w M p q r A) (hp : p < q) (hc : q.Coprime 10)
    (hq : q ∣ X w) (hd : d=M ∨ d=M-r) : PreClear (w+d) p q A
```

### [`GuardSlotstest.lean`](lean/unverified/GuardSlotstest.lean)

**unverified (not standalone, imports `EarlySlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlySlots'

- `firstTwo_mem` · line 10 · unverified · axioms unavailable

```lean
theorem firstTwo_mem (h : p < q) (hi : d < i) (hj : i ≤ d+p+q) (hd : q ∣ i) :
    i ∈ firstTwo d q
```

- `early_card` · line 22 · unverified · axioms unavailable

```lean
theorem early_card (M q r : ℕ) : (earlyPegs M q r).card ≤ 5
```

- `guard_of_shadow` · line 31 · unverified · axioms unavailable

```lean
theorem guard_of_shadow (hp : 0 < p) (hc : p.Coprime 10) (hu : p ∣ X (u+M*i))
    (hi : i < 6) (he : i ∉ shadowSlots u M p A 6 (earlyPegs M q r)) :
    Guarded (u+M*i) M p q r A
```

- `Guarded.clear` · line 41 · unverified · axioms unavailable

```lean
theorem Guarded.clear {w : ℕ} (hg : Guarded w M p q r A) (hp : p < q) (hc : q.Coprime 10)
    (hq : q ∣ X w) (hd : d=M ∨ d=M-r) : PreClear (w+d) p q A
```

### [`HalfCross.lean`](lean/unverified/HalfCross.lean)

**unverified (not standalone, imports `Crossing.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Crossing'

- `denom_mod_two` · line 5 · unverified · axioms unavailable

```lean
theorem denom_mod_two (i : ℕ) : denom i % 2 = 1
```

- `half_cross` · line 17 · unverified · axioms unavailable

```lean
theorem half_cross (hc : ¬(X n).Prime) : ∃ j, CrossesAt b n 1 2 j
```

- `half_cases` · line 24 · unverified · axioms unavailable

```lean
theorem half_cases {j : ℕ} (hj : CrossesAt b n 1 2 j) :
    denom j = 2 * postNum j + 1 ∨
    ∃ u ∈ ({1,3,5,7,9,11} : Finset ℕ), denom j = 2*(postNum j + 1) + u ∧
      u * g j + 2 ≤ 12 * gapTime b n j ∧
      g j < 12 * gapTime b n j ∧ ((g j).Prime ∨ g j < 144)
```

- `height_wait` · line 39 · unverified · axioms unavailable

```lean
theorem height_wait {j p : ℕ} (hj : j ∈ events b n) (hp : 1 < p)
    (hd : p ∣ heightBefore j) : gapTime b n j ≤ p
```

- `half_thirds` · line 46 · unverified · axioms unavailable

```lean
theorem half_thirds {j u : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2*(postNum j+1)+u) (hu : 3 ∣ u)
    (he : u * g j + 2 ≤ 12 * gapTime b n j) :
    gapTime b n j ≤ 3 ∧ u * g j ≤ 34
```

- `half_direct` · line 54 · unverified · axioms unavailable

```lean
theorem half_direct {j : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2 * postNum j + 1) :
    2 * a j = X j + g j ∧ 2 * a (j+1) + g j = X j
```

### [`HalfCrosstest.lean`](lean/unverified/HalfCrosstest.lean)

**unverified (not standalone, imports `Crossing.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Crossing'

- `denom_mod_two` · line 5 · unverified · axioms unavailable

```lean
theorem denom_mod_two (i : ℕ) : denom i % 2 = 1
```

- `half_cross` · line 17 · unverified · axioms unavailable

```lean
theorem half_cross (hc : ¬(X n).Prime) : ∃ j, CrossesAt b n 1 2 j
```

- `half_cases` · line 24 · unverified · axioms unavailable

```lean
theorem half_cases {j : ℕ} (hj : CrossesAt b n 1 2 j) :
    denom j = 2 * postNum j + 1 ∨
    ∃ u ∈ ({1,3,5,7,9,11} : Finset ℕ), denom j = 2*(postNum j + 1) + u ∧
      u * g j + 2 ≤ 12 * gapTime b n j ∧
      g j < 12 * gapTime b n j ∧ ((g j).Prime ∨ g j < 144)
```

- `height_wait` · line 39 · unverified · axioms unavailable

```lean
theorem height_wait {j p : ℕ} (hj : j ∈ events b n) (hp : 1 < p)
    (hd : p ∣ heightBefore j) : gapTime b n j ≤ p
```

- `half_thirds` · line 46 · unverified · axioms unavailable

```lean
theorem half_thirds {j u : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2*(postNum j+1)+u) (hu : 3 ∣ u)
    (he : u * g j + 2 ≤ 12 * gapTime b n j) :
    gapTime b n j ≤ 3 ∧ u * g j ≤ 34
```

- `half_direct` · line 54 · unverified · axioms unavailable

```lean
theorem half_direct {j : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2 * postNum j + 1) :
    2 * a j = X j + g j ∧ 2 * a (j+1) + g j = X j
```

### [`Height.lean`](lean/unverified/Height.lean)

**unverified (not standalone, imports `Neighbor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Neighbor'

- `denom_clean` · line 5 · unverified · axioms unavailable

```lean
theorem denom_clean (i : ℕ) : (denom i).Coprime 10
```

- `height_clean` · line 8 · unverified · axioms unavailable

```lean
theorem height_clean (i : ℕ) : (heightAfter i).Coprime 10
```

- `height_before_clean` · line 12 · unverified · axioms unavailable

```lean
theorem height_before_clean (i : ℕ) : (heightBefore i).Coprime 10
```

- `pre_coprime` · line 16 · unverified · axioms unavailable

```lean
theorem pre_coprime {i s : ℕ} (hv : a i=s*g i) : (denom i).Coprime s
```

- `height_factor` · line 25 · unverified · axioms unavailable

```lean
theorem height_factor (i : ℕ) : Nat.gcd (denom i) (heightAfter i) = postFactor i
```

- `det_common` · line 30 · unverified · axioms unavailable

```lean
theorem det_common {u v d r a : ℕ} (he : u*a=v+d*r) (hr : r.Coprime u) :
    Nat.gcd d u = Nat.gcd v u
```

- `common_ten` · line 44 · unverified · axioms unavailable

```lean
theorem common_ten {a b m n : ℕ} (ha : a.Coprime 10)
    (he : a*m+10=b*n) : a.Coprime b
```

- `neighbor_product` · line 57 · unverified · axioms unavailable

```lean
theorem neighbor_product (hj : j ∈ events b n) :
    let i
```

- `neighbor_factors` · line 66 · unverified · axioms unavailable

```lean
theorem neighbor_factors (hj : j ∈ events b n) :
    let i
```

- `height_before_reduced` · line 79 · unverified · axioms unavailable

```lean
theorem height_before_reduced (hj : j ∈ events b n) :
    (denom j).Coprime (heightBefore j)
```

- `det_heights` · line 86 · unverified · axioms unavailable

```lean
theorem det_heights (hj : j ∈ events b n) :
    let i
```

### [`Heighttest.lean`](lean/unverified/Heighttest.lean)

**unverified (not standalone, imports `Neighbor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Neighbor'

- `denom_clean` · line 5 · unverified · axioms unavailable

```lean
theorem denom_clean (i : ℕ) : (denom i).Coprime 10
```

- `height_clean` · line 8 · unverified · axioms unavailable

```lean
theorem height_clean (i : ℕ) : (heightAfter i).Coprime 10
```

- `height_before_clean` · line 12 · unverified · axioms unavailable

```lean
theorem height_before_clean (i : ℕ) : (heightBefore i).Coprime 10
```

- `pre_coprime` · line 16 · unverified · axioms unavailable

```lean
theorem pre_coprime {i s : ℕ} (hv : a i=s*g i) : (denom i).Coprime s
```

- `height_factor` · line 25 · unverified · axioms unavailable

```lean
theorem height_factor (i : ℕ) : Nat.gcd (denom i) (heightAfter i) = postFactor i
```

- `det_common` · line 30 · unverified · axioms unavailable

```lean
theorem det_common {u v d r a : ℕ} (he : u*a=v+d*r) (hr : r.Coprime u) :
    Nat.gcd d u = Nat.gcd v u
```

- `common_ten` · line 44 · unverified · axioms unavailable

```lean
theorem common_ten {a b m n : ℕ} (ha : a.Coprime 10)
    (he : a*m+10=b*n) : a.Coprime b
```

- `neighbor_product` · line 57 · unverified · axioms unavailable

```lean
theorem neighbor_product (hj : j ∈ events b n) :
    let i
```

- `neighbor_factors` · line 66 · unverified · axioms unavailable

```lean
theorem neighbor_factors (hj : j ∈ events b n) :
    let i
```

- `height_before_reduced` · line 79 · unverified · axioms unavailable

```lean
theorem height_before_reduced (hj : j ∈ events b n) :
    (denom j).Coprime (heightBefore j)
```

- `det_heights` · line 86 · unverified · axioms unavailable

```lean
theorem det_heights (hj : j ∈ events b n) :
    let i
```

### [`HighRoot.lean`](lean/unverified/HighRoot.lean)

**unverified (not standalone, imports `SearchSound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchSound'

- `synchronized_all` · line 15 · unverified · axioms unavailable

```lean
theorem synchronized_all (f : TrioCycle b n p q r) : ∃ t, Synced b n t p q r
```

- `sync_dvd` · line 47 · unverified · axioms unavailable

```lean
theorem sync_dvd (hs : Synced b n t p q r) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+8*r) : g i ∣ i-t
```

- `advance_slot` · line 59 · unverified · axioms unavailable

```lean
theorem advance_slot (hu : b ≤ u) (hn : u < prevJump b n n) :
    ∃ i ∈ events b n, u < i ∧ i ≤ u+r ∧ C i=C (u+1) ∧
      ∀ a, a.Prime → a ∣ g i → a ∈ [p,q,r] ∧ i-u ≤ a ∧ 3 ≤ a
```

### [`HighRoottest.lean`](lean/unverified/HighRoottest.lean)

**unverified (not standalone, imports `SearchSound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchSound'

- `synchronized_all` · line 15 · unverified · axioms unavailable

```lean
theorem synchronized_all (f : TrioCycle b n p q r) : ∃ t, Synced b n t p q r
```

- `sync_dvd` · line 47 · unverified · axioms unavailable

```lean
theorem sync_dvd (hs : Synced b n t p q r) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+8*r) : g i ∣ i-t
```

- `advance_slot` · line 59 · unverified · axioms unavailable

```lean
theorem advance_slot (hu : b ≤ u) (hn : u < prevJump b n n) :
    ∃ i ∈ events b n, u < i ∧ i ≤ u+r ∧ C i=C (u+1) ∧
      ∀ a, a.Prime → a ∣ g i → a ∈ [p,q,r] ∧ i-u ≤ a ∧ 3 ≤ a
```

### [`Inside.lean`](lean/unverified/Inside.lean)

**unverified (not standalone, imports `EarlyCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCount'

- `Cycle.toInside` · line 10 · unverified · axioms unavailable

```lean
theorem Cycle.toInside (h : Cycle b n) : Inside b n
```

- `nested_events` · line 12 · unverified · axioms unavailable

```lean
theorem nested_events {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (hi : i ∈ events b n) :
    i ∈ events a z
```

- `nested_prev` · line 17 · unverified · axioms unavailable

```lean
theorem nested_prev {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (ht : b < t) :
    prevJump a z t ≤ prevJump b n t ∨ n < t
```

- `wait_minFac` · line 40 · unverified · axioms unavailable

```lean
theorem wait_minFac (hi : i ∈ events b n) : gapTime b n i ≤ (g i).minFac
```

- `shift_single` · line 46 · unverified · axioms unavailable

```lean
theorem shift_single (ht : b < t) (hn : t < n) : C t=C (t+1)+10*(g t-1)
```

- `shift_candidate` · line 50 · unverified · axioms unavailable

```lean
theorem shift_candidate (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) :
    C i=C j+10*drift i j
```

- `neighbors_coprime` · line 55 · unverified · axioms unavailable

```lean
theorem neighbors_coprime (hi : i ∈ events b n) (he : C (i+1)=C j) :
    (g j).Coprime (g i)
```

- `two_primes` · line 60 · unverified · axioms unavailable

```lean
theorem two_primes {S : Finset ℕ} (hs : S.card ≤ 2) : shortRuns b n (usesPrimes S) 7
```

- `full_record` · line 65 · unverified · axioms unavailable

```lean
theorem full_record (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Records u t l ∧ Word (C t) l
```

- `word_between` · line 70 · unverified · axioms unavailable

```lean
theorem word_between (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i
```

- `previous_candidate` · line 77 · unverified · axioms unavailable

```lean
theorem previous_candidate {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    (prevJump b n t = b ∨ prevJump b n t ∈ events b n) ∧
    C (prevJump b n t+1) = C t
```

- `Nearest.interval` · line 99 · unverified · axioms unavailable

```lean
theorem Nearest.interval (w : Nearest b n i j k) (h : Inside b n) :
    drift (i+1) k=g j-1
```

### [`Insidetest.lean`](lean/unverified/Insidetest.lean)

**unverified (not standalone, imports `EarlyCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCount'

- `Cycle.toInside` · line 10 · unverified · axioms unavailable

```lean
theorem Cycle.toInside (h : Cycle b n) : Inside b n
```

- `nested_events` · line 12 · unverified · axioms unavailable

```lean
theorem nested_events {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (hi : i ∈ events b n) :
    i ∈ events a z
```

- `nested_prev` · line 17 · unverified · axioms unavailable

```lean
theorem nested_prev {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (ht : b < t) :
    prevJump a z t ≤ prevJump b n t ∨ n < t
```

- `wait_minFac` · line 40 · unverified · axioms unavailable

```lean
theorem wait_minFac (hi : i ∈ events b n) : gapTime b n i ≤ (g i).minFac
```

- `shift_single` · line 46 · unverified · axioms unavailable

```lean
theorem shift_single (ht : b < t) (hn : t < n) : C t=C (t+1)+10*(g t-1)
```

- `shift_candidate` · line 50 · unverified · axioms unavailable

```lean
theorem shift_candidate (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) :
    C i=C j+10*drift i j
```

- `neighbors_coprime` · line 55 · unverified · axioms unavailable

```lean
theorem neighbors_coprime (hi : i ∈ events b n) (he : C (i+1)=C j) :
    (g j).Coprime (g i)
```

- `two_primes` · line 60 · unverified · axioms unavailable

```lean
theorem two_primes {S : Finset ℕ} (hs : S.card ≤ 2) : shortRuns b n (usesPrimes S) 7
```

- `full_record` · line 65 · unverified · axioms unavailable

```lean
theorem full_record (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Records u t l ∧ Word (C t) l
```

- `word_between` · line 70 · unverified · axioms unavailable

```lean
theorem word_between (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i
```

- `previous_candidate` · line 77 · unverified · axioms unavailable

```lean
theorem previous_candidate {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    (prevJump b n t = b ∨ prevJump b n t ∈ events b n) ∧
    C (prevJump b n t+1) = C t
```

- `Nearest.interval` · line 99 · unverified · axioms unavailable

```lean
theorem Nearest.interval (w : Nearest b n i j k) (h : Inside b n) :
    drift (i+1) k=g j-1
```

### [`Intervals.lean`](lean/unverified/Intervals.lean)

**unverified (not standalone, imports `Prune.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prune'

- `few.decomp` · line 7 · unverified · axioms unavailable

```lean
theorem few.decomp {r : ℕ} (hf : few r) (hd : ¬ r ∣ 1440747) :
    729 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r
```

- `few.small` · line 30 · unverified · axioms unavailable

```lean
theorem few.small {r : ℕ} (hf : few r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 11 ∧ q ∣ r
```

- `word_between` · line 40 · unverified · axioms unavailable

```lean
theorem word_between {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i
```

- `interval_short` · line 74 · unverified · axioms unavailable

```lean
theorem interval_short {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → g i ∣ 1440747) : J t < J u + 8
```

- `elapsed` · line 84 · unverified · axioms unavailable

```lean
theorem elapsed {i j d : ℕ} (hi : b < i) (hij : i ≤ j) (hj : j < n)
    (hgi : 1 < g i) (hgj : 1 < g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g t) :
    j + J i*d ≤ i + J j*d
```

- `first_out` · line 110 · unverified · axioms unavailable

```lean
theorem first_out {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 8 ≤ J t) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 ∧ J i < J u + 8
```

- `too_close` · line 125 · unverified · axioms unavailable

```lean
theorem too_close {a b c d r s t u : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < a+343) (hr : r ∣ g a) (hs : s ∣ g b) (ht : t ∣ g c) (hu : u ∣ g d)
    (hr' : r=729 ∨ r=343 ∨ r=1331) (hs' : s=729 ∨ s=343 ∨ s=1331)
    (ht' : t=729 ∨ t=343 ∨ t=1331) (hu' : u=729 ∨ u=343 ∨ u=1331) : False
```

- `short_few` · line 142 · unverified · axioms unavailable

```lean
theorem short_few {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → few (g i)) : J t < J u + 32
```

- `has_prime` · line 166 · unverified · axioms unavailable

```lean
theorem has_prime {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 32 ≤ J t) :
    ∃ i p, u ≤ i ∧ i < t ∧ 1 < g i ∧ 13 ≤ p ∧ Nat.Prime p ∧ p ∣ g i
```

### [`Intervalstest.lean`](lean/unverified/Intervalstest.lean)

**unverified (not standalone, imports `Prune.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prune'

- `few.decomp` · line 7 · unverified · axioms unavailable

```lean
theorem few.decomp {r : ℕ} (hf : few r) (hd : ¬ r ∣ 1440747) :
    729 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r
```

- `few.small` · line 30 · unverified · axioms unavailable

```lean
theorem few.small {r : ℕ} (hf : few r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 11 ∧ q ∣ r
```

- `word_between` · line 40 · unverified · axioms unavailable

```lean
theorem word_between {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i
```

- `interval_short` · line 74 · unverified · axioms unavailable

```lean
theorem interval_short {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → g i ∣ 1440747) : J t < J u + 8
```

- `elapsed` · line 84 · unverified · axioms unavailable

```lean
theorem elapsed {i j d : ℕ} (hi : b < i) (hij : i ≤ j) (hj : j < n)
    (hgi : 1 < g i) (hgj : 1 < g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g t) :
    j + J i*d ≤ i + J j*d
```

- `first_out` · line 110 · unverified · axioms unavailable

```lean
theorem first_out {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 8 ≤ J t) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 ∧ J i < J u + 8
```

- `too_close` · line 125 · unverified · axioms unavailable

```lean
theorem too_close {a b c d r s t u : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < a+343) (hr : r ∣ g a) (hs : s ∣ g b) (ht : t ∣ g c) (hu : u ∣ g d)
    (hr' : r=729 ∨ r=343 ∨ r=1331) (hs' : s=729 ∨ s=343 ∨ s=1331)
    (ht' : t=729 ∨ t=343 ∨ t=1331) (hu' : u=729 ∨ u=343 ∨ u=1331) : False
```

- `short_few` · line 142 · unverified · axioms unavailable

```lean
theorem short_few {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → few (g i)) : J t < J u + 32
```

- `has_prime` · line 166 · unverified · axioms unavailable

```lean
theorem has_prime {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 32 ≤ J t) :
    ∃ i p, u ≤ i ∧ i < t ∧ 1 < g i ∧ 13 ≤ p ∧ Nat.Prime p ∧ p ∣ g i
```

### [`Joint.lean`](lean/unverified/Joint.lean)

**unverified (not standalone, imports `FourPower.lean`, `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FourPower'

- `Cycle.prime_of_rate` · line 15 · unverified · axioms unavailable

```lean
theorem Cycle.prime_of_rate {b n : ℕ} (h : Cycle b n) (hf : RateCover b n) :
    (X n).Prime
```

- `restrictions_of_bad` · line 40 · unverified · axioms unavailable

```lean
theorem restrictions_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬ (X n).Prime) :
    ∃ b n, Restrictions b n ∧ ¬ (X n).Prime
```

- `of_restrictions` · line 51 · unverified · axioms unavailable

```lean
theorem of_restrictions (h : ∀ b n, Restrictions b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointFive.lean`](lean/unverified/JointFive.lean)

**unverified (not standalone, imports `CapLower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapLower'

- `constrained_obstruction` · line 27 · unverified · axioms unavailable

```lean
theorem constrained_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, ConstrainedCycle b n ∧ ¬swiftBound b n ∧ ¬softBound b n ∧
      ¬truncBound b n ∧ ¬(X n).Prime
```

- `of_swift` · line 38 · unverified · axioms unavailable

```lean
theorem of_swift (hf : ∀ b n, ConstrainedCycle b n →
    swiftBound b n ∨ softBound b n ∨ truncBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_constrained` · line 46 · unverified · axioms unavailable

```lean
theorem of_constrained (hf : ∀ b n, ConstrainedCycle b n → ¬swiftBound b n →
    ¬softBound b n → ¬truncBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointFivetest.lean`](lean/unverified/JointFivetest.lean)

**unverified (not standalone, imports `CapLower.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CapLower'

- `constrained_obstruction` · line 27 · unverified · axioms unavailable

```lean
theorem constrained_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, ConstrainedCycle b n ∧ ¬swiftBound b n ∧ ¬softBound b n ∧
      ¬truncBound b n ∧ ¬(X n).Prime
```

- `of_swift` · line 38 · unverified · axioms unavailable

```lean
theorem of_swift (hf : ∀ b n, ConstrainedCycle b n →
    swiftBound b n ∨ softBound b n ∨ truncBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_constrained` · line 46 · unverified · axioms unavailable

```lean
theorem of_constrained (hf : ∀ b n, ConstrainedCycle b n → ¬swiftBound b n →
    ¬softBound b n → ¬truncBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointFour.lean`](lean/unverified/JointFour.lean)

**unverified (not standalone, imports `RateReturn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateReturn'

- `tight_obstruction` · line 25 · unverified · axioms unavailable

```lean
theorem tight_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, TightCycle b n ∧ ¬strongBound b n ∧ ¬softBound b n ∧ ¬(X n).Prime
```

- `of_strong` · line 34 · unverified · axioms unavailable

```lean
theorem of_strong (hf : ∀ b n, TightCycle b n → strongBound b n ∨ softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_tight` · line 41 · unverified · axioms unavailable

```lean
theorem of_tight (hf : ∀ b n, TightCycle b n → ¬strongBound b n → ¬softBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointFourtest.lean`](lean/unverified/JointFourtest.lean)

**unverified (not standalone, imports `RateReturn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateReturn'

- `tight_obstruction` · line 25 · unverified · axioms unavailable

```lean
theorem tight_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, TightCycle b n ∧ ¬strongBound b n ∧ ¬softBound b n ∧ ¬(X n).Prime
```

- `of_strong` · line 34 · unverified · axioms unavailable

```lean
theorem of_strong (hf : ∀ b n, TightCycle b n → strongBound b n ∨ softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_tight` · line 41 · unverified · axioms unavailable

```lean
theorem of_tight (hf : ∀ b n, TightCycle b n → ¬strongBound b n → ¬softBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointSix.lean`](lean/unverified/JointSix.lean)

**unverified (not standalone, imports `CrossProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CrossProduct'

- `restricted_failure` · line 28 · unverified · axioms unavailable

```lean
theorem restricted_failure (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, RestrictedFailure b n ∧ ¬smallProduct b n ∧ ¬cheapNines b n ∧ ¬(X n).Prime
```

- `of_restricted` · line 37 · unverified · axioms unavailable

```lean
theorem of_restricted (hf : ∀ b n, RestrictedFailure b n → ¬smallProduct b n →
    ¬cheapNines b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_cut_products` · line 45 · unverified · axioms unavailable

```lean
theorem of_cut_products (hf : ∀ b n, ConstrainedCycle b n → smallProduct b n ∨
    cheapNines b n ∨ ∃ E, CutCover b n E (panel b (swiftCut b)) ∧ panelTest b n E) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointSixtest.lean`](lean/unverified/JointSixtest.lean)

**unverified (not standalone, imports `CrossProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CrossProduct'

- `restricted_failure` · line 28 · unverified · axioms unavailable

```lean
theorem restricted_failure (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, RestrictedFailure b n ∧ ¬smallProduct b n ∧ ¬cheapNines b n ∧ ¬(X n).Prime
```

- `of_restricted` · line 37 · unverified · axioms unavailable

```lean
theorem of_restricted (hf : ∀ b n, RestrictedFailure b n → ¬smallProduct b n →
    ¬cheapNines b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_cut_products` · line 45 · unverified · axioms unavailable

```lean
theorem of_cut_products (hf : ∀ b n, ConstrainedCycle b n → smallProduct b n ∨
    cheapNines b n ∨ ∃ E, CutCover b n E (panel b (swiftCut b)) ∧ panelTest b n E) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointThree.lean`](lean/unverified/JointThree.lean)

**unverified (not standalone, imports `Return.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Return'

- `many_near` · line 7 · unverified · axioms unavailable

```lean
theorem many_near {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (nearlyMax b n).card
```

- `million_near` · line 24 · unverified · axioms unavailable

```lean
theorem million_near (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (nearlyMax b n).card
```

- `narrow_cycle` · line 62 · unverified · axioms unavailable

```lean
theorem narrow_cycle {b n : ℕ} (hr : Restrictions b n) (hc : ¬(X n).Prime) :
    NarrowCycle b n
```

- `narrow_of_bad` · line 72 · unverified · axioms unavailable

```lean
theorem narrow_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, NarrowCycle b n ∧ ¬adjustedBound b n ∧ ¬(X n).Prime
```

- `of_narrow_adjusted` · line 77 · unverified · axioms unavailable

```lean
theorem of_narrow_adjusted (hf : ∀ b n, NarrowCycle b n → adjustedBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

- `of_narrow` · line 84 · unverified · axioms unavailable

```lean
theorem of_narrow (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JointThreetest.lean`](lean/unverified/JointThreetest.lean)

**unverified (not standalone, imports `Return.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Return'

- `many_near` · line 7 · unverified · axioms unavailable

```lean
theorem many_near {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (nearlyMax b n).card
```

- `million_near` · line 24 · unverified · axioms unavailable

```lean
theorem million_near (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (nearlyMax b n).card
```

- `narrow_cycle` · line 62 · unverified · axioms unavailable

```lean
theorem narrow_cycle {b n : ℕ} (hr : Restrictions b n) (hc : ¬(X n).Prime) :
    NarrowCycle b n
```

### [`Jointtest.lean`](lean/unverified/Jointtest.lean)

**unverified (not standalone, imports `FourPower.lean`, `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FourPower'

- `Cycle.prime_of_rate` · line 15 · unverified · axioms unavailable

```lean
theorem Cycle.prime_of_rate {b n : ℕ} (h : Cycle b n) (hf : RateCover b n) :
    (X n).Prime
```

- `restrictions_of_bad` · line 40 · unverified · axioms unavailable

```lean
theorem restrictions_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬ (X n).Prime) :
    ∃ b n, Restrictions b n ∧ ¬ (X n).Prime
```

- `of_restrictions` · line 51 · unverified · axioms unavailable

```lean
theorem of_restrictions (h : ∀ b n, Restrictions b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime
```

### [`JumpLimit.lean`](lean/unverified/JumpLimit.lean)

**unverified (not standalone, imports `DualFeed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DualFeed'

- `jumps533` · line 10 · unverified · axioms unavailable

```lean
theorem jumps533 (hc : ¬(X n).Prime) : 533 ≤ K b n
```

### [`JumpLimittest.lean`](lean/unverified/JumpLimittest.lean)

**unverified (not standalone, imports `DualFeed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DualFeed'

- `jumps533` · line 10 · unverified · axioms unavailable

```lean
theorem jumps533 (hc : ¬(X n).Prime) : 533 ≤ K b n
```

### [`Labels4.lean`](lean/unverified/Labels4.lean)

**unverified (not standalone, imports `RankSpace.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankSpace'

- `eligible_scaled` · line 7 · unverified · axioms unavailable

```lean
theorem eligible_scaled {x : ℕ} (hi : i ∈ E) (hx : 46 ≤ x)
    (he : (X b:ℚ)*scale (x+1) ≤ (g i:ℚ)) : Fine.eligible E b x i
```

- `low_label` · line 17 · unverified · axioms unavailable

```lean
theorem low_label (h : Cycle b n) (w : Sparse E b n N) (hi : i ∈ bucket E (b+1) n) :
    (g i:ℚ) ≤ X b * scale 46
```

- `label_exists` · line 37 · unverified · axioms unavailable

```lean
theorem label_exists {H : ℕ} (hi : i ∈ E) (hl : (g i:ℚ) ≤ X b * scale 46)
    (hh : 46 ≤ H) (hv : (X b:ℚ)*scale (H+1) ≤ g i) :
    ∃ x, 46 ≤ x ∧ x ≤ H ∧ Fine.eligible E b x i ∧ (g i:ℚ) ≤ X b * scale x
```

- `large_sum` · line 51 · unverified · axioms unavailable

```lean
theorem large_sum (h : Cycle b n) (w : Sparse E b n N) :
    100 * (∑ i ∈ bucket E (b+1) n with substantial b N i, g i) < 98 * X b
```

### [`Labels4test.lean`](lean/unverified/Labels4test.lean)

**unverified (not standalone, imports `RankSpace.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankSpace'

4 declarations are in [`Labels4test.lean`](lean/unverified/Labels4test.lean).

### [`LargePrime.lean`](lean/unverified/LargePrime.lean)

**unverified (not standalone, imports `WeightedCore.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WeightedCore'

5 declarations are in [`LargePrime.lean`](lean/unverified/LargePrime.lean).

### [`LargePrimetest.lean`](lean/unverified/LargePrimetest.lean)

**unverified (not standalone, imports `WeightedCore.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WeightedCore'

5 declarations are in [`LargePrimetest.lean`](lean/unverified/LargePrimetest.lean).

### [`Layers4.lean`](lean/unverified/Layers4.lean)

**unverified (not standalone, imports `Giant4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Giant4'

6 declarations are in [`Layers4.lean`](lean/unverified/Layers4.lean).

### [`Layers4test.lean`](lean/unverified/Layers4test.lean)

**unverified (not standalone, imports `Giant4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Giant4'

6 declarations are in [`Layers4test.lean`](lean/unverified/Layers4test.lean).

### [`Letters.lean`](lean/unverified/Letters.lean)

**unverified (not standalone, imports `Words.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Words'

16 declarations are in [`Letters.lean`](lean/unverified/Letters.lean).

### [`Letterstest.lean`](lean/unverified/Letterstest.lean)

**unverified (not standalone, imports `Words.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Words'

16 declarations are in [`Letterstest.lean`](lean/unverified/Letterstest.lean).

### [`Levels.lean`](lean/unverified/Levels.lean)

**unverified (not standalone, imports `Ratio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ratio'

5 declarations are in [`Levels.lean`](lean/unverified/Levels.lean).

### [`Levelstest.lean`](lean/unverified/Levelstest.lean)

**unverified (not standalone, imports `Ratio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ratio'

5 declarations are in [`Levelstest.lean`](lean/unverified/Levelstest.lean).

### [`Lift.lean`](lean/unverified/Lift.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

11 declarations are in [`Lift.lean`](lean/unverified/Lift.lean).

### [`Lifttest.lean`](lean/unverified/Lifttest.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

11 declarations are in [`Lifttest.lean`](lean/unverified/Lifttest.lean).

### [`LightMod.lean`](lean/unverified/LightMod.lean)

**unverified (not standalone, imports `SevenSizes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenSizes'

5 declarations are in [`LightMod.lean`](lean/unverified/LightMod.lean).

### [`LightModtest.lean`](lean/unverified/LightModtest.lean)

**unverified (not standalone, imports `SevenSizes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SevenSizes'

5 declarations are in [`LightModtest.lean`](lean/unverified/LightModtest.lean).

### [`Link.lean`](lean/unverified/Link.lean)

**unverified (not standalone, imports `Rare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rare'

4 declarations are in [`Link.lean`](lean/unverified/Link.lean).

### [`LinkAudit.lean`](lean/unverified/LinkAudit.lean)

**unverified (not standalone, imports `Link.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Link'

No named theorems or lemmas found.

### [`Linktest.lean`](lean/unverified/Linktest.lean)

**unverified (not standalone, imports `Rare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rare'

3 declarations are in [`Linktest.lean`](lean/unverified/Linktest.lean).

### [`Local.lean`](lean/unverified/Local.lean)

**unverified (not standalone, imports `Inside.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Inside'

142 declarations are in [`Local.lean`](lean/unverified/Local.lean).

### [`LocalChecks.lean`](lean/unverified/LocalChecks.lean)

**unverified (not standalone, imports `Local.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local'

10 declarations are in [`LocalChecks.lean`](lean/unverified/LocalChecks.lean).

### [`LocalExpense.lean`](lean/unverified/LocalExpense.lean)

**unverified (not standalone, imports `SmallWindow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallWindow'

4 declarations are in [`LocalExpense.lean`](lean/unverified/LocalExpense.lean).

### [`LocalExpensetest.lean`](lean/unverified/LocalExpensetest.lean)

**unverified (not standalone, imports `SmallWindow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallWindow'

4 declarations are in [`LocalExpensetest.lean`](lean/unverified/LocalExpensetest.lean).

### [`LocalPack.lean`](lean/unverified/LocalPack.lean)

**unverified (not standalone, imports `PackMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PackMany'

5 declarations are in [`LocalPack.lean`](lean/unverified/LocalPack.lean).

### [`LocalPacktest.lean`](lean/unverified/LocalPacktest.lean)

**unverified (not standalone, imports `PackMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PackMany'

5 declarations are in [`LocalPacktest.lean`](lean/unverified/LocalPacktest.lean).

### [`LocalProof.lean`](lean/unverified/LocalProof.lean)

**unverified (not standalone, imports `LocalShort.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalShort'

10 declarations are in [`LocalProof.lean`](lean/unverified/LocalProof.lean).

### [`LocalShort.lean`](lean/unverified/LocalShort.lean)

**unverified (not standalone, imports `Inside.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Inside'

143 declarations are in [`LocalShort.lean`](lean/unverified/LocalShort.lean).

### [`LocalSize.lean`](lean/unverified/LocalSize.lean)

**unverified (not standalone, imports `Local.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local'

5 declarations are in [`LocalSize.lean`](lean/unverified/LocalSize.lean).

### [`LocalSizetest.lean`](lean/unverified/LocalSizetest.lean)

**unverified (not standalone, imports `Local.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local'

5 declarations are in [`LocalSizetest.lean`](lean/unverified/LocalSizetest.lean).

### [`Loose.lean`](lean/unverified/Loose.lean)

**unverified (not standalone, imports `GapMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapMass'

5 declarations are in [`Loose.lean`](lean/unverified/Loose.lean).

### [`Loosetest.lean`](lean/unverified/Loosetest.lean)

**unverified (not standalone, imports `GapMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapMass'

5 declarations are in [`Loosetest.lean`](lean/unverified/Loosetest.lean).

### [`LossCases.lean`](lean/unverified/LossCases.lean)

**unverified (not standalone, imports `LossStart.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossStart'

2 declarations are in [`LossCases.lean`](lean/unverified/LossCases.lean).

### [`LossCasestest.lean`](lean/unverified/LossCasestest.lean)

**unverified (not standalone, imports `LossStart.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossStart'

2 declarations are in [`LossCasestest.lean`](lean/unverified/LossCasestest.lean).

### [`LossLink.lean`](lean/unverified/LossLink.lean)

**unverified (not standalone, imports `LossCases.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossCases'

6 declarations are in [`LossLink.lean`](lean/unverified/LossLink.lean).

### [`LossLinktest.lean`](lean/unverified/LossLinktest.lean)

**unverified (not standalone, imports `LossCases.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossCases'

6 declarations are in [`LossLinktest.lean`](lean/unverified/LossLinktest.lean).

### [`LossStart.lean`](lean/unverified/LossStart.lean)

**unverified (not standalone, imports `RateOne.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateOne'

3 declarations are in [`LossStart.lean`](lean/unverified/LossStart.lean).

### [`LossStarttest.lean`](lean/unverified/LossStarttest.lean)

**unverified (not standalone, imports `RateOne.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateOne'

3 declarations are in [`LossStarttest.lean`](lean/unverified/LossStarttest.lean).

### [`LossTurn.lean`](lean/unverified/LossTurn.lean)

**unverified (not standalone, imports `LossLink.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossLink'

5 declarations are in [`LossTurn.lean`](lean/unverified/LossTurn.lean).

### [`LossTurntest.lean`](lean/unverified/LossTurntest.lean)

**unverified (not standalone, imports `LossLink.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossLink'

5 declarations are in [`LossTurntest.lean`](lean/unverified/LossTurntest.lean).

### [`Mirror.lean`](lean/unverified/Mirror.lean)

**unverified (not standalone, imports `HalfCross.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HalfCross'

8 declarations are in [`Mirror.lean`](lean/unverified/Mirror.lean).

### [`Mirrortest.lean`](lean/unverified/Mirrortest.lean)

**unverified (not standalone, imports `HalfCross.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HalfCross'

8 declarations are in [`Mirrortest.lean`](lean/unverified/Mirrortest.lean).

### [`MorePrune.lean`](lean/unverified/MorePrune.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

1 declarations are in [`MorePrune.lean`](lean/unverified/MorePrune.lean).

### [`NarrowRatio.lean`](lean/unverified/NarrowRatio.lean)

**unverified (not standalone, imports `SoloInterval.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoloInterval'

4 declarations are in [`NarrowRatio.lean`](lean/unverified/NarrowRatio.lean).

### [`NarrowRatiotest.lean`](lean/unverified/NarrowRatiotest.lean)

**unverified (not standalone, imports `SoloInterval.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoloInterval'

4 declarations are in [`NarrowRatiotest.lean`](lean/unverified/NarrowRatiotest.lean).

### [`Neighbor.lean`](lean/unverified/Neighbor.lean)

**unverified (not standalone, imports `Coordinates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Coordinates'

5 declarations are in [`Neighbor.lean`](lean/unverified/Neighbor.lean).

### [`Neighbortest.lean`](lean/unverified/Neighbortest.lean)

**unverified (not standalone, imports `Coordinates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Coordinates'

5 declarations are in [`Neighbortest.lean`](lean/unverified/Neighbortest.lean).

### [`NineArithmetic.lean`](lean/unverified/NineArithmetic.lean)

**unverified (not standalone, imports `PaidExpense.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PaidExpense'

5 declarations are in [`NineArithmetic.lean`](lean/unverified/NineArithmetic.lean).

### [`NineArithmetictest.lean`](lean/unverified/NineArithmetictest.lean)

**unverified (not standalone, imports `PaidExpense.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PaidExpense'

5 declarations are in [`NineArithmetictest.lean`](lean/unverified/NineArithmetictest.lean).

### [`NineCuts.lean`](lean/unverified/NineCuts.lean)

**unverified (not standalone, imports `OverlapProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OverlapProduct'

2 declarations are in [`NineCuts.lean`](lean/unverified/NineCuts.lean).

### [`NineCutstest.lean`](lean/unverified/NineCutstest.lean)

**unverified (not standalone, imports `OverlapProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OverlapProduct'

2 declarations are in [`NineCutstest.lean`](lean/unverified/NineCutstest.lean).

### [`NineLCM.lean`](lean/unverified/NineLCM.lean)

**unverified (not standalone, imports `NineRoot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineRoot'

3 declarations are in [`NineLCM.lean`](lean/unverified/NineLCM.lean).

### [`NineLCMtest.lean`](lean/unverified/NineLCMtest.lean)

**unverified (not standalone, imports `NineRoot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineRoot'

3 declarations are in [`NineLCMtest.lean`](lean/unverified/NineLCMtest.lean).

### [`NineMissed.lean`](lean/unverified/NineMissed.lean)

**unverified (not standalone, imports `NineArithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineArithmetic'

6 declarations are in [`NineMissed.lean`](lean/unverified/NineMissed.lean).

### [`NineMissedtest.lean`](lean/unverified/NineMissedtest.lean)

**unverified (not standalone, imports `NineArithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineArithmetic'

6 declarations are in [`NineMissedtest.lean`](lean/unverified/NineMissedtest.lean).

### [`NineProduct.lean`](lean/unverified/NineProduct.lean)

**unverified (not standalone, imports `NineCuts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineCuts'

4 declarations are in [`NineProduct.lean`](lean/unverified/NineProduct.lean).

### [`NineProducttest.lean`](lean/unverified/NineProducttest.lean)

**unverified (not standalone, imports `NineCuts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineCuts'

4 declarations are in [`NineProducttest.lean`](lean/unverified/NineProducttest.lean).

### [`NineRoot.lean`](lean/unverified/NineRoot.lean)

**unverified (not standalone, imports `NineProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineProduct'

2 declarations are in [`NineRoot.lean`](lean/unverified/NineRoot.lean).

### [`NineRoottest.lean`](lean/unverified/NineRoottest.lean)

**unverified (not standalone, imports `NineProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineProduct'

2 declarations are in [`NineRoottest.lean`](lean/unverified/NineRoottest.lean).

### [`NineScale.lean`](lean/unverified/NineScale.lean)

**unverified (not standalone, imports `NineLCM.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineLCM'

2 declarations are in [`NineScale.lean`](lean/unverified/NineScale.lean).

### [`NineScaletest.lean`](lean/unverified/NineScaletest.lean)

**unverified (not standalone, imports `NineLCM.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineLCM'

2 declarations are in [`NineScaletest.lean`](lean/unverified/NineScaletest.lean).

### [`NoTrio.lean`](lean/unverified/NoTrio.lean)

**unverified (not standalone, imports `CheckPaths.lean`, `PassLimits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PassLimits'

3 declarations are in [`NoTrio.lean`](lean/unverified/NoTrio.lean).

### [`Omit4.lean`](lean/unverified/Omit4.lean)

**unverified (not standalone, imports `SingleDigit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SingleDigit'

3 declarations are in [`Omit4.lean`](lean/unverified/Omit4.lean).

### [`Omit4test.lean`](lean/unverified/Omit4test.lean)

**unverified (not standalone, imports `SingleDigit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SingleDigit'

3 declarations are in [`Omit4test.lean`](lean/unverified/Omit4test.lean).

### [`OmitPrime.lean`](lean/unverified/OmitPrime.lean)

**unverified (not standalone, imports `SmallBarrier.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallBarrier'

5 declarations are in [`OmitPrime.lean`](lean/unverified/OmitPrime.lean).

### [`OmitPrimetest.lean`](lean/unverified/OmitPrimetest.lean)

**unverified (not standalone, imports `SmallBarrier.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallBarrier'

5 declarations are in [`OmitPrimetest.lean`](lean/unverified/OmitPrimetest.lean).

### [`OneThird.lean`](lean/unverified/OneThird.lean)

**unverified (not standalone, imports `SizeCeiling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SizeCeiling'

3 declarations are in [`OneThird.lean`](lean/unverified/OneThird.lean).

### [`OneThirdtest.lean`](lean/unverified/OneThirdtest.lean)

**unverified (not standalone, imports `SizeCeiling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SizeCeiling'

3 declarations are in [`OneThirdtest.lean`](lean/unverified/OneThirdtest.lean).

### [`OuterBounds.lean`](lean/unverified/OuterBounds.lean)

**unverified (not standalone, imports `OuterTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterTime'

3 declarations are in [`OuterBounds.lean`](lean/unverified/OuterBounds.lean).

### [`OuterBoundstest.lean`](lean/unverified/OuterBoundstest.lean)

**unverified (not standalone, imports `OuterTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterTime'

3 declarations are in [`OuterBoundstest.lean`](lean/unverified/OuterBoundstest.lean).

### [`OuterDigits.lean`](lean/unverified/OuterDigits.lean)

**unverified (not standalone, imports `NineMissed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineMissed'

3 declarations are in [`OuterDigits.lean`](lean/unverified/OuterDigits.lean).

### [`OuterDigitstest.lean`](lean/unverified/OuterDigitstest.lean)

**unverified (not standalone, imports `NineMissed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NineMissed'

3 declarations are in [`OuterDigitstest.lean`](lean/unverified/OuterDigitstest.lean).

### [`OuterDrop.lean`](lean/unverified/OuterDrop.lean)

**unverified (not standalone, imports `OuterOmit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterOmit'

2 declarations are in [`OuterDrop.lean`](lean/unverified/OuterDrop.lean).

### [`OuterDroptest.lean`](lean/unverified/OuterDroptest.lean)

**unverified (not standalone, imports `OuterOmit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterOmit'

2 declarations are in [`OuterDroptest.lean`](lean/unverified/OuterDroptest.lean).

### [`OuterGrowth.lean`](lean/unverified/OuterGrowth.lean)

**unverified (not standalone, imports `OuterDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterDrop'

4 declarations are in [`OuterGrowth.lean`](lean/unverified/OuterGrowth.lean).

### [`OuterGrowthtest.lean`](lean/unverified/OuterGrowthtest.lean)

**unverified (not standalone, imports `OuterDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterDrop'

4 declarations are in [`OuterGrowthtest.lean`](lean/unverified/OuterGrowthtest.lean).

### [`OuterOmit.lean`](lean/unverified/OuterOmit.lean)

**unverified (not standalone, imports `OuterDigits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterDigits'

3 declarations are in [`OuterOmit.lean`](lean/unverified/OuterOmit.lean).

### [`OuterOmittest.lean`](lean/unverified/OuterOmittest.lean)

**unverified (not standalone, imports `OuterDigits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterDigits'

3 declarations are in [`OuterOmittest.lean`](lean/unverified/OuterOmittest.lean).

### [`OuterTime.lean`](lean/unverified/OuterTime.lean)

**unverified (not standalone, imports `OuterGrowth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterGrowth'

4 declarations are in [`OuterTime.lean`](lean/unverified/OuterTime.lean).

### [`OuterTimetest.lean`](lean/unverified/OuterTimetest.lean)

**unverified (not standalone, imports `OuterGrowth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OuterGrowth'

4 declarations are in [`OuterTimetest.lean`](lean/unverified/OuterTimetest.lean).

### [`OverlapProduct.lean`](lean/unverified/OverlapProduct.lean)

**unverified (not standalone, imports `WeightPairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WeightPairs'

3 declarations are in [`OverlapProduct.lean`](lean/unverified/OverlapProduct.lean).

### [`OverlapProducttest.lean`](lean/unverified/OverlapProducttest.lean)

**unverified (not standalone, imports `WeightPairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WeightPairs'

3 declarations are in [`OverlapProducttest.lean`](lean/unverified/OverlapProducttest.lean).

### [`Pack.lean`](lean/unverified/Pack.lean)

**unverified (not standalone, imports `Volume.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Volume'

7 declarations are in [`Pack.lean`](lean/unverified/Pack.lean).

### [`PackLog.lean`](lean/unverified/PackLog.lean)

**unverified (not standalone, imports `ShortM.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortM'

4 declarations are in [`PackLog.lean`](lean/unverified/PackLog.lean).

### [`PackLogtest.lean`](lean/unverified/PackLogtest.lean)

**unverified (not standalone, imports `ShortM.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortM'

4 declarations are in [`PackLogtest.lean`](lean/unverified/PackLogtest.lean).

### [`PackMany.lean`](lean/unverified/PackMany.lean)

**unverified (not standalone, imports `FastTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastTest'

2 declarations are in [`PackMany.lean`](lean/unverified/PackMany.lean).

### [`PackQ.lean`](lean/unverified/PackQ.lean)

**unverified (not standalone, imports `Volume.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Volume'

No named theorems or lemmas found.

### [`PackQtest.lean`](lean/unverified/PackQtest.lean)

**unverified (not standalone, imports `Volume.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Volume'

No named theorems or lemmas found.

### [`Packtest.lean`](lean/unverified/Packtest.lean)

**unverified (not standalone, imports `Volume.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Volume'

7 declarations are in [`Packtest.lean`](lean/unverified/Packtest.lean).

### [`PaidExpense.lean`](lean/unverified/PaidExpense.lean)

**unverified (not standalone, imports `PayLarge.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PayLarge'

2 declarations are in [`PaidExpense.lean`](lean/unverified/PaidExpense.lean).

### [`PaidExpensetest.lean`](lean/unverified/PaidExpensetest.lean)

**unverified (not standalone, imports `PayLarge.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PayLarge'

2 declarations are in [`PaidExpensetest.lean`](lean/unverified/PaidExpensetest.lean).

### [`Pair4.lean`](lean/unverified/Pair4.lean)

**unverified (not standalone, imports `Seven4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Seven4'

4 declarations are in [`Pair4.lean`](lean/unverified/Pair4.lean).

### [`Pair4test.lean`](lean/unverified/Pair4test.lean)

**unverified (not standalone, imports `Seven4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Seven4'

4 declarations are in [`Pair4test.lean`](lean/unverified/Pair4test.lean).

### [`PairAnchor.lean`](lean/unverified/PairAnchor.lean)

**unverified (not standalone, imports `PowerSlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSlots'

7 declarations are in [`PairAnchor.lean`](lean/unverified/PairAnchor.lean).

### [`PairAnchortest.lean`](lean/unverified/PairAnchortest.lean)

**unverified (not standalone, imports `PowerSlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSlots'

7 declarations are in [`PairAnchortest.lean`](lean/unverified/PairAnchortest.lean).

### [`PairSum.lean`](lean/unverified/PairSum.lean)

**unverified (not standalone, imports `PackLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PackLog'

6 declarations are in [`PairSum.lean`](lean/unverified/PairSum.lean).

### [`PairSumtest.lean`](lean/unverified/PairSumtest.lean)

**unverified (not standalone, imports `PackLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PackLog'

6 declarations are in [`PairSumtest.lean`](lean/unverified/PairSumtest.lean).

### [`Pairs.lean`](lean/unverified/Pairs.lean)

**unverified (not standalone, imports `Width.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Width'

15 declarations are in [`Pairs.lean`](lean/unverified/Pairs.lean).

### [`Pairstest.lean`](lean/unverified/Pairstest.lean)

**unverified (not standalone, imports `Width.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Width'

15 declarations are in [`Pairstest.lean`](lean/unverified/Pairstest.lean).

### [`PassLimits.lean`](lean/unverified/PassLimits.lean)

**unverified (not standalone, imports `RealRoute.lean`, `SmallPool.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallPool'

2 declarations are in [`PassLimits.lean`](lean/unverified/PassLimits.lean).

### [`PassLimitstest.lean`](lean/unverified/PassLimitstest.lean)

**unverified (not standalone, imports `RealRoute.lean`, `SmallPool.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallPool'

2 declarations are in [`PassLimitstest.lean`](lean/unverified/PassLimitstest.lean).

### [`Passage.lean`](lean/unverified/Passage.lean)

**unverified (not standalone, imports `FirstAbove.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstAbove'

10 declarations are in [`Passage.lean`](lean/unverified/Passage.lean).

### [`PassageBound.lean`](lean/unverified/PassageBound.lean)

**unverified (not standalone, imports `ThirdOrder.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThirdOrder'

5 declarations are in [`PassageBound.lean`](lean/unverified/PassageBound.lean).

### [`PassageBoundtest.lean`](lean/unverified/PassageBoundtest.lean)

**unverified (not standalone, imports `ThirdOrder.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThirdOrder'

5 declarations are in [`PassageBoundtest.lean`](lean/unverified/PassageBoundtest.lean).

### [`PassageCube.lean`](lean/unverified/PassageCube.lean)

**unverified (not standalone, imports `PassageBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PassageBound'

3 declarations are in [`PassageCube.lean`](lean/unverified/PassageCube.lean).

### [`PassageCubetest.lean`](lean/unverified/PassageCubetest.lean)

**unverified (not standalone, imports `PassageBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PassageBound'

3 declarations are in [`PassageCubetest.lean`](lean/unverified/PassageCubetest.lean).

### [`Passagetest.lean`](lean/unverified/Passagetest.lean)

**unverified (not standalone, imports `FirstAbove.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstAbove'

10 declarations are in [`Passagetest.lean`](lean/unverified/Passagetest.lean).

### [`Pattern.lean`](lean/unverified/Pattern.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

7 declarations are in [`Pattern.lean`](lean/unverified/Pattern.lean).

### [`Patterntest.lean`](lean/unverified/Patterntest.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

7 declarations are in [`Patterntest.lean`](lean/unverified/Patterntest.lean).

### [`PayLarge.lean`](lean/unverified/PayLarge.lean)

**unverified (not standalone, imports `PayNext.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PayNext'

3 declarations are in [`PayLarge.lean`](lean/unverified/PayLarge.lean).

### [`PayLargetest.lean`](lean/unverified/PayLargetest.lean)

**unverified (not standalone, imports `PayNext.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PayNext'

3 declarations are in [`PayLargetest.lean`](lean/unverified/PayLargetest.lean).

### [`PayNext.lean`](lean/unverified/PayNext.lean)

**unverified (not standalone, imports `WindowBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WindowBound'

6 declarations are in [`PayNext.lean`](lean/unverified/PayNext.lean).

### [`PayNexttest.lean`](lean/unverified/PayNexttest.lean)

**unverified (not standalone, imports `WindowBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WindowBound'

6 declarations are in [`PayNexttest.lean`](lean/unverified/PayNexttest.lean).

### [`PeakGap.lean`](lean/unverified/PeakGap.lean)

**unverified (not standalone, imports `EdgeBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeBound'

5 declarations are in [`PeakGap.lean`](lean/unverified/PeakGap.lean).

### [`PeakGaptest.lean`](lean/unverified/PeakGaptest.lean)

**unverified (not standalone, imports `EdgeBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EdgeBound'

5 declarations are in [`PeakGaptest.lean`](lean/unverified/PeakGaptest.lean).

### [`PeakLength.lean`](lean/unverified/PeakLength.lean)

**unverified (not standalone, imports `PeakShape.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakShape'

3 declarations are in [`PeakLength.lean`](lean/unverified/PeakLength.lean).

### [`PeakLengthtest.lean`](lean/unverified/PeakLengthtest.lean)

**unverified (not standalone, imports `PeakShape.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakShape'

3 declarations are in [`PeakLengthtest.lean`](lean/unverified/PeakLengthtest.lean).

### [`PeakShape.lean`](lean/unverified/PeakShape.lean)

**unverified (not standalone, imports `PeakGap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakGap'

5 declarations are in [`PeakShape.lean`](lean/unverified/PeakShape.lean).

### [`PeakShapetest.lean`](lean/unverified/PeakShapetest.lean)

**unverified (not standalone, imports `PeakGap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PeakGap'

5 declarations are in [`PeakShapetest.lean`](lean/unverified/PeakShapetest.lean).

### [`PeakTime.lean`](lean/unverified/PeakTime.lean)

**unverified (not standalone, imports `SumWait.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SumWait'

3 declarations are in [`PeakTime.lean`](lean/unverified/PeakTime.lean).

### [`PeakTimetest.lean`](lean/unverified/PeakTimetest.lean)

**unverified (not standalone, imports `SumWait.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SumWait'

3 declarations are in [`PeakTimetest.lean`](lean/unverified/PeakTimetest.lean).

### [`Peel.lean`](lean/unverified/Peel.lean)

**unverified (not standalone, imports `PairSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PairSum'

4 declarations are in [`Peel.lean`](lean/unverified/Peel.lean).

### [`Peeltest.lean`](lean/unverified/Peeltest.lean)

**unverified (not standalone, imports `PairSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PairSum'

4 declarations are in [`Peeltest.lean`](lean/unverified/Peeltest.lean).

### [`PegSlot.lean`](lean/unverified/PegSlot.lean)

**unverified (not standalone, imports `Shade.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Shade'

2 declarations are in [`PegSlot.lean`](lean/unverified/PegSlot.lean).

### [`PegSlottest.lean`](lean/unverified/PegSlottest.lean)

**unverified (not standalone, imports `Shade.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Shade'

2 declarations are in [`PegSlottest.lean`](lean/unverified/PegSlottest.lean).

### [`Penalty.lean`](lean/unverified/Penalty.lean)

**unverified (not standalone, imports `LargePrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LargePrime'

5 declarations are in [`Penalty.lean`](lean/unverified/Penalty.lean).

### [`Penaltytest.lean`](lean/unverified/Penaltytest.lean)

**unverified (not standalone, imports `LargePrime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LargePrime'

5 declarations are in [`Penaltytest.lean`](lean/unverified/Penaltytest.lean).

### [`Pivot.lean`](lean/unverified/Pivot.lean)

**unverified (not standalone, imports `Area.lean`, `Clip.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Clip'

6 declarations are in [`Pivot.lean`](lean/unverified/Pivot.lean).

### [`Pivottest.lean`](lean/unverified/Pivottest.lean)

**unverified (not standalone, imports `Area.lean`, `Clip.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Clip'

6 declarations are in [`Pivottest.lean`](lean/unverified/Pivottest.lean).

### [`PlateauCap.lean`](lean/unverified/PlateauCap.lean)

**unverified (not standalone, imports `OneThird.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OneThird'

7 declarations are in [`PlateauCap.lean`](lean/unverified/PlateauCap.lean).

### [`PlateauCaptest.lean`](lean/unverified/PlateauCaptest.lean)

**unverified (not standalone, imports `OneThird.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'OneThird'

7 declarations are in [`PlateauCaptest.lean`](lean/unverified/PlateauCaptest.lean).

### [`PlateauRank.lean`](lean/unverified/PlateauRank.lean)

**unverified (not standalone, imports `PlateauCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauCap'

6 declarations are in [`PlateauRank.lean`](lean/unverified/PlateauRank.lean).

### [`PlateauRanktest.lean`](lean/unverified/PlateauRanktest.lean)

**unverified (not standalone, imports `PlateauCap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauCap'

6 declarations are in [`PlateauRanktest.lean`](lean/unverified/PlateauRanktest.lean).

### [`PlateauTotal.lean`](lean/unverified/PlateauTotal.lean)

**unverified (not standalone, imports `PlateauRank.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauRank'

7 declarations are in [`PlateauTotal.lean`](lean/unverified/PlateauTotal.lean).

### [`PlateauTotaltest.lean`](lean/unverified/PlateauTotaltest.lean)

**unverified (not standalone, imports `PlateauRank.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PlateauRank'

7 declarations are in [`PlateauTotaltest.lean`](lean/unverified/PlateauTotaltest.lean).

### [`PowerCover.lean`](lean/unverified/PowerCover.lean)

**unverified (not standalone, imports `Carries.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Carries'

3 declarations are in [`PowerCover.lean`](lean/unverified/PowerCover.lean).

### [`PowerCovertest.lean`](lean/unverified/PowerCovertest.lean)

**unverified (not standalone, imports `Carries.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Carries'

3 declarations are in [`PowerCovertest.lean`](lean/unverified/PowerCovertest.lean).

### [`PowerSized.lean`](lean/unverified/PowerSized.lean)

**unverified (not standalone, imports `PowerCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerCover'

3 declarations are in [`PowerSized.lean`](lean/unverified/PowerSized.lean).

### [`PowerSizedtest.lean`](lean/unverified/PowerSizedtest.lean)

**unverified (not standalone, imports `PowerCover.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerCover'

3 declarations are in [`PowerSizedtest.lean`](lean/unverified/PowerSizedtest.lean).

### [`PowerSlots.lean`](lean/unverified/PowerSlots.lean)

**unverified (not standalone, imports `AvoidSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AvoidSquare'

5 declarations are in [`PowerSlots.lean`](lean/unverified/PowerSlots.lean).

### [`PowerSlotstest.lean`](lean/unverified/PowerSlotstest.lean)

**unverified (not standalone, imports `AvoidSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AvoidSquare'

5 declarations are in [`PowerSlotstest.lean`](lean/unverified/PowerSlotstest.lean).

### [`PrefixInner.lean`](lean/unverified/PrefixInner.lean)

**unverified (not standalone, imports `PrefixInside.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixInside'

1 declarations are in [`PrefixInner.lean`](lean/unverified/PrefixInner.lean).

### [`PrefixInside.lean`](lean/unverified/PrefixInside.lean)

**unverified (not standalone, imports `EarlyHeight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyHeight'

1 declarations are in [`PrefixInside.lean`](lean/unverified/PrefixInside.lean).

### [`PrefixMore.lean`](lean/unverified/PrefixMore.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

63 declarations are in [`PrefixMore.lean`](lean/unverified/PrefixMore.lean).

### [`PrefixNext.lean`](lean/unverified/PrefixNext.lean)

**unverified (not standalone, imports `Double.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Double'

769 declarations are in [`PrefixNext.lean`](lean/unverified/PrefixNext.lean).

### [`PrefixSquare.lean`](lean/unverified/PrefixSquare.lean)

**unverified (not standalone, imports `PrefixTop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixTop'

2 declarations are in [`PrefixSquare.lean`](lean/unverified/PrefixSquare.lean).

### [`PrefixSquaretest.lean`](lean/unverified/PrefixSquaretest.lean)

**unverified (not standalone, imports `PrefixTop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixTop'

2 declarations are in [`PrefixSquaretest.lean`](lean/unverified/PrefixSquaretest.lean).

### [`PrefixTop.lean`](lean/unverified/PrefixTop.lean)

**unverified (not standalone, imports `PrefixInner.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrefixInner'

1 declarations are in [`PrefixTop.lean`](lean/unverified/PrefixTop.lean).

### [`PrimeCases.lean`](lean/unverified/PrimeCases.lean)

**unverified (not standalone, imports `PrimePair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimePair'

5 declarations are in [`PrimeCases.lean`](lean/unverified/PrimeCases.lean).

### [`PrimeCasestest.lean`](lean/unverified/PrimeCasestest.lean)

**unverified (not standalone, imports `PrimePair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimePair'

5 declarations are in [`PrimeCasestest.lean`](lean/unverified/PrimeCasestest.lean).

### [`PrimeCenters.lean`](lean/unverified/PrimeCenters.lean)

**unverified (not standalone, imports `ApproxPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ApproxPair'

4 declarations are in [`PrimeCenters.lean`](lean/unverified/PrimeCenters.lean).

### [`PrimeCenterstest.lean`](lean/unverified/PrimeCenterstest.lean)

**unverified (not standalone, imports `ApproxPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ApproxPair'

4 declarations are in [`PrimeCenterstest.lean`](lean/unverified/PrimeCenterstest.lean).

### [`PrimePair.lean`](lean/unverified/PrimePair.lean)

**unverified (not standalone, imports `BarrierPlan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BarrierPlan'

4 declarations are in [`PrimePair.lean`](lean/unverified/PrimePair.lean).

### [`PrimePairtest.lean`](lean/unverified/PrimePairtest.lean)

**unverified (not standalone, imports `BarrierPlan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BarrierPlan'

4 declarations are in [`PrimePairtest.lean`](lean/unverified/PrimePairtest.lean).

### [`PrimeProbe6.lean`](lean/unverified/PrimeProbe6.lean)

**unverified (not standalone, imports `DeleteMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteMany'

No named theorems or lemmas found.

### [`PrimeProbe6test.lean`](lean/unverified/PrimeProbe6test.lean)

**unverified (not standalone, imports `DeleteMany.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DeleteMany'

No named theorems or lemmas found.

### [`Projection.lean`](lean/unverified/Projection.lean)

**unverified (not standalone, imports `TailLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TailLog'

9 declarations are in [`Projection.lean`](lean/unverified/Projection.lean).

### [`Projectiontest.lean`](lean/unverified/Projectiontest.lean)

**unverified (not standalone, imports `TailLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TailLog'

9 declarations are in [`Projectiontest.lean`](lean/unverified/Projectiontest.lean).

### [`Prune.lean`](lean/unverified/Prune.lean)

**unverified (not standalone, imports `DigitBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitBound'

6 declarations are in [`Prune.lean`](lean/unverified/Prune.lean).

### [`Prunetest.lean`](lean/unverified/Prunetest.lean)

**unverified (not standalone, imports `DigitBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitBound'

6 declarations are in [`Prunetest.lean`](lean/unverified/Prunetest.lean).

### [`QuickCheck.lean`](lean/unverified/QuickCheck.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

2 declarations are in [`QuickCheck.lean`](lean/unverified/QuickCheck.lean).

### [`QuickChecktest.lean`](lean/unverified/QuickChecktest.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

2 declarations are in [`QuickChecktest.lean`](lean/unverified/QuickChecktest.lean).

### [`QuickEnd.lean`](lean/unverified/QuickEnd.lean)

**unverified (not standalone, imports `QuickProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickProof'

1 declarations are in [`QuickEnd.lean`](lean/unverified/QuickEnd.lean).

### [`QuickLast.lean`](lean/unverified/QuickLast.lean)

**unverified (not standalone, imports `QuickProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickProof'

1 declarations are in [`QuickLast.lean`](lean/unverified/QuickLast.lean).

### [`QuickProof.lean`](lean/unverified/QuickProof.lean)

**unverified (not standalone, imports `QuickCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuickCheck'

19 declarations are in [`QuickProof.lean`](lean/unverified/QuickProof.lean).

### [`RankLine.lean`](lean/unverified/RankLine.lean)

**unverified (not standalone, imports `RankSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankSum'

4 declarations are in [`RankLine.lean`](lean/unverified/RankLine.lean).

### [`RankLinetest.lean`](lean/unverified/RankLinetest.lean)

**unverified (not standalone, imports `RankSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankSum'

4 declarations are in [`RankLinetest.lean`](lean/unverified/RankLinetest.lean).

### [`RankSpace.lean`](lean/unverified/RankSpace.lean)

**unverified (not standalone, imports `RankLine.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankLine'

4 declarations are in [`RankSpace.lean`](lean/unverified/RankSpace.lean).

### [`RankSpacetest.lean`](lean/unverified/RankSpacetest.lean)

**unverified (not standalone, imports `RankLine.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankLine'

4 declarations are in [`RankSpacetest.lean`](lean/unverified/RankSpacetest.lean).

### [`RankSum.lean`](lean/unverified/RankSum.lean)

**unverified (not standalone, imports `RankWeights.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankWeights'

4 declarations are in [`RankSum.lean`](lean/unverified/RankSum.lean).

### [`RankSumtest.lean`](lean/unverified/RankSumtest.lean)

**unverified (not standalone, imports `RankWeights.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RankWeights'

4 declarations are in [`RankSumtest.lean`](lean/unverified/RankSumtest.lean).

### [`RankWeights.lean`](lean/unverified/RankWeights.lean)

**unverified (not standalone, imports `Residues.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Residues'

8 declarations are in [`RankWeights.lean`](lean/unverified/RankWeights.lean).

### [`RankWeightstest.lean`](lean/unverified/RankWeightstest.lean)

**unverified (not standalone, imports `Residues.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Residues'

8 declarations are in [`RankWeightstest.lean`](lean/unverified/RankWeightstest.lean).

### [`Ranks.lean`](lean/unverified/Ranks.lean)

**unverified (not standalone, imports `Drop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Drop'

7 declarations are in [`Ranks.lean`](lean/unverified/Ranks.lean).

### [`Rankstest.lean`](lean/unverified/Rankstest.lean)

**unverified (not standalone, imports `Drop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Drop'

7 declarations are in [`Rankstest.lean`](lean/unverified/Rankstest.lean).

### [`Rare.lean`](lean/unverified/Rare.lean)

**unverified (not standalone, imports `JointThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointThree'

9 declarations are in [`Rare.lean`](lean/unverified/Rare.lean).

### [`Raretest.lean`](lean/unverified/Raretest.lean)

**unverified (not standalone, imports `JointThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointThree'

5 declarations are in [`Raretest.lean`](lean/unverified/Raretest.lean).

### [`RateCube.lean`](lean/unverified/RateCube.lean)

**unverified (not standalone, imports `RateStart.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateStart'

2 declarations are in [`RateCube.lean`](lean/unverified/RateCube.lean).

### [`RateCubetest.lean`](lean/unverified/RateCubetest.lean)

**unverified (not standalone, imports `RateStart.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateStart'

2 declarations are in [`RateCubetest.lean`](lean/unverified/RateCubetest.lean).

### [`RateLevel.lean`](lean/unverified/RateLevel.lean)

**unverified (not standalone, imports `TrioBoth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBoth'

4 declarations are in [`RateLevel.lean`](lean/unverified/RateLevel.lean).

### [`RateLeveltest.lean`](lean/unverified/RateLeveltest.lean)

**unverified (not standalone, imports `TrioBoth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBoth'

4 declarations are in [`RateLeveltest.lean`](lean/unverified/RateLeveltest.lean).

### [`RateMass.lean`](lean/unverified/RateMass.lean)

**unverified (not standalone, imports `RateSpacing.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateSpacing'

5 declarations are in [`RateMass.lean`](lean/unverified/RateMass.lean).

### [`RateMasstest.lean`](lean/unverified/RateMasstest.lean)

**unverified (not standalone, imports `RateSpacing.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateSpacing'

5 declarations are in [`RateMasstest.lean`](lean/unverified/RateMasstest.lean).

### [`RateOne.lean`](lean/unverified/RateOne.lean)

**unverified (not standalone, imports `PrimeCases.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeCases'

6 declarations are in [`RateOne.lean`](lean/unverified/RateOne.lean).

### [`RateOnetest.lean`](lean/unverified/RateOnetest.lean)

**unverified (not standalone, imports `PrimeCases.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeCases'

6 declarations are in [`RateOnetest.lean`](lean/unverified/RateOnetest.lean).

### [`RateQuot.lean`](lean/unverified/RateQuot.lean)

**unverified (not standalone, imports `JointFour.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointFour'

1 declarations are in [`RateQuot.lean`](lean/unverified/RateQuot.lean).

### [`RateQuottest.lean`](lean/unverified/RateQuottest.lean)

**unverified (not standalone, imports `JointFour.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JointFour'

1 declarations are in [`RateQuottest.lean`](lean/unverified/RateQuottest.lean).

### [`RateReturn.lean`](lean/unverified/RateReturn.lean)

**unverified (not standalone, imports `RateTurn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateTurn'

2 declarations are in [`RateReturn.lean`](lean/unverified/RateReturn.lean).

### [`RateReturntest.lean`](lean/unverified/RateReturntest.lean)

**unverified (not standalone, imports `RateTurn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateTurn'

2 declarations are in [`RateReturntest.lean`](lean/unverified/RateReturntest.lean).

### [`RateSpacing.lean`](lean/unverified/RateSpacing.lean)

**unverified (not standalone, imports `DetectComposite.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectComposite'

4 declarations are in [`RateSpacing.lean`](lean/unverified/RateSpacing.lean).

### [`RateSpacingtest.lean`](lean/unverified/RateSpacingtest.lean)

**unverified (not standalone, imports `DetectComposite.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DetectComposite'

4 declarations are in [`RateSpacingtest.lean`](lean/unverified/RateSpacingtest.lean).

### [`RateStart.lean`](lean/unverified/RateStart.lean)

**unverified (not standalone, imports `RateLevel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateLevel'

5 declarations are in [`RateStart.lean`](lean/unverified/RateStart.lean).

### [`RateStarttest.lean`](lean/unverified/RateStarttest.lean)

**unverified (not standalone, imports `RateLevel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateLevel'

5 declarations are in [`RateStarttest.lean`](lean/unverified/RateStarttest.lean).

### [`RateTurn.lean`](lean/unverified/RateTurn.lean)

**unverified (not standalone, imports `RateCube.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateCube'

5 declarations are in [`RateTurn.lean`](lean/unverified/RateTurn.lean).

### [`RateTurntest.lean`](lean/unverified/RateTurntest.lean)

**unverified (not standalone, imports `RateCube.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateCube'

5 declarations are in [`RateTurntest.lean`](lean/unverified/RateTurntest.lean).

### [`Rates.lean`](lean/unverified/Rates.lean)

**unverified (not standalone, imports `Doubling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

4 declarations are in [`Rates.lean`](lean/unverified/Rates.lean).

### [`Ratestest.lean`](lean/unverified/Ratestest.lean)

**unverified (not standalone, imports `Doubling.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Doubling'

4 declarations are in [`Ratestest.lean`](lean/unverified/Ratestest.lean).

### [`Ratio.lean`](lean/unverified/Ratio.lean)

**unverified (not standalone, imports `Fast.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Fast'

7 declarations are in [`Ratio.lean`](lean/unverified/Ratio.lean).

### [`RatioSharp.lean`](lean/unverified/RatioSharp.lean)

**unverified (not standalone, imports `FastSharper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastSharper'

4 declarations are in [`RatioSharp.lean`](lean/unverified/RatioSharp.lean).

### [`RatioSharptest.lean`](lean/unverified/RatioSharptest.lean)

**unverified (not standalone, imports `FastSharper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastSharper'

4 declarations are in [`RatioSharptest.lean`](lean/unverified/RatioSharptest.lean).

### [`Ratiotest.lean`](lean/unverified/Ratiotest.lean)

**unverified (not standalone, imports `Fast.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Fast'

7 declarations are in [`Ratiotest.lean`](lean/unverified/Ratiotest.lean).

### [`RealRoute.lean`](lean/unverified/RealRoute.lean)

**unverified (not standalone, imports `HighRoot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HighRoot'

3 declarations are in [`RealRoute.lean`](lean/unverified/RealRoute.lean).

### [`RealRoutetest.lean`](lean/unverified/RealRoutetest.lean)

**unverified (not standalone, imports `HighRoot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HighRoot'

3 declarations are in [`RealRoutetest.lean`](lean/unverified/RealRoutetest.lean).

### [`RecordList.lean`](lean/unverified/RecordList.lean)

**unverified (not standalone, imports `SmallAlphabet.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallAlphabet'

6 declarations are in [`RecordList.lean`](lean/unverified/RecordList.lean).

### [`RecordListtest.lean`](lean/unverified/RecordListtest.lean)

**unverified (not standalone, imports `SmallAlphabet.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallAlphabet'

6 declarations are in [`RecordListtest.lean`](lean/unverified/RecordListtest.lean).

### [`Repeat.lean`](lean/unverified/Repeat.lean)

**unverified (not standalone, imports `Penalty.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Penalty'

7 declarations are in [`Repeat.lean`](lean/unverified/Repeat.lean).

### [`Repeattest.lean`](lean/unverified/Repeattest.lean)

**unverified (not standalone, imports `Penalty.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Penalty'

7 declarations are in [`Repeattest.lean`](lean/unverified/Repeattest.lean).

### [`Residues.lean`](lean/unverified/Residues.lean)

**unverified (not standalone, imports `GridBuild.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridBuild'

8 declarations are in [`Residues.lean`](lean/unverified/Residues.lean).

### [`Residuestest.lean`](lean/unverified/Residuestest.lean)

**unverified (not standalone, imports `GridBuild.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridBuild'

8 declarations are in [`Residuestest.lean`](lean/unverified/Residuestest.lean).

### [`Return.lean`](lean/unverified/Return.lean)

**unverified (not standalone, imports `Repeat.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Repeat'

5 declarations are in [`Return.lean`](lean/unverified/Return.lean).

### [`ReturnSlot.lean`](lean/unverified/ReturnSlot.lean)

**unverified (not standalone, imports `ClockSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ClockSlot'

3 declarations are in [`ReturnSlot.lean`](lean/unverified/ReturnSlot.lean).

### [`ReturnSlottest.lean`](lean/unverified/ReturnSlottest.lean)

**unverified (not standalone, imports `ClockSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ClockSlot'

3 declarations are in [`ReturnSlottest.lean`](lean/unverified/ReturnSlottest.lean).

### [`Returntest.lean`](lean/unverified/Returntest.lean)

**unverified (not standalone, imports `Repeat.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Repeat'

5 declarations are in [`Returntest.lean`](lean/unverified/Returntest.lean).

### [`RoundTwo.lean`](lean/unverified/RoundTwo.lean)

**unverified (not standalone, imports `Joint.lean`, `Shadow.lean`, `Weighted.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Joint'

No named theorems or lemmas found.

### [`Rounded.lean`](lean/unverified/Rounded.lean)

**unverified (not standalone, imports `ExactGap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ExactGap'

7 declarations are in [`Rounded.lean`](lean/unverified/Rounded.lean).

### [`Roundedtest.lean`](lean/unverified/Roundedtest.lean)

**unverified (not standalone, imports `ExactGap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ExactGap'

7 declarations are in [`Roundedtest.lean`](lean/unverified/Roundedtest.lean).

### [`Rtwo.lean`](lean/unverified/Rtwo.lean)

**unverified (not standalone, imports `latest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'latest'

10 declarations are in [`Rtwo.lean`](lean/unverified/Rtwo.lean).

### [`Rtwotest.lean`](lean/unverified/Rtwotest.lean)

**unverified (not standalone, imports `latest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'latest'

10 declarations are in [`Rtwotest.lean`](lean/unverified/Rtwotest.lean).

### [`SearchSound.lean`](lean/unverified/SearchSound.lean)

**unverified (not standalone, imports `SearchThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchThree'

3 declarations are in [`SearchSound.lean`](lean/unverified/SearchSound.lean).

### [`SearchSoundtest.lean`](lean/unverified/SearchSoundtest.lean)

**unverified (not standalone, imports `SearchThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchThree'

3 declarations are in [`SearchSoundtest.lean`](lean/unverified/SearchSoundtest.lean).

### [`SearchThree.lean`](lean/unverified/SearchThree.lean)

**unverified (not standalone, imports `FiniteTrio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiniteTrio'

No named theorems or lemmas found.

### [`SearchThreetest.lean`](lean/unverified/SearchThreetest.lean)

**unverified (not standalone, imports `FiniteTrio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiniteTrio'

No named theorems or lemmas found.

### [`Segments.lean`](lean/unverified/Segments.lean)

**unverified (not standalone, imports `StretchLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StretchLog'

10 declarations are in [`Segments.lean`](lean/unverified/Segments.lean).

### [`Segmentstest.lean`](lean/unverified/Segmentstest.lean)

**unverified (not standalone, imports `StretchLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StretchLog'

10 declarations are in [`Segmentstest.lean`](lean/unverified/Segmentstest.lean).

### [`Seven.lean`](lean/unverified/Seven.lean)

**unverified (not standalone, imports `Slopes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slopes'

7 declarations are in [`Seven.lean`](lean/unverified/Seven.lean).

### [`Seven4.lean`](lean/unverified/Seven4.lean)

**unverified (not standalone, imports `ClockTriple.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ClockTriple'

3 declarations are in [`Seven4.lean`](lean/unverified/Seven4.lean).

### [`Seven4test.lean`](lean/unverified/Seven4test.lean)

**unverified (not standalone, imports `ClockTriple.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ClockTriple'

3 declarations are in [`Seven4test.lean`](lean/unverified/Seven4test.lean).

### [`SevenSizes.lean`](lean/unverified/SevenSizes.lean)

**unverified (not standalone, imports `SixSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixSpan'

3 declarations are in [`SevenSizes.lean`](lean/unverified/SevenSizes.lean).

### [`SevenSizestest.lean`](lean/unverified/SevenSizestest.lean)

**unverified (not standalone, imports `SixSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixSpan'

3 declarations are in [`SevenSizestest.lean`](lean/unverified/SevenSizestest.lean).

### [`Seventest.lean`](lean/unverified/Seventest.lean)

**unverified (not standalone, imports `Slopes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Slopes'

7 declarations are in [`Seventest.lean`](lean/unverified/Seventest.lean).

### [`Shade.lean`](lean/unverified/Shade.lean)

**unverified (not standalone, imports `TrioRatio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioRatio'

6 declarations are in [`Shade.lean`](lean/unverified/Shade.lean).

### [`Shadetest.lean`](lean/unverified/Shadetest.lean)

**unverified (not standalone, imports `TrioRatio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioRatio'

6 declarations are in [`Shadetest.lean`](lean/unverified/Shadetest.lean).

### [`Shadow.lean`](lean/unverified/Shadow.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

4 declarations are in [`Shadow.lean`](lean/unverified/Shadow.lean).

### [`ShadowAudit.lean`](lean/unverified/ShadowAudit.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

4 declarations are in [`ShadowAudit.lean`](lean/unverified/ShadowAudit.lean).

### [`Shadowtest.lean`](lean/unverified/Shadowtest.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

4 declarations are in [`Shadowtest.lean`](lean/unverified/Shadowtest.lean).

### [`ShortBranch.lean`](lean/unverified/ShortBranch.lean)

**unverified (not standalone, imports `TurnStraight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnStraight'

7 declarations are in [`ShortBranch.lean`](lean/unverified/ShortBranch.lean).

### [`ShortBranchtest.lean`](lean/unverified/ShortBranchtest.lean)

**unverified (not standalone, imports `TurnStraight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnStraight'

7 declarations are in [`ShortBranchtest.lean`](lean/unverified/ShortBranchtest.lean).

### [`ShortM.lean`](lean/unverified/ShortM.lean)

**unverified (not standalone, imports `Pack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pack'

3 declarations are in [`ShortM.lean`](lean/unverified/ShortM.lean).

### [`ShortMtest.lean`](lean/unverified/ShortMtest.lean)

**unverified (not standalone, imports `Pack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pack'

3 declarations are in [`ShortMtest.lean`](lean/unverified/ShortMtest.lean).

### [`ShortPrime.lean`](lean/unverified/ShortPrime.lean)

**unverified (not standalone, imports `PrimeCenters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeCenters'

2 declarations are in [`ShortPrime.lean`](lean/unverified/ShortPrime.lean).

### [`ShortPrimetest.lean`](lean/unverified/ShortPrimetest.lean)

**unverified (not standalone, imports `PrimeCenters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeCenters'

2 declarations are in [`ShortPrimetest.lean`](lean/unverified/ShortPrimetest.lean).

### [`Sieve.lean`](lean/unverified/Sieve.lean)

**unverified (not standalone, imports `Levels.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Levels'

8 declarations are in [`Sieve.lean`](lean/unverified/Sieve.lean).

### [`Sievetest.lean`](lean/unverified/Sievetest.lean)

**unverified (not standalone, imports `Levels.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Levels'

8 declarations are in [`Sievetest.lean`](lean/unverified/Sievetest.lean).

### [`SingleDigit.lean`](lean/unverified/SingleDigit.lean)

**unverified (not standalone, imports `TrioLift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioLift'

4 declarations are in [`SingleDigit.lean`](lean/unverified/SingleDigit.lean).

### [`SingleDigittest.lean`](lean/unverified/SingleDigittest.lean)

**unverified (not standalone, imports `TrioLift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioLift'

4 declarations are in [`SingleDigittest.lean`](lean/unverified/SingleDigittest.lean).

### [`SixProduct.lean`](lean/unverified/SixProduct.lean)

**unverified (not standalone, imports `GridPeel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridPeel'

1 declarations are in [`SixProduct.lean`](lean/unverified/SixProduct.lean).

### [`SixProducttest.lean`](lean/unverified/SixProducttest.lean)

**unverified (not standalone, imports `GridPeel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GridPeel'

1 declarations are in [`SixProducttest.lean`](lean/unverified/SixProducttest.lean).

### [`SixSizes.lean`](lean/unverified/SixSizes.lean)

**unverified (not standalone, imports `FiveShift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveShift'

3 declarations are in [`SixSizes.lean`](lean/unverified/SixSizes.lean).

### [`SixSizestest.lean`](lean/unverified/SixSizestest.lean)

**unverified (not standalone, imports `FiveShift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FiveShift'

3 declarations are in [`SixSizestest.lean`](lean/unverified/SixSizestest.lean).

### [`SixSpan.lean`](lean/unverified/SixSpan.lean)

**unverified (not standalone, imports `SixProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixProduct'

2 declarations are in [`SixSpan.lean`](lean/unverified/SixSpan.lean).

### [`SixSpantest.lean`](lean/unverified/SixSpantest.lean)

**unverified (not standalone, imports `SixProduct.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SixProduct'

2 declarations are in [`SixSpantest.lean`](lean/unverified/SixSpantest.lean).

### [`SixUp.lean`](lean/unverified/SixUp.lean)

**unverified (not standalone, imports `GoUp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GoUp'

2 declarations are in [`SixUp.lean`](lean/unverified/SixUp.lean).

### [`SixUptest.lean`](lean/unverified/SixUptest.lean)

**unverified (not standalone, imports `GoUp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GoUp'

2 declarations are in [`SixUptest.lean`](lean/unverified/SixUptest.lean).

### [`SizeCeiling.lean`](lean/unverified/SizeCeiling.lean)

**unverified (not standalone, imports `StockSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockSpan'

2 declarations are in [`SizeCeiling.lean`](lean/unverified/SizeCeiling.lean).

### [`SizeCeilingtest.lean`](lean/unverified/SizeCeilingtest.lean)

**unverified (not standalone, imports `StockSpan.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockSpan'

2 declarations are in [`SizeCeilingtest.lean`](lean/unverified/SizeCeilingtest.lean).

### [`SliceMass.lean`](lean/unverified/SliceMass.lean)

**unverified (not standalone, imports `Common.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Common'

5 declarations are in [`SliceMass.lean`](lean/unverified/SliceMass.lean).

### [`SliceMasstest.lean`](lean/unverified/SliceMasstest.lean)

**unverified (not standalone, imports `Common.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Common'

5 declarations are in [`SliceMasstest.lean`](lean/unverified/SliceMasstest.lean).

### [`Slopes.lean`](lean/unverified/Slopes.lean)

**unverified (not standalone, imports `Projection.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Projection'

15 declarations are in [`Slopes.lean`](lean/unverified/Slopes.lean).

### [`SlotChoice.lean`](lean/unverified/SlotChoice.lean)

**unverified (not standalone, imports `PegSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PegSlot'

2 declarations are in [`SlotChoice.lean`](lean/unverified/SlotChoice.lean).

### [`SlotChoicetest.lean`](lean/unverified/SlotChoicetest.lean)

**unverified (not standalone, imports `PegSlot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PegSlot'

2 declarations are in [`SlotChoicetest.lean`](lean/unverified/SlotChoicetest.lean).

### [`SlotWidth.lean`](lean/unverified/SlotWidth.lean)

**unverified (not standalone, imports `SlotChoice.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SlotChoice'

3 declarations are in [`SlotWidth.lean`](lean/unverified/SlotWidth.lean).

### [`SlotWidthtest.lean`](lean/unverified/SlotWidthtest.lean)

**unverified (not standalone, imports `SlotChoice.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SlotChoice'

3 declarations are in [`SlotWidthtest.lean`](lean/unverified/SlotWidthtest.lean).

### [`Slots.lean`](lean/unverified/Slots.lean)

**unverified (not standalone, imports `TCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TCheck'

3 declarations are in [`Slots.lean`](lean/unverified/Slots.lean).

### [`Slotstest.lean`](lean/unverified/Slotstest.lean)

**unverified (not standalone, imports `TCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TCheck'

3 declarations are in [`Slotstest.lean`](lean/unverified/Slotstest.lean).

### [`SmallAlphabet.lean`](lean/unverified/SmallAlphabet.lean)

**unverified (not standalone, imports `Segments.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Segments'

6 declarations are in [`SmallAlphabet.lean`](lean/unverified/SmallAlphabet.lean).

### [`SmallAlphabettest.lean`](lean/unverified/SmallAlphabettest.lean)

**unverified (not standalone, imports `Segments.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Segments'

6 declarations are in [`SmallAlphabettest.lean`](lean/unverified/SmallAlphabettest.lean).

### [`SmallBarrier.lean`](lean/unverified/SmallBarrier.lean)

**unverified (not standalone, imports `RateMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateMass'

8 declarations are in [`SmallBarrier.lean`](lean/unverified/SmallBarrier.lean).

### [`SmallBarriertest.lean`](lean/unverified/SmallBarriertest.lean)

**unverified (not standalone, imports `RateMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RateMass'

8 declarations are in [`SmallBarriertest.lean`](lean/unverified/SmallBarriertest.lean).

### [`SmallBase.lean`](lean/unverified/SmallBase.lean)

**unverified (not standalone, imports `SlotWidth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SlotWidth'

4 declarations are in [`SmallBase.lean`](lean/unverified/SmallBase.lean).

### [`SmallBasetest.lean`](lean/unverified/SmallBasetest.lean)

**unverified (not standalone, imports `SlotWidth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SlotWidth'

4 declarations are in [`SmallBasetest.lean`](lean/unverified/SmallBasetest.lean).

### [`SmallPool.lean`](lean/unverified/SmallPool.lean)

**unverified (not standalone, imports `SearchThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchThree'

1 declarations are in [`SmallPool.lean`](lean/unverified/SmallPool.lean).

### [`SmallPooltest.lean`](lean/unverified/SmallPooltest.lean)

**unverified (not standalone, imports `SearchThree.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SearchThree'

1 declarations are in [`SmallPooltest.lean`](lean/unverified/SmallPooltest.lean).

### [`SmallWindow.lean`](lean/unverified/SmallWindow.lean)

**unverified (not standalone, imports `LocalShort.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalShort'

6 declarations are in [`SmallWindow.lean`](lean/unverified/SmallWindow.lean).

### [`SoftBase.lean`](lean/unverified/SoftBase.lean)

**unverified (not standalone, imports `TrioEnd.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioEnd'

6 declarations are in [`SoftBase.lean`](lean/unverified/SoftBase.lean).

### [`SoftBasetest.lean`](lean/unverified/SoftBasetest.lean)

**unverified (not standalone, imports `TrioEnd.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioEnd'

6 declarations are in [`SoftBasetest.lean`](lean/unverified/SoftBasetest.lean).

### [`SoftDrop.lean`](lean/unverified/SoftDrop.lean)

**unverified (not standalone, imports `SoftLayers.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftLayers'

5 declarations are in [`SoftDrop.lean`](lean/unverified/SoftDrop.lean).

### [`SoftDroptest.lean`](lean/unverified/SoftDroptest.lean)

**unverified (not standalone, imports `SoftLayers.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftLayers'

5 declarations are in [`SoftDroptest.lean`](lean/unverified/SoftDroptest.lean).

### [`SoftLayers.lean`](lean/unverified/SoftLayers.lean)

**unverified (not standalone, imports `SoftBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftBase'

4 declarations are in [`SoftLayers.lean`](lean/unverified/SoftLayers.lean).

### [`SoftLayerstest.lean`](lean/unverified/SoftLayerstest.lean)

**unverified (not standalone, imports `SoftBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftBase'

4 declarations are in [`SoftLayerstest.lean`](lean/unverified/SoftLayerstest.lean).

### [`SoftScale.lean`](lean/unverified/SoftScale.lean)

**unverified (not standalone, imports `SoftDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftDrop'

8 declarations are in [`SoftScale.lean`](lean/unverified/SoftScale.lean).

### [`SoftScaletest.lean`](lean/unverified/SoftScaletest.lean)

**unverified (not standalone, imports `SoftDrop.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftDrop'

8 declarations are in [`SoftScaletest.lean`](lean/unverified/SoftScaletest.lean).

### [`SoloInterval.lean`](lean/unverified/SoloInterval.lean)

**unverified (not standalone, imports `SoloShift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoloShift'

2 declarations are in [`SoloInterval.lean`](lean/unverified/SoloInterval.lean).

### [`SoloIntervaltest.lean`](lean/unverified/SoloIntervaltest.lean)

**unverified (not standalone, imports `SoloShift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoloShift'

2 declarations are in [`SoloIntervaltest.lean`](lean/unverified/SoloIntervaltest.lean).

### [`SoloShift.lean`](lean/unverified/SoloShift.lean)

**unverified (not standalone, imports `TrioGrid.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioGrid'

3 declarations are in [`SoloShift.lean`](lean/unverified/SoloShift.lean).

### [`SoloShifttest.lean`](lean/unverified/SoloShifttest.lean)

**unverified (not standalone, imports `TrioGrid.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioGrid'

3 declarations are in [`SoloShifttest.lean`](lean/unverified/SoloShifttest.lean).

### [`SpanAsym.lean`](lean/unverified/SpanAsym.lean)

**unverified (not standalone, imports `SpanTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanTime'

6 declarations are in [`SpanAsym.lean`](lean/unverified/SpanAsym.lean).

### [`SpanAsymtest.lean`](lean/unverified/SpanAsymtest.lean)

**unverified (not standalone, imports `SpanTime.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanTime'

6 declarations are in [`SpanAsymtest.lean`](lean/unverified/SpanAsymtest.lean).

### [`SpanCap.lean`](lean/unverified/SpanCap.lean)

**unverified (not standalone, imports `SpanSupport.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanSupport'

3 declarations are in [`SpanCap.lean`](lean/unverified/SpanCap.lean).

### [`SpanCaptest.lean`](lean/unverified/SpanCaptest.lean)

**unverified (not standalone, imports `SpanSupport.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanSupport'

3 declarations are in [`SpanCaptest.lean`](lean/unverified/SpanCaptest.lean).

### [`SpanProduct.lean`](lean/unverified/SpanProduct.lean)

**unverified (not standalone, imports `SliceMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SliceMass'

6 declarations are in [`SpanProduct.lean`](lean/unverified/SpanProduct.lean).

### [`SpanProducttest.lean`](lean/unverified/SpanProducttest.lean)

**unverified (not standalone, imports `SliceMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SliceMass'

6 declarations are in [`SpanProducttest.lean`](lean/unverified/SpanProducttest.lean).

### [`SpanSum.lean`](lean/unverified/SpanSum.lean)

**unverified (not standalone, imports `DigitCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitCount'

4 declarations are in [`SpanSum.lean`](lean/unverified/SpanSum.lean).

### [`SpanSumtest.lean`](lean/unverified/SpanSumtest.lean)

**unverified (not standalone, imports `DigitCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DigitCount'

4 declarations are in [`SpanSumtest.lean`](lean/unverified/SpanSumtest.lean).

### [`SpanSupport.lean`](lean/unverified/SpanSupport.lean)

**unverified (not standalone, imports `Support4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Support4'

6 declarations are in [`SpanSupport.lean`](lean/unverified/SpanSupport.lean).

### [`SpanSupporttest.lean`](lean/unverified/SpanSupporttest.lean)

**unverified (not standalone, imports `Support4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Support4'

6 declarations are in [`SpanSupporttest.lean`](lean/unverified/SpanSupporttest.lean).

### [`SpanTime.lean`](lean/unverified/SpanTime.lean)

**unverified (not standalone, imports `SpanSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanSum'

4 declarations are in [`SpanTime.lean`](lean/unverified/SpanTime.lean).

### [`SpanTimetest.lean`](lean/unverified/SpanTimetest.lean)

**unverified (not standalone, imports `SpanSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SpanSum'

4 declarations are in [`SpanTimetest.lean`](lean/unverified/SpanTimetest.lean).

### [`Sparse.lean`](lean/unverified/Sparse.lean)

**unverified (not standalone, imports `Bounds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bounds'

6 declarations are in [`Sparse.lean`](lean/unverified/Sparse.lean).

### [`Sparsetest.lean`](lean/unverified/Sparsetest.lean)

**unverified (not standalone, imports `Bounds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bounds'

6 declarations are in [`Sparsetest.lean`](lean/unverified/Sparsetest.lean).

### [`Spectrum.lean`](lean/unverified/Spectrum.lean)

**unverified (not standalone, imports `Exact.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Exact'

8 declarations are in [`Spectrum.lean`](lean/unverified/Spectrum.lean).

### [`Spectrumtest.lean`](lean/unverified/Spectrumtest.lean)

**unverified (not standalone, imports `Exact.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Exact'

8 declarations are in [`Spectrumtest.lean`](lean/unverified/Spectrumtest.lean).

### [`Square.lean`](lean/unverified/Square.lean)

**unverified (not standalone, imports `Pivot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pivot'

2 declarations are in [`Square.lean`](lean/unverified/Square.lean).

### [`Squaretest.lean`](lean/unverified/Squaretest.lean)

**unverified (not standalone, imports `Pivot.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pivot'

2 declarations are in [`Squaretest.lean`](lean/unverified/Squaretest.lean).

### [`Stamps.lean`](lean/unverified/Stamps.lean)

**unverified (not standalone, imports `TrioBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBase'

4 declarations are in [`Stamps.lean`](lean/unverified/Stamps.lean).

### [`Stampstest.lean`](lean/unverified/Stampstest.lean)

**unverified (not standalone, imports `TrioBase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBase'

4 declarations are in [`Stampstest.lean`](lean/unverified/Stampstest.lean).

### [`StockFive.lean`](lean/unverified/StockFive.lean)

**unverified (not standalone, imports `StockScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockScale'

2 declarations are in [`StockFive.lean`](lean/unverified/StockFive.lean).

### [`StockFivetest.lean`](lean/unverified/StockFivetest.lean)

**unverified (not standalone, imports `StockScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockScale'

2 declarations are in [`StockFivetest.lean`](lean/unverified/StockFivetest.lean).

### [`StockScale.lean`](lean/unverified/StockScale.lean)

**unverified (not standalone, imports `StockStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockStep'

10 declarations are in [`StockScale.lean`](lean/unverified/StockScale.lean).

### [`StockScaletest.lean`](lean/unverified/StockScaletest.lean)

**unverified (not standalone, imports `StockStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockStep'

10 declarations are in [`StockScaletest.lean`](lean/unverified/StockScaletest.lean).

### [`StockSpan.lean`](lean/unverified/StockSpan.lean)

**unverified (not standalone, imports `StockFive.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockFive'

2 declarations are in [`StockSpan.lean`](lean/unverified/StockSpan.lean).

### [`StockSpantest.lean`](lean/unverified/StockSpantest.lean)

**unverified (not standalone, imports `StockFive.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StockFive'

2 declarations are in [`StockSpantest.lean`](lean/unverified/StockSpantest.lean).

### [`StockStep.lean`](lean/unverified/StockStep.lean)

**unverified (not standalone, imports `LightMod.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LightMod'

2 declarations are in [`StockStep.lean`](lean/unverified/StockStep.lean).

### [`StockSteptest.lean`](lean/unverified/StockSteptest.lean)

**unverified (not standalone, imports `LightMod.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LightMod'

2 declarations are in [`StockSteptest.lean`](lean/unverified/StockSteptest.lean).

### [`Stretch.lean`](lean/unverified/Stretch.lean)

**unverified (not standalone, imports `Loose.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Loose'

2 declarations are in [`Stretch.lean`](lean/unverified/Stretch.lean).

### [`StretchLog.lean`](lean/unverified/StretchLog.lean)

**unverified (not standalone, imports `Stretch.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Stretch'

7 declarations are in [`StretchLog.lean`](lean/unverified/StretchLog.lean).

### [`StretchLogtest.lean`](lean/unverified/StretchLogtest.lean)

**unverified (not standalone, imports `Stretch.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Stretch'

7 declarations are in [`StretchLogtest.lean`](lean/unverified/StretchLogtest.lean).

### [`Stretchtest.lean`](lean/unverified/Stretchtest.lean)

**unverified (not standalone, imports `Loose.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Loose'

2 declarations are in [`Stretchtest.lean`](lean/unverified/Stretchtest.lean).

### [`StripeLength.lean`](lean/unverified/StripeLength.lean)

**unverified (not standalone, imports `StripeStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StripeStep'

2 declarations are in [`StripeLength.lean`](lean/unverified/StripeLength.lean).

### [`StripeLengthtest.lean`](lean/unverified/StripeLengthtest.lean)

**unverified (not standalone, imports `StripeStep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StripeStep'

2 declarations are in [`StripeLengthtest.lean`](lean/unverified/StripeLengthtest.lean).

### [`StripeStep.lean`](lean/unverified/StripeStep.lean)

**unverified (not standalone, imports `CenterChain.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CenterChain'

2 declarations are in [`StripeStep.lean`](lean/unverified/StripeStep.lean).

### [`StripeSteptest.lean`](lean/unverified/StripeSteptest.lean)

**unverified (not standalone, imports `CenterChain.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CenterChain'

2 declarations are in [`StripeSteptest.lean`](lean/unverified/StripeSteptest.lean).

### [`SumWait.lean`](lean/unverified/SumWait.lean)

**unverified (not standalone, imports `NarrowRatio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NarrowRatio'

5 declarations are in [`SumWait.lean`](lean/unverified/SumWait.lean).

### [`SumWaittest.lean`](lean/unverified/SumWaittest.lean)

**unverified (not standalone, imports `NarrowRatio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NarrowRatio'

5 declarations are in [`SumWaittest.lean`](lean/unverified/SumWaittest.lean).

### [`Support.lean`](lean/unverified/Support.lean)

**unverified (not standalone, imports `Intervals.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Intervals'

11 declarations are in [`Support.lean`](lean/unverified/Support.lean).

### [`Support4.lean`](lean/unverified/Support4.lean)

**unverified (not standalone, imports `LocalPack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalPack'

3 declarations are in [`Support4.lean`](lean/unverified/Support4.lean).

### [`Support4test.lean`](lean/unverified/Support4test.lean)

**unverified (not standalone, imports `LocalPack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalPack'

3 declarations are in [`Support4test.lean`](lean/unverified/Support4test.lean).

### [`Supporttest.lean`](lean/unverified/Supporttest.lean)

**unverified (not standalone, imports `Intervals.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Intervals'

11 declarations are in [`Supporttest.lean`](lean/unverified/Supporttest.lean).

### [`Swift.lean`](lean/unverified/Swift.lean)

**unverified (not standalone, imports `RatioSharp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RatioSharp'

3 declarations are in [`Swift.lean`](lean/unverified/Swift.lean).

### [`Swifttest.lean`](lean/unverified/Swifttest.lean)

**unverified (not standalone, imports `RatioSharp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RatioSharp'

3 declarations are in [`Swifttest.lean`](lean/unverified/Swifttest.lean).

### [`TCheck.lean`](lean/unverified/TCheck.lean)

**unverified (not standalone, imports `Waits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Waits'

20 declarations are in [`TCheck.lean`](lean/unverified/TCheck.lean).

### [`Tail4.lean`](lean/unverified/Tail4.lean)

**unverified (not standalone, imports `Labels4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Labels4'

6 declarations are in [`Tail4.lean`](lean/unverified/Tail4.lean).

### [`Tail4test.lean`](lean/unverified/Tail4test.lean)

**unverified (not standalone, imports `Labels4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Labels4'

6 declarations are in [`Tail4test.lean`](lean/unverified/Tail4test.lean).

### [`TailLog.lean`](lean/unverified/TailLog.lean)

**unverified (not standalone, imports `FineLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineLog'

5 declarations are in [`TailLog.lean`](lean/unverified/TailLog.lean).

### [`TailLogtest.lean`](lean/unverified/TailLogtest.lean)

**unverified (not standalone, imports `FineLog.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FineLog'

5 declarations are in [`TailLogtest.lean`](lean/unverified/TailLogtest.lean).

### [`ThirdOrder.lean`](lean/unverified/ThirdOrder.lean)

**unverified (not standalone, imports `ThreePass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThreePass'

5 declarations are in [`ThirdOrder.lean`](lean/unverified/ThirdOrder.lean).

### [`ThirdOrdertest.lean`](lean/unverified/ThirdOrdertest.lean)

**unverified (not standalone, imports `ThreePass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThreePass'

5 declarations are in [`ThirdOrdertest.lean`](lean/unverified/ThirdOrdertest.lean).

### [`ThreeClock.lean`](lean/unverified/ThreeClock.lean)

**unverified (not standalone, imports `EarlyCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCount'

9 declarations are in [`ThreeClock.lean`](lean/unverified/ThreeClock.lean).

### [`ThreeClocktest.lean`](lean/unverified/ThreeClocktest.lean)

**unverified (not standalone, imports `EarlyCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'EarlyCount'

9 declarations are in [`ThreeClocktest.lean`](lean/unverified/ThreeClocktest.lean).

### [`ThreePass.lean`](lean/unverified/ThreePass.lean)

**unverified (not standalone, imports `Passage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Passage'

4 declarations are in [`ThreePass.lean`](lean/unverified/ThreePass.lean).

### [`ThreePasstest.lean`](lean/unverified/ThreePasstest.lean)

**unverified (not standalone, imports `Passage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Passage'

4 declarations are in [`ThreePasstest.lean`](lean/unverified/ThreePasstest.lean).

### [`TrioBase.lean`](lean/unverified/TrioBase.lean)

**unverified (not standalone, imports `Pair4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pair4'

6 declarations are in [`TrioBase.lean`](lean/unverified/TrioBase.lean).

### [`TrioBasetest.lean`](lean/unverified/TrioBasetest.lean)

**unverified (not standalone, imports `Pair4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pair4'

6 declarations are in [`TrioBasetest.lean`](lean/unverified/TrioBasetest.lean).

### [`TrioBoth.lean`](lean/unverified/TrioBoth.lean)

**unverified (not standalone, imports `TrioScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioScale'

3 declarations are in [`TrioBoth.lean`](lean/unverified/TrioBoth.lean).

### [`TrioBothtest.lean`](lean/unverified/TrioBothtest.lean)

**unverified (not standalone, imports `TrioScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioScale'

3 declarations are in [`TrioBothtest.lean`](lean/unverified/TrioBothtest.lean).

### [`TrioBound.lean`](lean/unverified/TrioBound.lean)

**unverified (not standalone, imports `TrioHigh.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioHigh'

5 declarations are in [`TrioBound.lean`](lean/unverified/TrioBound.lean).

### [`TrioBoundtest.lean`](lean/unverified/TrioBoundtest.lean)

**unverified (not standalone, imports `TrioHigh.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioHigh'

5 declarations are in [`TrioBoundtest.lean`](lean/unverified/TrioBoundtest.lean).

### [`TrioCount.lean`](lean/unverified/TrioCount.lean)

**unverified (not standalone, imports `Omit4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Omit4'

5 declarations are in [`TrioCount.lean`](lean/unverified/TrioCount.lean).

### [`TrioCounttest.lean`](lean/unverified/TrioCounttest.lean)

**unverified (not standalone, imports `Omit4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Omit4'

5 declarations are in [`TrioCounttest.lean`](lean/unverified/TrioCounttest.lean).

### [`TrioCut.lean`](lean/unverified/TrioCut.lean)

**unverified (not standalone, imports `Stamps.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Stamps'

6 declarations are in [`TrioCut.lean`](lean/unverified/TrioCut.lean).

### [`TrioCuttest.lean`](lean/unverified/TrioCuttest.lean)

**unverified (not standalone, imports `Stamps.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Stamps'

6 declarations are in [`TrioCuttest.lean`](lean/unverified/TrioCuttest.lean).

### [`TrioEnd.lean`](lean/unverified/TrioEnd.lean)

**unverified (not standalone, imports `TrioCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioCount'

3 declarations are in [`TrioEnd.lean`](lean/unverified/TrioEnd.lean).

### [`TrioEndtest.lean`](lean/unverified/TrioEndtest.lean)

**unverified (not standalone, imports `TrioCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioCount'

3 declarations are in [`TrioEndtest.lean`](lean/unverified/TrioEndtest.lean).

### [`TrioGrid.lean`](lean/unverified/TrioGrid.lean)

**unverified (not standalone, imports `StripeLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StripeLength'

6 declarations are in [`TrioGrid.lean`](lean/unverified/TrioGrid.lean).

### [`TrioGridtest.lean`](lean/unverified/TrioGridtest.lean)

**unverified (not standalone, imports `StripeLength.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'StripeLength'

6 declarations are in [`TrioGridtest.lean`](lean/unverified/TrioGridtest.lean).

### [`TrioHigh.lean`](lean/unverified/TrioHigh.lean)

**unverified (not standalone, imports `TrioMark.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioMark'

6 declarations are in [`TrioHigh.lean`](lean/unverified/TrioHigh.lean).

### [`TrioHightest.lean`](lean/unverified/TrioHightest.lean)

**unverified (not standalone, imports `TrioMark.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioMark'

6 declarations are in [`TrioHightest.lean`](lean/unverified/TrioHightest.lean).

### [`TrioLift.lean`](lean/unverified/TrioLift.lean)

**unverified (not standalone, imports `TrioBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBound'

4 declarations are in [`TrioLift.lean`](lean/unverified/TrioLift.lean).

### [`TrioLifttest.lean`](lean/unverified/TrioLifttest.lean)

**unverified (not standalone, imports `TrioBound.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioBound'

4 declarations are in [`TrioLifttest.lean`](lean/unverified/TrioLifttest.lean).

### [`TrioMark.lean`](lean/unverified/TrioMark.lean)

**unverified (not standalone, imports `TrioOffsets.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioOffsets'

5 declarations are in [`TrioMark.lean`](lean/unverified/TrioMark.lean).

### [`TrioMarktest.lean`](lean/unverified/TrioMarktest.lean)

**unverified (not standalone, imports `TrioOffsets.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioOffsets'

5 declarations are in [`TrioMarktest.lean`](lean/unverified/TrioMarktest.lean).

### [`TrioMass.lean`](lean/unverified/TrioMass.lean)

**unverified (not standalone, imports `SoftScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftScale'

5 declarations are in [`TrioMass.lean`](lean/unverified/TrioMass.lean).

### [`TrioMasstest.lean`](lean/unverified/TrioMasstest.lean)

**unverified (not standalone, imports `SoftScale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SoftScale'

5 declarations are in [`TrioMasstest.lean`](lean/unverified/TrioMasstest.lean).

### [`TrioOffsets.lean`](lean/unverified/TrioOffsets.lean)

**unverified (not standalone, imports `TrioCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioCut'

5 declarations are in [`TrioOffsets.lean`](lean/unverified/TrioOffsets.lean).

### [`TrioOffsetstest.lean`](lean/unverified/TrioOffsetstest.lean)

**unverified (not standalone, imports `TrioCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioCut'

5 declarations are in [`TrioOffsetstest.lean`](lean/unverified/TrioOffsetstest.lean).

### [`TrioRatio.lean`](lean/unverified/TrioRatio.lean)

**unverified (not standalone, imports `PairAnchor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PairAnchor'

3 declarations are in [`TrioRatio.lean`](lean/unverified/TrioRatio.lean).

### [`TrioRatiotest.lean`](lean/unverified/TrioRatiotest.lean)

**unverified (not standalone, imports `PairAnchor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PairAnchor'

3 declarations are in [`TrioRatiotest.lean`](lean/unverified/TrioRatiotest.lean).

### [`TrioScale.lean`](lean/unverified/TrioScale.lean)

**unverified (not standalone, imports `TrioMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioMass'

4 declarations are in [`TrioScale.lean`](lean/unverified/TrioScale.lean).

### [`TrioScaletest.lean`](lean/unverified/TrioScaletest.lean)

**unverified (not standalone, imports `TrioMass.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TrioMass'

4 declarations are in [`TrioScaletest.lean`](lean/unverified/TrioScaletest.lean).

### [`TruncScale.lean`](lean/unverified/TruncScale.lean)

**unverified (not standalone, imports `Concentration.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Concentration'

5 declarations are in [`TruncScale.lean`](lean/unverified/TruncScale.lean).

### [`TruncScaletest.lean`](lean/unverified/TruncScaletest.lean)

**unverified (not standalone, imports `Concentration.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Concentration'

5 declarations are in [`TruncScaletest.lean`](lean/unverified/TruncScaletest.lean).

### [`TurnMod.lean`](lean/unverified/TurnMod.lean)

**unverified (not standalone, imports `LossTurn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossTurn'

3 declarations are in [`TurnMod.lean`](lean/unverified/TurnMod.lean).

### [`TurnModtest.lean`](lean/unverified/TurnModtest.lean)

**unverified (not standalone, imports `LossTurn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossTurn'

3 declarations are in [`TurnModtest.lean`](lean/unverified/TurnModtest.lean).

### [`TurnOuter.lean`](lean/unverified/TurnOuter.lean)

**unverified (not standalone, imports `TurnMod.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnMod'

3 declarations are in [`TurnOuter.lean`](lean/unverified/TurnOuter.lean).

### [`TurnOutertest.lean`](lean/unverified/TurnOutertest.lean)

**unverified (not standalone, imports `TurnMod.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnMod'

3 declarations are in [`TurnOutertest.lean`](lean/unverified/TurnOutertest.lean).

### [`TurnStraight.lean`](lean/unverified/TurnStraight.lean)

**unverified (not standalone, imports `TurnOuter.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnOuter'

3 declarations are in [`TurnStraight.lean`](lean/unverified/TurnStraight.lean).

### [`TurnStraighttest.lean`](lean/unverified/TurnStraighttest.lean)

**unverified (not standalone, imports `TurnOuter.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TurnOuter'

3 declarations are in [`TurnStraighttest.lean`](lean/unverified/TurnStraighttest.lean).

### [`TwinGuard.lean`](lean/unverified/TwinGuard.lean)

**unverified (not standalone, imports `GuardSlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GuardSlots'

2 declarations are in [`TwinGuard.lean`](lean/unverified/TwinGuard.lean).

### [`TwinGuardtest.lean`](lean/unverified/TwinGuardtest.lean)

**unverified (not standalone, imports `GuardSlots.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GuardSlots'

2 declarations are in [`TwinGuardtest.lean`](lean/unverified/TwinGuardtest.lean).

### [`TwinLetters.lean`](lean/unverified/TwinLetters.lean)

**unverified (not standalone, imports `TwinGuard.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwinGuard'

3 declarations are in [`TwinLetters.lean`](lean/unverified/TwinLetters.lean).

### [`TwinLetterstest.lean`](lean/unverified/TwinLetterstest.lean)

**unverified (not standalone, imports `TwinGuard.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwinGuard'

3 declarations are in [`TwinLetterstest.lean`](lean/unverified/TwinLetterstest.lean).

### [`ValProbe.lean`](lean/unverified/ValProbe.lean)

**unverified (not standalone, imports `PowerSized.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSized'

No named theorems or lemmas found.

### [`ValProbetest.lean`](lean/unverified/ValProbetest.lean)

**unverified (not standalone, imports `PowerSized.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSized'

No named theorems or lemmas found.

### [`Vec.lean`](lean/unverified/Vec.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

No named theorems or lemmas found.

### [`VecProof.lean`](lean/unverified/VecProof.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

2 declarations are in [`VecProof.lean`](lean/unverified/VecProof.lean).

### [`VecProoftest.lean`](lean/unverified/VecProoftest.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

2 declarations are in [`VecProoftest.lean`](lean/unverified/VecProoftest.lean).

### [`Vectest.lean`](lean/unverified/Vectest.lean)

**unverified (not standalone, imports `Asym.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Asym'

No named theorems or lemmas found.

### [`Volume.lean`](lean/unverified/Volume.lean)

**unverified (not standalone, imports `Seven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Seven'

6 declarations are in [`Volume.lean`](lean/unverified/Volume.lean).

### [`Volumetest.lean`](lean/unverified/Volumetest.lean)

**unverified (not standalone, imports `Seven.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Seven'

6 declarations are in [`Volumetest.lean`](lean/unverified/Volumetest.lean).

### [`Waits.lean`](lean/unverified/Waits.lean)

**unverified (not standalone, imports `RoundTwo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RoundTwo'

13 declarations are in [`Waits.lean`](lean/unverified/Waits.lean).

### [`Waitstest.lean`](lean/unverified/Waitstest.lean)

**unverified (not standalone, imports `RoundTwo.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RoundTwo'

13 declarations are in [`Waitstest.lean`](lean/unverified/Waitstest.lean).

### [`WeightPairs.lean`](lean/unverified/WeightPairs.lean)

**unverified (not standalone, imports `PowerSized.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSized'

2 declarations are in [`WeightPairs.lean`](lean/unverified/WeightPairs.lean).

### [`WeightPairstest.lean`](lean/unverified/WeightPairstest.lean)

**unverified (not standalone, imports `PowerSized.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PowerSized'

2 declarations are in [`WeightPairstest.lean`](lean/unverified/WeightPairstest.lean).

### [`Weighted.lean`](lean/unverified/Weighted.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

6 declarations are in [`Weighted.lean`](lean/unverified/Weighted.lean).

### [`WeightedAudit.lean`](lean/unverified/WeightedAudit.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

6 declarations are in [`WeightedAudit.lean`](lean/unverified/WeightedAudit.lean).

### [`WeightedCore.lean`](lean/unverified/WeightedCore.lean)

**unverified (not standalone, imports `Far.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Far'

4 declarations are in [`WeightedCore.lean`](lean/unverified/WeightedCore.lean).

### [`WeightedCoreInitial.lean`](lean/unverified/WeightedCoreInitial.lean)

**unverified (not standalone, imports `Far.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Far'

4 declarations are in [`WeightedCoreInitial.lean`](lean/unverified/WeightedCoreInitial.lean).

### [`WeightedCoretest.lean`](lean/unverified/WeightedCoretest.lean)

**unverified (not standalone, imports `Far.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Far'

4 declarations are in [`WeightedCoretest.lean`](lean/unverified/WeightedCoretest.lean).

### [`Weightedtest.lean`](lean/unverified/Weightedtest.lean)

**unverified (not standalone, imports `Rates.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rates'

6 declarations are in [`Weightedtest.lean`](lean/unverified/Weightedtest.lean).

### [`Width.lean`](lean/unverified/Width.lean)

**unverified (not standalone, imports `Letters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Letters'

23 declarations are in [`Width.lean`](lean/unverified/Width.lean).

### [`Widthtest.lean`](lean/unverified/Widthtest.lean)

**unverified (not standalone, imports `Letters.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Letters'

23 declarations are in [`Widthtest.lean`](lean/unverified/Widthtest.lean).

### [`WindowBound.lean`](lean/unverified/WindowBound.lean)

**unverified (not standalone, imports `LocalExpense.lean`, `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalExpense'

6 declarations are in [`WindowBound.lean`](lean/unverified/WindowBound.lean).

### [`WindowBoundtest.lean`](lean/unverified/WindowBoundtest.lean)

**unverified (not standalone, imports `LocalExpense.lean`, `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalExpense'

6 declarations are in [`WindowBoundtest.lean`](lean/unverified/WindowBoundtest.lean).

### [`Words.lean`](lean/unverified/Words.lean)

**unverified (not standalone, imports `Cells.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cells'

20 declarations are in [`Words.lean`](lean/unverified/Words.lean).

### [`Wordstest.lean`](lean/unverified/Wordstest.lean)

**unverified (not standalone, imports `Cells.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cells'

20 declarations are in [`Wordstest.lean`](lean/unverified/Wordstest.lean).

### [`all.lean`](lean/all.lean)

**verified.**

1,947 declarations are in [`all.lean`](lean/all.lean).

### [`anal.lean`](lean/unverified/anal.lean)

**unverified — fails.**

First error

> unknown tactic

2 declarations are in [`anal.lean`](lean/unverified/anal.lean).

### [`analhead.lean`](lean/analhead.lean)

**verified.**

53 declarations are in [`analhead.lean`](lean/analhead.lean).

### [`analtest.lean`](lean/analtest.lean)

**verified.**

55 declarations are in [`analtest.lean`](lean/analtest.lean).

### [`back.lean`](lean/unverified/back.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

7 declarations are in [`back.lean`](lean/unverified/back.lean).

### [`backhead.lean`](lean/backhead.lean)

**verified.**

19 declarations are in [`backhead.lean`](lean/backhead.lean).

### [`backtest.lean`](lean/backtest.lean)

**verified.**

32 declarations are in [`backtest.lean`](lean/backtest.lean).

### [`band.lean`](lean/unverified/band.lean)

**unverified — fails.**

First error

> Function expected at
>   Finset
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   ℕ
> 
> Hint: The identifier `Finset` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

3 declarations are in [`band.lean`](lean/unverified/band.lean).

### [`bandhead.lean`](lean/bandhead.lean)

**verified.**

No named theorems or lemmas found.

### [`bandtest.lean`](lean/bandtest.lean)

**verified.**

3 declarations are in [`bandtest.lean`](lean/bandtest.lean).

### [`bar.lean`](lean/unverified/bar.lean)

**unverified — fails.**

First error

> Invalid `end`: There is no current scope to end
> 
> Note: Scopes are introduced using `namespace` and `section`

5 declarations are in [`bar.lean`](lean/unverified/bar.lean).

### [`blocks.lean`](lean/unverified/blocks.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

6 declarations are in [`blocks.lean`](lean/unverified/blocks.lean).

### [`body.lean`](lean/unverified/body.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

35 declarations are in [`body.lean`](lean/unverified/body.lean).

### [`btest.lean`](lean/btest.lean)

**verified.**

14 declarations are in [`btest.lean`](lean/btest.lean).

### [`cert.lean`](lean/unverified/cert.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime`

1,851 declarations are in [`cert.lean`](lean/unverified/cert.lean).

### [`certlift.lean`](lean/unverified/certlift.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LT ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

1 declarations are in [`certlift.lean`](lean/unverified/certlift.lean).

### [`checkedcore.lean`](lean/unverified/checkedcore.lean)

**unverified — fails.**

First error

> 20-minute limit reached

7,296 declarations are in [`checkedcore.lean`](lean/unverified/checkedcore.lean).

### [`checkmore.lean`](lean/checkmore.lean)

**verified.**

59 declarations are in [`checkmore.lean`](lean/checkmore.lean).

### [`chunk.lean`](lean/unverified/chunk.lean)

**unverified — fails.**

First error

> Invalid `end`: There is no current scope to end
> 
> Note: Scopes are introduced using `namespace` and `section`

11 declarations are in [`chunk.lean`](lean/unverified/chunk.lean).

### [`chunkhead.lean`](lean/chunkhead.lean)

**verified.**

22 declarations are in [`chunkhead.lean`](lean/chunkhead.lean).

### [`chunktest.lean`](lean/chunktest.lean)

**verified.**

33 declarations are in [`chunktest.lean`](lean/chunktest.lean).

### [`combined.lean`](lean/combined.lean)

**verified.**

68 declarations are in [`combined.lean`](lean/combined.lean).

### [`combo.lean`](lean/unverified/combo.lean)

**unverified — fails.**

First error

> Invalid `end`: There is no current scope to end
> 
> Note: Scopes are introduced using `namespace` and `section`

8 declarations are in [`combo.lean`](lean/unverified/combo.lean).

### [`connect.lean`](lean/unverified/connect.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

3 declarations are in [`connect.lean`](lean/unverified/connect.lean).

### [`ctest.lean`](lean/ctest.lean)

**verified.**

1,863 declarations are in [`ctest.lean`](lean/ctest.lean).

### [`dense.lean`](lean/unverified/dense.lean)

**unverified — fails.**

First error

> Unknown identifier `Ico`

10 declarations are in [`dense.lean`](lean/unverified/dense.lean).

### [`densehead.lean`](lean/densehead.lean)

**verified.**

40 declarations are in [`densehead.lean`](lean/densehead.lean).

### [`densetest.lean`](lean/densetest.lean)

**verified.**

50 declarations are in [`densetest.lean`](lean/densetest.lean).

### [`endtest.lean`](lean/unverified/endtest.lean)

**unverified — fails · excluded sibling `Audited.lean`.**

First error

> unknown module prefix 'Audited'

9 declarations are in [`endtest.lean`](lean/unverified/endtest.lean).

### [`extra.lean`](lean/unverified/extra.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime`

5,256 declarations are in [`extra.lean`](lean/unverified/extra.lean).

### [`extraend.lean`](lean/unverified/extraend.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

3 declarations are in [`extraend.lean`](lean/unverified/extraend.lean).

### [`finaltest.lean`](lean/unverified/finaltest.lean)

**unverified — fails.**

First error

> unknown tactic

3 declarations are in [`finaltest.lean`](lean/unverified/finaltest.lean).

### [`gap.lean`](lean/unverified/gap.lean)

**unverified — fails.**

First error

> unknown tactic

5 declarations are in [`gap.lean`](lean/unverified/gap.lean).

### [`gaphead.lean`](lean/gaphead.lean)

**verified.**

55 declarations are in [`gaphead.lean`](lean/gaphead.lean).

### [`gaptest.lean`](lean/gaptest.lean)

**verified.**

60 declarations are in [`gaptest.lean`](lean/gaptest.lean).

### [`giant.lean`](lean/unverified/giant.lean)

**unverified — fails.**

First error

> Invalid `end`: There is no current scope to end
> 
> Note: Scopes are introduced using `namespace` and `section`

5 declarations are in [`giant.lean`](lean/unverified/giant.lean).

### [`gtest.lean`](lean/gtest.lean)

**verified.**

45 declarations are in [`gtest.lean`](lean/gtest.lean).

### [`head.lean`](lean/head.lean)

**verified.**

No named theorems or lemmas found.

### [`heavyend.lean`](lean/unverified/heavyend.lean)

**unverified — fails.**

First error

> Function expected at
>   Cycle
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   b

2 declarations are in [`heavyend.lean`](lean/unverified/heavyend.lean).

### [`heavyfinal.lean`](lean/unverified/heavyfinal.lean)

**unverified — fails.**

First error

> unknown tactic

1 declarations are in [`heavyfinal.lean`](lean/unverified/heavyfinal.lean).

### [`heavytest.lean`](lean/heavytest.lean)

**verified.**

35 declarations are in [`heavytest.lean`](lean/heavytest.lean).

### [`keyaudit.lean`](lean/unverified/keyaudit.lean)

**unverified (not standalone, imports `latest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'latest'

No named theorems or lemmas found.

### [`latest.lean`](lean/unverified/latest.lean)

**unverified — fails · excluded sibling `Audited.lean`.**

First error

> unknown module prefix 'Audited'

3 declarations are in [`latest.lean`](lean/unverified/latest.lean).

### [`lifttest.lean`](lean/lifttest.lean)

**verified.**

7 declarations are in [`lifttest.lean`](lean/lifttest.lean).

### [`local.lean`](lean/unverified/local.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

5 declarations are in [`local.lean`](lean/unverified/local.lean).

### [`localtest.lean`](lean/localtest.lean)

**verified.**

11 declarations are in [`localtest.lean`](lean/localtest.lean).

### [`long.lean`](lean/unverified/long.lean)

**unverified — fails.**

First error

> 20-minute limit reached

7,291 declarations are in [`long.lean`](lean/unverified/long.lean).

### [`longtest.lean`](lean/unverified/longtest.lean)

**unverified — fails.**

First error

> 20-minute limit reached

7,291 declarations are in [`longtest.lean`](lean/unverified/longtest.lean).

### [`lq.lean`](lean/unverified/lq.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.log_le_iff_le_pow`

No named theorems or lemmas found.

### [`m2.lean`](lean/unverified/m2.lean)

**unverified — fails.**

First error

> Function expected at
>   X
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   b
> 
> Hint: The identifier `X` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

8 declarations are in [`m2.lean`](lean/unverified/m2.lean).

### [`mass.lean`](lean/unverified/mass.lean)

**unverified — fails.**

First error

> Function expected at
>   X
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   b
> 
> Hint: The identifier `X` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

8 declarations are in [`mass.lean`](lean/unverified/mass.lean).

### [`mbtest.lean`](lean/mbtest.lean)

**verified.**

45 declarations are in [`mbtest.lean`](lean/mbtest.lean).

### [`more.lean`](lean/unverified/more.lean)

**unverified — fails.**

First error

> Function expected at
>   Cycle
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   b

15 declarations are in [`more.lean`](lean/unverified/more.lean).

### [`original.lean`](lean/unverified/original.lean)

**unverified — fails.**

First error

> unknown tactic

1 declarations are in [`original.lean`](lean/unverified/original.lean).

### [`pairlast.lean`](lean/unverified/pairlast.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

1 declarations are in [`pairlast.lean`](lean/unverified/pairlast.lean).

### [`part2.lean`](lean/unverified/part2.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

1,020 declarations are in [`part2.lean`](lean/unverified/part2.lean).

### [`part2pre.lean`](lean/unverified/part2pre.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

1,014 declarations are in [`part2pre.lean`](lean/unverified/part2pre.lean).

### [`part3.lean`](lean/unverified/part3.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

312 declarations are in [`part3.lean`](lean/unverified/part3.lean).

### [`part3a.lean`](lean/unverified/part3a.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

83 declarations are in [`part3a.lean`](lean/unverified/part3a.lean).

### [`part3b.lean`](lean/unverified/part3b.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

155 declarations are in [`part3b.lean`](lean/unverified/part3b.lean).

### [`part3c.lean`](lean/unverified/part3c.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

209 declarations are in [`part3c.lean`](lean/unverified/part3c.lean).

### [`part3d.lean`](lean/unverified/part3d.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

263 declarations are in [`part3d.lean`](lean/unverified/part3d.lean).

### [`part3e.lean`](lean/unverified/part3e.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

299 declarations are in [`part3e.lean`](lean/unverified/part3e.lean).

### [`part3f.lean`](lean/unverified/part3f.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

308 declarations are in [`part3f.lean`](lean/unverified/part3f.lean).

### [`part4.lean`](lean/unverified/part4.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

336 declarations are in [`part4.lean`](lean/unverified/part4.lean).

### [`part5.lean`](lean/unverified/part5.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

319 declarations are in [`part5.lean`](lean/unverified/part5.lean).

### [`part6.lean`](lean/unverified/part6.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

352 declarations are in [`part6.lean`](lean/unverified/part6.lean).

### [`part6a.lean`](lean/unverified/part6a.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

207 declarations are in [`part6a.lean`](lean/unverified/part6a.lean).

### [`pl.lean`](lean/unverified/pl.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Prime`

956 declarations are in [`pl.lean`](lean/unverified/pl.lean).

### [`powers.lean`](lean/unverified/powers.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

11 declarations are in [`powers.lean`](lean/unverified/powers.lean).

### [`powerstest.lean`](lean/powerstest.lean)

**verified.**

22 declarations are in [`powerstest.lean`](lean/powerstest.lean).

### [`pratt.lean`](lean/unverified/pratt.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

3 declarations are in [`pratt.lean`](lean/unverified/pratt.lean).

### [`ptest.lean`](lean/ptest.lean)

**verified.**

959 declarations are in [`ptest.lean`](lean/ptest.lean).

### [`qcheck.lean`](lean/unverified/qcheck.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.exists_mul_modEq_one_of_coprime`

No named theorems or lemmas found.

### [`query.lean`](lean/unverified/query.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.minFac_le_sqrt`

No named theorems or lemmas found.

### [`query2.lean`](lean/unverified/query2.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Coprime.exists_mul_mod_eq_one`

No named theorems or lemmas found.

### [`rem.lean`](lean/unverified/rem.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

6 declarations are in [`rem.lean`](lean/unverified/rem.lean).

### [`remhead.lean`](lean/remhead.lean)

**verified.**

22 declarations are in [`remhead.lean`](lean/remhead.lean).

### [`remtest.lean`](lean/remtest.lean)

**verified.**

25 declarations are in [`remtest.lean`](lean/remtest.lean).

### [`robust.lean`](lean/unverified/robust.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

2 declarations are in [`robust.lean`](lean/unverified/robust.lean).

### [`robusttest.lean`](lean/unverified/robusttest.lean)

**unverified — fails · excluded sibling `Audited.lean`.**

First error

> unknown module prefix 'Audited'

11 declarations are in [`robusttest.lean`](lean/unverified/robusttest.lean).

### [`root.lean`](lean/unverified/root.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   Dvd ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

7 declarations are in [`root.lean`](lean/unverified/root.lean).

### [`roothead.lean`](lean/roothead.lean)

**verified.**

32 declarations are in [`roothead.lean`](lean/roothead.lean).

### [`roottest.lean`](lean/roottest.lean)

**verified.**

39 declarations are in [`roottest.lean`](lean/roottest.lean).

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

9,653 declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

### [`salvage1.lean`](lean/unverified/salvage1.lean)

**unverified — fails.**

First error

> 20-minute limit reached

7,308 declarations are in [`salvage1.lean`](lean/unverified/salvage1.lean).

### [`salvage2.lean`](lean/unverified/salvage2.lean)

**unverified — fails.**

First error

> 20-minute limit reached

8,332 declarations are in [`salvage2.lean`](lean/unverified/salvage2.lean).

### [`salvage3.lean`](lean/unverified/salvage3.lean)

**unverified — fails.**

First error

> 20-minute limit reached

8,646 declarations are in [`salvage3.lean`](lean/unverified/salvage3.lean).

### [`salvage4.lean`](lean/unverified/salvage4.lean)

**unverified — fails.**

First error

> 20-minute limit reached

8,982 declarations are in [`salvage4.lean`](lean/unverified/salvage4.lean).

### [`salvage5.lean`](lean/unverified/salvage5.lean)

**unverified — fails.**

First error

> 20-minute limit reached

9,301 declarations are in [`salvage5.lean`](lean/unverified/salvage5.lean).

### [`sample.lean`](lean/unverified/sample.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ
>     27161885660626546482064713145898190528177019759897582889854131136016626289423321875915534997554101224910385699163360407903703557297907141920073445365264649371884949328785434887988532886780762112414343733167436040490498798365436925439094843295087533156764815110048431577921755960138425397459525297051421772157278973568066702766505805494575091779960778225333345103695345332565954916603305686939204679772092259584519631792550366971908092072790594611141300684591800105678008048084419521467239459270973413619859908680135935092253147303843020580960581328451462324351125878951616646514220472295885912212271999580396967386112220001105761934702450750140488811740957357602140994659951345942129265818050807955469136086491686352583197638471575633453345718758448533570529244942981331377329687125329366974847610762546859162510341268531411835729036817849658

2 declarations are in [`sample.lean`](lean/unverified/sample.lean).

### [`sampletest.lean`](lean/sampletest.lean)

**verified.**

9 declarations are in [`sampletest.lean`](lean/sampletest.lean).

### [`suffix.lean`](lean/unverified/suffix.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261310`

9 declarations are in [`suffix.lean`](lean/unverified/suffix.lean).

### [`test.lean`](lean/test.lean)

**verified.**

40 declarations are in [`test.lean`](lean/test.lean).

### [`traceend.lean`](lean/unverified/traceend.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

3 declarations are in [`traceend.lean`](lean/unverified/traceend.lean).

### [`tree.lean`](lean/unverified/tree.lean)

**unverified — fails.**

First error

> Invalid `end`: There is no current scope to end
> 
> Note: Scopes are introduced using `namespace` and `section`

15 declarations are in [`tree.lean`](lean/unverified/tree.lean).

### [`tri.lean`](lean/unverified/tri.lean)

**unverified — fails.**

First error

> unknown namespace `Finset`

5 declarations are in [`tri.lean`](lean/unverified/tri.lean).

### [`trial.lean`](lean/trial.lean)

**verified.**

48 declarations are in [`trial.lean`](lean/trial.lean).

### [`trihead.lean`](lean/trihead.lean)

**verified.**

7 declarations are in [`trihead.lean`](lean/trihead.lean).

### [`trim.lean`](lean/unverified/trim.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

3 declarations are in [`trim.lean`](lean/unverified/trim.lean).

### [`trimhead.lean`](lean/trimhead.lean)

**verified.**

39 declarations are in [`trimhead.lean`](lean/trimhead.lean).

### [`trimtest.lean`](lean/trimtest.lean)

**verified.**

42 declarations are in [`trimtest.lean`](lean/trimtest.lean).

### [`tritest.lean`](lean/tritest.lean)

**verified.**

12 declarations are in [`tritest.lean`](lean/tritest.lean).

### [`ttest.lean`](lean/ttest.lean)

**verified.**

55 declarations are in [`ttest.lean`](lean/ttest.lean).

### [`two.lean`](lean/unverified/two.lean)

**unverified — fails.**

First error

> Function expected at
>   Cycle
> but this term has type
>   ?m.2
> 
> Note: Expected a function because this term is being applied to the argument
>   b

5 declarations are in [`two.lean`](lean/unverified/two.lean).

### [`twoTest.lean`](lean/twoTest.lean)

**verified.**

50 declarations are in [`twoTest.lean`](lean/twoTest.lean).

### [`verified36.lean`](lean/verified36.lean)

**verified.**

1,947 declarations are in [`verified36.lean`](lean/verified36.lean).

### [`verified49.lean`](lean/verified49.lean)

**verified.**

4,053 declarations are in [`verified49.lean`](lean/verified49.lean).

### [`verified53.lean`](lean/unverified/verified53.lean)

**unverified — fails.**

First error

> 20-minute limit reached

5,881 declarations are in [`verified53.lean`](lean/unverified/verified53.lean).

### [`verified58.lean`](lean/verified58.lean)

**verified.**

6,259 declarations are in [`verified58.lean`](lean/verified58.lean).

### [`verified58b.lean`](lean/verified58b.lean)

**verified.**

6,286 declarations are in [`verified58b.lean`](lean/verified58b.lean).

### [`verified61.lean`](lean/unverified/verified61.lean)

**unverified — fails.**

First error

> 20-minute limit reached

7,291 declarations are in [`verified61.lean`](lean/unverified/verified61.lean).

## Beaten and unfiled work

- [`oeis-a261310.lean`](unfiled/oeis-a261310.lean) · unfiled · Proof attempt for A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1. · `type_of% @OMA.S_oeis_a261310.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
