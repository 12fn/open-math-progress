# oeis-a225551

A225551: Longest checkmate in king and queen versus king endgame on an n X n chessboard.

[Left to Solve](https://lefttosolve.com/p/oeis-a225551) · [OEIS A225551](https://oeis.org/A225551)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:03:37Z
- Time spent · 146 min
- Outcome · released (gap)

**Approach.** Put L(n)=n-2+floor((n-1)/2). Prove the upper budget n-2+R(n,w), where R is the Chebyshev distance of the white king from the central square or four central squares. Prove a matching lower bound for WK=(0,0), Q=(1,0), BK=(c,c), c=floor((n+1)/2). Explore exact retrograde distances, centralization, alternating king and queen phases, distance-plus-edge-margin potentials, board extension, and restricted defensive bands.

**Where it broke.** The lemma upper_of_central_exceptions reduces the upper bound to positions with central white king, kings at Chebyshev distance at most two, black king on an edge, or queen occupying the canonical centering destination. A uniform strategy with budget n-2+R is still missing for these exceptional positions. Independently, no adaptive Black defense proves not Win n k (0,0) (1,0) (c,c) for every k<L(n). These are the two unproved hypotheses of formula_of_central_bound; finite retrograde tables cannot discharge their universal quantifiers.

**Salvage.** `OMA.S_oeis_a225551.attacked_aligned`, `OMA.S_oeis_a225551.escape_left`, `OMA.S_oeis_a225551.escape_local`, `OMA.S_oeis_a225551.interior_has_reply`, `OMA.S_oeis_a225551.no_reply_on_edge`, `OMA.S_oeis_a225551.kadj_comm`, `OMA.S_oeis_a225551.white_preserves_separation`, `OMA.S_oeis_a225551.not_win_of_margin`, `OMA.S_oeis_a225551.margin_lt_of_win`, `OMA.S_oeis_a225551.checked_quadrant_escape`, `OMA.S_oeis_a225551.checked_local_escape`, `OMA.S_oeis_a225551.checked_far_has_reply`, `OMA.S_oeis_a225551.mate_requires_near_king`, `OMA.S_oeis_a225551.finite_least_budgets`, `OMA.S_oeis_a225551.onboard_finite`, `OMA.S_oeis_a225551.finite_lengths`, `OMA.S_oeis_a225551.lengths_bddAbove`, `OMA.S_oeis_a225551.longest_attained`, `OMA.S_oeis_a225551.mate_one_example`, `OMA.S_oeis_a225551.one_le_a`, `OMA.S_oeis_a225551.a_attained`, `OMA.S_oeis_a225551.win_transport`, `OMA.S_oeis_a225551.dirs_swap`, `OMA.S_oeis_a225551.slide_swap`, `OMA.S_oeis_a225551.attacked_swap`, `OMA.S_oeis_a225551.onboard_swap`, `OMA.S_oeis_a225551.kadj_swap`, `OMA.S_oeis_a225551.bmove_swap`, `OMA.S_oeis_a225551.wmove_swap`, `OMA.S_oeis_a225551.win_swap`, `OMA.S_oeis_a225551.flipX_involutive`, `OMA.S_oeis_a225551.flipX_flipX`, `OMA.S_oeis_a225551.flipX_inj`, `OMA.S_oeis_a225551.flipX_eq_iff`, `OMA.S_oeis_a225551.dirs_flipX`, `OMA.S_oeis_a225551.slide_flipX`, `OMA.S_oeis_a225551.attacked_flipX`, `OMA.S_oeis_a225551.onboard_flipX`, `OMA.S_oeis_a225551.kadj_flipX`, `OMA.S_oeis_a225551.bmove_flipX`, `OMA.S_oeis_a225551.wmove_flipX`, `OMA.S_oeis_a225551.win_flipX`, `OMA.S_oeis_a225551.axisStep_distance`, `OMA.S_oeis_a225551.axisStep_onboard`, `OMA.S_oeis_a225551.axisRadius_step`, `OMA.S_oeis_a225551.centralRadius_nonneg`, `OMA.S_oeis_a225551.centralStep_radius`, `OMA.S_oeis_a225551.centralStep_legal`, `OMA.S_oeis_a225551.centralRadius_le`, `OMA.S_oeis_a225551.extremal_start`, `OMA.S_oeis_a225551.formula_of_central_bound`, `OMA.S_oeis_a225551.adjacent_queen_attacks`, `OMA.S_oeis_a225551.quiet_no_queen_capture`, `OMA.S_oeis_a225551.centering_stalemate_example`, `OMA.S_oeis_a225551.slide_free_row`, `OMA.S_oeis_a225551.slide_free_col`, `OMA.S_oeis_a225551.quiet_clear_axis`, `OMA.S_oeis_a225551.park_queen_on_edge`, `OMA.S_oeis_a225551.win_succ`, `OMA.S_oeis_a225551.win_mono`, `OMA.S_oeis_a225551.reply_start`, `OMA.S_oeis_a225551.least_budget_reply`, `OMA.S_oeis_a225551.shorter_least_budget`, `OMA.S_oeis_a225551.boardCode_injective`, `OMA.S_oeis_a225551.least_budget_le_positions`, `OMA.S_oeis_a225551.a_le_positions`, `OMA.S_oeis_a225551.no_reply_covers_neighbor`, `OMA.S_oeis_a225551.left_edge_mate_shape`, `OMA.S_oeis_a225551.kadj_cases`, `OMA.S_oeis_a225551.upper_of_central_exceptions`, `OMA.S_oeis_a225551.left_edge_mate_of_shape`, `OMA.S_oeis_a225551.edgeMargin_nonneg`, `OMA.S_oeis_a225551.edgeMargin_le_half`, `OMA.S_oeis_a225551.kingDistance_add_edgeMargin_le`, `OMA.S_oeis_a225551.distance_margin_cap`, `OMA.S_oeis_a225551.corner_mate_shape`, `OMA.S_oeis_a225551.king_corner_cannot_mate`, `OMA.S_oeis_a225551.cert_0`, `OMA.S_oeis_a225551.cert_1`, `OMA.S_oeis_a225551.cert_2`, `OMA.S_oeis_a225551.cert_3`, `OMA.S_oeis_a225551.cert_4`, `OMA.S_oeis_a225551.cert_5`, `OMA.S_oeis_a225551.cert_6`, `OMA.S_oeis_a225551.cert_7`, `OMA.S_oeis_a225551.cert_8`, `OMA.S_oeis_a225551.cert_9`, `OMA.S_oeis_a225551.cert_10`, `OMA.S_oeis_a225551.cert_11`, `OMA.S_oeis_a225551.cert_12`, `OMA.S_oeis_a225551.cert_13`, `OMA.S_oeis_a225551.cert_14`, `OMA.S_oeis_a225551.cert_15`, `OMA.S_oeis_a225551.cert_16`, `OMA.S_oeis_a225551.cert_17`, `OMA.S_oeis_a225551.cert_18`, `OMA.S_oeis_a225551.cert_19`, `OMA.S_oeis_a225551.cert_20`, `OMA.S_oeis_a225551.cert_21`, `OMA.S_oeis_a225551.cert_22`, `OMA.S_oeis_a225551.cert_23`, `OMA.S_oeis_a225551.cert_24`, `OMA.S_oeis_a225551.cert_25`, `OMA.S_oeis_a225551.cert_26`, `OMA.S_oeis_a225551.cert_27`, `OMA.S_oeis_a225551.cert_28`, `OMA.S_oeis_a225551.cert_29`, `OMA.S_oeis_a225551.cert_30`, `OMA.S_oeis_a225551.cert_31`, `OMA.S_oeis_a225551.cert_32`, `OMA.S_oeis_a225551.cert_33`, `OMA.S_oeis_a225551.cert_34`, `OMA.S_oeis_a225551.cert_35`, `OMA.S_oeis_a225551.cert_36`, `OMA.S_oeis_a225551.cert_37`, `OMA.S_oeis_a225551.cert_38`, `OMA.S_oeis_a225551.cert_39`, `OMA.S_oeis_a225551.cert_40`, `OMA.S_oeis_a225551.cert_41`, `OMA.S_oeis_a225551.cert_42`, `OMA.S_oeis_a225551.cert_43`, `OMA.S_oeis_a225551.cert_44`, `OMA.S_oeis_a225551.cert_45`, `OMA.S_oeis_a225551.cert_46`, `OMA.S_oeis_a225551.cert_47`, `OMA.S_oeis_a225551.cert_48`, `OMA.S_oeis_a225551.cert_49`, `OMA.S_oeis_a225551.cert_50`, `OMA.S_oeis_a225551.cert_51`, `OMA.S_oeis_a225551.cert_52`, `OMA.S_oeis_a225551.cert_53`, `OMA.S_oeis_a225551.cert_54`, `OMA.S_oeis_a225551.cert_55`, `OMA.S_oeis_a225551.cert_56`, `OMA.S_oeis_a225551.cert_57`, `OMA.S_oeis_a225551.cert_58`, `OMA.S_oeis_a225551.cert_59`, `OMA.S_oeis_a225551.cert_60`, `OMA.S_oeis_a225551.cert_61`, `OMA.S_oeis_a225551.cert_62`, `OMA.S_oeis_a225551.cert_63`, `OMA.S_oeis_a225551.cert_64`, `OMA.S_oeis_a225551.cert_65`, `OMA.S_oeis_a225551.cert_66`, `OMA.S_oeis_a225551.cert_67`, `OMA.S_oeis_a225551.cert_68`, `OMA.S_oeis_a225551.cert_69`, `OMA.S_oeis_a225551.cert_70`, `OMA.S_oeis_a225551.cert_71`, `OMA.S_oeis_a225551.cert_72`, `OMA.S_oeis_a225551.cert_73`, `OMA.S_oeis_a225551.cert_74`, `OMA.S_oeis_a225551.cert_75`, `OMA.S_oeis_a225551.cert_76`, `OMA.S_oeis_a225551.cert_77`, `OMA.S_oeis_a225551.cert_78`, `OMA.S_oeis_a225551.cert_79`, `OMA.S_oeis_a225551.cert_80`, `OMA.S_oeis_a225551.cert_81`, `OMA.S_oeis_a225551.cert_82`, `OMA.S_oeis_a225551.cert_83`, `OMA.S_oeis_a225551.cert_84`, `OMA.S_oeis_a225551.cert_85`, `OMA.S_oeis_a225551.cert_86`, `OMA.S_oeis_a225551.cert_87`, `OMA.S_oeis_a225551.cert_88`, `OMA.S_oeis_a225551.cert_89`, `OMA.S_oeis_a225551.cert_90`, `OMA.S_oeis_a225551.cert_91`, `OMA.S_oeis_a225551.cert_92`, `OMA.S_oeis_a225551.cert_93`, `OMA.S_oeis_a225551.cert_94`, `OMA.S_oeis_a225551.cert_95`, `OMA.S_oeis_a225551.cert_96`, `OMA.S_oeis_a225551.cert_97`, `OMA.S_oeis_a225551.cert_98`, `OMA.S_oeis_a225551.cert_99`, `OMA.S_oeis_a225551.cert_100`, `OMA.S_oeis_a225551.cert_101`, `OMA.S_oeis_a225551.cert_102`, `OMA.S_oeis_a225551.cert_103`, `OMA.S_oeis_a225551.cert_104`, `OMA.S_oeis_a225551.cert_105`, `OMA.S_oeis_a225551.cert_106`, `OMA.S_oeis_a225551.cert_107`, `OMA.S_oeis_a225551.cert_108`, `OMA.S_oeis_a225551.cert_109`, `OMA.S_oeis_a225551.cert_110`, `OMA.S_oeis_a225551.cert_111`, `OMA.S_oeis_a225551.cert_112`, `OMA.S_oeis_a225551.cert_113`, `OMA.S_oeis_a225551.cert_114`, `OMA.S_oeis_a225551.cert_115`, `OMA.S_oeis_a225551.cert_116`, `OMA.S_oeis_a225551.cert_117`, `OMA.S_oeis_a225551.cert_118`, `OMA.S_oeis_a225551.cert_119`, `OMA.S_oeis_a225551.cert_120`, `OMA.S_oeis_a225551.cert_121`, `OMA.S_oeis_a225551.cert_122`, `OMA.S_oeis_a225551.cert_123`, `OMA.S_oeis_a225551.cert_124`, `OMA.S_oeis_a225551.cert_125`, `OMA.S_oeis_a225551.cert_126`, `OMA.S_oeis_a225551.cert_127`, `OMA.S_oeis_a225551.cert_128`, `OMA.S_oeis_a225551.cert_129`, `OMA.S_oeis_a225551.cert_130`, `OMA.S_oeis_a225551.cert_131`, `OMA.S_oeis_a225551.cert_132`, `OMA.S_oeis_a225551.cert_133`, `OMA.S_oeis_a225551.cert_134`, `OMA.S_oeis_a225551.cert_135`, `OMA.S_oeis_a225551.cert_136`, `OMA.S_oeis_a225551.cert_137`, `OMA.S_oeis_a225551.cert_138`, `OMA.S_oeis_a225551.cert_139`, `OMA.S_oeis_a225551.cert_140`, `OMA.S_oeis_a225551.cert_141`, `OMA.S_oeis_a225551.cert_142`, `OMA.S_oeis_a225551.cert_143`, `OMA.S_oeis_a225551.cert_144`, `OMA.S_oeis_a225551.cert_145`, `OMA.S_oeis_a225551.cert_146`, `OMA.S_oeis_a225551.cert_147`, `OMA.S_oeis_a225551.cert_148`, `OMA.S_oeis_a225551.cert_149`, `OMA.S_oeis_a225551.cert_150`, `OMA.S_oeis_a225551.cert_151`, `OMA.S_oeis_a225551.cert_152`, `OMA.S_oeis_a225551.cert_153`, `OMA.S_oeis_a225551.cert_154`, `OMA.S_oeis_a225551.cert_155`, `OMA.S_oeis_a225551.cert_156`, `OMA.S_oeis_a225551.cert_157`, `OMA.S_oeis_a225551.cert_158`, `OMA.S_oeis_a225551.cert_159`, `OMA.S_oeis_a225551.cert_160`, `OMA.S_oeis_a225551.cert_161`, `OMA.S_oeis_a225551.cert_162`, `OMA.S_oeis_a225551.cert_163`, `OMA.S_oeis_a225551.cert_164`, `OMA.S_oeis_a225551.cert_165`, `OMA.S_oeis_a225551.cert_166`, `OMA.S_oeis_a225551.cert_167`, `OMA.S_oeis_a225551.cert_168`, `OMA.S_oeis_a225551.cert_169`, `OMA.S_oeis_a225551.cert_170`, `OMA.S_oeis_a225551.cert_171`, `OMA.S_oeis_a225551.cert_172`, `OMA.S_oeis_a225551.cert_173`, `OMA.S_oeis_a225551.cert_174`, `OMA.S_oeis_a225551.cert_175`, `OMA.S_oeis_a225551.cert_176`, `OMA.S_oeis_a225551.cert_177`, `OMA.S_oeis_a225551.cert_178`, `OMA.S_oeis_a225551.cert_179`, `OMA.S_oeis_a225551.cert_180`, `OMA.S_oeis_a225551.cert_181`, `OMA.S_oeis_a225551.cert_182`, `OMA.S_oeis_a225551.cert_183`, `OMA.S_oeis_a225551.cert_184`, `OMA.S_oeis_a225551.cert_185`, `OMA.S_oeis_a225551.cert_186`, `OMA.S_oeis_a225551.cert_187`, `OMA.S_oeis_a225551.cert_188`, `OMA.S_oeis_a225551.cert_189`, `OMA.S_oeis_a225551.cert_190`, `OMA.S_oeis_a225551.cert_191`, `OMA.S_oeis_a225551.cert_192`, `OMA.S_oeis_a225551.cert_193`, `OMA.S_oeis_a225551.cert_194`, `OMA.S_oeis_a225551.cert_195`, `OMA.S_oeis_a225551.cert_196`, `OMA.S_oeis_a225551.cert_197`, `OMA.S_oeis_a225551.cert_198`, `OMA.S_oeis_a225551.cert_199`, `OMA.S_oeis_a225551.cert_200`, `OMA.S_oeis_a225551.cert_201`, `OMA.S_oeis_a225551.cert_202`, `OMA.S_oeis_a225551.cert_203`, `OMA.S_oeis_a225551.cert_204`, `OMA.S_oeis_a225551.cert_205`, `OMA.S_oeis_a225551.cert_206`, `OMA.S_oeis_a225551.cert_207`, `OMA.S_oeis_a225551.cert_208`, `OMA.S_oeis_a225551.cert_209`, `OMA.S_oeis_a225551.cert_210`, `OMA.S_oeis_a225551.cert_211`, `OMA.S_oeis_a225551.cert_212`, `OMA.S_oeis_a225551.cert_213`, `OMA.S_oeis_a225551.cert_214`, `OMA.S_oeis_a225551.cert_215`, `OMA.S_oeis_a225551.cert_216`, `OMA.S_oeis_a225551.cert_217`, `OMA.S_oeis_a225551.cert_218`, `OMA.S_oeis_a225551.cert_219`, `OMA.S_oeis_a225551.cert_220`, `OMA.S_oeis_a225551.cert_221`, `OMA.S_oeis_a225551.cert_222`, `OMA.S_oeis_a225551.cert_223`, `OMA.S_oeis_a225551.cert_224`, `OMA.S_oeis_a225551.cert_225`, `OMA.S_oeis_a225551.cert_226`, `OMA.S_oeis_a225551.cert_227`, `OMA.S_oeis_a225551.cert_228`, `OMA.S_oeis_a225551.cert_229`, `OMA.S_oeis_a225551.cert_230`, `OMA.S_oeis_a225551.cert_231`, `OMA.S_oeis_a225551.cert_232`, `OMA.S_oeis_a225551.cert_233`, `OMA.S_oeis_a225551.cert_234`, `OMA.S_oeis_a225551.cert_235`, `OMA.S_oeis_a225551.cert_236`, `OMA.S_oeis_a225551.cert_237`, `OMA.S_oeis_a225551.cert_238`, `OMA.S_oeis_a225551.cert_239`, `OMA.S_oeis_a225551.cert_240`, `OMA.S_oeis_a225551.cert_241`, `OMA.S_oeis_a225551.cert_242`, `OMA.S_oeis_a225551.cert_243`, `OMA.S_oeis_a225551.cert_244`, `OMA.S_oeis_a225551.cert_245`, `OMA.S_oeis_a225551.cert_246`, `OMA.S_oeis_a225551.cert_247`, `OMA.S_oeis_a225551.cert_248`, `OMA.S_oeis_a225551.cert_249`, `OMA.S_oeis_a225551.cert_250`, `OMA.S_oeis_a225551.cert_251`, `OMA.S_oeis_a225551.cert_252`, `OMA.S_oeis_a225551.cert_253`, `OMA.S_oeis_a225551.cert_254`, `OMA.S_oeis_a225551.cert_255`, `OMA.S_oeis_a225551.cert_256`, `OMA.S_oeis_a225551.cert_257`, `OMA.S_oeis_a225551.cert_258`, `OMA.S_oeis_a225551.cert_259`, `OMA.S_oeis_a225551.cert_260`, `OMA.S_oeis_a225551.cert_261`, `OMA.S_oeis_a225551.cert_262`, `OMA.S_oeis_a225551.cert_263`, `OMA.S_oeis_a225551.cert_264`, `OMA.S_oeis_a225551.cert_265`, `OMA.S_oeis_a225551.cert_266`, `OMA.S_oeis_a225551.cert_267`, `OMA.S_oeis_a225551.cert_268`, `OMA.S_oeis_a225551.cert_269`, `OMA.S_oeis_a225551.cert_270`, `OMA.S_oeis_a225551.cert_271`, `OMA.S_oeis_a225551.cert_272`, `OMA.S_oeis_a225551.cert_273`, `OMA.S_oeis_a225551.cert_274`, `OMA.S_oeis_a225551.cert_275`, `OMA.S_oeis_a225551.cert_276`, `OMA.S_oeis_a225551.cert_277`, `OMA.S_oeis_a225551.cert_278`, `OMA.S_oeis_a225551.cert_279`, `OMA.S_oeis_a225551.cert_280`, `OMA.S_oeis_a225551.cert_281`, `OMA.S_oeis_a225551.cert_282`, `OMA.S_oeis_a225551.cert_283`, `OMA.S_oeis_a225551.cert_284`, `OMA.S_oeis_a225551.cert_285`, `OMA.S_oeis_a225551.cert_286`, `OMA.S_oeis_a225551.cert_287`, `OMA.S_oeis_a225551.cert_288`, `OMA.S_oeis_a225551.cert_289`, `OMA.S_oeis_a225551.cert_290`, `OMA.S_oeis_a225551.cert_291`, `OMA.S_oeis_a225551.cert_292`, `OMA.S_oeis_a225551.cert_293`, `OMA.S_oeis_a225551.cert_294`, `OMA.S_oeis_a225551.cert_295`, `OMA.S_oeis_a225551.cert_296`, `OMA.S_oeis_a225551.cert_297`, `OMA.S_oeis_a225551.cert_298`, `OMA.S_oeis_a225551.cert_299`, `OMA.S_oeis_a225551.cert_300`, `OMA.S_oeis_a225551.cert_301`, `OMA.S_oeis_a225551.cert_302`, `OMA.S_oeis_a225551.cert_303`, `OMA.S_oeis_a225551.cert_304`, `OMA.S_oeis_a225551.cert_305`, `OMA.S_oeis_a225551.cert_306`, `OMA.S_oeis_a225551.cert_307`, `OMA.S_oeis_a225551.cert_308`, `OMA.S_oeis_a225551.cert_309`, `OMA.S_oeis_a225551.cert_310`, `OMA.S_oeis_a225551.cert_311`, `OMA.S_oeis_a225551.cert_312`, `OMA.S_oeis_a225551.cert_313`, `OMA.S_oeis_a225551.cert_314`, `OMA.S_oeis_a225551.cert_315`, `OMA.S_oeis_a225551.cert_316`, `OMA.S_oeis_a225551.cert_317`, `OMA.S_oeis_a225551.cert_318`, `OMA.S_oeis_a225551.cert_319`, `OMA.S_oeis_a225551.cert_320`, `OMA.S_oeis_a225551.cert_321`, `OMA.S_oeis_a225551.cert_322`, `OMA.S_oeis_a225551.cert_323`, `OMA.S_oeis_a225551.cert_324`, `OMA.S_oeis_a225551.cert_325`, `OMA.S_oeis_a225551.cert_326`, `OMA.S_oeis_a225551.cert_327`, `OMA.S_oeis_a225551.cert_328`, `OMA.S_oeis_a225551.cert_329`, `OMA.S_oeis_a225551.cert_330`, `OMA.S_oeis_a225551.cert_331`, `OMA.S_oeis_a225551.cert_332`, `OMA.S_oeis_a225551.cert_333`, `OMA.S_oeis_a225551.cert_334`, `OMA.S_oeis_a225551.cert_335`, `OMA.S_oeis_a225551.cert_336`, `OMA.S_oeis_a225551.cert_337`, `OMA.S_oeis_a225551.cert_338`, `OMA.S_oeis_a225551.cert_339`, `OMA.S_oeis_a225551.cert_340`, `OMA.S_oeis_a225551.cert_341`, `OMA.S_oeis_a225551.cert_342`, `OMA.S_oeis_a225551.cert_343`, `OMA.S_oeis_a225551.cert_344`, `OMA.S_oeis_a225551.cert_345`, `OMA.S_oeis_a225551.cert_346`, `OMA.S_oeis_a225551.cert_347`, `OMA.S_oeis_a225551.cert_348`, `OMA.S_oeis_a225551.cert_349`, `OMA.S_oeis_a225551.cert_350`, `OMA.S_oeis_a225551.cert_351`, `OMA.S_oeis_a225551.cert_352`, `OMA.S_oeis_a225551.cert_353`, `OMA.S_oeis_a225551.cert_354`, `OMA.S_oeis_a225551.cert_355`, `OMA.S_oeis_a225551.cert_356`, `OMA.S_oeis_a225551.cert_357`, `OMA.S_oeis_a225551.cert_358`, `OMA.S_oeis_a225551.cert_359`, `OMA.S_oeis_a225551.cert_360`, `OMA.S_oeis_a225551.cert_361`, `OMA.S_oeis_a225551.cert_362`, `OMA.S_oeis_a225551.cert_363`, `OMA.S_oeis_a225551.cert_364`, `OMA.S_oeis_a225551.cert_365`, `OMA.S_oeis_a225551.cert_366`, `OMA.S_oeis_a225551.cert_367`, `OMA.S_oeis_a225551.cert_368`, `OMA.S_oeis_a225551.cert_369`, `OMA.S_oeis_a225551.cert_370`, `OMA.S_oeis_a225551.cert_371`, `OMA.S_oeis_a225551.cert_372`, `OMA.S_oeis_a225551.cert_373`, `OMA.S_oeis_a225551.cert_374`, `OMA.S_oeis_a225551.cert_375`, `OMA.S_oeis_a225551.cert_376`, `OMA.S_oeis_a225551.cert_377`, `OMA.S_oeis_a225551.cert_378`, `OMA.S_oeis_a225551.cert_379`, `OMA.S_oeis_a225551.cert_380`, `OMA.S_oeis_a225551.cert_381`, `OMA.S_oeis_a225551.cert_382`, `OMA.S_oeis_a225551.cert_383`, `OMA.S_oeis_a225551.cert_384`, `OMA.S_oeis_a225551.cert_385`, `OMA.S_oeis_a225551.cert_386`, `OMA.S_oeis_a225551.cert_387`, `OMA.S_oeis_a225551.cert_388`, `OMA.S_oeis_a225551.cert_389`, `OMA.S_oeis_a225551.cert_390`, `OMA.S_oeis_a225551.cert_391`, `OMA.S_oeis_a225551.cert_392`, `OMA.S_oeis_a225551.cert_393`, `OMA.S_oeis_a225551.cert_394`, `OMA.S_oeis_a225551.cert_395`, `OMA.S_oeis_a225551.cert_396`, `OMA.S_oeis_a225551.cert_397`, `OMA.S_oeis_a225551.cert_398`, `OMA.S_oeis_a225551.cert_399`, `OMA.S_oeis_a225551.cert_400`, `OMA.S_oeis_a225551.cert_401`, `OMA.S_oeis_a225551.cert_402`, `OMA.S_oeis_a225551.cert_403`, `OMA.S_oeis_a225551.cert_404`, `OMA.S_oeis_a225551.cert_405`, `OMA.S_oeis_a225551.cert_406`, `OMA.S_oeis_a225551.cert_407`, `OMA.S_oeis_a225551.cert_408`, `OMA.S_oeis_a225551.cert_409`, `OMA.S_oeis_a225551.cert_410`, `OMA.S_oeis_a225551.cert_411`, `OMA.S_oeis_a225551.cert_412`, `OMA.S_oeis_a225551.cert_413`, `OMA.S_oeis_a225551.cert_414`, `OMA.S_oeis_a225551.cert_415`, `OMA.S_oeis_a225551.cert_416`, `OMA.S_oeis_a225551.cert_417`, `OMA.S_oeis_a225551.cert_418`, `OMA.S_oeis_a225551.cert_419`, `OMA.S_oeis_a225551.cert_420`, `OMA.S_oeis_a225551.cert_421`, `OMA.S_oeis_a225551.cert_422`, `OMA.S_oeis_a225551.cert_423`, `OMA.S_oeis_a225551.cert_424`, `OMA.S_oeis_a225551.cert_425`, `OMA.S_oeis_a225551.cert_426`, `OMA.S_oeis_a225551.cert_427`, `OMA.S_oeis_a225551.cert_428`, `OMA.S_oeis_a225551.cert_429`, `OMA.S_oeis_a225551.cert_430`, `OMA.S_oeis_a225551.cert_431`, `OMA.S_oeis_a225551.cert_432`, `OMA.S_oeis_a225551.cert_433`, `OMA.S_oeis_a225551.cert_434`, `OMA.S_oeis_a225551.cert_435`, `OMA.S_oeis_a225551.cert_436`, `OMA.S_oeis_a225551.cert_437`, `OMA.S_oeis_a225551.cert_438`, `OMA.S_oeis_a225551.cert_439`, `OMA.S_oeis_a225551.cert_440`, `OMA.S_oeis_a225551.cert_441`, `OMA.S_oeis_a225551.cert_442`, `OMA.S_oeis_a225551.cert_443`, `OMA.S_oeis_a225551.cert_444`, `OMA.S_oeis_a225551.cert_445`, `OMA.S_oeis_a225551.cert_446`, `OMA.S_oeis_a225551.cert_447`, `OMA.S_oeis_a225551.cert_448`, `OMA.S_oeis_a225551.cert_449`, `OMA.S_oeis_a225551.cert_450`, `OMA.S_oeis_a225551.cert_451`, `OMA.S_oeis_a225551.cert_452`, `OMA.S_oeis_a225551.cert_453`, `OMA.S_oeis_a225551.cert_454`, `OMA.S_oeis_a225551.cert_455`, `OMA.S_oeis_a225551.cert_456`, `OMA.S_oeis_a225551.cert_457`, `OMA.S_oeis_a225551.cert_458`, `OMA.S_oeis_a225551.cert_459`, `OMA.S_oeis_a225551.cert_460`, `OMA.S_oeis_a225551.cert_461`, `OMA.S_oeis_a225551.cert_462`, `OMA.S_oeis_a225551.cert_463`, `OMA.S_oeis_a225551.cert_464`, `OMA.S_oeis_a225551.cert_465`, `OMA.S_oeis_a225551.cert_466`, `OMA.S_oeis_a225551.cert_467`, `OMA.S_oeis_a225551.cert_468`, `OMA.S_oeis_a225551.cert_469`, `OMA.S_oeis_a225551.cert_470`, `OMA.S_oeis_a225551.cert_471`, `OMA.S_oeis_a225551.cert_472`, `OMA.S_oeis_a225551.cert_473`, `OMA.S_oeis_a225551.cert_474`, `OMA.S_oeis_a225551.cert_475`, `OMA.S_oeis_a225551.cert_476`, `OMA.S_oeis_a225551.cert_477`, `OMA.S_oeis_a225551.cert_478`, `OMA.S_oeis_a225551.cert_479`, `OMA.S_oeis_a225551.cert_480`, `OMA.S_oeis_a225551.cert_481`, `OMA.S_oeis_a225551.cert_482`, `OMA.S_oeis_a225551.cert_483`, `OMA.S_oeis_a225551.cert_484`, `OMA.S_oeis_a225551.cert_485`, `OMA.S_oeis_a225551.cert_486`, `OMA.S_oeis_a225551.cert_487`, `OMA.S_oeis_a225551.cert_488`, `OMA.S_oeis_a225551.cert_489`, `OMA.S_oeis_a225551.cert_490`, `OMA.S_oeis_a225551.cert_491`, `OMA.S_oeis_a225551.cert_492`, `OMA.S_oeis_a225551.cert_493`, `OMA.S_oeis_a225551.cert_494`, `OMA.S_oeis_a225551.cert_495`, `OMA.S_oeis_a225551.cert_496`, `OMA.S_oeis_a225551.cert_497`, `OMA.S_oeis_a225551.cert_498`, `OMA.S_oeis_a225551.cert_499`, `OMA.S_oeis_a225551.cert_500`, `OMA.S_oeis_a225551.cert_501`, `OMA.S_oeis_a225551.cert_502`, `OMA.S_oeis_a225551.cert_503`, `OMA.S_oeis_a225551.cert_504`, `OMA.S_oeis_a225551.cert_505`, `OMA.S_oeis_a225551.cert_506`, `OMA.S_oeis_a225551.cert_507`, `OMA.S_oeis_a225551.cert_508`, `OMA.S_oeis_a225551.cert_509`, `OMA.S_oeis_a225551.cert_510`, `OMA.S_oeis_a225551.cert_511`, `OMA.S_oeis_a225551.cert_512`, `OMA.S_oeis_a225551.cert_513`, `OMA.S_oeis_a225551.cert_514`, `OMA.S_oeis_a225551.cert_515`, `OMA.S_oeis_a225551.cert_516`, `OMA.S_oeis_a225551.cert_517`, `OMA.S_oeis_a225551.cert_518`, `OMA.S_oeis_a225551.cert_519`, `OMA.S_oeis_a225551.cert_520`, `OMA.S_oeis_a225551.cert_521`, `OMA.S_oeis_a225551.cert_522`, `OMA.S_oeis_a225551.cert_523`, `OMA.S_oeis_a225551.cert_524`, `OMA.S_oeis_a225551.cert_525`, `OMA.S_oeis_a225551.cert_526`, `OMA.S_oeis_a225551.cert_527`, `OMA.S_oeis_a225551.cert_528`, `OMA.S_oeis_a225551.cert_529`, `OMA.S_oeis_a225551.cert_530`, `OMA.S_oeis_a225551.cert_531`, `OMA.S_oeis_a225551.cert_532`, `OMA.S_oeis_a225551.cert_533`, `OMA.S_oeis_a225551.cert_534`, `OMA.S_oeis_a225551.cert_535`, `OMA.S_oeis_a225551.cert_536`, `OMA.S_oeis_a225551.cert_537`, `OMA.S_oeis_a225551.cert_538`, `OMA.S_oeis_a225551.cert_539`, `OMA.S_oeis_a225551.cert_540`, `OMA.S_oeis_a225551.cert_541`, `OMA.S_oeis_a225551.cert_542`, `OMA.S_oeis_a225551.cert_543`, `OMA.S_oeis_a225551.cert_544`, `OMA.S_oeis_a225551.auxiliary_bound_counterexample`, `OMA.S_oeis_a225551.auxiliary_cap_lower_false`

**Closeness (self-estimate).** The supremum and least-budget reductions, a polynomial finite-state upper bound, symmetry transport, legal ordinary centralization, mate geometry, and a conditional exact-formula theorem are proved. Both sharp uniform game-theoretic bounds remain unproved; the result does not follow from the saved lemmas alone.

**Recorded Lean result.** The target check reports REJECTED: lint: forbidden: 'sorry'. The target remains an unproved theorem. The standalone salvage.lean compiles without errors or proof holes; the 79 public declarations have only propext, Classical.choice and Quot.sound in their axiom dependencies, with onboard_swap requiring no axioms.

**Dead-end summary.**

DEAD END: the sharp uniform upper strategy and matching lower defense remain unproved.

Write L(n)=n-2+floor((n-1)/2), the natural-number form of the claimed formula. Let R(n,w) be the Chebyshev distance of the white king from the central square or four central squares. The proved lemma `formula_of_central_bound` derives the target from two explicit hypotheses:

1. Every quiet legal start has `Win n (n-2+R(n,w)) w q b`.
2. For c=floor((n+1)/2), the quiet start WK=(0,0), Q=(1,0), BK=(c,c) has no winning budget smaller than L(n).

Neither hypothesis is proved. The lemma `upper_of_central_exceptions` reduces the first to four classes: R=0; kings at Chebyshev distance at most two; Black on an edge; or the queen occupying the canonical centering destination. Ordinary centering outside these classes is legal, decreases R, avoids queen capture, and cannot stalemate. The missing exceptional strategies must preserve the exact budget. The lower bound requires an adaptive Black defense; a fixed anti-diagonal band or greedy distance potential is insufficient.

`salvage.lean` compiles and contains 79 public lemmas plus 545 subsidiary finite-strategy lemmas. Its public declarations use only `propext`, `Classical.choice`, and `Quot.sound`; `onboard_swap` uses no axioms. There are no proof holes. Useful results include attainment of the largest least winning budget, monotonicity of `Win`, the bound a(n)<=n^6 for n>=3, coordinate symmetries, legal centralization, necessary and sufficient non-corner edge mate shapes, necessary corner mate shapes, and the impossibility of checkmate supported by a white king fixed at a corner when n>=4.

Two failed shortcuts are refuted in Lean. `centering_stalemate_example` verifies that the n=9 start WK=(0,3), Q=(1,8), BK=(0,6) is stalemated by the canonical king step to (1,4). `auxiliary_cap_lower_false` refutes the proposed lower bound d+2e-4, where d is the kings' Chebyshev distance and e is Black's edge margin: on n=11, WK=(4,0), Q=(0,2), BK=(5,5) has d=e=5 but admits a fully checked winning strategy within 10 moves. This auxiliary counterexample is not a counterexample to the conjecture.

Exact numerical searches agree with the formula for every n=9,...,24 and for n=26,27,35,41,42,51, whose additional maxima are 36,38,50,59,60,74. Every quiet start in those searches is winning, and the diagonal extremal family attains the maximum. Finite computation does not establish the universal statement. Other failed restrictions and board-extension examples are detailed in `proof.md`.

The target check rejects the remaining `sorry`. The missing steps are mathematical bounds, not a Lean tactic error. No counterexample to the target or reduction to a specific well-known open problem has been established.

**Logged details.**

- 2026-12-09T12:03:37Z · released · 146m

**Lean files.** [`Certificate.lean`](lean/Certificate.lean), [`Probe.lean`](lean/unverified/Probe.lean), [`Scratch.lean`](lean/Scratch.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Certificate.lean`](lean/Certificate.lean)

**verified.**

- `OMA.S_oeis_a225551.attacked_aligned` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_aligned {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Attacked w q b) :
  OMA.S_oeis_a225551.Aligned q b
```

- `OMA.S_oeis_a225551.escape_left` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_left (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0)) :
  ∃ b,
    (b = (-1, -1) ∨ b = (-1, 0) ∨ b = (-1, 1) ∨ b = (0, -1) ∨ b = (0, 1)) ∧
      ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.escape_local` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_local (wx wy qx qy : ℤ) (hw : wx ≤ -2 ∨ 2 ≤ wx ∨ wy ≤ -2 ∨ 2 ≤ wy) (hq : qx ≠ 0 ∨ qy ≠ 0) :
  ∃ x y,
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∧
      (x ≠ 0 ∨ y ≠ 0) ∧
        (wx - x ≤ -2 ∨ 2 ≤ wx - x ∨ wy - y ≤ -2 ∨ 2 ≤ wy - y) ∧
          (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.interior_has_reply` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.interior_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hxb : 0 < b.1) (hxn : b.1 + 1 < ↑n) (hyb : 0 < b.2)
  (hyn : b.2 + 1 < ↑n) (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.no_reply_on_edge` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.no_reply_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  b.1 = 0 ∨ b.1 = ↑n - 1 ∨ b.2 = 0 ∨ b.2 = ↑n - 1
```

- `OMA.S_oeis_a225551.kadj_comm` · line 178 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_comm {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj b a
```

- `OMA.S_oeis_a225551.white_preserves_separation` · line 181 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.white_preserves_separation {n : ℕ} {w q b w' q' : ℤ × ℤ} (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hm : OMA.S_oeis_a225551.WMove n w q b w' q') :
  w' ≠ b ∧ ¬OMA.S_oeis_a225551.KAdj w' b ∧ q' ≠ b
```

- `OMA.S_oeis_a225551.not_win_of_margin` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.not_win_of_margin {n k : ℕ} {w q b : ℤ × ℤ} (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b)
  (hqb : q ≠ b) (hxlo : ↑k ≤ b.1) (hxhi : b.1 + ↑k < ↑n) (hylo : ↑k ≤ b.2) (hyhi : b.2 + ↑k < ↑n) :
  ¬OMA.S_oeis_a225551.Win n k w q b
```

- `OMA.S_oeis_a225551.margin_lt_of_win` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.margin_lt_of_win {n k e : ℕ} {w q b : ℤ × ℤ} (hstart : OMA.S_oeis_a225551.Start n w q b)
  (hwin : OMA.S_oeis_a225551.Win n k w q b) (hxlo : ↑e ≤ b.1) (hxhi : b.1 + ↑e < ↑n) (hylo : ↑e ≤ b.2)
  (hyhi : b.2 + ↑e < ↑n) : e < k
```

- `OMA.S_oeis_a225551.checked_quadrant_escape` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_quadrant_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) :
  ∃ b, (b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1)) ∧ ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.checked_local_escape` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_local_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) (sx sy : ℤ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
  ∃ x y,
    (x = sx ∧ y = 0 ∨ x = 0 ∧ y = sy ∨ x = sx ∧ y = sy) ∧
      (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.checked_far_has_reply` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_far_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.mate_requires_near_king` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_requires_near_king {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  |w.1 - b.1| ≤ 2 ∧ |w.2 - b.2| ≤ 2
```

- `OMA.S_oeis_a225551.finite_least_budgets` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_least_budgets {ι : Type} [Finite ι] (P : ι → ℕ → Prop) :
  {k | ∃ i, IsLeast {j | P i j} k}.Finite
```

- `OMA.S_oeis_a225551.onboard_finite` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_finite (n : ℕ) : {s | OMA.S_oeis_a225551.OnBoard n s}.Finite
```

- `OMA.S_oeis_a225551.finite_lengths` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_lengths (n : ℕ) :
  {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}.Finite
```

- `OMA.S_oeis_a225551.lengths_bddAbove` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.lengths_bddAbove (n : ℕ) :
  BddAbove {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}
```

- `OMA.S_oeis_a225551.longest_attained` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.longest_attained {n : ℕ}
  (hex : ∃ w q b k, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.mate_one_example` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_one_example {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a225551.Start n (0, 2) (2, 1) (0, 0) ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j (0, 2) (2, 1) (0, 0)} 1
```

- `OMA.S_oeis_a225551.one_le_a` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225551.a n
```

- `OMA.S_oeis_a225551.a_attained` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_attained {n : ℕ} (hn : 3 ≤ n) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.win_transport` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_transport {n : ℕ} (f : ℤ × ℤ ≃ ℤ × ℤ)
  (ha : ∀ (w q b : ℤ × ℤ), OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked (f w) (f q) (f b))
  (hb : ∀ (w q b c : ℤ × ℤ), OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n (f w) (f q) (f b) (f c))
  (hw :
    ∀ (w q b w' q' : ℤ × ℤ),
      OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n (f w) (f q) (f b) (f w') (f q'))
  (k : ℕ) (w q b : ℤ × ℤ) : OMA.S_oeis_a225551.Win n k w q b → OMA.S_oeis_a225551.Win n k (f w) (f q) (f b)
```

- `OMA.S_oeis_a225551.dirs_swap` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_swap {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : d.swap ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_swap` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_swap {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk s.swap) q.swap b.swap
```

- `OMA.S_oeis_a225551.attacked_swap` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_swap {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.onboard_swap` · line 416 · verified · axioms none

```lean
OMA.S_oeis_a225551.onboard_swap {n : ℕ} {s : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n s ↔ OMA.S_oeis_a225551.OnBoard n s.swap
```

- `OMA.S_oeis_a225551.kadj_swap` · line 419 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_swap {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj a.swap b.swap
```

- `OMA.S_oeis_a225551.bmove_swap` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_swap {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n w.swap q.swap b.swap c.swap
```

- `OMA.S_oeis_a225551.wmove_swap` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_swap {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n w.swap q.swap b.swap w'.swap q'.swap
```

- `OMA.S_oeis_a225551.win_swap` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_swap {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔ OMA.S_oeis_a225551.Win n k w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.flipX_involutive` · line 466 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_involutive (n : ℕ) : Function.Involutive (OMA.S_oeis_a225551.flipX n)
```

- `OMA.S_oeis_a225551.flipX_flipX` · line 469 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_flipX (n : ℕ) (p : ℤ × ℤ) : OMA.S_oeis_a225551.flipX n (OMA.S_oeis_a225551.flipX n p) = p
```

- `OMA.S_oeis_a225551.flipX_inj` · line 472 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_inj {n : ℕ} {p q : ℤ × ℤ} : OMA.S_oeis_a225551.flipX n p = OMA.S_oeis_a225551.flipX n q ↔ p = q
```

- `OMA.S_oeis_a225551.flipX_eq_iff` · line 475 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_eq_iff {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.flipX n p = q ↔ p = OMA.S_oeis_a225551.flipX n q
```

- `OMA.S_oeis_a225551.dirs_flipX` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_flipX {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : (-d.1, d.2) ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_flipX` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_flipX (n : ℕ) {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk (OMA.S_oeis_a225551.flipX n s)) (OMA.S_oeis_a225551.flipX n q)
    (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.attacked_flipX` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_flipX {n : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔
    OMA.S_oeis_a225551.Attacked (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.onboard_flipX` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_flipX {n : ℕ} {p : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n p ↔ OMA.S_oeis_a225551.OnBoard n (OMA.S_oeis_a225551.flipX n p)
```

- `OMA.S_oeis_a225551.kadj_flipX` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_flipX {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.KAdj p q ↔ OMA.S_oeis_a225551.KAdj (OMA.S_oeis_a225551.flipX n p) (OMA.S_oeis_a225551.flipX n q)
```

- `OMA.S_oeis_a225551.bmove_flipX` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_flipX {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔
    OMA.S_oeis_a225551.BMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n c)
```

- `OMA.S_oeis_a225551.wmove_flipX` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_flipX {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔
    OMA.S_oeis_a225551.WMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n w') (OMA.S_oeis_a225551.flipX n q')
```

- `OMA.S_oeis_a225551.win_flipX` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_flipX {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔
    OMA.S_oeis_a225551.Win n k (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.axisStep_distance` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_distance (n : ℕ) (x : ℤ) : |OMA.S_oeis_a225551.axisStep n x - x| ≤ 1
```

- `OMA.S_oeis_a225551.axisStep_onboard` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_onboard {n : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hxn : x < ↑n) :
  0 ≤ OMA.S_oeis_a225551.axisStep n x ∧ OMA.S_oeis_a225551.axisStep n x < ↑n
```

- `OMA.S_oeis_a225551.axisRadius_step` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisRadius_step {n : ℕ} {x : ℤ} (hn : 0 < n) :
  OMA.S_oeis_a225551.axisRadius n (OMA.S_oeis_a225551.axisStep n x) = max 0 (OMA.S_oeis_a225551.axisRadius n x - 1)
```

- `OMA.S_oeis_a225551.centralRadius_nonneg` · line 581 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_nonneg (n : ℕ) (w : ℤ × ℤ) : 0 ≤ OMA.S_oeis_a225551.centralRadius n w
```

- `OMA.S_oeis_a225551.centralStep_radius` · line 584 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_radius {n : ℕ} {w : ℤ × ℤ} (hn : 0 < n) (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) :
  OMA.S_oeis_a225551.centralRadius n (OMA.S_oeis_a225551.centralStep n w) = OMA.S_oeis_a225551.centralRadius n w - 1
```

- `OMA.S_oeis_a225551.centralStep_legal` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_legal {n : ℕ} {w q b : ℤ × ℤ} (hn : 0 < n) (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|)
  (hq : OMA.S_oeis_a225551.centralStep n w ≠ q) :
  OMA.S_oeis_a225551.WMove n w q b (OMA.S_oeis_a225551.centralStep n w) q
```

- `OMA.S_oeis_a225551.centralRadius_le` · line 612 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_le {n : ℕ} {w : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w) :
  OMA.S_oeis_a225551.centralRadius n w ≤ ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.extremal_start` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.extremal_start {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a225551.Start n (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2))
```

- `OMA.S_oeis_a225551.formula_of_central_bound` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.formula_of_central_bound
  (upper :
    ∀ (n : ℕ),
      8 < n →
        ∀ (w q b : ℤ × ℤ),
          OMA.S_oeis_a225551.Start n w q b →
            OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b)
  (lower :
    ∀ (n : ℕ),
      8 < n → ∀ k < n - 2 + (n - 1) / 2, ¬OMA.S_oeis_a225551.Win n k (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2)))
  (n : ℕ) : 8 < n → ↑(OMA.S_oeis_a225551.a n) = 2 * ↑n - 3 - ↑(n / 2)
```

- `OMA.S_oeis_a225551.adjacent_queen_attacks` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.adjacent_queen_attacks {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj q b) :
  OMA.S_oeis_a225551.Attacked w q b
```

- `OMA.S_oeis_a225551.quiet_no_queen_capture` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_no_queen_capture {n : ℕ} {w w' q b : ℤ × ℤ} (hq : ¬OMA.S_oeis_a225551.Attacked w q b) :
  ¬OMA.S_oeis_a225551.BMove n w' q b q
```

- `OMA.S_oeis_a225551.centering_stalemate_example` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centering_stalemate_example :
  OMA.S_oeis_a225551.Start 9 (0, 3) (1, 8) (0, 6) ∧
    OMA.S_oeis_a225551.centralStep 9 (0, 3) = (1, 4) ∧
      OMA.S_oeis_a225551.WMove 9 (0, 3) (1, 8) (0, 6) (1, 4) (1, 8) ∧
        ¬OMA.S_oeis_a225551.Attacked (1, 4) (1, 8) (0, 6) ∧ ¬∃ c, OMA.S_oeis_a225551.BMove 9 (1, 4) (1, 8) (0, 6) c
```

- `OMA.S_oeis_a225551.slide_free_row` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_row {blk : ℤ × ℤ → Prop} {qx qy bx : ℤ} (hne : bx ≠ qx)
  (hfree : ∀ (t : ℤ), ¬blk (t, qy)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (bx, qy)
```

- `OMA.S_oeis_a225551.slide_free_col` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_col {blk : ℤ × ℤ → Prop} {qx qy by' : ℤ} (hne : by' ≠ qy)
  (hfree : ∀ (t : ℤ), ¬blk (qx, t)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (qx, by')
```

- `OMA.S_oeis_a225551.quiet_clear_axis` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_clear_axis {n : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b) :
  w.2 ≠ q.2 ∧ b.2 ≠ q.2 ∨ w.1 ≠ q.1 ∧ b.1 ≠ q.1
```

- `OMA.S_oeis_a225551.park_queen_on_edge` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.park_queen_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hn : 4 ≤ n) (hs : OMA.S_oeis_a225551.Start n w q b)
  (hqx : 0 < q.1) (hqxn : q.1 + 1 < ↑n) (hqy : 0 < q.2) (hqyn : q.2 + 1 < ↑n) :
  ∃ q',
    OMA.S_oeis_a225551.WMove n w q b w q' ∧
      (q'.1 = 0 ∨ q'.1 = ↑n - 1 ∨ q'.2 = 0 ∨ q'.2 = ↑n - 1) ∧ ¬OMA.S_oeis_a225551.KAdj q' b
```

- `OMA.S_oeis_a225551.win_succ` · line 816 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_succ {n k : ℕ} {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n (k + 1) w q b
```

- `OMA.S_oeis_a225551.win_mono` · line 824 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_mono {n k l : ℕ} {w q b : ℤ × ℤ} (hkl : k ≤ l) (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n l w q b
```

- `OMA.S_oeis_a225551.reply_start` · line 830 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.reply_start {n : ℕ} {w q b w' q' c : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hm : OMA.S_oeis_a225551.WMove n w q b w' q') (hc : OMA.S_oeis_a225551.BMove n w' q' b c) (hne : c ≠ q') :
  OMA.S_oeis_a225551.Start n w' q' c
```

- `OMA.S_oeis_a225551.least_budget_reply` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_reply {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (k + 2)) :
  ∃ w' q' c, OMA.S_oeis_a225551.Start n w' q' c ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w' q' c} (k + 1)
```

- `OMA.S_oeis_a225551.shorter_least_budget` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.shorter_least_budget {n k j : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {l | OMA.S_oeis_a225551.Win n l w q b} k) (hj : 1 ≤ j) (hjk : j ≤ k) :
  ∃ w' q' b', OMA.S_oeis_a225551.Start n w' q' b' ∧ IsLeast {l | OMA.S_oeis_a225551.Win n l w' q' b'} j
```

- `OMA.S_oeis_a225551.boardCode_injective` · line 879 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.boardCode_injective (n : ℕ) : Function.Injective OMA.S_oeis_a225551.boardCode
```

- `OMA.S_oeis_a225551.least_budget_le_positions` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_le_positions {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) : k ≤ n ^ 6
```

- `OMA.S_oeis_a225551.a_le_positions` · line 917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_le_positions {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225551.a n ≤ n ^ 6
```

- `OMA.S_oeis_a225551.kadj_cases` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_cases {b c : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj b c) :
  c = (b.1 + 1, b.2) ∨
    c = (b.1 - 1, b.2) ∨
      c = (b.1, b.2 + 1) ∨
        c = (b.1, b.2 - 1) ∨
          c = (b.1 + 1, b.2 + 1) ∨ c = (b.1 + 1, b.2 - 1) ∨ c = (b.1 - 1, b.2 + 1) ∨ c = (b.1 - 1, b.2 - 1)
```

- `OMA.S_oeis_a225551.cert_0` · line 938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_0 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 1) (0, 1)
```

- `OMA.S_oeis_a225551.cert_1` · line 971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_1 : OMA.S_oeis_a225551.Win 11 2 (3, 0) (3, 1) (0, 0)
```

- `OMA.S_oeis_a225551.cert_2` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_2 : OMA.S_oeis_a225551.Win 11 3 (4, 0) (3, 1) (1, 0)
```

- `OMA.S_oeis_a225551.cert_3` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_3 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_4` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_4 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (2, 0)
```

- `OMA.S_oeis_a225551.cert_5` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_5 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_6` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_6 : OMA.S_oeis_a225551.Win 11 2 (3, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_7` · line 1142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_7 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_8` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_8 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_9` · line 1189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_9 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_10` · line 1218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_10 : OMA.S_oeis_a225551.Win 11 3 (3, 0) (3, 2) (1, 1)
```

- `OMA.S_oeis_a225551.cert_11` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_11 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_12` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_12 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (4, 3) (1, 1)
```

- `OMA.S_oeis_a225551.cert_13` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_13 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (1, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_14` · line 1372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_14 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 3) (0, 0)
```

- `OMA.S_oeis_a225551.cert_15` · line 1391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_15 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_16` · line 1434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_16 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (0, 3) (2, 0)
```

- `OMA.S_oeis_a225551.cert_17` · line 1467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_17 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (0, 3) (1, 0)
```

- `OMA.S_oeis_a225551.cert_18` · line 1496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_18 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 3) (1, 1)
```

- `OMA.S_oeis_a225551.cert_19` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_19 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (4, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_20` · line 1572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_20 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (4, 3) (0, 2)
```

- `OMA.S_oeis_a225551.cert_21` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_21 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (4, 3) (1, 2)
```

- `OMA.S_oeis_a225551.cert_22` · line 1635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_22 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (2, 2)
```

- `OMA.S_oeis_a225551.cert_23` · line 1683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_23 : OMA.S_oeis_a225551.Win 11 1 (4, 2) (6, 3) (4, 0)
```

- `OMA.S_oeis_a225551.cert_24` · line 1716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_24 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (6, 3) (5, 0)
```

- `OMA.S_oeis_a225551.cert_25` · line 1745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_25 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (6, 3) (5, 1)
```

- `OMA.S_oeis_a225551.cert_26` · line 1784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_26 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (5, 4) (4, 2)
```

- `OMA.S_oeis_a225551.cert_27` · line 1832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_27 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_28` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_28 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_29` · line 1903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_29 : OMA.S_oeis_a225551.Win 11 2 (2, 1) (3, 4) (0, 3)
```

- `OMA.S_oeis_a225551.cert_30` · line 1932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_30 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (4, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_31` · line 1975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_31 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (5, 4) (2, 3)
```

- `OMA.S_oeis_a225551.cert_32` · line 2018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_32 : OMA.S_oeis_a225551.Win 11 5 (3, 0) (5, 4) (3, 3)
```

- `OMA.S_oeis_a225551.cert_33` · line 2057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_33 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (4, 2)
```

- `OMA.S_oeis_a225551.cert_34` · line 2101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_34 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (1, 4) (0, 0)
```

- `OMA.S_oeis_a225551.cert_35` · line 2129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_35 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (1, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_36` · line 2167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_36 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 4) (0, 1)
```

- `OMA.S_oeis_a225551.cert_37` · line 2186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_37 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (1, 4) (0, 1)
```

- `OMA.S_oeis_a225551.cert_38` · line 2224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_38 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_39` · line 2258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_39 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (5, 4) (1, 2)
```

- `OMA.S_oeis_a225551.cert_40` · line 2301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_40 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_41` · line 2344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_41 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 4) (0, 3)
```

- `OMA.S_oeis_a225551.cert_42` · line 2373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_42 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (5, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_43` · line 2421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_43 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_44` · line 2459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_44 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_45` · line 2492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_45 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_46` · line 2521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_46 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (4, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_47` · line 2564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_47 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_48` · line 2603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_48 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (5, 4) (3, 3)
```

- `OMA.S_oeis_a225551.cert_49` · line 2646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_49 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (2, 3)
```

- `OMA.S_oeis_a225551.cert_50` · line 2680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_50 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (5, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_51` · line 2728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_51 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (5, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_52` · line 2771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_52 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 6) (0, 2)
```

- `OMA.S_oeis_a225551.cert_53` · line 2809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_53 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_54` · line 2847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_54 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_55` · line 2866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_55 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_56` · line 2904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_56 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (1, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_57` · line 2938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_57 : OMA.S_oeis_a225551.Win 11 3 (3, 3) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_58` · line 2981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_58 : OMA.S_oeis_a225551.Win 11 3 (3, 3) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_59` · line 3024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_59 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_60` · line 3057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_60 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_61` · line 3086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_61 : OMA.S_oeis_a225551.Win 11 4 (3, 3) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_62` · line 3134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_62 : OMA.S_oeis_a225551.Win 11 5 (3, 3) (5, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_63` · line 3177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_63 : OMA.S_oeis_a225551.Win 11 6 (3, 2) (5, 6) (3, 5)
```

- `OMA.S_oeis_a225551.cert_64` · line 3216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_64 : OMA.S_oeis_a225551.Win 11 7 (3, 1) (5, 6) (4, 4)
```

- `OMA.S_oeis_a225551.cert_65` · line 3260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_65 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (4, 3)
```

- `OMA.S_oeis_a225551.cert_66` · line 3299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_66 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 5) (1, 3)
```

- `OMA.S_oeis_a225551.cert_67` · line 3347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_67 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_68` · line 3386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_68 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 5) (3, 3)
```

- `OMA.S_oeis_a225551.cert_69` · line 3430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_69 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (4, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_70` · line 3468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_70 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (4, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_71` · line 3501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_71 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (4, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_72` · line 3530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_72 : OMA.S_oeis_a225551.Win 11 2 (1, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_73` · line 3559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_73 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_74` · line 3598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_74 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_75` · line 3641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_75 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_76` · line 3675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_76 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (5, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_77` · line 3723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_77 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 5) (0, 1)
```

- `OMA.S_oeis_a225551.cert_78` · line 3761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_78 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_79` · line 3799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_79 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 5) (0, 2)
```

- `OMA.S_oeis_a225551.cert_80` · line 3818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_80 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_81` · line 3861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_81 : OMA.S_oeis_a225551.Win 11 2 (1, 2) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_82` · line 3890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_82 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (3, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_83` · line 3929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_83 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 5) (2, 3)
```

- `OMA.S_oeis_a225551.cert_84` · line 3968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_84 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_85` · line 4007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_85 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_86` · line 4036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_86 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_87` · line 4084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_87 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_88` · line 4122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_88 : OMA.S_oeis_a225551.Win 11 2 (2, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_89` · line 4151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_89 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_90` · line 4194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_90 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_91` · line 4233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_91 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (3, 4)
```

- `OMA.S_oeis_a225551.cert_92` · line 4277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_92 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_93` · line 4320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_93 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_94` · line 4363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_94 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_95` · line 4402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_95 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_96` · line 4440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_96 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_97` · line 4474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_97 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_98` · line 4522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_98 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (5, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_99` · line 4570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_99 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (3, 5)
```

- `OMA.S_oeis_a225551.cert_100` · line 4614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_100 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (4, 4)
```

- `OMA.S_oeis_a225551.cert_101` · line 4662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_101 : OMA.S_oeis_a225551.Win 11 1 (5, 2) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_102` · line 4700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_102 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_103` · line 4733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_103 : OMA.S_oeis_a225551.Win 11 2 (5, 2) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_104` · line 4762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_104 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_105` · line 4801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_105 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_106` · line 4834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_106 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_107` · line 4867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_107 : OMA.S_oeis_a225551.Win 11 2 (6, 1) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_108` · line 4896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_108 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_109` · line 4935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_109 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_110` · line 4964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_110 : OMA.S_oeis_a225551.Win 11 3 (5, 2) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_111` · line 5003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_111 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (7, 2)
```

- `OMA.S_oeis_a225551.cert_112` · line 5042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_112 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (5, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_113` · line 5090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_113 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (5, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_114` · line 5133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_114 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_115` · line 5161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_115 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_116` · line 5190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_116 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_117` · line 5219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_117 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_118` · line 5257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_118 : OMA.S_oeis_a225551.Win 11 2 (6, 2) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_119` · line 5286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_119 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_120` · line 5325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_120 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_121` · line 5363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_121 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_122` · line 5382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_122 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_123` · line 5421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_123 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (5, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_124` · line 5464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_124 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_125` · line 5497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_125 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_126` · line 5526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_126 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (5, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_127` · line 5569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_127 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_128` · line 5588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_128 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (5, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_129` · line 5631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_129 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (5, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_130` · line 5664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_130 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (5, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_131` · line 5693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_131 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (5, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_132` · line 5727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_132 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (5, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_133` · line 5761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_133 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 6) (7, 2)
```

- `OMA.S_oeis_a225551.cert_134` · line 5804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_134 : OMA.S_oeis_a225551.Win 11 2 (5, 1) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_135` · line 5833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_135 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (6, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_136` · line 5876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_136 : OMA.S_oeis_a225551.Win 11 1 (5, 2) (10, 1) (6, 0)
```

- `OMA.S_oeis_a225551.cert_137` · line 5914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_137 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_138` · line 5952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_138 : OMA.S_oeis_a225551.Win 11 2 (5, 2) (10, 1) (8, 0)
```

- `OMA.S_oeis_a225551.cert_139` · line 5986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_139 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_140` · line 6015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_140 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_141` · line 6058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_141 : OMA.S_oeis_a225551.Win 11 2 (6, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_142` · line 6096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_142 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (10, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_143` · line 6135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_143 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_144` · line 6169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_144 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (10, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_145` · line 6208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_145 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_146` · line 6252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_146 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_147` · line 6300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_147 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_148` · line 6343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_148 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_149` · line 6386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_149 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_150` · line 6434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_150 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_151` · line 6472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_151 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_152` · line 6491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_152 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_153` · line 6529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_153 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_154` · line 6567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_154 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_155` · line 6586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_155 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_156` · line 6620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_156 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_157` · line 6654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_157 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_158` · line 6688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_158 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_159` · line 6726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_159 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_160` · line 6765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_160 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_161` · line 6813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_161 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 4) (8, 1)
```

- `OMA.S_oeis_a225551.cert_162` · line 6856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_162 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (5, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_163` · line 6899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_163 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_164` · line 6937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_164 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (6, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_165` · line 6961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_165 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 4) (9, 0)
```

- `OMA.S_oeis_a225551.cert_166` · line 6994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_166 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_167` · line 7027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_167 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_168` · line 7046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_168 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_169` · line 7074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_169 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_170` · line 7098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_170 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_171` · line 7126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_171 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_172` · line 7164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_172 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_173` · line 7183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_173 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_174` · line 7221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_174 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_175` · line 7255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_175 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_176` · line 7298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_176 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (9, 1)
```

- `OMA.S_oeis_a225551.cert_177` · line 7322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_177 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_178` · line 7351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_178 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_179` · line 7380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_179 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_180` · line 7423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_180 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_181` · line 7462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_181 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (5, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_182` · line 7510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_182 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_183` · line 7529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_183 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_184` · line 7562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_184 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_185` · line 7591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_185 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (5, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_186` · line 7629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_186 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (5, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_187` · line 7672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_187 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (5, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_188` · line 7705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_188 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (5, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_189` · line 7734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_189 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (5, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_190` · line 7768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_190 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 4) (8, 3)
```

- `OMA.S_oeis_a225551.cert_191` · line 7802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_191 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_192` · line 7850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_192 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_193` · line 7888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_193 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_194` · line 7926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_194 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_195` · line 7945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_195 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_196` · line 7979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_196 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_197` · line 8022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_197 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_198` · line 8065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_198 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_199` · line 8098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_199 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_200` · line 8127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_200 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_201` · line 8175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_201 : OMA.S_oeis_a225551.Win 11 5 (7, 3) (5, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_202` · line 8218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_202 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (7, 5)
```

- `OMA.S_oeis_a225551.cert_203` · line 8257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_203 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (6, 4)
```

- `OMA.S_oeis_a225551.cert_204` · line 8296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_204 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (6, 3)
```

- `OMA.S_oeis_a225551.cert_205` · line 8330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_205 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (6, 5) (7, 1)
```

- `OMA.S_oeis_a225551.cert_206` · line 8373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_206 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 1) (10, 1)
```

- `OMA.S_oeis_a225551.cert_207` · line 8406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_207 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (6, 1) (10, 0)
```

- `OMA.S_oeis_a225551.cert_208` · line 8430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_208 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (6, 1) (9, 0)
```

- `OMA.S_oeis_a225551.cert_209` · line 8459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_209 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_210` · line 8492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_210 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_211` · line 8525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_211 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_212` · line 8558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_212 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_213` · line 8577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_213 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_214` · line 8620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_214 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_215` · line 8654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_215 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_216` · line 8688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_216 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 2) (10, 1)
```

- `OMA.S_oeis_a225551.cert_217` · line 8721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_217 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (7, 2) (10, 0)
```

- `OMA.S_oeis_a225551.cert_218` · line 8740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_218 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (7, 2) (10, 0)
```

- `OMA.S_oeis_a225551.cert_219` · line 8768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_219 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (7, 2) (10, 1)
```

- `OMA.S_oeis_a225551.cert_220` · line 8797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_220 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_221` · line 8840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_221 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_222` · line 8864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_222 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_223` · line 8883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_223 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_224` · line 8917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_224 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_225` · line 8951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_225 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_226` · line 8994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_226 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_227` · line 9038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_227 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (8, 1)
```

- `OMA.S_oeis_a225551.cert_228` · line 9081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_228 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_229` · line 9129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_229 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_230` · line 9172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_230 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_231` · line 9215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_231 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_232` · line 9248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_232 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_233` · line 9277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_233 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_234` · line 9311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_234 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_235` · line 9354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_235 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_236` · line 9392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_236 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_237` · line 9430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_237 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_238` · line 9449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_238 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_239` · line 9487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_239 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_240` · line 9521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_240 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_241` · line 9564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_241 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_242` · line 9607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_242 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (7, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_243` · line 9640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_243 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (7, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_244` · line 9669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_244 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_245` · line 9717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_245 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_246` · line 9756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_246 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (7, 3)
```

- `OMA.S_oeis_a225551.cert_247` · line 9795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_247 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (7, 2)
```

- `OMA.S_oeis_a225551.cert_248` · line 9824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_248 : OMA.S_oeis_a225551.Win 11 2 (5, 1) (10, 1) (8, 0)
```

- `OMA.S_oeis_a225551.cert_249` · line 9858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_249 : OMA.S_oeis_a225551.Win 11 3 (4, 0) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_250` · line 9887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_250 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_251` · line 9920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_251 : OMA.S_oeis_a225551.Win 11 3 (5, 0) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_252` · line 9959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_252 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_253` · line 9988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_253 : OMA.S_oeis_a225551.Win 11 3 (4, 1) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_254` · line 10027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_254 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (6, 2)
```

- `OMA.S_oeis_a225551.cert_255` · line 10071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_255 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (6, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_256` · line 10119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_256 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_257` · line 10152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_257 : OMA.S_oeis_a225551.Win 11 3 (5, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_258` · line 10191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_258 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_259` · line 10225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_259 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_260` · line 10254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_260 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_261` · line 10293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_261 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_262` · line 10322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_262 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_263` · line 10351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_263 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_264` · line 10390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_264 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (7, 2)
```

- `OMA.S_oeis_a225551.cert_265` · line 10434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_265 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_266` · line 10478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_266 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_267` · line 10517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_267 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_268` · line 10546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_268 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_269` · line 10585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_269 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_270` · line 10628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_270 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_271` · line 10671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_271 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_272` · line 10714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_272 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_273` · line 10753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_273 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_274` · line 10781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_274 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_275` · line 10819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_275 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_276` · line 10838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_276 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_277` · line 10867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_277 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_278` · line 10886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_278 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_279` · line 10905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_279 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_280` · line 10939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_280 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_281` · line 10973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_281 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_282` · line 11012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_282 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_283` · line 11046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_283 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_284` · line 11084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_284 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_285` · line 11123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_285 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_286` · line 11171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_286 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (7, 3)
```

- `OMA.S_oeis_a225551.cert_287` · line 11210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_287 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_288` · line 11229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_288 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (9, 0)
```

- `OMA.S_oeis_a225551.cert_289` · line 11257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_289 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_290` · line 11295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_290 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_291` · line 11314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_291 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_292` · line 11342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_292 : OMA.S_oeis_a225551.Win 11 2 (8, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_293` · line 11375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_293 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_294` · line 11394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_294 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_295` · line 11437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_295 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_296` · line 11480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_296 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (9, 1)
```

- `OMA.S_oeis_a225551.cert_297` · line 11499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_297 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_298` · line 11528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_298 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_299` · line 11567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_299 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_300` · line 11605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_300 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_301` · line 11639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_301 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_302` · line 11682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_302 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_303` · line 11720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_303 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_304` · line 11763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_304 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_305` · line 11806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_305 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_306` · line 11840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_306 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_307` · line 11879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_307 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_308` · line 11908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_308 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_309` · line 11947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_309 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_310` · line 11981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_310 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_311` · line 12024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_311 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_312` · line 12067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_312 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_313` · line 12115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_313 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (9, 1)
```

- `OMA.S_oeis_a225551.cert_314` · line 12158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_314 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_315` · line 12196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_315 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_316` · line 12229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_316 : OMA.S_oeis_a225551.Win 11 2 (8, 1) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_317` · line 12258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_317 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_318` · line 12297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_318 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_319` · line 12336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_319 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_320` · line 12379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_320 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_321` · line 12422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_321 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_322` · line 12456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_322 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_323` · line 12504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_323 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_324` · line 12532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_324 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_325` · line 12551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_325 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_326` · line 12585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_326 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_327` · line 12619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_327 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_328` · line 12662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_328 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 7) (10, 2)
```

- `OMA.S_oeis_a225551.cert_329` · line 12700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_329 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_330` · line 12738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_330 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 7) (10, 3)
```

- `OMA.S_oeis_a225551.cert_331` · line 12757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_331 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_332` · line 12791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_332 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_333` · line 12825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_333 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (9, 2) (10, 5)
```

- `OMA.S_oeis_a225551.cert_334` · line 12868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_334 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_335` · line 12911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_335 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_336` · line 12950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_336 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_337` · line 12994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_337 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_338` · line 13042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_338 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_339` · line 13081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_339 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_340` · line 13115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_340 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_341` · line 13158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_341 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_342` · line 13192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_342 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_343` · line 13235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_343 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_344` · line 13283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_344 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_345` · line 13326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_345 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_346` · line 13360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_346 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_347` · line 13403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_347 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_348` · line 13446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_348 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (7, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_349` · line 13485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_349 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_350` · line 13519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_350 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_351` · line 13567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_351 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_352` · line 13586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_352 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_353` · line 13620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_353 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_354` · line 13654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_354 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_355` · line 13697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_355 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_356` · line 13736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_356 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 8) (10, 1)
```

- `OMA.S_oeis_a225551.cert_357` · line 13774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_357 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_358` · line 13812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_358 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 2)
```

- `OMA.S_oeis_a225551.cert_359` · line 13831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_359 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_360` · line 13869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_360 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 8) (10, 5)
```

- `OMA.S_oeis_a225551.cert_361` · line 13907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_361 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 4)
```

- `OMA.S_oeis_a225551.cert_362` · line 13926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_362 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_363` · line 13960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_363 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 6)
```

- `OMA.S_oeis_a225551.cert_364` · line 13994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_364 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 8) (10, 5)
```

- `OMA.S_oeis_a225551.cert_365` · line 14028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_365 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_366` · line 14066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_366 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_367` · line 14105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_367 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_368` · line 14153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_368 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_369` · line 14172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_369 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_370` · line 14205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_370 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_371` · line 14234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_371 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_372` · line 14272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_372 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_373` · line 14315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_373 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_374` · line 14348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_374 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_375` · line 14377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_375 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_376` · line 14411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_376 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_377` · line 14459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_377 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_378` · line 14497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_378 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_379` · line 14526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_379 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 1)
```

- `OMA.S_oeis_a225551.cert_380` · line 14569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_380 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_381` · line 14588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_381 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_382` · line 14631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_382 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_383` · line 14655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_383 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_384` · line 14698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_384 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_385` · line 14732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_385 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_386` · line 14775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_386 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (8, 6) (9, 3)
```

- `OMA.S_oeis_a225551.cert_387` · line 14823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_387 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_388` · line 14866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_388 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_389` · line 14900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_389 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_390` · line 14943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_390 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_391` · line 14991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_391 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_392` · line 15034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_392 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_393` · line 15063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_393 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (7, 6) (9, 3)
```

- `OMA.S_oeis_a225551.cert_394` · line 15106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_394 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_395` · line 15144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_395 : OMA.S_oeis_a225551.Win 11 2 (8, 3) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_396` · line 15173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_396 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_397` · line 15212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_397 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (7, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_398` · line 15251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_398 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_399` · line 15294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_399 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_400` · line 15337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_400 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_401` · line 15371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_401 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_402` · line 15419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_402 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_403` · line 15458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_403 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (7, 5)
```

- `OMA.S_oeis_a225551.cert_404` · line 15502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_404 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (6, 4)
```

- `OMA.S_oeis_a225551.cert_405` · line 15550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_405 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 4) (1, 2)
```

- `OMA.S_oeis_a225551.cert_406` · line 15593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_406 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_407` · line 15641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_407 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (2, 3)
```

- `OMA.S_oeis_a225551.cert_408` · line 15684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_408 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_409` · line 15727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_409 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_410` · line 15770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_410 : OMA.S_oeis_a225551.Win 11 4 (3, 2) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_411` · line 15809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_411 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 6) (3, 4)
```

- `OMA.S_oeis_a225551.cert_412` · line 15848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_412 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (4, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_413` · line 15881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_413 : OMA.S_oeis_a225551.Win 11 2 (1, 3) (4, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_414` · line 15910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_414 : OMA.S_oeis_a225551.Win 11 1 (2, 5) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_415` · line 15943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_415 : OMA.S_oeis_a225551.Win 11 2 (1, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_416` · line 15972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_416 : OMA.S_oeis_a225551.Win 11 3 (1, 3) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_417` · line 16011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_417 : OMA.S_oeis_a225551.Win 11 4 (1, 3) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_418` · line 16059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_418 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_419` · line 16093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_419 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_420` · line 16137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_420 : OMA.S_oeis_a225551.Win 11 7 (3, 1) (5, 7) (3, 4)
```

- `OMA.S_oeis_a225551.cert_421` · line 16185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_421 : OMA.S_oeis_a225551.Win 11 5 (3, 2) (5, 7) (3, 4)
```

- `OMA.S_oeis_a225551.cert_422` · line 16228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_422 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (1, 7) (0, 3)
```

- `OMA.S_oeis_a225551.cert_423` · line 16266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_423 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (1, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_424` · line 16304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_424 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_425` · line 16323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_425 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_426` · line 16361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_426 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (1, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_427` · line 16395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_427 : OMA.S_oeis_a225551.Win 11 3 (3, 4) (4, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_428` · line 16438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_428 : OMA.S_oeis_a225551.Win 11 3 (3, 4) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_429` · line 16481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_429 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_430` · line 16510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_430 : OMA.S_oeis_a225551.Win 11 4 (3, 4) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_431` · line 16558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_431 : OMA.S_oeis_a225551.Win 11 5 (3, 4) (5, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_432` · line 16601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_432 : OMA.S_oeis_a225551.Win 11 6 (3, 3) (5, 7) (3, 6)
```

- `OMA.S_oeis_a225551.cert_433` · line 16640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_433 : OMA.S_oeis_a225551.Win 11 7 (3, 2) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_434` · line 16684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_434 : OMA.S_oeis_a225551.Win 11 8 (3, 1) (5, 7) (4, 4)
```

- `OMA.S_oeis_a225551.cert_435` · line 16723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_435 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 7) (1, 4)
```

- `OMA.S_oeis_a225551.cert_436` · line 16766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_436 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (2, 4)
```

- `OMA.S_oeis_a225551.cert_437` · line 16809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_437 : OMA.S_oeis_a225551.Win 11 2 (2, 3) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_438` · line 16847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_438 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (3, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_439` · line 16891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_439 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (2, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_440` · line 16934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_440 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_441` · line 16977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_441 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_442` · line 17021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_442 : OMA.S_oeis_a225551.Win 11 6 (2, 2) (5, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_443` · line 17069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_443 : OMA.S_oeis_a225551.Win 11 7 (2, 2) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_444` · line 17113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_444 : OMA.S_oeis_a225551.Win 11 3 (1, 2) (3, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_445` · line 17152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_445 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_446` · line 17196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_446 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (2, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_447` · line 17239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_447 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_448` · line 17282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_448 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_449` · line 17330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_449 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_450` · line 17368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_450 : OMA.S_oeis_a225551.Win 11 2 (2, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_451` · line 17397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_451 : OMA.S_oeis_a225551.Win 11 3 (2, 4) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_452` · line 17440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_452 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (4, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_453` · line 17479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_453 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (3, 5)
```

- `OMA.S_oeis_a225551.cert_454` · line 17523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_454 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_455` · line 17561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_455 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_456` · line 17604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_456 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_457` · line 17648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_457 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_458` · line 17687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_458 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_459` · line 17721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_459 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_460` · line 17769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_460 : OMA.S_oeis_a225551.Win 11 6 (2, 2) (5, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_461` · line 17817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_461 : OMA.S_oeis_a225551.Win 11 8 (3, 1) (5, 7) (3, 6)
```

- `OMA.S_oeis_a225551.cert_462` · line 17861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_462 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_463` · line 17905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_463 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_464` · line 17939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_464 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (5, 5) (8, 3)
```

- `OMA.S_oeis_a225551.cert_465` · line 17982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_465 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_466` · line 18030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_466 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (7, 4)
```

- `OMA.S_oeis_a225551.cert_467` · line 18073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_467 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 7) (10, 3)
```

- `OMA.S_oeis_a225551.cert_468` · line 18111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_468 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_469` · line 18149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_469 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_470` · line 18168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_470 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_471` · line 18202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_471 : OMA.S_oeis_a225551.Win 11 3 (7, 4) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_472` · line 18245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_472 : OMA.S_oeis_a225551.Win 11 3 (7, 4) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_473` · line 18288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_473 : OMA.S_oeis_a225551.Win 11 1 (8, 5) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_474` · line 18321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_474 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (7, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_475` · line 18350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_475 : OMA.S_oeis_a225551.Win 11 4 (7, 4) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_476` · line 18398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_476 : OMA.S_oeis_a225551.Win 11 5 (7, 4) (5, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_477` · line 18441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_477 : OMA.S_oeis_a225551.Win 11 6 (6, 3) (5, 7) (7, 6)
```

- `OMA.S_oeis_a225551.cert_478` · line 18480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_478 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (6, 5)
```

- `OMA.S_oeis_a225551.cert_479` · line 18519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_479 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (6, 4)
```

- `OMA.S_oeis_a225551.cert_480` · line 18553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_480 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 6) (8, 2)
```

- `OMA.S_oeis_a225551.cert_481` · line 18596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_481 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (7, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_482` · line 18639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_482 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_483` · line 18682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_483 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_484` · line 18725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_484 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_485` · line 18763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_485 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_486` · line 18796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_486 : OMA.S_oeis_a225551.Win 11 2 (8, 0) (7, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_487` · line 18825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_487 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_488` · line 18864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_488 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_489` · line 18898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_489 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_490` · line 18946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_490 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_491` · line 18984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_491 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_492` · line 19027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_492 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_493` · line 19060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_493 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_494` · line 19089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_494 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_495` · line 19123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_495 : OMA.S_oeis_a225551.Win 11 6 (6, 1) (6, 6) (8, 3)
```

- `OMA.S_oeis_a225551.cert_496` · line 19171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_496 : OMA.S_oeis_a225551.Win 11 3 (8, 3) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_497` · line 19214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_497 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_498` · line 19253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_498 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 6) (7, 4)
```

- `OMA.S_oeis_a225551.cert_499` · line 19292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_499 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (6, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_500` · line 19326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_500 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_501` · line 19365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_501 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_502` · line 19404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_502 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_503` · line 19447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_503 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_504` · line 19481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_504 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (8, 2)
```

- `OMA.S_oeis_a225551.cert_505` · line 19519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_505 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (9, 4) (7, 0)
```

- `OMA.S_oeis_a225551.cert_506` · line 19552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_506 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_507` · line 19585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_507 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_508` · line 19618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_508 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_509` · line 19637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_509 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_510` · line 19665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_510 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_511` · line 19689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_511 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 6) (9, 1)
```

- `OMA.S_oeis_a225551.cert_512` · line 19727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_512 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_513` · line 19755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_513 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_514` · line 19779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_514 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_515` · line 19817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_515 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_516` · line 19841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_516 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 6) (9, 2)
```

- `OMA.S_oeis_a225551.cert_517` · line 19870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_517 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (7, 4)
```

- `OMA.S_oeis_a225551.cert_518` · line 19909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_518 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_519` · line 19933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_519 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_520` · line 19976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_520 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_521` · line 20015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_521 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_522` · line 20048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_522 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_523` · line 20077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_523 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_524` · line 20101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_524 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 6) (8, 3)
```

- `OMA.S_oeis_a225551.cert_525` · line 20130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_525 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_526` · line 20164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_526 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_527` · line 20208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_527 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (7, 4)
```

- `OMA.S_oeis_a225551.cert_528` · line 20256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_528 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 7) (8, 5)
```

- `OMA.S_oeis_a225551.cert_529` · line 20304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_529 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_530` · line 20342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_530 : OMA.S_oeis_a225551.Win 11 2 (8, 4) (7, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_531` · line 20371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_531 : OMA.S_oeis_a225551.Win 11 3 (8, 4) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_532` · line 20414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_532 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_533` · line 20453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_533 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 7) (7, 5)
```

- `OMA.S_oeis_a225551.cert_534` · line 20492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_534 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_535` · line 20540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_535 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_536` · line 20588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_536 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_537` · line 20607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_537 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_538` · line 20650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_538 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (6, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_539` · line 20688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_539 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_540` · line 20717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_540 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_541` · line 20756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_541 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_542` · line 20804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_542 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (7, 6)
```

- `OMA.S_oeis_a225551.cert_543` · line 20848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_543 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (6, 5)
```

- `OMA.S_oeis_a225551.cert_544` · line 20892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_544 : OMA.S_oeis_a225551.Win 11 10 (4, 0) (0, 2) (5, 5)
```

- `OMA.S_oeis_a225551.auxiliary_bound_counterexample` · line 20935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.auxiliary_bound_counterexample :
  OMA.S_oeis_a225551.Start 11 (4, 0) (0, 2) (5, 5) ∧ OMA.S_oeis_a225551.Win 11 10 (4, 0) (0, 2) (5, 5)
```

### [`Probe.lean`](lean/unverified/Probe.lean)

**unverified — fails.**

First error

> Unknown identifier `csSup_mem`

No named theorems or lemmas found.

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

- `OMA.S_oeis_a225551.attacked_aligned` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_aligned {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Attacked w q b) :
  OMA.S_oeis_a225551.Aligned q b
```

- `OMA.S_oeis_a225551.escape_left` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_left (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0)) :
  ∃ b,
    (b = (-1, -1) ∨ b = (-1, 0) ∨ b = (-1, 1) ∨ b = (0, -1) ∨ b = (0, 1)) ∧
      ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.escape_local` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_local (wx wy qx qy : ℤ) (hw : wx ≤ -2 ∨ 2 ≤ wx ∨ wy ≤ -2 ∨ 2 ≤ wy) (hq : qx ≠ 0 ∨ qy ≠ 0) :
  ∃ x y,
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∧
      (x ≠ 0 ∨ y ≠ 0) ∧
        (wx - x ≤ -2 ∨ 2 ≤ wx - x ∨ wy - y ≤ -2 ∨ 2 ≤ wy - y) ∧
          (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.interior_has_reply` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.interior_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hxb : 0 < b.1) (hxn : b.1 + 1 < ↑n) (hyb : 0 < b.2)
  (hyn : b.2 + 1 < ↑n) (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.no_reply_on_edge` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.no_reply_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  b.1 = 0 ∨ b.1 = ↑n - 1 ∨ b.2 = 0 ∨ b.2 = ↑n - 1
```

- `OMA.S_oeis_a225551.kadj_comm` · line 178 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_comm {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj b a
```

- `OMA.S_oeis_a225551.white_preserves_separation` · line 181 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.white_preserves_separation {n : ℕ} {w q b w' q' : ℤ × ℤ} (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hm : OMA.S_oeis_a225551.WMove n w q b w' q') :
  w' ≠ b ∧ ¬OMA.S_oeis_a225551.KAdj w' b ∧ q' ≠ b
```

- `OMA.S_oeis_a225551.not_win_of_margin` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.not_win_of_margin {n k : ℕ} {w q b : ℤ × ℤ} (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b)
  (hqb : q ≠ b) (hxlo : ↑k ≤ b.1) (hxhi : b.1 + ↑k < ↑n) (hylo : ↑k ≤ b.2) (hyhi : b.2 + ↑k < ↑n) :
  ¬OMA.S_oeis_a225551.Win n k w q b
```

- `OMA.S_oeis_a225551.margin_lt_of_win` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.margin_lt_of_win {n k e : ℕ} {w q b : ℤ × ℤ} (hstart : OMA.S_oeis_a225551.Start n w q b)
  (hwin : OMA.S_oeis_a225551.Win n k w q b) (hxlo : ↑e ≤ b.1) (hxhi : b.1 + ↑e < ↑n) (hylo : ↑e ≤ b.2)
  (hyhi : b.2 + ↑e < ↑n) : e < k
```

- `OMA.S_oeis_a225551.checked_quadrant_escape` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_quadrant_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) :
  ∃ b, (b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1)) ∧ ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.checked_local_escape` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_local_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) (sx sy : ℤ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
  ∃ x y,
    (x = sx ∧ y = 0 ∨ x = 0 ∧ y = sy ∨ x = sx ∧ y = sy) ∧
      (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.checked_far_has_reply` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_far_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.mate_requires_near_king` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_requires_near_king {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  |w.1 - b.1| ≤ 2 ∧ |w.2 - b.2| ≤ 2
```

- `OMA.S_oeis_a225551.finite_least_budgets` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_least_budgets {ι : Type} [Finite ι] (P : ι → ℕ → Prop) :
  {k | ∃ i, IsLeast {j | P i j} k}.Finite
```

- `OMA.S_oeis_a225551.onboard_finite` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_finite (n : ℕ) : {s | OMA.S_oeis_a225551.OnBoard n s}.Finite
```

- `OMA.S_oeis_a225551.finite_lengths` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_lengths (n : ℕ) :
  {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}.Finite
```

- `OMA.S_oeis_a225551.lengths_bddAbove` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.lengths_bddAbove (n : ℕ) :
  BddAbove {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}
```

- `OMA.S_oeis_a225551.longest_attained` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.longest_attained {n : ℕ}
  (hex : ∃ w q b k, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.mate_one_example` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_one_example {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a225551.Start n (0, 2) (2, 1) (0, 0) ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j (0, 2) (2, 1) (0, 0)} 1
```

- `OMA.S_oeis_a225551.one_le_a` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225551.a n
```

- `OMA.S_oeis_a225551.a_attained` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_attained {n : ℕ} (hn : 3 ≤ n) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.win_transport` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_transport {n : ℕ} (f : ℤ × ℤ ≃ ℤ × ℤ)
  (ha : ∀ (w q b : ℤ × ℤ), OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked (f w) (f q) (f b))
  (hb : ∀ (w q b c : ℤ × ℤ), OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n (f w) (f q) (f b) (f c))
  (hw :
    ∀ (w q b w' q' : ℤ × ℤ),
      OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n (f w) (f q) (f b) (f w') (f q'))
  (k : ℕ) (w q b : ℤ × ℤ) : OMA.S_oeis_a225551.Win n k w q b → OMA.S_oeis_a225551.Win n k (f w) (f q) (f b)
```

- `OMA.S_oeis_a225551.dirs_swap` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_swap {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : d.swap ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_swap` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_swap {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk s.swap) q.swap b.swap
```

- `OMA.S_oeis_a225551.attacked_swap` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_swap {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.onboard_swap` · line 416 · verified · axioms none

```lean
OMA.S_oeis_a225551.onboard_swap {n : ℕ} {s : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n s ↔ OMA.S_oeis_a225551.OnBoard n s.swap
```

- `OMA.S_oeis_a225551.kadj_swap` · line 419 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_swap {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj a.swap b.swap
```

- `OMA.S_oeis_a225551.bmove_swap` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_swap {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n w.swap q.swap b.swap c.swap
```

- `OMA.S_oeis_a225551.wmove_swap` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_swap {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n w.swap q.swap b.swap w'.swap q'.swap
```

- `OMA.S_oeis_a225551.win_swap` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_swap {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔ OMA.S_oeis_a225551.Win n k w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.flipX_involutive` · line 466 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_involutive (n : ℕ) : Function.Involutive (OMA.S_oeis_a225551.flipX n)
```

- `OMA.S_oeis_a225551.flipX_flipX` · line 469 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_flipX (n : ℕ) (p : ℤ × ℤ) : OMA.S_oeis_a225551.flipX n (OMA.S_oeis_a225551.flipX n p) = p
```

- `OMA.S_oeis_a225551.flipX_inj` · line 472 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_inj {n : ℕ} {p q : ℤ × ℤ} : OMA.S_oeis_a225551.flipX n p = OMA.S_oeis_a225551.flipX n q ↔ p = q
```

- `OMA.S_oeis_a225551.flipX_eq_iff` · line 475 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_eq_iff {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.flipX n p = q ↔ p = OMA.S_oeis_a225551.flipX n q
```

- `OMA.S_oeis_a225551.dirs_flipX` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_flipX {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : (-d.1, d.2) ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_flipX` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_flipX (n : ℕ) {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk (OMA.S_oeis_a225551.flipX n s)) (OMA.S_oeis_a225551.flipX n q)
    (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.attacked_flipX` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_flipX {n : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔
    OMA.S_oeis_a225551.Attacked (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.onboard_flipX` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_flipX {n : ℕ} {p : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n p ↔ OMA.S_oeis_a225551.OnBoard n (OMA.S_oeis_a225551.flipX n p)
```

- `OMA.S_oeis_a225551.kadj_flipX` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_flipX {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.KAdj p q ↔ OMA.S_oeis_a225551.KAdj (OMA.S_oeis_a225551.flipX n p) (OMA.S_oeis_a225551.flipX n q)
```

- `OMA.S_oeis_a225551.bmove_flipX` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_flipX {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔
    OMA.S_oeis_a225551.BMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n c)
```

- `OMA.S_oeis_a225551.wmove_flipX` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_flipX {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔
    OMA.S_oeis_a225551.WMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n w') (OMA.S_oeis_a225551.flipX n q')
```

- `OMA.S_oeis_a225551.win_flipX` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_flipX {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔
    OMA.S_oeis_a225551.Win n k (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.axisStep_distance` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_distance (n : ℕ) (x : ℤ) : |OMA.S_oeis_a225551.axisStep n x - x| ≤ 1
```

- `OMA.S_oeis_a225551.axisStep_onboard` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_onboard {n : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hxn : x < ↑n) :
  0 ≤ OMA.S_oeis_a225551.axisStep n x ∧ OMA.S_oeis_a225551.axisStep n x < ↑n
```

- `OMA.S_oeis_a225551.axisRadius_step` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisRadius_step {n : ℕ} {x : ℤ} (hn : 0 < n) :
  OMA.S_oeis_a225551.axisRadius n (OMA.S_oeis_a225551.axisStep n x) = max 0 (OMA.S_oeis_a225551.axisRadius n x - 1)
```

- `OMA.S_oeis_a225551.centralRadius_nonneg` · line 581 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_nonneg (n : ℕ) (w : ℤ × ℤ) : 0 ≤ OMA.S_oeis_a225551.centralRadius n w
```

- `OMA.S_oeis_a225551.centralStep_radius` · line 584 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_radius {n : ℕ} {w : ℤ × ℤ} (hn : 0 < n) (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) :
  OMA.S_oeis_a225551.centralRadius n (OMA.S_oeis_a225551.centralStep n w) = OMA.S_oeis_a225551.centralRadius n w - 1
```

- `OMA.S_oeis_a225551.centralStep_legal` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_legal {n : ℕ} {w q b : ℤ × ℤ} (hn : 0 < n) (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|)
  (hq : OMA.S_oeis_a225551.centralStep n w ≠ q) :
  OMA.S_oeis_a225551.WMove n w q b (OMA.S_oeis_a225551.centralStep n w) q
```

- `OMA.S_oeis_a225551.centralRadius_le` · line 612 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_le {n : ℕ} {w : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w) :
  OMA.S_oeis_a225551.centralRadius n w ≤ ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.extremal_start` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.extremal_start {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a225551.Start n (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2))
```

- `OMA.S_oeis_a225551.formula_of_central_bound` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.formula_of_central_bound
  (upper :
    ∀ (n : ℕ),
      8 < n →
        ∀ (w q b : ℤ × ℤ),
          OMA.S_oeis_a225551.Start n w q b →
            OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b)
  (lower :
    ∀ (n : ℕ),
      8 < n → ∀ k < n - 2 + (n - 1) / 2, ¬OMA.S_oeis_a225551.Win n k (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2)))
  (n : ℕ) : 8 < n → ↑(OMA.S_oeis_a225551.a n) = 2 * ↑n - 3 - ↑(n / 2)
```

- `OMA.S_oeis_a225551.adjacent_queen_attacks` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.adjacent_queen_attacks {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj q b) :
  OMA.S_oeis_a225551.Attacked w q b
```

- `OMA.S_oeis_a225551.quiet_no_queen_capture` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_no_queen_capture {n : ℕ} {w w' q b : ℤ × ℤ} (hq : ¬OMA.S_oeis_a225551.Attacked w q b) :
  ¬OMA.S_oeis_a225551.BMove n w' q b q
```

- `OMA.S_oeis_a225551.centering_stalemate_example` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centering_stalemate_example :
  OMA.S_oeis_a225551.Start 9 (0, 3) (1, 8) (0, 6) ∧
    OMA.S_oeis_a225551.centralStep 9 (0, 3) = (1, 4) ∧
      OMA.S_oeis_a225551.WMove 9 (0, 3) (1, 8) (0, 6) (1, 4) (1, 8) ∧
        ¬OMA.S_oeis_a225551.Attacked (1, 4) (1, 8) (0, 6) ∧ ¬∃ c, OMA.S_oeis_a225551.BMove 9 (1, 4) (1, 8) (0, 6) c
```

- `OMA.S_oeis_a225551.slide_free_row` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_row {blk : ℤ × ℤ → Prop} {qx qy bx : ℤ} (hne : bx ≠ qx)
  (hfree : ∀ (t : ℤ), ¬blk (t, qy)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (bx, qy)
```

- `OMA.S_oeis_a225551.slide_free_col` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_col {blk : ℤ × ℤ → Prop} {qx qy by' : ℤ} (hne : by' ≠ qy)
  (hfree : ∀ (t : ℤ), ¬blk (qx, t)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (qx, by')
```

- `OMA.S_oeis_a225551.quiet_clear_axis` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_clear_axis {n : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b) :
  w.2 ≠ q.2 ∧ b.2 ≠ q.2 ∨ w.1 ≠ q.1 ∧ b.1 ≠ q.1
```

- `OMA.S_oeis_a225551.park_queen_on_edge` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.park_queen_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hn : 4 ≤ n) (hs : OMA.S_oeis_a225551.Start n w q b)
  (hqx : 0 < q.1) (hqxn : q.1 + 1 < ↑n) (hqy : 0 < q.2) (hqyn : q.2 + 1 < ↑n) :
  ∃ q',
    OMA.S_oeis_a225551.WMove n w q b w q' ∧
      (q'.1 = 0 ∨ q'.1 = ↑n - 1 ∨ q'.2 = 0 ∨ q'.2 = ↑n - 1) ∧ ¬OMA.S_oeis_a225551.KAdj q' b
```

- `OMA.S_oeis_a225551.win_succ` · line 816 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_succ {n k : ℕ} {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n (k + 1) w q b
```

- `OMA.S_oeis_a225551.win_mono` · line 824 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_mono {n k l : ℕ} {w q b : ℤ × ℤ} (hkl : k ≤ l) (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n l w q b
```

- `OMA.S_oeis_a225551.reply_start` · line 830 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.reply_start {n : ℕ} {w q b w' q' c : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hm : OMA.S_oeis_a225551.WMove n w q b w' q') (hc : OMA.S_oeis_a225551.BMove n w' q' b c) (hne : c ≠ q') :
  OMA.S_oeis_a225551.Start n w' q' c
```

- `OMA.S_oeis_a225551.least_budget_reply` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_reply {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (k + 2)) :
  ∃ w' q' c, OMA.S_oeis_a225551.Start n w' q' c ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w' q' c} (k + 1)
```

- `OMA.S_oeis_a225551.shorter_least_budget` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.shorter_least_budget {n k j : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {l | OMA.S_oeis_a225551.Win n l w q b} k) (hj : 1 ≤ j) (hjk : j ≤ k) :
  ∃ w' q' b', OMA.S_oeis_a225551.Start n w' q' b' ∧ IsLeast {l | OMA.S_oeis_a225551.Win n l w' q' b'} j
```

- `OMA.S_oeis_a225551.boardCode_injective` · line 879 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.boardCode_injective (n : ℕ) : Function.Injective OMA.S_oeis_a225551.boardCode
```

- `OMA.S_oeis_a225551.least_budget_le_positions` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_le_positions {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) : k ≤ n ^ 6
```

- `OMA.S_oeis_a225551.a_le_positions` · line 917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_le_positions {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225551.a n ≤ n ^ 6
```

- `OMA.S_oeis_a225551.no_reply_covers_neighbor` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.no_reply_covers_neighbor {n : ℕ} {w q b c : ℤ × ℤ}
  (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) (hc : OMA.S_oeis_a225551.OnBoard n c)
  (hadj : OMA.S_oeis_a225551.KAdj b c) : c = w ∨ OMA.S_oeis_a225551.KAdj c w ∨ c ≠ q ∧ OMA.S_oeis_a225551.Attacked w q c
```

- `OMA.S_oeis_a225551.left_edge_mate_shape` · line 937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.left_edge_mate_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ} (ht : 1 ≤ t) (htn : t + 1 < ↑n)
  (hw : OMA.S_oeis_a225551.OnBoard n w) (hq : OMA.S_oeis_a225551.OnBoard n q) (hsep : ¬OMA.S_oeis_a225551.KAdj w (0, t))
  (hwb : w ≠ (0, t)) (hqb : q ≠ (0, t)) (hcheck : OMA.S_oeis_a225551.Attacked w q (0, t))
  (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, t) c) :
  w.1 = 2 ∧
    (q = (1, t) ∧ |w.2 - t| ≤ 1 ∨
      q.1 = 0 ∧ 2 ≤ |q.2 - t| ∧ (w.2 = t ∨ w.2 = t - 1 ∧ q.2 = t + 2 ∨ w.2 = t + 1 ∧ q.2 = t - 2))
```

- `OMA.S_oeis_a225551.kadj_cases` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_cases {b c : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj b c) :
  c = (b.1 + 1, b.2) ∨
    c = (b.1 - 1, b.2) ∨
      c = (b.1, b.2 + 1) ∨
        c = (b.1, b.2 - 1) ∨
          c = (b.1 + 1, b.2 + 1) ∨ c = (b.1 + 1, b.2 - 1) ∨ c = (b.1 - 1, b.2 + 1) ∨ c = (b.1 - 1, b.2 - 1)
```

- `OMA.S_oeis_a225551.upper_of_central_exceptions` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.upper_of_central_exceptions {n : ℕ} (hn : 8 < n)
  (base :
    ∀ (w q b : ℤ × ℤ),
      OMA.S_oeis_a225551.Start n w q b →
        OMA.S_oeis_a225551.CentralException n w q b →
          OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b)
  (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225551.Start n w q b →
    OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b
```

- `OMA.S_oeis_a225551.left_edge_mate_of_shape` · line 1035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.left_edge_mate_of_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ}
  (shape :
    w.1 = 2 ∧
      (q = (1, t) ∧ |w.2 - t| ≤ 1 ∨
        q.1 = 0 ∧ 2 ≤ |q.2 - t| ∧ (w.2 = t ∨ w.2 = t - 1 ∧ q.2 = t + 2 ∨ w.2 = t + 1 ∧ q.2 = t - 2))) :
  OMA.S_oeis_a225551.Attacked w q (0, t) ∧ ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, t) c
```

- `OMA.S_oeis_a225551.edgeMargin_nonneg` · line 1101 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.edgeMargin_nonneg {n : ℕ} {b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) :
  0 ≤ OMA.S_oeis_a225551.edgeMargin n b
```

- `OMA.S_oeis_a225551.edgeMargin_le_half` · line 1106 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.edgeMargin_le_half {n : ℕ} {b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.edgeMargin n b ≤ ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.kingDistance_add_edgeMargin_le` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kingDistance_add_edgeMargin_le {n : ℕ} {w b : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.kingDistance w b + OMA.S_oeis_a225551.edgeMargin n b ≤ ↑n - 1
```

- `OMA.S_oeis_a225551.distance_margin_cap` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.distance_margin_cap {n : ℕ} {w b : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.kingDistance w b + 2 * OMA.S_oeis_a225551.edgeMargin n b ≤ ↑n - 1 + ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.corner_mate_shape` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.corner_mate_shape {n : ℕ} {w q : ℤ × ℤ} (hn : 2 ≤ n) (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hq : OMA.S_oeis_a225551.OnBoard n q) (hsep : ¬OMA.S_oeis_a225551.KAdj w (0, 0)) (hwb : w ≠ (0, 0)) (hqb : q ≠ (0, 0))
  (hcheck : OMA.S_oeis_a225551.Attacked w q (0, 0)) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, 0) c) :
  q = (1, 1) ∨
    q = (0, 1) ∧ w.2 = 2 ∧ w.1 ≤ 1 ∨
      q.1 = 0 ∧ 2 ≤ q.2 ∧ w.1 = 2 ∧ w.2 ≤ 1 ∨ q = (1, 0) ∧ w.1 = 2 ∧ w.2 ≤ 1 ∨ q.2 = 0 ∧ 2 ≤ q.1 ∧ w.2 = 2 ∧ w.1 ≤ 1
```

- `OMA.S_oeis_a225551.king_corner_cannot_mate` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.king_corner_cannot_mate {n : ℕ} {q b : ℤ × ℤ} (hn : 4 ≤ n) (hq : OMA.S_oeis_a225551.OnBoard n q)
  (hb : OMA.S_oeis_a225551.OnBoard n b) (hwb : (0, 0) ≠ b) (hsep : ¬OMA.S_oeis_a225551.KAdj (0, 0) b) (hqb : q ≠ b)
  (hcheck : OMA.S_oeis_a225551.Attacked (0, 0) q b) : ∃ c, OMA.S_oeis_a225551.BMove n (0, 0) q b c
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a225551.attacked_aligned` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_aligned {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Attacked w q b) :
  OMA.S_oeis_a225551.Aligned q b
```

- `OMA.S_oeis_a225551.escape_left` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_left (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0)) :
  ∃ b,
    (b = (-1, -1) ∨ b = (-1, 0) ∨ b = (-1, 1) ∨ b = (0, -1) ∨ b = (0, 1)) ∧
      ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.escape_local` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.escape_local (wx wy qx qy : ℤ) (hw : wx ≤ -2 ∨ 2 ≤ wx ∨ wy ≤ -2 ∨ 2 ≤ wy) (hq : qx ≠ 0 ∨ qy ≠ 0) :
  ∃ x y,
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∧
      (x ≠ 0 ∨ y ≠ 0) ∧
        (wx - x ≤ -2 ∨ 2 ≤ wx - x ∨ wy - y ≤ -2 ∨ 2 ≤ wy - y) ∧
          (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.interior_has_reply` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.interior_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hxb : 0 < b.1) (hxn : b.1 + 1 < ↑n) (hyb : 0 < b.2)
  (hyn : b.2 + 1 < ↑n) (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.no_reply_on_edge` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.no_reply_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  b.1 = 0 ∨ b.1 = ↑n - 1 ∨ b.2 = 0 ∨ b.2 = ↑n - 1
```

- `OMA.S_oeis_a225551.kadj_comm` · line 178 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_comm {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj b a
```

- `OMA.S_oeis_a225551.white_preserves_separation` · line 181 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.white_preserves_separation {n : ℕ} {w q b w' q' : ℤ × ℤ} (hwb : w ≠ b)
  (hkb : ¬OMA.S_oeis_a225551.KAdj w b) (hqb : q ≠ b) (hm : OMA.S_oeis_a225551.WMove n w q b w' q') :
  w' ≠ b ∧ ¬OMA.S_oeis_a225551.KAdj w' b ∧ q' ≠ b
```

- `OMA.S_oeis_a225551.not_win_of_margin` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.not_win_of_margin {n k : ℕ} {w q b : ℤ × ℤ} (hwb : w ≠ b) (hkb : ¬OMA.S_oeis_a225551.KAdj w b)
  (hqb : q ≠ b) (hxlo : ↑k ≤ b.1) (hxhi : b.1 + ↑k < ↑n) (hylo : ↑k ≤ b.2) (hyhi : b.2 + ↑k < ↑n) :
  ¬OMA.S_oeis_a225551.Win n k w q b
```

- `OMA.S_oeis_a225551.margin_lt_of_win` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.margin_lt_of_win {n k e : ℕ} {w q b : ℤ × ℤ} (hstart : OMA.S_oeis_a225551.Start n w q b)
  (hwin : OMA.S_oeis_a225551.Win n k w q b) (hxlo : ↑e ≤ b.1) (hxhi : b.1 + ↑e < ↑n) (hylo : ↑e ≤ b.2)
  (hyhi : b.2 + ↑e < ↑n) : e < k
```

- `OMA.S_oeis_a225551.checked_quadrant_escape` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_quadrant_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) :
  ∃ b, (b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1)) ∧ ((qx, qy) = b ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) b)
```

- `OMA.S_oeis_a225551.checked_local_escape` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_local_escape (qx qy : ℤ) (hq : (qx, qy) ≠ (0, 0))
  (hal : OMA.S_oeis_a225551.Aligned (qx, qy) (0, 0)) (sx sy : ℤ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
  ∃ x y,
    (x = sx ∧ y = 0 ∨ x = 0 ∧ y = sy ∨ x = sx ∧ y = sy) ∧
      (qx = x ∧ qy = y ∨ ¬OMA.S_oeis_a225551.Aligned (qx, qy) (x, y))
```

- `OMA.S_oeis_a225551.checked_far_has_reply` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.checked_far_has_reply {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|) :
  ∃ c, OMA.S_oeis_a225551.BMove n w q b c
```

- `OMA.S_oeis_a225551.mate_requires_near_king` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_requires_near_king {n : ℕ} {w q b : ℤ × ℤ} (hn : 2 ≤ n) (hb : OMA.S_oeis_a225551.OnBoard n b)
  (hqb : q ≠ b) (hcheck : OMA.S_oeis_a225551.Attacked w q b) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) :
  |w.1 - b.1| ≤ 2 ∧ |w.2 - b.2| ≤ 2
```

- `OMA.S_oeis_a225551.finite_least_budgets` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_least_budgets {ι : Type} [Finite ι] (P : ι → ℕ → Prop) :
  {k | ∃ i, IsLeast {j | P i j} k}.Finite
```

- `OMA.S_oeis_a225551.onboard_finite` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_finite (n : ℕ) : {s | OMA.S_oeis_a225551.OnBoard n s}.Finite
```

- `OMA.S_oeis_a225551.finite_lengths` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.finite_lengths (n : ℕ) :
  {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}.Finite
```

- `OMA.S_oeis_a225551.lengths_bddAbove` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.lengths_bddAbove (n : ℕ) :
  BddAbove {k | ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k}
```

- `OMA.S_oeis_a225551.longest_attained` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.longest_attained {n : ℕ}
  (hex : ∃ w q b k, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.mate_one_example` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.mate_one_example {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a225551.Start n (0, 2) (2, 1) (0, 0) ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j (0, 2) (2, 1) (0, 0)} 1
```

- `OMA.S_oeis_a225551.one_le_a` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.one_le_a {n : ℕ} (hn : 3 ≤ n) : 1 ≤ OMA.S_oeis_a225551.a n
```

- `OMA.S_oeis_a225551.a_attained` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_attained {n : ℕ} (hn : 3 ≤ n) :
  ∃ w q b, OMA.S_oeis_a225551.Start n w q b ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (OMA.S_oeis_a225551.a n)
```

- `OMA.S_oeis_a225551.win_transport` · line 364 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_transport {n : ℕ} (f : ℤ × ℤ ≃ ℤ × ℤ)
  (ha : ∀ (w q b : ℤ × ℤ), OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked (f w) (f q) (f b))
  (hb : ∀ (w q b c : ℤ × ℤ), OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n (f w) (f q) (f b) (f c))
  (hw :
    ∀ (w q b w' q' : ℤ × ℤ),
      OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n (f w) (f q) (f b) (f w') (f q'))
  (k : ℕ) (w q b : ℤ × ℤ) : OMA.S_oeis_a225551.Win n k w q b → OMA.S_oeis_a225551.Win n k (f w) (f q) (f b)
```

- `OMA.S_oeis_a225551.dirs_swap` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_swap {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : d.swap ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_swap` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_swap {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk s.swap) q.swap b.swap
```

- `OMA.S_oeis_a225551.attacked_swap` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_swap {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔ OMA.S_oeis_a225551.Attacked w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.onboard_swap` · line 416 · verified · axioms none

```lean
OMA.S_oeis_a225551.onboard_swap {n : ℕ} {s : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n s ↔ OMA.S_oeis_a225551.OnBoard n s.swap
```

- `OMA.S_oeis_a225551.kadj_swap` · line 419 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.kadj_swap {a b : ℤ × ℤ} : OMA.S_oeis_a225551.KAdj a b ↔ OMA.S_oeis_a225551.KAdj a.swap b.swap
```

- `OMA.S_oeis_a225551.bmove_swap` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_swap {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔ OMA.S_oeis_a225551.BMove n w.swap q.swap b.swap c.swap
```

- `OMA.S_oeis_a225551.wmove_swap` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_swap {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔ OMA.S_oeis_a225551.WMove n w.swap q.swap b.swap w'.swap q'.swap
```

- `OMA.S_oeis_a225551.win_swap` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_swap {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔ OMA.S_oeis_a225551.Win n k w.swap q.swap b.swap
```

- `OMA.S_oeis_a225551.flipX_involutive` · line 466 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_involutive (n : ℕ) : Function.Involutive (OMA.S_oeis_a225551.flipX n)
```

- `OMA.S_oeis_a225551.flipX_flipX` · line 469 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_flipX (n : ℕ) (p : ℤ × ℤ) : OMA.S_oeis_a225551.flipX n (OMA.S_oeis_a225551.flipX n p) = p
```

- `OMA.S_oeis_a225551.flipX_inj` · line 472 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_inj {n : ℕ} {p q : ℤ × ℤ} : OMA.S_oeis_a225551.flipX n p = OMA.S_oeis_a225551.flipX n q ↔ p = q
```

- `OMA.S_oeis_a225551.flipX_eq_iff` · line 475 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.flipX_eq_iff {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.flipX n p = q ↔ p = OMA.S_oeis_a225551.flipX n q
```

- `OMA.S_oeis_a225551.dirs_flipX` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.dirs_flipX {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a225551.dirs) : (-d.1, d.2) ∈ OMA.S_oeis_a225551.dirs
```

- `OMA.S_oeis_a225551.slide_flipX` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_flipX (n : ℕ) {blk : ℤ × ℤ → Prop} {q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Slide blk q b) :
  OMA.S_oeis_a225551.Slide (fun s => blk (OMA.S_oeis_a225551.flipX n s)) (OMA.S_oeis_a225551.flipX n q)
    (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.attacked_flipX` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.attacked_flipX {n : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Attacked w q b ↔
    OMA.S_oeis_a225551.Attacked (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.onboard_flipX` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.onboard_flipX {n : ℕ} {p : ℤ × ℤ} :
  OMA.S_oeis_a225551.OnBoard n p ↔ OMA.S_oeis_a225551.OnBoard n (OMA.S_oeis_a225551.flipX n p)
```

- `OMA.S_oeis_a225551.kadj_flipX` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_flipX {n : ℕ} {p q : ℤ × ℤ} :
  OMA.S_oeis_a225551.KAdj p q ↔ OMA.S_oeis_a225551.KAdj (OMA.S_oeis_a225551.flipX n p) (OMA.S_oeis_a225551.flipX n q)
```

- `OMA.S_oeis_a225551.bmove_flipX` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.bmove_flipX {n : ℕ} {w q b c : ℤ × ℤ} :
  OMA.S_oeis_a225551.BMove n w q b c ↔
    OMA.S_oeis_a225551.BMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n c)
```

- `OMA.S_oeis_a225551.wmove_flipX` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.wmove_flipX {n : ℕ} {w q b w' q' : ℤ × ℤ} :
  OMA.S_oeis_a225551.WMove n w q b w' q' ↔
    OMA.S_oeis_a225551.WMove n (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b) (OMA.S_oeis_a225551.flipX n w') (OMA.S_oeis_a225551.flipX n q')
```

- `OMA.S_oeis_a225551.win_flipX` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.win_flipX {n k : ℕ} {w q b : ℤ × ℤ} :
  OMA.S_oeis_a225551.Win n k w q b ↔
    OMA.S_oeis_a225551.Win n k (OMA.S_oeis_a225551.flipX n w) (OMA.S_oeis_a225551.flipX n q)
      (OMA.S_oeis_a225551.flipX n b)
```

- `OMA.S_oeis_a225551.axisStep_distance` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_distance (n : ℕ) (x : ℤ) : |OMA.S_oeis_a225551.axisStep n x - x| ≤ 1
```

- `OMA.S_oeis_a225551.axisStep_onboard` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisStep_onboard {n : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hxn : x < ↑n) :
  0 ≤ OMA.S_oeis_a225551.axisStep n x ∧ OMA.S_oeis_a225551.axisStep n x < ↑n
```

- `OMA.S_oeis_a225551.axisRadius_step` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.axisRadius_step {n : ℕ} {x : ℤ} (hn : 0 < n) :
  OMA.S_oeis_a225551.axisRadius n (OMA.S_oeis_a225551.axisStep n x) = max 0 (OMA.S_oeis_a225551.axisRadius n x - 1)
```

- `OMA.S_oeis_a225551.centralRadius_nonneg` · line 581 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_nonneg (n : ℕ) (w : ℤ × ℤ) : 0 ≤ OMA.S_oeis_a225551.centralRadius n w
```

- `OMA.S_oeis_a225551.centralStep_radius` · line 584 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_radius {n : ℕ} {w : ℤ × ℤ} (hn : 0 < n) (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) :
  OMA.S_oeis_a225551.centralRadius n (OMA.S_oeis_a225551.centralStep n w) = OMA.S_oeis_a225551.centralRadius n w - 1
```

- `OMA.S_oeis_a225551.centralStep_legal` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralStep_legal {n : ℕ} {w q b : ℤ × ℤ} (hn : 0 < n) (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hr : 0 < OMA.S_oeis_a225551.centralRadius n w) (hfar : 3 ≤ |w.1 - b.1| ∨ 3 ≤ |w.2 - b.2|)
  (hq : OMA.S_oeis_a225551.centralStep n w ≠ q) :
  OMA.S_oeis_a225551.WMove n w q b (OMA.S_oeis_a225551.centralStep n w) q
```

- `OMA.S_oeis_a225551.centralRadius_le` · line 612 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centralRadius_le {n : ℕ} {w : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w) :
  OMA.S_oeis_a225551.centralRadius n w ≤ ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.extremal_start` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.extremal_start {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a225551.Start n (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2))
```

- `OMA.S_oeis_a225551.formula_of_central_bound` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.formula_of_central_bound
  (upper :
    ∀ (n : ℕ),
      8 < n →
        ∀ (w q b : ℤ × ℤ),
          OMA.S_oeis_a225551.Start n w q b →
            OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b)
  (lower :
    ∀ (n : ℕ),
      8 < n → ∀ k < n - 2 + (n - 1) / 2, ¬OMA.S_oeis_a225551.Win n k (0, 0) (1, 0) (↑((n + 1) / 2), ↑((n + 1) / 2)))
  (n : ℕ) : 8 < n → ↑(OMA.S_oeis_a225551.a n) = 2 * ↑n - 3 - ↑(n / 2)
```

- `OMA.S_oeis_a225551.adjacent_queen_attacks` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.adjacent_queen_attacks {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj q b) :
  OMA.S_oeis_a225551.Attacked w q b
```

- `OMA.S_oeis_a225551.quiet_no_queen_capture` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_no_queen_capture {n : ℕ} {w w' q b : ℤ × ℤ} (hq : ¬OMA.S_oeis_a225551.Attacked w q b) :
  ¬OMA.S_oeis_a225551.BMove n w' q b q
```

- `OMA.S_oeis_a225551.centering_stalemate_example` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.centering_stalemate_example :
  OMA.S_oeis_a225551.Start 9 (0, 3) (1, 8) (0, 6) ∧
    OMA.S_oeis_a225551.centralStep 9 (0, 3) = (1, 4) ∧
      OMA.S_oeis_a225551.WMove 9 (0, 3) (1, 8) (0, 6) (1, 4) (1, 8) ∧
        ¬OMA.S_oeis_a225551.Attacked (1, 4) (1, 8) (0, 6) ∧ ¬∃ c, OMA.S_oeis_a225551.BMove 9 (1, 4) (1, 8) (0, 6) c
```

- `OMA.S_oeis_a225551.slide_free_row` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_row {blk : ℤ × ℤ → Prop} {qx qy bx : ℤ} (hne : bx ≠ qx)
  (hfree : ∀ (t : ℤ), ¬blk (t, qy)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (bx, qy)
```

- `OMA.S_oeis_a225551.slide_free_col` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.slide_free_col {blk : ℤ × ℤ → Prop} {qx qy by' : ℤ} (hne : by' ≠ qy)
  (hfree : ∀ (t : ℤ), ¬blk (qx, t)) : OMA.S_oeis_a225551.Slide blk (qx, qy) (qx, by')
```

- `OMA.S_oeis_a225551.quiet_clear_axis` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.quiet_clear_axis {n : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b) :
  w.2 ≠ q.2 ∧ b.2 ≠ q.2 ∨ w.1 ≠ q.1 ∧ b.1 ≠ q.1
```

- `OMA.S_oeis_a225551.park_queen_on_edge` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.park_queen_on_edge {n : ℕ} {w q b : ℤ × ℤ} (hn : 4 ≤ n) (hs : OMA.S_oeis_a225551.Start n w q b)
  (hqx : 0 < q.1) (hqxn : q.1 + 1 < ↑n) (hqy : 0 < q.2) (hqyn : q.2 + 1 < ↑n) :
  ∃ q',
    OMA.S_oeis_a225551.WMove n w q b w q' ∧
      (q'.1 = 0 ∨ q'.1 = ↑n - 1 ∨ q'.2 = 0 ∨ q'.2 = ↑n - 1) ∧ ¬OMA.S_oeis_a225551.KAdj q' b
```

- `OMA.S_oeis_a225551.win_succ` · line 816 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_succ {n k : ℕ} {w q b : ℤ × ℤ} (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n (k + 1) w q b
```

- `OMA.S_oeis_a225551.win_mono` · line 824 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.win_mono {n k l : ℕ} {w q b : ℤ × ℤ} (hkl : k ≤ l) (h : OMA.S_oeis_a225551.Win n k w q b) :
  OMA.S_oeis_a225551.Win n l w q b
```

- `OMA.S_oeis_a225551.reply_start` · line 830 · verified · axioms `propext`

```lean
OMA.S_oeis_a225551.reply_start {n : ℕ} {w q b w' q' c : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hm : OMA.S_oeis_a225551.WMove n w q b w' q') (hc : OMA.S_oeis_a225551.BMove n w' q' b c) (hne : c ≠ q') :
  OMA.S_oeis_a225551.Start n w' q' c
```

- `OMA.S_oeis_a225551.least_budget_reply` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_reply {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} (k + 2)) :
  ∃ w' q' c, OMA.S_oeis_a225551.Start n w' q' c ∧ IsLeast {j | OMA.S_oeis_a225551.Win n j w' q' c} (k + 1)
```

- `OMA.S_oeis_a225551.shorter_least_budget` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.shorter_least_budget {n k j : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {l | OMA.S_oeis_a225551.Win n l w q b} k) (hj : 1 ≤ j) (hjk : j ≤ k) :
  ∃ w' q' b', OMA.S_oeis_a225551.Start n w' q' b' ∧ IsLeast {l | OMA.S_oeis_a225551.Win n l w' q' b'} j
```

- `OMA.S_oeis_a225551.boardCode_injective` · line 879 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.boardCode_injective (n : ℕ) : Function.Injective OMA.S_oeis_a225551.boardCode
```

- `OMA.S_oeis_a225551.least_budget_le_positions` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.least_budget_le_positions {n k : ℕ} {w q b : ℤ × ℤ} (hs : OMA.S_oeis_a225551.Start n w q b)
  (hk : IsLeast {j | OMA.S_oeis_a225551.Win n j w q b} k) : k ≤ n ^ 6
```

- `OMA.S_oeis_a225551.a_le_positions` · line 917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.a_le_positions {n : ℕ} (hn : 3 ≤ n) : OMA.S_oeis_a225551.a n ≤ n ^ 6
```

- `OMA.S_oeis_a225551.no_reply_covers_neighbor` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.no_reply_covers_neighbor {n : ℕ} {w q b c : ℤ × ℤ}
  (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q b c) (hc : OMA.S_oeis_a225551.OnBoard n c)
  (hadj : OMA.S_oeis_a225551.KAdj b c) : c = w ∨ OMA.S_oeis_a225551.KAdj c w ∨ c ≠ q ∧ OMA.S_oeis_a225551.Attacked w q c
```

- `OMA.S_oeis_a225551.left_edge_mate_shape` · line 937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.left_edge_mate_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ} (ht : 1 ≤ t) (htn : t + 1 < ↑n)
  (hw : OMA.S_oeis_a225551.OnBoard n w) (hq : OMA.S_oeis_a225551.OnBoard n q) (hsep : ¬OMA.S_oeis_a225551.KAdj w (0, t))
  (hwb : w ≠ (0, t)) (hqb : q ≠ (0, t)) (hcheck : OMA.S_oeis_a225551.Attacked w q (0, t))
  (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, t) c) :
  w.1 = 2 ∧
    (q = (1, t) ∧ |w.2 - t| ≤ 1 ∨
      q.1 = 0 ∧ 2 ≤ |q.2 - t| ∧ (w.2 = t ∨ w.2 = t - 1 ∧ q.2 = t + 2 ∨ w.2 = t + 1 ∧ q.2 = t - 2))
```

- `OMA.S_oeis_a225551.kadj_cases` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kadj_cases {b c : ℤ × ℤ} (h : OMA.S_oeis_a225551.KAdj b c) :
  c = (b.1 + 1, b.2) ∨
    c = (b.1 - 1, b.2) ∨
      c = (b.1, b.2 + 1) ∨
        c = (b.1, b.2 - 1) ∨
          c = (b.1 + 1, b.2 + 1) ∨ c = (b.1 + 1, b.2 - 1) ∨ c = (b.1 - 1, b.2 + 1) ∨ c = (b.1 - 1, b.2 - 1)
```

- `OMA.S_oeis_a225551.upper_of_central_exceptions` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.upper_of_central_exceptions {n : ℕ} (hn : 8 < n)
  (base :
    ∀ (w q b : ℤ × ℤ),
      OMA.S_oeis_a225551.Start n w q b →
        OMA.S_oeis_a225551.CentralException n w q b →
          OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b)
  (w q b : ℤ × ℤ) :
  OMA.S_oeis_a225551.Start n w q b →
    OMA.S_oeis_a225551.Win n (n - 2 + (OMA.S_oeis_a225551.centralRadius n w).toNat) w q b
```

- `OMA.S_oeis_a225551.left_edge_mate_of_shape` · line 1035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.left_edge_mate_of_shape {n : ℕ} {w q : ℤ × ℤ} {t : ℤ}
  (shape :
    w.1 = 2 ∧
      (q = (1, t) ∧ |w.2 - t| ≤ 1 ∨
        q.1 = 0 ∧ 2 ≤ |q.2 - t| ∧ (w.2 = t ∨ w.2 = t - 1 ∧ q.2 = t + 2 ∨ w.2 = t + 1 ∧ q.2 = t - 2))) :
  OMA.S_oeis_a225551.Attacked w q (0, t) ∧ ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, t) c
```

- `OMA.S_oeis_a225551.edgeMargin_nonneg` · line 1101 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.edgeMargin_nonneg {n : ℕ} {b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) :
  0 ≤ OMA.S_oeis_a225551.edgeMargin n b
```

- `OMA.S_oeis_a225551.edgeMargin_le_half` · line 1106 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.edgeMargin_le_half {n : ℕ} {b : ℤ × ℤ} (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.edgeMargin n b ≤ ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.kingDistance_add_edgeMargin_le` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.kingDistance_add_edgeMargin_le {n : ℕ} {w b : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.kingDistance w b + OMA.S_oeis_a225551.edgeMargin n b ≤ ↑n - 1
```

- `OMA.S_oeis_a225551.distance_margin_cap` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.distance_margin_cap {n : ℕ} {w b : ℤ × ℤ} (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hb : OMA.S_oeis_a225551.OnBoard n b) :
  OMA.S_oeis_a225551.kingDistance w b + 2 * OMA.S_oeis_a225551.edgeMargin n b ≤ ↑n - 1 + ↑((n - 1) / 2)
```

- `OMA.S_oeis_a225551.corner_mate_shape` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.corner_mate_shape {n : ℕ} {w q : ℤ × ℤ} (hn : 2 ≤ n) (hw : OMA.S_oeis_a225551.OnBoard n w)
  (hq : OMA.S_oeis_a225551.OnBoard n q) (hsep : ¬OMA.S_oeis_a225551.KAdj w (0, 0)) (hwb : w ≠ (0, 0)) (hqb : q ≠ (0, 0))
  (hcheck : OMA.S_oeis_a225551.Attacked w q (0, 0)) (hnomove : ¬∃ c, OMA.S_oeis_a225551.BMove n w q (0, 0) c) :
  q = (1, 1) ∨
    q = (0, 1) ∧ w.2 = 2 ∧ w.1 ≤ 1 ∨
      q.1 = 0 ∧ 2 ≤ q.2 ∧ w.1 = 2 ∧ w.2 ≤ 1 ∨ q = (1, 0) ∧ w.1 = 2 ∧ w.2 ≤ 1 ∨ q.2 = 0 ∧ 2 ≤ q.1 ∧ w.2 = 2 ∧ w.1 ≤ 1
```

- `OMA.S_oeis_a225551.king_corner_cannot_mate` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.king_corner_cannot_mate {n : ℕ} {q b : ℤ × ℤ} (hn : 4 ≤ n) (hq : OMA.S_oeis_a225551.OnBoard n q)
  (hb : OMA.S_oeis_a225551.OnBoard n b) (hwb : (0, 0) ≠ b) (hsep : ¬OMA.S_oeis_a225551.KAdj (0, 0) b) (hqb : q ≠ b)
  (hcheck : OMA.S_oeis_a225551.Attacked (0, 0) q b) : ∃ c, OMA.S_oeis_a225551.BMove n (0, 0) q b c
```

- `OMA.S_oeis_a225551.cert_0` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_0 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 1) (0, 1)
```

- `OMA.S_oeis_a225551.cert_1` · line 1267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_1 : OMA.S_oeis_a225551.Win 11 2 (3, 0) (3, 1) (0, 0)
```

- `OMA.S_oeis_a225551.cert_2` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_2 : OMA.S_oeis_a225551.Win 11 3 (4, 0) (3, 1) (1, 0)
```

- `OMA.S_oeis_a225551.cert_3` · line 1320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_3 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_4` · line 1353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_4 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (2, 0)
```

- `OMA.S_oeis_a225551.cert_5` · line 1386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_5 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_6` · line 1419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_6 : OMA.S_oeis_a225551.Win 11 2 (3, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_7` · line 1438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_7 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_8` · line 1457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_8 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (3, 2) (0, 0)
```

- `OMA.S_oeis_a225551.cert_9` · line 1485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_9 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_10` · line 1514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_10 : OMA.S_oeis_a225551.Win 11 3 (3, 0) (3, 2) (1, 1)
```

- `OMA.S_oeis_a225551.cert_11` · line 1548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_11 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (3, 2) (0, 1)
```

- `OMA.S_oeis_a225551.cert_12` · line 1582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_12 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (4, 3) (1, 1)
```

- `OMA.S_oeis_a225551.cert_13` · line 1630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_13 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (1, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_14` · line 1668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_14 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 3) (0, 0)
```

- `OMA.S_oeis_a225551.cert_15` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_15 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_16` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_16 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (0, 3) (2, 0)
```

- `OMA.S_oeis_a225551.cert_17` · line 1763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_17 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (0, 3) (1, 0)
```

- `OMA.S_oeis_a225551.cert_18` · line 1792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_18 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 3) (1, 1)
```

- `OMA.S_oeis_a225551.cert_19` · line 1835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_19 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (4, 3) (0, 1)
```

- `OMA.S_oeis_a225551.cert_20` · line 1868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_20 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (4, 3) (0, 2)
```

- `OMA.S_oeis_a225551.cert_21` · line 1897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_21 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (4, 3) (1, 2)
```

- `OMA.S_oeis_a225551.cert_22` · line 1931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_22 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (2, 2)
```

- `OMA.S_oeis_a225551.cert_23` · line 1979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_23 : OMA.S_oeis_a225551.Win 11 1 (4, 2) (6, 3) (4, 0)
```

- `OMA.S_oeis_a225551.cert_24` · line 2012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_24 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (6, 3) (5, 0)
```

- `OMA.S_oeis_a225551.cert_25` · line 2041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_25 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (6, 3) (5, 1)
```

- `OMA.S_oeis_a225551.cert_26` · line 2080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_26 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (5, 4) (4, 2)
```

- `OMA.S_oeis_a225551.cert_27` · line 2128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_27 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_28` · line 2166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_28 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_29` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_29 : OMA.S_oeis_a225551.Win 11 2 (2, 1) (3, 4) (0, 3)
```

- `OMA.S_oeis_a225551.cert_30` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_30 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (4, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_31` · line 2271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_31 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (5, 4) (2, 3)
```

- `OMA.S_oeis_a225551.cert_32` · line 2314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_32 : OMA.S_oeis_a225551.Win 11 5 (3, 0) (5, 4) (3, 3)
```

- `OMA.S_oeis_a225551.cert_33` · line 2353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_33 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (4, 2)
```

- `OMA.S_oeis_a225551.cert_34` · line 2397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_34 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (1, 4) (0, 0)
```

- `OMA.S_oeis_a225551.cert_35` · line 2425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_35 : OMA.S_oeis_a225551.Win 11 1 (2, 1) (1, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_36` · line 2463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_36 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 4) (0, 1)
```

- `OMA.S_oeis_a225551.cert_37` · line 2482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_37 : OMA.S_oeis_a225551.Win 11 1 (2, 0) (1, 4) (0, 1)
```

- `OMA.S_oeis_a225551.cert_38` · line 2520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_38 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_39` · line 2554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_39 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (5, 4) (1, 2)
```

- `OMA.S_oeis_a225551.cert_40` · line 2597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_40 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (3, 4) (0, 2)
```

- `OMA.S_oeis_a225551.cert_41` · line 2640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_41 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (3, 4) (0, 3)
```

- `OMA.S_oeis_a225551.cert_42` · line 2669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_42 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (5, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_43` · line 2717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_43 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_44` · line 2755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_44 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_45` · line 2788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_45 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_46` · line 2817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_46 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (4, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_47` · line 2860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_47 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_48` · line 2899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_48 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (5, 4) (3, 3)
```

- `OMA.S_oeis_a225551.cert_49` · line 2942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_49 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (5, 4) (2, 3)
```

- `OMA.S_oeis_a225551.cert_50` · line 2976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_50 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (5, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_51` · line 3024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_51 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (5, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_52` · line 3067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_52 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 6) (0, 2)
```

- `OMA.S_oeis_a225551.cert_53` · line 3105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_53 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_54` · line 3143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_54 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_55` · line 3162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_55 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_56` · line 3200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_56 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (1, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_57` · line 3234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_57 : OMA.S_oeis_a225551.Win 11 3 (3, 3) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_58` · line 3277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_58 : OMA.S_oeis_a225551.Win 11 3 (3, 3) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_59` · line 3320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_59 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_60` · line 3353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_60 : OMA.S_oeis_a225551.Win 11 2 (3, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_61` · line 3382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_61 : OMA.S_oeis_a225551.Win 11 4 (3, 3) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_62` · line 3430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_62 : OMA.S_oeis_a225551.Win 11 5 (3, 3) (5, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_63` · line 3473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_63 : OMA.S_oeis_a225551.Win 11 6 (3, 2) (5, 6) (3, 5)
```

- `OMA.S_oeis_a225551.cert_64` · line 3512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_64 : OMA.S_oeis_a225551.Win 11 7 (3, 1) (5, 6) (4, 4)
```

- `OMA.S_oeis_a225551.cert_65` · line 3556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_65 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (4, 3)
```

- `OMA.S_oeis_a225551.cert_66` · line 3595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_66 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 5) (1, 3)
```

- `OMA.S_oeis_a225551.cert_67` · line 3643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_67 : OMA.S_oeis_a225551.Win 11 4 (2, 1) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_68` · line 3682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_68 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 5) (3, 3)
```

- `OMA.S_oeis_a225551.cert_69` · line 3726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_69 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (4, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_70` · line 3764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_70 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (4, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_71` · line 3797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_71 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (4, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_72` · line 3826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_72 : OMA.S_oeis_a225551.Win 11 2 (1, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_73` · line 3855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_73 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_74` · line 3894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_74 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (4, 5) (2, 4)
```

- `OMA.S_oeis_a225551.cert_75` · line 3937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_75 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_76` · line 3971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_76 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (5, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_77` · line 4019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_77 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 5) (0, 1)
```

- `OMA.S_oeis_a225551.cert_78` · line 4057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_78 : OMA.S_oeis_a225551.Win 11 1 (2, 2) (1, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_79` · line 4095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_79 : OMA.S_oeis_a225551.Win 11 2 (3, 1) (1, 5) (0, 2)
```

- `OMA.S_oeis_a225551.cert_80` · line 4114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_80 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (3, 5) (0, 3)
```

- `OMA.S_oeis_a225551.cert_81` · line 4157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_81 : OMA.S_oeis_a225551.Win 11 2 (1, 2) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_82` · line 4186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_82 : OMA.S_oeis_a225551.Win 11 3 (2, 1) (3, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_83` · line 4225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_83 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 5) (2, 3)
```

- `OMA.S_oeis_a225551.cert_84` · line 4264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_84 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 5) (1, 4)
```

- `OMA.S_oeis_a225551.cert_85` · line 4303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_85 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 5) (0, 4)
```

- `OMA.S_oeis_a225551.cert_86` · line 4332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_86 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_87` · line 4380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_87 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_88` · line 4418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_88 : OMA.S_oeis_a225551.Win 11 2 (2, 3) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_89` · line 4447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_89 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_90` · line 4490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_90 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_91` · line 4529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_91 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (3, 4)
```

- `OMA.S_oeis_a225551.cert_92` · line 4573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_92 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (1, 6) (0, 3)
```

- `OMA.S_oeis_a225551.cert_93` · line 4616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_93 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_94` · line 4659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_94 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_95` · line 4698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_95 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (3, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_96` · line 4736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_96 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_97` · line 4770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_97 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_98` · line 4818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_98 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (5, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_99` · line 4866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_99 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (3, 5)
```

- `OMA.S_oeis_a225551.cert_100` · line 4910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_100 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (4, 4)
```

- `OMA.S_oeis_a225551.cert_101` · line 4958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_101 : OMA.S_oeis_a225551.Win 11 1 (5, 2) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_102` · line 4996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_102 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_103` · line 5029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_103 : OMA.S_oeis_a225551.Win 11 2 (5, 2) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_104` · line 5058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_104 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_105` · line 5097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_105 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_106` · line 5130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_106 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_107` · line 5163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_107 : OMA.S_oeis_a225551.Win 11 2 (6, 1) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_108` · line 5192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_108 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_109` · line 5231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_109 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_110` · line 5260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_110 : OMA.S_oeis_a225551.Win 11 3 (5, 2) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_111` · line 5299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_111 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 3) (7, 2)
```

- `OMA.S_oeis_a225551.cert_112` · line 5338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_112 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (5, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_113` · line 5386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_113 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (5, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_114` · line 5429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_114 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_115` · line 5457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_115 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_116` · line 5486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_116 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_117` · line 5515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_117 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_118` · line 5553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_118 : OMA.S_oeis_a225551.Win 11 2 (6, 2) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_119` · line 5582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_119 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_120` · line 5621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_120 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_121` · line 5659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_121 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_122` · line 5678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_122 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_123` · line 5717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_123 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (5, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_124` · line 5760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_124 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_125` · line 5793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_125 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_126` · line 5822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_126 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (5, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_127` · line 5865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_127 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_128` · line 5884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_128 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (5, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_129` · line 5927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_129 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (5, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_130` · line 5960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_130 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (5, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_131` · line 5989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_131 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (5, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_132` · line 6023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_132 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (5, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_133` · line 6057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_133 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 6) (7, 2)
```

- `OMA.S_oeis_a225551.cert_134` · line 6100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_134 : OMA.S_oeis_a225551.Win 11 2 (5, 1) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_135` · line 6129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_135 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (6, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_136` · line 6172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_136 : OMA.S_oeis_a225551.Win 11 1 (5, 2) (10, 1) (6, 0)
```

- `OMA.S_oeis_a225551.cert_137` · line 6210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_137 : OMA.S_oeis_a225551.Win 11 1 (6, 2) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_138` · line 6248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_138 : OMA.S_oeis_a225551.Win 11 2 (5, 2) (10, 1) (8, 0)
```

- `OMA.S_oeis_a225551.cert_139` · line 6282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_139 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_140` · line 6311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_140 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_141` · line 6354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_141 : OMA.S_oeis_a225551.Win 11 2 (6, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_142` · line 6392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_142 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (10, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_143` · line 6431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_143 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_144` · line 6465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_144 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (10, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_145` · line 6504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_145 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (10, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_146` · line 6548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_146 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_147` · line 6596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_147 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_148` · line 6639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_148 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_149` · line 6682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_149 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_150` · line 6730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_150 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_151` · line 6768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_151 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_152` · line 6787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_152 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_153` · line 6825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_153 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_154` · line 6863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_154 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_155` · line 6882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_155 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_156` · line 6916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_156 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_157` · line 6950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_157 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_158` · line 6984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_158 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_159` · line 7022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_159 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_160` · line 7061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_160 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_161` · line 7109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_161 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 4) (8, 1)
```

- `OMA.S_oeis_a225551.cert_162` · line 7152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_162 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (5, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_163` · line 7195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_163 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_164` · line 7233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_164 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (6, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_165` · line 7257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_165 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 4) (9, 0)
```

- `OMA.S_oeis_a225551.cert_166` · line 7290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_166 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_167` · line 7323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_167 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_168` · line 7342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_168 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_169` · line 7370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_169 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_170` · line 7394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_170 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_171` · line 7422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_171 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_172` · line 7460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_172 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_173` · line 7479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_173 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_174` · line 7517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_174 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_175` · line 7551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_175 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_176` · line 7594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_176 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (9, 1)
```

- `OMA.S_oeis_a225551.cert_177` · line 7618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_177 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_178` · line 7647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_178 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_179` · line 7676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_179 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_180` · line 7719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_180 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_181` · line 7758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_181 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (5, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_182` · line 7806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_182 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_183` · line 7825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_183 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_184` · line 7858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_184 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_185` · line 7887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_185 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (5, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_186` · line 7925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_186 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (5, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_187` · line 7968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_187 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (5, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_188` · line 8001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_188 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (5, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_189` · line 8030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_189 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (5, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_190` · line 8064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_190 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (5, 4) (8, 3)
```

- `OMA.S_oeis_a225551.cert_191` · line 8098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_191 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_192` · line 8146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_192 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_193` · line 8184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_193 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_194` · line 8222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_194 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_195` · line 8241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_195 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_196` · line 8275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_196 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_197` · line 8318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_197 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_198` · line 8361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_198 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_199` · line 8394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_199 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_200` · line 8423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_200 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_201` · line 8471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_201 : OMA.S_oeis_a225551.Win 11 5 (7, 3) (5, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_202` · line 8514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_202 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (7, 5)
```

- `OMA.S_oeis_a225551.cert_203` · line 8553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_203 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (6, 4)
```

- `OMA.S_oeis_a225551.cert_204` · line 8592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_204 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (6, 3)
```

- `OMA.S_oeis_a225551.cert_205` · line 8626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_205 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (6, 5) (7, 1)
```

- `OMA.S_oeis_a225551.cert_206` · line 8669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_206 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 1) (10, 1)
```

- `OMA.S_oeis_a225551.cert_207` · line 8702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_207 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (6, 1) (10, 0)
```

- `OMA.S_oeis_a225551.cert_208` · line 8726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_208 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (6, 1) (9, 0)
```

- `OMA.S_oeis_a225551.cert_209` · line 8755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_209 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_210` · line 8788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_210 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_211` · line 8821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_211 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_212` · line 8854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_212 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_213` · line 8873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_213 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_214` · line 8916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_214 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_215` · line 8950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_215 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_216` · line 8984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_216 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 2) (10, 1)
```

- `OMA.S_oeis_a225551.cert_217` · line 9017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_217 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (7, 2) (10, 0)
```

- `OMA.S_oeis_a225551.cert_218` · line 9036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_218 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (7, 2) (10, 0)
```

- `OMA.S_oeis_a225551.cert_219` · line 9064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_219 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (7, 2) (10, 1)
```

- `OMA.S_oeis_a225551.cert_220` · line 9093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_220 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_221` · line 9136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_221 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_222` · line 9160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_222 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_223` · line 9179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_223 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_224` · line 9213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_224 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_225` · line 9247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_225 : OMA.S_oeis_a225551.Win 11 4 (6, 0) (8, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_226` · line 9290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_226 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_227` · line 9334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_227 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (8, 1)
```

- `OMA.S_oeis_a225551.cert_228` · line 9377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_228 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_229` · line 9425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_229 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_230` · line 9468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_230 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_231` · line 9511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_231 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_232` · line 9544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_232 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_233` · line 9573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_233 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_234` · line 9607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_234 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_235` · line 9650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_235 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_236` · line 9688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_236 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_237` · line 9726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_237 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_238` · line 9745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_238 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_239` · line 9783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_239 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_240` · line 9817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_240 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_241` · line 9860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_241 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_242` · line 9903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_242 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (7, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_243` · line 9936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_243 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (7, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_244` · line 9965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_244 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_245` · line 10013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_245 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_246` · line 10052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_246 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (7, 3)
```

- `OMA.S_oeis_a225551.cert_247` · line 10091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_247 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (7, 2)
```

- `OMA.S_oeis_a225551.cert_248` · line 10120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_248 : OMA.S_oeis_a225551.Win 11 2 (5, 1) (10, 1) (8, 0)
```

- `OMA.S_oeis_a225551.cert_249` · line 10154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_249 : OMA.S_oeis_a225551.Win 11 3 (4, 0) (10, 1) (7, 0)
```

- `OMA.S_oeis_a225551.cert_250` · line 10183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_250 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (6, 0)
```

- `OMA.S_oeis_a225551.cert_251` · line 10216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_251 : OMA.S_oeis_a225551.Win 11 3 (5, 0) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_252` · line 10255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_252 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_253` · line 10284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_253 : OMA.S_oeis_a225551.Win 11 3 (4, 1) (8, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_254` · line 10323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_254 : OMA.S_oeis_a225551.Win 11 4 (4, 0) (8, 3) (6, 2)
```

- `OMA.S_oeis_a225551.cert_255` · line 10367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_255 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (6, 3) (7, 1)
```

- `OMA.S_oeis_a225551.cert_256` · line 10415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_256 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (7, 0)
```

- `OMA.S_oeis_a225551.cert_257` · line 10448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_257 : OMA.S_oeis_a225551.Win 11 3 (5, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_258` · line 10487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_258 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_259` · line 10521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_259 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_260` · line 10550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_260 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_261` · line 10589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_261 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_262` · line 10618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_262 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_263` · line 10647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_263 : OMA.S_oeis_a225551.Win 11 3 (5, 1) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_264` · line 10686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_264 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (7, 2)
```

- `OMA.S_oeis_a225551.cert_265` · line 10730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_265 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_266` · line 10774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_266 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_267` · line 10813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_267 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_268` · line 10842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_268 : OMA.S_oeis_a225551.Win 11 5 (4, 0) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_269` · line 10881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_269 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_270` · line 10924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_270 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_271` · line 10967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_271 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_272` · line 11010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_272 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (8, 2)
```

- `OMA.S_oeis_a225551.cert_273` · line 11049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_273 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_274` · line 11077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_274 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_275` · line 11115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_275 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_276` · line 11134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_276 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_277` · line 11163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_277 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_278` · line 11182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_278 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_279` · line 11201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_279 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 2)
```

- `OMA.S_oeis_a225551.cert_280` · line 11235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_280 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_281` · line 11269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_281 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_282` · line 11308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_282 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_283` · line 11342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_283 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (6, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_284` · line 11380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_284 : OMA.S_oeis_a225551.Win 11 6 (4, 0) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_285` · line 11419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_285 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (8, 2)
```

- `OMA.S_oeis_a225551.cert_286` · line 11467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_286 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (7, 3)
```

- `OMA.S_oeis_a225551.cert_287` · line 11506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_287 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_288` · line 11525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_288 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (9, 0)
```

- `OMA.S_oeis_a225551.cert_289` · line 11553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_289 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_290` · line 11591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_290 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (8, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_291` · line 11610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_291 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (8, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_292` · line 11638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_292 : OMA.S_oeis_a225551.Win 11 2 (8, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_293` · line 11671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_293 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_294` · line 11690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_294 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_295` · line 11733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_295 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_296` · line 11776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_296 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (9, 1)
```

- `OMA.S_oeis_a225551.cert_297` · line 11795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_297 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_298` · line 11824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_298 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_299` · line 11863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_299 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_300` · line 11901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_300 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_301` · line 11935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_301 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_302` · line 11978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_302 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_303` · line 12016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_303 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_304` · line 12059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_304 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_305` · line 12102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_305 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_306` · line 12136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_306 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_307` · line 12175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_307 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 0)
```

- `OMA.S_oeis_a225551.cert_308` · line 12204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_308 : OMA.S_oeis_a225551.Win 11 3 (6, 0) (9, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_309` · line 12243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_309 : OMA.S_oeis_a225551.Win 11 4 (5, 0) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_310` · line 12277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_310 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_311` · line 12320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_311 : OMA.S_oeis_a225551.Win 11 5 (5, 0) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_312` · line 12363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_312 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_313` · line 12411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_313 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (9, 1)
```

- `OMA.S_oeis_a225551.cert_314` · line 12454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_314 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_315` · line 12492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_315 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_316` · line 12525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_316 : OMA.S_oeis_a225551.Win 11 2 (8, 1) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_317` · line 12554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_317 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_318` · line 12593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_318 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_319` · line 12632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_319 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_320` · line 12675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_320 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_321` · line 12718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_321 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_322` · line 12752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_322 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_323` · line 12800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_323 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 5) (10, 0)
```

- `OMA.S_oeis_a225551.cert_324` · line 12828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_324 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_325` · line 12847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_325 : OMA.S_oeis_a225551.Win 11 2 (7, 0) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_326` · line 12881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_326 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_327` · line 12915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_327 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_328` · line 12958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_328 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 7) (10, 2)
```

- `OMA.S_oeis_a225551.cert_329` · line 12996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_329 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_330` · line 13034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_330 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 7) (10, 3)
```

- `OMA.S_oeis_a225551.cert_331` · line 13053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_331 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_332` · line 13087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_332 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_333` · line 13121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_333 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (9, 2) (10, 5)
```

- `OMA.S_oeis_a225551.cert_334` · line 13164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_334 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_335` · line 13207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_335 : OMA.S_oeis_a225551.Win 11 6 (5, 0) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_336` · line 13246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_336 : OMA.S_oeis_a225551.Win 11 7 (4, 0) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_337` · line 13290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_337 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_338` · line 13338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_338 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_339` · line 13377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_339 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_340` · line 13411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_340 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_341` · line 13454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_341 : OMA.S_oeis_a225551.Win 11 4 (5, 1) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_342` · line 13488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_342 : OMA.S_oeis_a225551.Win 11 5 (5, 1) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_343` · line 13531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_343 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_344` · line 13579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_344 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (8, 2)
```

- `OMA.S_oeis_a225551.cert_345` · line 13622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_345 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 4) (10, 1)
```

- `OMA.S_oeis_a225551.cert_346` · line 13656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_346 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_347` · line 13699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_347 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_348` · line 13742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_348 : OMA.S_oeis_a225551.Win 11 3 (7, 1) (7, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_349` · line 13781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_349 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_350` · line 13815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_350 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_351` · line 13863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_351 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_352` · line 13882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_352 : OMA.S_oeis_a225551.Win 11 2 (7, 1) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_353` · line 13916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_353 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_354` · line 13950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_354 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_355` · line 13993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_355 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_356` · line 14032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_356 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 8) (10, 1)
```

- `OMA.S_oeis_a225551.cert_357` · line 14070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_357 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_358` · line 14108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_358 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 2)
```

- `OMA.S_oeis_a225551.cert_359` · line 14127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_359 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_360` · line 14165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_360 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 8) (10, 5)
```

- `OMA.S_oeis_a225551.cert_361` · line 14203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_361 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 4)
```

- `OMA.S_oeis_a225551.cert_362` · line 14222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_362 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 8) (10, 3)
```

- `OMA.S_oeis_a225551.cert_363` · line 14256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_363 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 8) (10, 6)
```

- `OMA.S_oeis_a225551.cert_364` · line 14290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_364 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 8) (10, 5)
```

- `OMA.S_oeis_a225551.cert_365` · line 14324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_365 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_366` · line 14362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_366 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_367` · line 14401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_367 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_368` · line 14449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_368 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_369` · line 14468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_369 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (9, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_370` · line 14501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_370 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_371` · line 14530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_371 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_372` · line 14568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_372 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_373` · line 14611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_373 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (6, 5) (10, 3)
```

- `OMA.S_oeis_a225551.cert_374` · line 14644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_374 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_375` · line 14673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_375 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 5) (9, 4)
```

- `OMA.S_oeis_a225551.cert_376` · line 14707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_376 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_377` · line 14755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_377 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (10, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_378` · line 14793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_378 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (10, 3) (9, 0)
```

- `OMA.S_oeis_a225551.cert_379` · line 14822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_379 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 1)
```

- `OMA.S_oeis_a225551.cert_380` · line 14865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_380 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (10, 1)
```

- `OMA.S_oeis_a225551.cert_381` · line 14884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_381 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_382` · line 14927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_382 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (9, 2)
```

- `OMA.S_oeis_a225551.cert_383` · line 14951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_383 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (10, 2)
```

- `OMA.S_oeis_a225551.cert_384` · line 14994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_384 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_385` · line 15028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_385 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (10, 4)
```

- `OMA.S_oeis_a225551.cert_386` · line 15071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_386 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (8, 6) (9, 3)
```

- `OMA.S_oeis_a225551.cert_387` · line 15119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_387 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_388` · line 15162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_388 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_389` · line 15196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_389 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_390` · line 15239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_390 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_391` · line 15287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_391 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_392` · line 15330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_392 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (7, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_393` · line 15359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_393 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (7, 6) (9, 3)
```

- `OMA.S_oeis_a225551.cert_394` · line 15402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_394 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_395` · line 15440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_395 : OMA.S_oeis_a225551.Win 11 2 (8, 3) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_396` · line 15469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_396 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_397` · line 15508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_397 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (7, 6) (8, 4)
```

- `OMA.S_oeis_a225551.cert_398` · line 15547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_398 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_399` · line 15590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_399 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (7, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_400` · line 15633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_400 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (7, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_401` · line 15667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_401 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_402` · line 15715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_402 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (5, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_403` · line 15754 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_403 : OMA.S_oeis_a225551.Win 11 8 (4, 0) (5, 6) (7, 5)
```

- `OMA.S_oeis_a225551.cert_404` · line 15798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_404 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (6, 4)
```

- `OMA.S_oeis_a225551.cert_405` · line 15846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_405 : OMA.S_oeis_a225551.Win 11 3 (3, 1) (4, 4) (1, 2)
```

- `OMA.S_oeis_a225551.cert_406` · line 15889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_406 : OMA.S_oeis_a225551.Win 11 4 (3, 1) (4, 4) (1, 3)
```

- `OMA.S_oeis_a225551.cert_407` · line 15937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_407 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (2, 3)
```

- `OMA.S_oeis_a225551.cert_408` · line 15980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_408 : OMA.S_oeis_a225551.Win 11 5 (3, 1) (4, 6) (3, 3)
```

- `OMA.S_oeis_a225551.cert_409` · line 16023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_409 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (4, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_410` · line 16066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_410 : OMA.S_oeis_a225551.Win 11 4 (3, 2) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_411` · line 16105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_411 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 6) (3, 4)
```

- `OMA.S_oeis_a225551.cert_412` · line 16144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_412 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (4, 6) (0, 4)
```

- `OMA.S_oeis_a225551.cert_413` · line 16177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_413 : OMA.S_oeis_a225551.Win 11 2 (1, 3) (4, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_414` · line 16206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_414 : OMA.S_oeis_a225551.Win 11 1 (2, 5) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_415` · line 16239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_415 : OMA.S_oeis_a225551.Win 11 2 (1, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_416` · line 16268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_416 : OMA.S_oeis_a225551.Win 11 3 (1, 3) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_417` · line 16307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_417 : OMA.S_oeis_a225551.Win 11 4 (1, 3) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_418` · line 16355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_418 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_419` · line 16389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_419 : OMA.S_oeis_a225551.Win 11 6 (3, 1) (4, 6) (2, 5)
```

- `OMA.S_oeis_a225551.cert_420` · line 16433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_420 : OMA.S_oeis_a225551.Win 11 7 (3, 1) (5, 7) (3, 4)
```

- `OMA.S_oeis_a225551.cert_421` · line 16481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_421 : OMA.S_oeis_a225551.Win 11 5 (3, 2) (5, 7) (3, 4)
```

- `OMA.S_oeis_a225551.cert_422` · line 16524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_422 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (1, 7) (0, 3)
```

- `OMA.S_oeis_a225551.cert_423` · line 16562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_423 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (1, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_424` · line 16600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_424 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_425` · line 16619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_425 : OMA.S_oeis_a225551.Win 11 1 (2, 3) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_426` · line 16657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_426 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (1, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_427` · line 16691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_427 : OMA.S_oeis_a225551.Win 11 3 (3, 4) (4, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_428` · line 16734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_428 : OMA.S_oeis_a225551.Win 11 3 (3, 4) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_429` · line 16777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_429 : OMA.S_oeis_a225551.Win 11 2 (3, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_430` · line 16806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_430 : OMA.S_oeis_a225551.Win 11 4 (3, 4) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_431` · line 16854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_431 : OMA.S_oeis_a225551.Win 11 5 (3, 4) (5, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_432` · line 16897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_432 : OMA.S_oeis_a225551.Win 11 6 (3, 3) (5, 7) (3, 6)
```

- `OMA.S_oeis_a225551.cert_433` · line 16936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_433 : OMA.S_oeis_a225551.Win 11 7 (3, 2) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_434` · line 16980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_434 : OMA.S_oeis_a225551.Win 11 8 (3, 1) (5, 7) (4, 4)
```

- `OMA.S_oeis_a225551.cert_435` · line 17019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_435 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 7) (1, 4)
```

- `OMA.S_oeis_a225551.cert_436` · line 17062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_436 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (2, 4)
```

- `OMA.S_oeis_a225551.cert_437` · line 17105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_437 : OMA.S_oeis_a225551.Win 11 2 (2, 3) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_438` · line 17143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_438 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (3, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_439` · line 17187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_439 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (2, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_440` · line 17230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_440 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_441` · line 17273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_441 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_442` · line 17317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_442 : OMA.S_oeis_a225551.Win 11 6 (2, 2) (5, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_443` · line 17365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_443 : OMA.S_oeis_a225551.Win 11 7 (2, 2) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_444` · line 17409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_444 : OMA.S_oeis_a225551.Win 11 3 (1, 2) (3, 6) (1, 5)
```

- `OMA.S_oeis_a225551.cert_445` · line 17448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_445 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 6) (2, 4)
```

- `OMA.S_oeis_a225551.cert_446` · line 17492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_446 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (2, 6) (1, 4)
```

- `OMA.S_oeis_a225551.cert_447` · line 17535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_447 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 6) (0, 5)
```

- `OMA.S_oeis_a225551.cert_448` · line 17578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_448 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (1, 5)
```

- `OMA.S_oeis_a225551.cert_449` · line 17626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_449 : OMA.S_oeis_a225551.Win 11 1 (2, 4) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_450` · line 17664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_450 : OMA.S_oeis_a225551.Win 11 2 (2, 4) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_451` · line 17693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_451 : OMA.S_oeis_a225551.Win 11 3 (2, 4) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_452` · line 17736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_452 : OMA.S_oeis_a225551.Win 11 4 (2, 3) (4, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_453` · line 17775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_453 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (3, 5)
```

- `OMA.S_oeis_a225551.cert_454` · line 17819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_454 : OMA.S_oeis_a225551.Win 11 2 (2, 2) (1, 7) (0, 4)
```

- `OMA.S_oeis_a225551.cert_455` · line 17857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_455 : OMA.S_oeis_a225551.Win 11 3 (2, 2) (3, 7) (0, 5)
```

- `OMA.S_oeis_a225551.cert_456` · line 17900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_456 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (2, 5)
```

- `OMA.S_oeis_a225551.cert_457` · line 17944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_457 : OMA.S_oeis_a225551.Win 11 3 (2, 3) (3, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_458` · line 17983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_458 : OMA.S_oeis_a225551.Win 11 4 (2, 2) (3, 7) (0, 6)
```

- `OMA.S_oeis_a225551.cert_459` · line 18017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_459 : OMA.S_oeis_a225551.Win 11 5 (2, 2) (4, 7) (1, 6)
```

- `OMA.S_oeis_a225551.cert_460` · line 18065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_460 : OMA.S_oeis_a225551.Win 11 6 (2, 2) (5, 7) (2, 6)
```

- `OMA.S_oeis_a225551.cert_461` · line 18113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_461 : OMA.S_oeis_a225551.Win 11 8 (3, 1) (5, 7) (3, 6)
```

- `OMA.S_oeis_a225551.cert_462` · line 18157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_462 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (4, 5)
```

- `OMA.S_oeis_a225551.cert_463` · line 18201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_463 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (8, 5) (9, 3)
```

- `OMA.S_oeis_a225551.cert_464` · line 18235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_464 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (5, 5) (8, 3)
```

- `OMA.S_oeis_a225551.cert_465` · line 18278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_465 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 5) (8, 4)
```

- `OMA.S_oeis_a225551.cert_466` · line 18326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_466 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (7, 4)
```

- `OMA.S_oeis_a225551.cert_467` · line 18369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_467 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 7) (10, 3)
```

- `OMA.S_oeis_a225551.cert_468` · line 18407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_468 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_469` · line 18445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_469 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_470` · line 18464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_470 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (9, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_471` · line 18498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_471 : OMA.S_oeis_a225551.Win 11 3 (7, 4) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_472` · line 18541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_472 : OMA.S_oeis_a225551.Win 11 3 (7, 4) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_473` · line 18584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_473 : OMA.S_oeis_a225551.Win 11 1 (8, 5) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_474` · line 18617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_474 : OMA.S_oeis_a225551.Win 11 2 (7, 4) (7, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_475` · line 18646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_475 : OMA.S_oeis_a225551.Win 11 4 (7, 4) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_476` · line 18694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_476 : OMA.S_oeis_a225551.Win 11 5 (7, 4) (5, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_477` · line 18737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_477 : OMA.S_oeis_a225551.Win 11 6 (6, 3) (5, 7) (7, 6)
```

- `OMA.S_oeis_a225551.cert_478` · line 18776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_478 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (6, 5)
```

- `OMA.S_oeis_a225551.cert_479` · line 18815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_479 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (6, 4)
```

- `OMA.S_oeis_a225551.cert_480` · line 18849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_480 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 6) (8, 2)
```

- `OMA.S_oeis_a225551.cert_481` · line 18892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_481 : OMA.S_oeis_a225551.Win 11 3 (6, 1) (7, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_482` · line 18935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_482 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_483` · line 18978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_483 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_484` · line 19021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_484 : OMA.S_oeis_a225551.Win 11 1 (8, 0) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_485` · line 19059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_485 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (7, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_486` · line 19092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_486 : OMA.S_oeis_a225551.Win 11 2 (8, 0) (7, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_487` · line 19121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_487 : OMA.S_oeis_a225551.Win 11 3 (7, 0) (7, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_488` · line 19160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_488 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (7, 3) (10, 2)
```

- `OMA.S_oeis_a225551.cert_489` · line 19194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_489 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_490` · line 19242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_490 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 4) (9, 2)
```

- `OMA.S_oeis_a225551.cert_491` · line 19280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_491 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_492` · line 19323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_492 : OMA.S_oeis_a225551.Win 11 1 (8, 2) (6, 4) (10, 2)
```

- `OMA.S_oeis_a225551.cert_493` · line 19356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_493 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 4) (10, 3)
```

- `OMA.S_oeis_a225551.cert_494` · line 19385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_494 : OMA.S_oeis_a225551.Win 11 4 (6, 1) (6, 4) (9, 3)
```

- `OMA.S_oeis_a225551.cert_495` · line 19419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_495 : OMA.S_oeis_a225551.Win 11 6 (6, 1) (6, 6) (8, 3)
```

- `OMA.S_oeis_a225551.cert_496` · line 19467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_496 : OMA.S_oeis_a225551.Win 11 3 (8, 3) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_497` · line 19510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_497 : OMA.S_oeis_a225551.Win 11 4 (7, 2) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_498` · line 19549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_498 : OMA.S_oeis_a225551.Win 11 5 (6, 1) (6, 6) (7, 4)
```

- `OMA.S_oeis_a225551.cert_499` · line 19588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_499 : OMA.S_oeis_a225551.Win 11 7 (5, 1) (6, 6) (7, 3)
```

- `OMA.S_oeis_a225551.cert_500` · line 19622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_500 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (8, 1)
```

- `OMA.S_oeis_a225551.cert_501` · line 19661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_501 : OMA.S_oeis_a225551.Win 11 3 (6, 2) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_502` · line 19700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_502 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 3) (9, 1)
```

- `OMA.S_oeis_a225551.cert_503` · line 19743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_503 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 3) (9, 2)
```

- `OMA.S_oeis_a225551.cert_504` · line 19777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_504 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (8, 2)
```

- `OMA.S_oeis_a225551.cert_505` · line 19815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_505 : OMA.S_oeis_a225551.Win 11 1 (7, 2) (9, 4) (7, 0)
```

- `OMA.S_oeis_a225551.cert_506` · line 19848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_506 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (8, 0)
```

- `OMA.S_oeis_a225551.cert_507` · line 19881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_507 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_508` · line 19914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_508 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_509` · line 19933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_509 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (9, 3) (10, 0)
```

- `OMA.S_oeis_a225551.cert_510` · line 19961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_510 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (9, 3) (10, 1)
```

- `OMA.S_oeis_a225551.cert_511` · line 19985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_511 : OMA.S_oeis_a225551.Win 11 3 (7, 2) (6, 6) (9, 1)
```

- `OMA.S_oeis_a225551.cert_512` · line 20023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_512 : OMA.S_oeis_a225551.Win 11 1 (8, 1) (6, 6) (10, 0)
```

- `OMA.S_oeis_a225551.cert_513` · line 20051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_513 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 6) (10, 1)
```

- `OMA.S_oeis_a225551.cert_514` · line 20075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_514 : OMA.S_oeis_a225551.Win 11 1 (8, 3) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_515` · line 20113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_515 : OMA.S_oeis_a225551.Win 11 2 (7, 2) (6, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_516` · line 20137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_516 : OMA.S_oeis_a225551.Win 11 4 (6, 2) (6, 6) (9, 2)
```

- `OMA.S_oeis_a225551.cert_517` · line 20166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_517 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (7, 4)
```

- `OMA.S_oeis_a225551.cert_518` · line 20205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_518 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 6) (10, 3)
```

- `OMA.S_oeis_a225551.cert_519` · line 20229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_519 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_520` · line 20272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_520 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_521` · line 20311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_521 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (6, 6) (10, 4)
```

- `OMA.S_oeis_a225551.cert_522` · line 20344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_522 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (6, 6) (10, 5)
```

- `OMA.S_oeis_a225551.cert_523` · line 20373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_523 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (9, 4)
```

- `OMA.S_oeis_a225551.cert_524` · line 20397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_524 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 6) (8, 3)
```

- `OMA.S_oeis_a225551.cert_525` · line 20426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_525 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 6) (9, 5)
```

- `OMA.S_oeis_a225551.cert_526` · line 20460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_526 : OMA.S_oeis_a225551.Win 11 6 (5, 1) (6, 6) (8, 5)
```

- `OMA.S_oeis_a225551.cert_527` · line 20504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_527 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (7, 4)
```

- `OMA.S_oeis_a225551.cert_528` · line 20552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_528 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (5, 7) (8, 5)
```

- `OMA.S_oeis_a225551.cert_529` · line 20600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_529 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (7, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_530` · line 20638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_530 : OMA.S_oeis_a225551.Win 11 2 (8, 4) (7, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_531` · line 20667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_531 : OMA.S_oeis_a225551.Win 11 3 (8, 4) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_532` · line 20710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_532 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_533` · line 20749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_533 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 7) (7, 5)
```

- `OMA.S_oeis_a225551.cert_534` · line 20788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_534 : OMA.S_oeis_a225551.Win 11 6 (6, 2) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_535` · line 20836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_535 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (9, 5)
```

- `OMA.S_oeis_a225551.cert_536` · line 20884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_536 : OMA.S_oeis_a225551.Win 11 2 (7, 3) (9, 7) (10, 4)
```

- `OMA.S_oeis_a225551.cert_537` · line 20903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_537 : OMA.S_oeis_a225551.Win 11 3 (7, 3) (6, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_538` · line 20946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_538 : OMA.S_oeis_a225551.Win 11 1 (8, 4) (6, 7) (10, 5)
```

- `OMA.S_oeis_a225551.cert_539` · line 20984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_539 : OMA.S_oeis_a225551.Win 11 4 (7, 3) (6, 7) (10, 6)
```

- `OMA.S_oeis_a225551.cert_540` · line 21013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_540 : OMA.S_oeis_a225551.Win 11 5 (6, 2) (6, 7) (9, 6)
```

- `OMA.S_oeis_a225551.cert_541` · line 21052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_541 : OMA.S_oeis_a225551.Win 11 7 (6, 2) (5, 7) (8, 6)
```

- `OMA.S_oeis_a225551.cert_542` · line 21100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_542 : OMA.S_oeis_a225551.Win 11 8 (5, 1) (5, 7) (7, 6)
```

- `OMA.S_oeis_a225551.cert_543` · line 21144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_543 : OMA.S_oeis_a225551.Win 11 9 (4, 0) (5, 7) (6, 5)
```

- `OMA.S_oeis_a225551.cert_544` · line 21188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.cert_544 : OMA.S_oeis_a225551.Win 11 10 (4, 0) (0, 2) (5, 5)
```

- `OMA.S_oeis_a225551.auxiliary_bound_counterexample` · line 21231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.auxiliary_bound_counterexample :
  OMA.S_oeis_a225551.Start 11 (4, 0) (0, 2) (5, 5) ∧ OMA.S_oeis_a225551.Win 11 10 (4, 0) (0, 2) (5, 5)
```

- `OMA.S_oeis_a225551.auxiliary_cap_lower_false` · line 21240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a225551.auxiliary_cap_lower_false :
  ¬∀ (n k : ℕ) (w q b : ℤ × ℤ),
      8 < n →
        OMA.S_oeis_a225551.Start n w q b →
          OMA.S_oeis_a225551.Win n k w q b →
            OMA.S_oeis_a225551.kingDistance w b + 2 * OMA.S_oeis_a225551.edgeMargin n b - 4 ≤ ↑k
```

## Beaten and unfiled work

- [`oeis-a225551.lean`](unfiled/oeis-a225551.lean) · unfiled · Proof attempt for A225551: Longest checkmate in king and queen versus king endgame on an n X n chessboard. · `type_of% @OMA.S_oeis_a225551.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
