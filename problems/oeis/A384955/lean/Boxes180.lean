import Boxes90

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem exclude_99 : excluded 99 := by
  apply elimination 99 21 73973506849774027735589410182974463878386309027150914851196780058228078862250465 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_108 : excluded 108 := by
  apply elimination 108 23 14466983503095378701528040052946812175339025577306944181939431840314667493637745308368004175 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_117 : excluded 117 := by
  apply elimination 117 25 11948135084604509593334658176151892917795442126454945256956285270681054729582389009938244121379203689425 (by decide +kernel)
  apply boxFromGroups _ _ 10 6 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_126 : excluded 126 := by
  apply elimination 126 26 14053089946651610455957662051966521368965286683997540548963338422039687638629795628914722386217321789824229573378125 (by decide +kernel)
  apply boxFromGroups _ _ 10 6 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_135 : excluded 135 := by
  apply elimination 135 30 219614487054394640062201157312886382106756281954853580037661787813919189804756256642890018313669930281090042545591186460788375 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_144 : excluded 144 := by
  apply elimination 144 34 6242453863134674159280493576873840010336617595295164767181706384337372867078665334825007175585358122771408075310502417124798597543181881 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_153 : excluded 153 := by
  apply elimination 153 35 621844374791766622652142883607411715402570851229214222416418639840819962460072374957927926299231812622331225622542807970188388317883592716286717922775 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_162 : excluded 162 := by
  apply elimination 162 38 75020921738568818969529023604777938816360981344040914825974514197382286625588309563317072945554137440544132797867846137655032363574323952359101932023935633009595 (by decide +kernel)
  apply boxFromGroups _ _ 10 8 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_171 : excluded 171 := by
  apply elimination 171 38 104320663643922854064759908597288899011583569565828552454759643749682329682607114026043091346580766956019559781612366432026161110913721907917560553073097102277321370362536116125 (by decide +kernel)
  apply boxFromGroups _ _ 10 8 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_180 : excluded 180 := by
  apply elimination 180 41 232686202693733862599049582035965612475106294718428622210917411512723310310325871966485045372279702732939171781430536230601320038144975906603343915376945110829291708457968783194867235085125 (by decide +kernel)
  apply boxFromGroups _ _ 10 9 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

end OMA.DecimalMultinomial
