set_option maxRecDepth 5000
namespace A264946Proof
open PowerSeries
noncomputable section
def recurrenceReal (x : ℝ) (b : ℕ → ℝ) : ℝ :=
  (x + 7)*(x + 9)*(x + 11)*(x + 12)*(1125*x^9 + 71100*x^8 + 1849290*x^7 + 25782456*x^6 +
    208721101*x^5 + 972463852*x^4 + 2219593700*x^3 + 50298752*x^2 - 10311481536*x -
    14857032960)*b 9 - (x + 8)*(x + 11)*(1125*x^11 + 105975*x^10 + 4287165*x^9 + 97635351*x^8 +
    1380358747*x^7 + 12566316081*x^6 + 73253605103*x^5 + 255547606333*x^4 + 398433897060*x^3 -
    409020958588*x^2 - 2573789550288*x - 2893020641280)*b 8 - (x + 7)*(55125*x^12 +
    5043150*x^11 + 203593785*x^10 + 4783109874*x^9 + 72494563771*x^8 + 740695604282*x^7 +
    5151899227595*x^6 + 23797245731102*x^5 + 66502991649164*x^4 + 73821686951912*x^3 -
    148787634331808*x^2 - 594255830565888*x - 585045220193280)*b 7 + (-111375*x^13 -
    10629900*x^12 - 452242260*x^11 - 11349359364*x^10 - 187042020462*x^9 - 2127929201500*x^8 -
    17043729555112*x^7 - 95651673757276*x^6 - 362118971182795*x^5 - 819923758737640*x^4 -
    569404973885116*x^3 + 2298397321892016*x^2 + 6690359386550016*x + 5779315376271360)*b 6 +
    4*(68625*x^13 + 6350850*x^12 + 262268790*x^11 + 6397257006*x^10 + 102643250092*x^9 +
    1138907266426*x^8 + 8907524302014*x^7 + 48769985579898*x^6 + 178866084976275*x^5 +
    380439835948764*x^4 + 162302253918524*x^3 - 1409022793603840*x^2 - 3584273436805056*x -
    2901502849512960)*b 5 + 8*(113625*x^13 + 10109475*x^12 + 400010115*x^11 + 9340598391*x^10 +
    143726469497*x^9 + 1536021852345*x^8 + 11649644036681*x^7 + 62442624371309*x^6 +
    227373943553018*x^5 + 494618567601008*x^4 + 295071232164264*x^3 - 1523160592469296*x^2 -
    4224581839405248*x - 3597712690682880)*b 4 + 16*(10125*x^13 + 791775*x^12 + 27734085*x^11 +
    599490219*x^10 + 9285055875*x^9 + 110260636645*x^8 + 1005826848007*x^7 + 6794028883657*x^6
    + 32142152171668*x^5 + 97251455731576*x^4 + 145564079336272*x^3 - 68830984119216*x^2 -
    616978454170176*x - 699609347458560)*b 3 - 16*(102375*x^13 + 8429850*x^12 + 302519490*x^11
    + 6252315786*x^10 + 82728789292*x^9 + 735119632054*x^8 + 4454619907050*x^7 +
    18120079094814*x^6 + 45886145527965*x^5 + 51009713975544*x^4 - 78118093654492*x^3 -
    396941915101552*x^2 - 632960801821824*x - 397766739363840)*b 2 - 64*(x + 1)*(28125*x^11 +
    2145375*x^10 + 69983925*x^9 + 1286257695*x^8 + 14737434403*x^7 + 109491713225*x^6 +
    526473720215*x^5 + 1544097805013*x^4 + 2140227079172*x^3 - 1382380121116*x^2 -
    9705594256208*x - 11040556116480)*x*b 1 - 512*(x - 1)*(x + 1)*(1125*x^9 + 81225*x^8 +
    2458590*x^7 + 40812786*x^6 + 406374277*x^5 + 2472650097*x^4 + 8781110488*x^3 +
    15058677204*x^2 + 1549576672*x - 21689733120)*x^2*b 0



lemma coeff_theta_iter (p : PowerSeries ℝ) (j n : ℕ) :
    coeff n ((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p)=(n:ℝ)^j*coeff n p := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',coeff_thetaPS,ih]; ring

lemma coeff_monomial_theta (p : PowerSeries ℝ) (c : ℝ) (j d n : ℕ) (hd : d≤9) :
    coeff (n+9) (C c*(X^d*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p))) =
      c*(n+(9-d):ℕ)^j*coeff (n+(9-d)) p := by
  rw [coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),coeff_theta_iter]
  rw [show n+9-d=n+(9-d) by omega]
  ring

set_option maxHeartbeats 4000000 in
lemma operatorAction_expanded (p : PowerSeries ℝ) : operatorAction p =
  C (-4768243200:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-56806686720:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (3090671603712:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-110417576951808:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (91609265018880:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-12372030720:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (15423375744:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-47358259200:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (18099336960:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (714713112576:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-4964684852736:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-236016065101824:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (294020940939264:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-239614227578880:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-1496502144:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-38191711056:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (9315148032:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (60505758648:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (1071659481600:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-20610992490624:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-226752321478656:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (310339791856512:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-56555051433984:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-11105143357440:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (8150234544:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (10907119652:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (75644737248:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-153487063924:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (785409342976:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-24880072882368:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-133233644595200:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (194185672589120:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (140218471612416:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (793383256064:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (85959184:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (10566975632:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (851243928:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-69153523438:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (286481357056:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-17292367099200:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-49862203009664:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (94169696894240:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (123192049978368:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (18815186085888:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-1884544112:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-4447818035:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-27950883436:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (37241142725:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-95623113760:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-7927330239344:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-10486969158464:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (35419525771312:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (40435942049792:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (3702545313792:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (177627196:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-570212386:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (1521533394:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (11561805236:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-130520683568:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-2445797181048:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-353422951520:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (7897490746592:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-299938790400:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-6444045878784:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (177177049:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (470507686:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (3295190849:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-815734984:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-56417448904:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-478199268536:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (435161849872:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (26746904416:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-5015404354816:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-4287864940032:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-33089426:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-27252250:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-547886742:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-392643832:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-14502411356:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-45434995416:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (118112544640:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-554251831648:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-1931849137344:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-1245100703232:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-5331485:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-16242856:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-181650259:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (408184578:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-2326368332:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (4543576456:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (14591476080:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-169142325952:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-382100913472:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-206804831744:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (1739856:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (1565034:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (36898326:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (122289396:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-7870776:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (2687735448:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (1222312224:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-25410134496:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-44686500480:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-20854559232:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-53985:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (209910:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (6454515:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (369540:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (60146160:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (452474520:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (101406960:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-2114305440:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-3087427200:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-1258222080:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-16650:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-10350:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-412650:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-1942650:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (7560900:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (33607800:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (6350400:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-92289600:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-115704000:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-41587200:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (1125:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1125:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-55125:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-111375:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (274500:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (909000:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (162000:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1638000:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1800000:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-576000:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) := by
  dsimp [operatorAction,operatorCoeff0,operatorCoeff1,operatorCoeff2,operatorCoeff3,operatorCoeff4,operatorCoeff5,operatorCoeff6,operatorCoeff7,operatorCoeff8,operatorCoeff9,operatorCoeff10,operatorCoeff11,operatorCoeff12,operatorCoeff13]
  simp only [map_neg,map_ofNat,map_one,map_zero]
  ring
set_option maxHeartbeats 5000000 in
lemma coeff_operatorAction (p : PowerSeries ℝ) (n : ℕ) :
    coeff (n+9) (operatorAction p)=recurrenceReal n (fun k => coeff (n+k) p) := by
  rw [operatorAction_expanded]
  simp only [map_add]
  simp only [coeff_monomial_theta p _ _ 0 n (by decide),show 9-0=9 from rfl]
  simp only [coeff_monomial_theta p _ _ 1 n (by decide),show 9-1=8 from rfl]
  simp only [coeff_monomial_theta p _ _ 2 n (by decide),show 9-2=7 from rfl]
  simp only [coeff_monomial_theta p _ _ 3 n (by decide),show 9-3=6 from rfl]
  simp only [coeff_monomial_theta p _ _ 4 n (by decide),show 9-4=5 from rfl]
  simp only [coeff_monomial_theta p _ _ 5 n (by decide),show 9-5=4 from rfl]
  simp only [coeff_monomial_theta p _ _ 6 n (by decide),show 9-6=3 from rfl]
  simp only [coeff_monomial_theta p _ _ 7 n (by decide),show 9-7=2 from rfl]
  simp only [coeff_monomial_theta p _ _ 8 n (by decide),show 9-8=1 from rfl]
  simp only [coeff_monomial_theta p _ _ 9 n (by decide),show 9-9=0 from rfl]
  dsimp [recurrenceReal]
  push_cast
  ring
end
end A264946Proof
