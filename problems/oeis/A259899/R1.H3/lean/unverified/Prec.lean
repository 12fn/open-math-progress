import Scale
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Bounds

def S : ℤ := (10^210)^10
lemma S_pos : (0:ℝ) < S := by unfold S; positivity

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Fits (b : Box) (u : ℝ) : Prop := b.lo ≤ u*(S:ℝ) ∧ u*(S:ℝ) ≤ b.hi

def whole (a : ℕ) : Box := ⟨a*S,a*S⟩

lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a := by simp [Fits, Bounds.whole]

instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Box := ⟨fun a b => a + (-b)⟩

def down (a b : ℤ) := a/b
def up (a b : ℤ) := -((-a)/b)
def shrink (a : Box) (b : ℕ) : Box := ⟨down a.lo b, up a.hi b⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨down (min (min ll lr) (min rl rr)) S, up (max (max ll lr) (max rl rr)) S⟩

instance : Mul Box := ⟨times⟩

variable {a b : Box} {x y : ℝ}

lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y) := by
  change Fits ⟨a.lo+b.lo,a.hi+b.hi⟩ _
  simp only [Fits, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x) := by
  change Fits ⟨-a.hi,-a.lo⟩ _
  simp only [Fits, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y) := ha.add hb.neg

lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a := by
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  have h := down_le (-a) b hb
  unfold down at h
  push_cast at *
  linarith

lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n) := by
  have hh : (0:ℝ) < (n:ℤ) := by exact_mod_cast hn
  have he := down_le a.lo n hh
  have hf := le_up a.hi n hh
  rw [Int.cast_natCast] at he hf
  unfold Fits shrink
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨he.trans ha.1,ha.2.trans hf⟩

lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v)) := by
  have H (t : ℝ) : min (t*u) (t*v) ≤ t*y ∧ t*y ≤ max (t*u) (t*v) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu ht),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv ht)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv ht),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hu ht)⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le ((H p).1.trans (mul_le_mul_of_nonneg_right hp hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hq hy).trans (H q).2)⟩
  · exact ⟨min_le_of_right_le ((H q).1.trans (mul_le_mul_of_nonpos_right hq hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hp hy).trans (H p).2)⟩

lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y) := by
  have hh := mul_corners ha.1 ha.2 hb.1 hb.2
  change Fits (times a b) _
  unfold Fits times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    refine (down_le _ _ S_pos).trans ?_
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.1
  · apply le_of_mul_le_mul_right _ S_pos
    refine le_trans ?_ (le_up _ _ S_pos)
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.2

end Bounds
namespace Lattice
open Bounds

def powers (x : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => powers x n * x

lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n) := by
  induction n with
  | zero => simpa [powers] using Fits.whole 1
  | succ n ih => rw [powers,pow_succ]; exact ih.mul hx

def seriesBox (x : Box) : ℕ → Box × Box
  | 0 => (whole 0, whole 1)
  | n+1 =>
    let b := seriesBox x n
    (b.1+b.2,shrink (b.2*x) (n+1))

lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial) := by
  induction n with
  | zero =>
    constructor
    · simpa [seriesBox] using Fits.whole 0
    · simpa [seriesBox] using Fits.whole 1
  | succ n ih =>
    rw [seriesBox,sum_range_succ]
    refine ⟨ih.1.add ih.2,?_⟩
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ),← div_div,
      ← div_mul_eq_mul_div]
    exact (ih.2.mul hx).div (n+1) (by omega)

def evBox (b : Box) := powers ((seriesBox (shrink (-b) 4) 900).1 + ⟨-1,1⟩) 4

set_option maxRecDepth 60000 in
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 900, v^k/k.factorial) := by
  have he := Real.exp_bound hv (by decide : 0 < 900)
  have h : 901*S ≤ ((Nat.factorial 900:ℤ)*900) := by decide +kernel
  have hh : (901:ℝ)*S ≤ (Nat.factorial 900:ℝ)*900 := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range 900, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_one₀ (abs_nonneg v) hv (n := 900)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div 4 (by decide)) 900).1
  rw [Nat.cast_ofNat] at ht
  have he := powers_ok (ht.add (series_accuracy hv)) 4
  rwa [add_sub_cancel, ← exp_nat_mul,Nat.cast_ofNat,show 4*(-s/4) = -s by ring] at he
def a0 : ℕ := 26799698595286613189684820689346345620795214160206982063088652652368345418360410293293830703809829150779323050985501718254870747616627549348445544539866731829835118471518249756525924490246991304095072958320090181035153494792273318822240301744705038603574420775983637551630793574843629342169562669694166180039361788531462400284503123759774857806751112057521557607014377878458392797795505050650392930858712958262567169911879741933462427199689702193451326861272146873526942416358559348009979018822263899743095198967533358252773045952053697941305141159649208936692505844347766335503650842957001977403456194050945663424078190734145444360866890389983075337583236908002571449410257680028550414585205867714226512996367742914571845514730135763083332185603650778931493530477526320033410231131486040079226875189618134583183642869109336135385668380082477289696855776396320252908491170767238425231659594072424624653277345483325268643185042730540674250551380616230496125454926972342669675541693104330784702060701652717239518601575773178915790227218237542877116849982365000290922836305828668915405228010062960299300629314500491083261531153639248204746001760335880821463324872730136016322036363063834534656700442131613132695604569510673821469815750694843902734328403727635399103224845635555531970429653149604904913937839841759957435252532920956208929082460410681986471040379421361564079883504304252373856029459609534557302076406621886097728853446185396992050521171567384548244429200161155906225841649810945230079793173962116273052539552067778039127420801915674501044259852475456601486364728075889501574367115788940104187951728215186330100156038457755261160670344604624468492298064558265903776322419617538024230781476333687425774309824464776684240680686755282773608816176841009400533189606025365133973482940726265403345221327344342645413433467072163430474609382478272295794569374326179459396459843871523583580879686863938626348561703097806106392040044830412596016414162874524541959742544195733230439359114197732536442521034818244164572946007603137225080796668319409359414263523844561358
def b0 : ℕ := 359341476406898341244898905046758403577487294853876119678985998386613365318137035046295094150590894310632039438302149301803506700900310764599229466646065551360422786768113684797935473850879028056339418327777053479598862663270895882619275609402771541704325674070699665164835953065084843304297283239543765389049488050856526242475453645511407934428936554883540965020956200878354971723230165616077458958386764845600250147084713313519908671106036271495226811774312679811636295497828413746539889384404401066125113783068742462456468365084648893638787692521673185377279008147250838396079604322253108372648672568343996182974528619735832117726574772843938928797433678058853554182867798054408781658724158030281431499096253141351877565212623107064244345008683371716997779420815493155445425324367533967128125833276902158574080623384747667222310733169561755768001871767023502815951886271898241495235183360878330683068093240516745786846209266462096033840685000458058315242554496650651890733698822234271466480638515228543244586213261370383014596886392610904281307512992393588567223089150013155117604228778843572428788047823606077101353813153163326677325061736016033446315135031907262629914687803313931336059082231192140560642246415717855362325306064215398616112724282748916361478892832188506798855754058660826322602233509136558088408993662847399527957497782373949059328982577628352243528302886426089120820339856336760482428350582468373267232816067300930514173419915131869021631329642578336088548974300147258484702142665813912529738340438796603562698368435747575029195192398327195512347119033137622937402231363311503712166861765106482249387006254705479790213783163757477309095441225084783027596576083809021091760928511666805374704691046962293710839614188724990730323628879355085945958726471688779189326132554299150177045879947604978616938764078635627753355817704793796522275326236453313866528240302669872503785057208032351415751857052695238173047672071783422972888275806209375310059995871977658214495274764524327431826701112888558951147824862788108851156631483081133954061921818
def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    powers (evBox x) (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    powers (evBox x) (a^2)

lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := powers_ok (ev_ok hb hs hs') (a^2)
  rwa [← exp_nat_mul,Nat.cast_pow,mul_neg] at he

lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a) := by
  have ha := powers_ok (Fits.whole a) 2
  have hz := ha.mul hx
  have hp := (((Fits.whole 4).mul (powers_ok hz 2)).sub ((Fits.whole 12).mul hz)).add
    (Fits.whole 3)
  have ht := (ha.mul hp).mul (ev_power hx hs hs' a)
  rw [baseTerm,leading,mul_comm (exp _),← mul_assoc]
  simpa only [Nat.cast_ofNat,pol,baseB] using ht

lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a) := by
  have ha := powers_ok (Fits.whole a)
  have hz := powers_ok hx
  have hu := (((Fits.whole 5).mul hx).div 2 (by decide)).sub hy
  have h1 := ((Fits.whole 7).div 2 (by decide)).mul (ha 2)
  have h2 := (((((Fits.whole 15).neg.mul hu).add hx).add
    ((Fits.whole 5).div 2 (by decide)))).mul (ha 4)
  have h3 := ((((Fits.whole 20).mul hx).mul hu).sub
    ((((Fits.whole 19).mul (hz 2)).div 2 (by decide)).add ((Fits.whole 15).mul hx))).mul (ha 6)
  have h4 := ((((Fits.whole 4).neg.mul (hz 2)).mul hu).sub
    ((((Fits.whole 2).mul (hz 3)).div 3 (by decide)).sub
      ((Fits.whole 10).mul (hz 2)))).mul (ha 8)
  have h5 := ((((Fits.whole 2).mul (hz 4)).sub
    ((Fits.whole 4).mul (hz 3))).div 3 (by decide)).mul (ha 10)
  have ht := ((((h1.add h2).add h3).add h4).add h5).mul (ev_power hx hs hs' a)
  rw [test_eq]
  simpa only [Nat.cast_ofNat,polyTest,testB] using ht

def firstBoxes (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | n+1 => firstBoxes f n + f (n+1)

lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1)) := by
  induction n with
  | zero => simpa [firstBoxes] using Fits.whole 0
  | succ n ih =>
    rw [firstBoxes,sum_range_succ]
    exact ih.add (by simpa only [Nat.cast_succ] using hf (n+1))

def leftS : Box := ⟨(a0-1:ℤ)*10^32,(a0-1:ℤ)*10^32⟩
def rightS : Box := ⟨(a0+2:ℤ)*10^32,(a0+2:ℤ)*10^32⟩
def betweenS : Box := ⟨leftS.lo,rightS.hi⟩
def leftQ : Box := ⟨(b0-1:ℤ)*10^40,(b0-1:ℤ)*10^40⟩
def rightQ : Box := ⟨(b0+2:ℤ)*10^40,(b0+2:ℤ)*10^40⟩

end Lattice
end
end HeightSwitch.Wide
