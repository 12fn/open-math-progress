import Chords
open OMA.S_oeis_a259899 Real
namespace HeightSwitch.Dual
open _root_.HeightSwitch.Wide.Bounds _root_.HeightSwitch.Wide.Lattice

def D : ℕ := 10^125
def H : ℕ := D^4

structure Triple where
  m : ℤ
  p : ℤ
  b : ℤ
def V0 : Triple := ⟨33590944648624197711112237456340255869952417260776554543675389171000047985079081442451754985944516481516825966051581328761587139052166754598013514830009152906384649113999010819242378984768790464252603261339415854529267516299503129513494524663837623168522633894942421670601029078391716341382873588520083311650745398395855070295305751768996317662402996220399265541814279341958641087619937381136646977485340281319936959063802884449471191948170997327590448098913630958184535744951446186186464618274333792,
  90022719211408428787176528568460247075021275873820540878013351731949010190335080252435047092816979487401561749449606776497944361245952642289715928447510740770019662262607128783756363753022815972584149121237543378724050895923902298286394885354590869110701857578141964258002352826700073213589442142863705178840895253342241055225301890878461256605380230833140890583217746813956111115908829107943818874602004504459257462032449776461252261748649263629667380593816600419323395535073179370594365898329782975,
  482824785757560809328051702170627780427743055490413045099400666498115050905690564086563473574922943151632006257517387197196103990911723565504795232016344116276651462933148002515757327158684816386275011730301493832502018655107910183589134952745065961196398342282016617167441737477269812943500239958708887616651454951818915588312285465361433329921736236180422979649350881184568486107476449754676379326029670063248109263404066307945825411957725984375014772711715350502594170768294751062065549153280796343⟩
def V1 : Triple := ⟨24905140592129923863068706409102586256897578695746477024507130535059902912008409074870169180862302590507711106228326667181482932155305422055776724268884735185358823121591270293542959940237491106282329148431397995053988703399346884096977870168315437219520400040465426277105107216253618680100438073668167968210827027073413625208461842088912222192580864401078038531941539565527489756540858082683813143072057581869125343864980597771672116573119093030886455621867128893466158969832134814912191318099953279,
  66745026134231993039519864486978546620665955894567087367914516137474807543995949891094601010868444161405566451626800360344689757412959986315126426546844877670501890419936896830864582709125814766816031930241093468598161623789292311131330216167153258865731134712619555941581636888717309867862250495712299768703863033745619717311429760097435682717971454690624424980920004471273536502708302749383764522019733431418525357809304891121979382145050221449580360064124729264405160354816288960769302433421814459,
  357977999619893648805255847513789822984422750892227183557100396611343735848808975050563476848818372015051433876715794007607665166628494719586825371294561671688261891574204109363295278705999451662220594614789042211911006837901521517925638876727518139402219906029338053910898952784487540909092857885376694160570857775107527476156322405522312039351399241854097441024653408939514819207651694176088066209847816639526417527094744188983311639545645409423392330917168184865662500032758193606327383608975348553⟩

def Checked (t : Triple) : Prop :=
  0 < t.m ∧ 100*t.m ≤ 34*H ∧
  -(61*S) ≤ 100*(D:ℤ)^3*(t.m*betweenS.lo-t.p*S) ∧
  100*(D:ℤ)^3*(t.m*betweenS.hi-t.p*S) ≤ 61*S ∧
  -(51*S) ≤ 100*D*(4*t.m*leftQ.lo-t.b*S) ∧
  100*D*(4*t.m*rightQ.hi-t.b*S) ≤ 51*S

instance (t : Triple) : Decidable (Checked t) := by unfold Checked; infer_instance

theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p := by
  decide +kernel

noncomputable section
lemma largeD : (100:ℝ) ≤ D := by norm_num [D]
lemma largeH : (100:ℝ)*D ≤ H := by norm_num [H,D]
lemma dpos : (0:ℝ) < D := lt_of_lt_of_le (by norm_num) largeD
lemma hpos : (0:ℝ) < H := lt_of_lt_of_le (mul_pos (by norm_num) dpos) largeH

lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100 := by
  rw [← abs_of_nonneg hw,← abs_mul,abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl,mul_le_mul_of_nonneg_left h.1 (mul_nonneg hw ha)]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr,mul_le_mul_of_nonneg_left h.2 (mul_nonneg hw ha)]

lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51 := by
  obtain ⟨hs,hq⟩ := fine_bounds hk hm
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅⟩ := h
  have ha : (0:ℝ) ≤ t.m := by exact_mod_cast ht.le
  have hb : 100*(t.m:ℝ) ≤ 34*H := by exact_mod_cast h₁
  refine ⟨ha,by linarith only [hb],?_,?_⟩
  · have hy := use_box (b := (t.p:ℝ)) (e := 61) (w := (D:ℝ)^3) hs ha (by positivity)
      (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    linarith only [hy]
  · have hy := use_box (a := 4*t.m) (b := (t.b:ℝ)) (e := 51) (w := (D:ℝ)) hq
      (by positivity) (by positivity) (by exact_mod_cast h₄) (by exact_mod_cast h₅)
    linarith only [hy]

lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3 := by
  have hH : 1 ≤ 2*(H:ℝ) := by linarith only [largeD,largeH]
  have hf := abs_le.mp ((le_mul_of_one_le_left (abs_nonneg _) hH).trans he)
  have h₁ := pow_le_pow_left₀ hd.le hd' 3
  have h₂ : 4*d*q ≤ 16*D := by linarith only [hd',mul_le_mul_of_nonneg_left hq' hd.le]
  have h₃ : 100*(D:ℝ) ≤ (D:ℝ)^3 := by
    have h : 100 ≤ (D:ℝ)^2 := by nlinarith [largeD]
    linarith only [mul_le_mul_of_nonneg_left h dpos.le]
  have hz : |s*z| ≤ (8/3)*(0.4*(D:ℝ)^3) := by
    rw [abs_le]
    constructor <;> linarith only [hf,h₁,h₂,h₃,largeD,pow_pos hd 3,
      mul_pos hd (show 0 < q by linarith)]
  rw [abs_mul,abs_of_pos (by linarith : 0 < s)] at hz
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hs (abs_nonneg z)).trans hz) (by norm_num : (0:ℝ)<8/3)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0 := by
  obtain ⟨ha,hb,hc,hf⟩ := approx hk hm ht
  obtain ⟨hl,hu⟩ := shift_range hk hm
  have hz := z_bound (scale_refined hk hm).1 hl hu hd hd' he
  let e := (d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z
  let g := 4*(t.m:ℝ)*shiftQ (K^2)-t.b
  let f := t.m*K^2-(t.p:ℝ)
  have h₁ : |t.m*e| ≤ 0.17 := by
    rw [abs_mul,abs_of_nonneg ha]
    have he' : 2*(H:ℝ)*|e| ≤ 1 := he
    linarith only [he',mul_le_mul_of_nonneg_right hb (abs_nonneg e)]
  have h₂ : |(d:ℝ)*g| ≤ 0.51 := by
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_right hd' (abs_nonneg g)).trans hf
  have h₃ : |(z:ℝ)*f| ≤ 0.4*0.61 := by
    rw [abs_mul]
    have hv : (D:ℝ)^3 * |f| ≤ 0.61 := hc
    linarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg f),hv]
  have hw : |(t.m:ℝ)*d^3-t.b*d-t.p*z| < 1 := by
    rw [show (t.m:ℝ)*d^3-t.b*d-t.p*z = t.m*e + d*g + z*f by unfold e f g; ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₁,h₂,h₃,abs_add_le ((t.m:ℝ)*e) (d*g)]
  have hw' : |t.m*d^3-t.b*d-t.p*z| < 1 := by exact_mod_cast hw
  rw [abs_lt] at hw'
  omega

lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False := by
  obtain ⟨v,w,hp,hq⟩ := triples
  have ha := integral hk hm v hd hd' he
  have hb := integral hk hm w hd hd' he
  have hr : 0 < d := by exact_mod_cast hd
  have ht : (V0.m*V1.p-V1.m*V0.p)*d^3 + (V1.b*V0.p-V0.b*V1.p)*d = 0 := by
    linear_combination V1.p*ha - V0.p*hb
  exact (ne_of_gt (add_pos (mul_pos (sub_pos.mpr hp) (pow_pos hr 3))
    (mul_pos (sub_pos.mpr hq) hr))) ht

omit hk hm in
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1 := by
  have hH := hpos
  have hp : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num) hpos) hl
  have ht : 6*d ≤ L := by linarith only [largeH,hl,hd',hd]
  have ha : 2*(H:ℝ)*(2*L+3*d) ≤ 3*L^2 := by
    have h := mul_le_mul (show 2*(H:ℝ) ≤ 10/9*L by linarith) (show 2*L+3*d ≤ 5/2*L by linarith)
      (by positivity) (by positivity)
    linarith only [h,sq_nonneg L]
  have hb : 2*(H:ℝ)*(2*L-d) ≤ 3*(L+d)^2 := by
    nlinarith [mul_pos hpos hd]
  rw [← abs_of_nonneg (show 0 ≤ 2*(H:ℝ) by positivity),← abs_mul, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb hy.1.le,hy.2,
      mul_pos (show 0 < 2*(H:ℝ)*(2*L+3*d) by positivity) hx.1]
  · linarith only [mul_le_mul_of_nonneg_right ha hx.1.le,hx.2,
      mul_nonneg (mul_nonneg (show 0 ≤ 2*(H:ℝ) by positivity)
        (show 0 ≤ 2*L-d by linarith)) hy.1.le]

def Close (s : ℝ) (n L : ℕ) : Prop :=
  1.8*H ≤ (L:ℝ) ∧ 0 < (L:ℝ)^2-s*n-shiftQ s ∧
    (L:ℝ)^2*((L:ℝ)^2-s*n-shiftQ s) < 1/3

lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J := by
  by_contra! hh
  let d : ℤ := (J:ℤ)-L
  let z : ℤ := (2*L+3*d)*n-(2*L-d)*m
  have hd : 0 < (d:ℝ) := by
    have hf : 0 < d := by unfold d; omega
    exact_mod_cast hf
  have hu : (d:ℝ) ≤ D := by
    have hf : d ≤ D := by unfold d; omega
    exact_mod_cast hf
  have hj : (L:ℝ)+d = J := by unfold d; push_cast; ring
  have he := two_terms (L := L) (d := d) hn.1 hd hu hn.2
    (y := (J:ℝ)^2-K^2*m-shiftQ (K^2)) (by rw [hj]; exact hm'.2)
  apply exclude hk hm (z := z) hd hu
  convert! he using 3
  unfold z d
  push_cast
  ring

lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1) := by
  let h := modalHeight n-1
  obtain ⟨⟨hh,_⟩,he⟩ := Isolation.miss_position hk hm hn.1 (mt (Local.pass_iff hn.1 _).mpr hn.2)
  change 18*10^99 < h+2 at hh
  change n = previous (K^2) h at he
  have hv : h+1 = modalHeight n := Nat.sub_add_cancel (mode_spec n hn.1).1
  have hu : grid (K^2) h < Threshold.cutoff 2 := by
    apply lt_of_not_ge
    intro hf
    have hl := (Threshold.sharp_late hk hm hh Threshold.tight_cert).2 hf
    rw [late_iff hk hm (by omega : 100 < h),← he,hv] at hl
    exact (mode_strict n h hn.1 (by omega) (by omega)).not_ge hl
  have hL : 18*(10^249)^2*10 < h+2 := by
    by_contra! hj
    have hb := grid_prefix hk hm h (by omega) (hj.trans_lt covered)
    exact hu.not_ge (Threshold.edge_bounds.1.le.trans hb)
  have hl : 1.8*H ≤ (↑(h+2:ℕ):ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr hL.le)
    norm_num [H,D]
  have hr : 0 < residual (K^2) n h := by
    obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h (by omega)
    rw [he,hr]
    positivity
  have hy := (RationalTest.grid_cross hk hm (by omega : 2 ≤ h) he _).mpr hu
  rw [← hv]
  refine ⟨hl,?_,?_⟩
  · push_cast
    simpa only [add_assoc,one_add_one_eq_two,residual] using hr
  · have h' : K^2*Threshold.cutoff 2 < 1/3 := by
      linarith only [mul_le_mul_of_nonneg_left Threshold.edge_bounds.2.2.2.le (sq_nonneg K),
        (scale_bounds hk hm).2]
    push_cast
    simpa only [add_assoc,one_add_one_eq_two,residual] using hy.trans h'

theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^125 < modalHeight m := by
  have ht := mode_mono n m hn.1 hnm.le
  have hlt : modalHeight n < modalHeight m := by
    apply lt_of_le_of_ne ht
    intro h
    have hn' := (Isolation.miss_position hk hm hn.1 (mt (Local.pass_iff hn.1 _).mpr hn.2)).2
    have hm'' := (Isolation.miss_position hk hm hm'.1 (mt (Local.pass_iff hm'.1 _).mpr hm'.2)).2
    rw [h] at hn'
    exact hnm.ne (hn'.trans hm''.symm)
  have he := spacing hk hm (close_of_bad hk hm hn) (close_of_bad hk hm hm') (by omega)
  unfold D at he
  omega

end
end HeightSwitch.Dual
