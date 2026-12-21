import Core
noncomputable section
namespace Plasma
open Set Polynomial

def A (v : ℝ) := 400*v^3-33129*v^2+2932800*v-2433600
def M (v : ℝ) := 36*v*(108329*v^2+1232400*v+71791200)
def R (v : ℝ) := v+78
def Y (v : ℝ) := 4000*R v ^ 2+323^2*v^2
def Q (u v : ℝ) := 400*R v ^ 2*(u^2-(36+v)*u)+36*Y v
def T (u v : ℝ) := (u-v)*(R v*u-1404)^2-144*v^2*u

def P {B : Type} [CommRing B] (v : B) :=
  359876670400*v^7 - 51247786788604*v^6 + 2744565874598400*v^5
  - 70340560565683200*v^4 + 901884917606400000*v^3 - 5542955054807040000*v^2
  + 15123463520256000000*v - 14782332764160000000

def S (v : ℝ) :=
  M v ^ 2 * (v^3-11856*v+24336) + M v*A v*R v*(5928*v^2+206856*v)
    -2190240*v*(A v*R v)^2

lemma division (u v : ℝ) : 400*R v*T u v =
    (R v*u+36*v)*Q u v + 36*(A v*R v*u-M v) := by
  unfold R T Q Y A M; unfold R; ring

lemma septic (u v : ℝ) (h : A v*R v*u=M v) : A v ^ 2 * Q u v = -351*P v := by
  have e : -351*P v = 400*M v^2-400*(36+v)*M v*A v*R v+36*Y v*A v^2 := by
    unfold P M A Y R; ring
  rw [e, ← h]; unfold Q; ring

lemma certS (u v : ℝ) (h : A v*R v*u=M v) :
    (A v*R v)^2*K u (u*v) = u*S v := by
  unfold S K
  rw [← h]; ring

set_option maxHeartbeats 2000000 in
lemma coprime (v : ℝ) (hp : P v = 0) (hs : S v = 0) : False := by
  have e :
    (-85979318220652296074292382185161247929093922109867571429347411076197242662968792029989112999318849704662798143431459020800000*v^0
     -71817987683044142278899612949720086797394806581905930184988931163572197458774578584675705557243045914452440637895636207360000*v^1
     -119416862684876822795331356189589221973907839699916471808224451950150516059838628169765067229478949803645842568860268487104000*v^2
     +6642268892401924151794775692836461786195211900899464190810668394500585321360409009094827206386793432133730995787124165980000*v^3
     +14439274462811740177365673978199065044799018100241488967480341086444581441520897188425719570992249404610016077029985149520*v^4
     +2621197319643365025759602599000877199591218989359264881571447117061679892819693653984555737193188713230610306530304383184*v^5
     -304753813227727769657998765351123896554414555174552638028742563651210271008069218814451061274049468856776353205135689928*v^6
     +1860695760187868142823551227522105962241000013673416524568722449850823045759806053448545583296190414318713582395078396*v^7
     +52823778755534280712830578801956044097969988464306362904848443042129642075684031367631239189831316519371067224660548*v^8) * P v +
    (-3024226573534137937995014276947679079069038695986650874973174334782181758016383565982030384562521141798926174113152000000*v^0
     +5092275033478147895306842125922829321964460735505487195219706840902141483927957166273669985095916383415701571148952320000*v^1
     -1332463839054008587116077475266938859324257390637725988028599831698319912790662249957674415481092117728569854182007400000*v^2
     +126979049541293515458197466876039361498996069463913128153211167950959518820626793612900114361249072265063217125966109600*v^3
     -5485112080051483852235186492849536818596341943255567821052031242517673927336240180133987373127865415668148479110409625*v^4
     +108493551468380391690201216175313536191477383353337790979414230850317457679562888863121086010000196802668735117283647*v^5
     -788613529971934140084007584215154768270664935909908375315650095829451307427761956674745219433306234149674197257200*v^6) * S v =
    1270974892773287308626145226663205811034998033306614436378731357318942586515453742760485142377927599751919620520311275774444230934528000000000000 := by
    unfold S P M A R; ring
  rw [hp, hs] at e
  norm_num at e

def roots7 := {v : ℝ | 0 < v ∧ P v = 0}

lemma upper7 : roots7.Finite ∧ roots7.ncard ≤ 7 := by
  classical
  let f : ℝ[X] := P X
  have ev (v : ℝ) : f.eval v = P v := by simp [f,P]
  have ne : f ≠ 0 := by
    intro h
    have := ev 0
    rw [h] at this
    norm_num [P] at this
  have le : f.natDegree ≤ 7 := by unfold f P; compute_degree
  have sub : roots7 ⊆ (↑f.roots.toFinset : Set ℝ) := by
    intro v hv
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ne, IsRoot, ev]
    exact hv.2
  refine ⟨(Finset.finite_toSet _).subset sub, (ncard_le_ncard sub).trans ?_⟩
  rw [ncard_coe_finset]
  exact f.roots.toFinset_card_le.trans ((Polynomial.card_roots' f).trans le)

lemma seven : roots7.ncard = 7 := by
  have hc : Continuous (P : ℝ → ℝ) := by unfold P; fun_prop
  have s0 : P (2 : ℝ) < 0 := by norm_num [P]
  have s1 : 0 < P ((11/4) : ℝ) := by norm_num [P]
  have s2 : P (3 : ℝ) < 0 := by norm_num [P]
  have s3 : 0 < P (8 : ℝ) := by norm_num [P]
  have s4 : P (20 : ℝ) < 0 := by norm_num [P]
  have s5 : 0 < P (25 : ℝ) := by norm_num [P]
  have s6 : P (34 : ℝ) < 0 := by norm_num [P]
  have s7 : 0 < P (55 : ℝ) := by norm_num [P]
  obtain ⟨v0, ⟨a0, b0⟩, c0⟩ := intermediate_value_Ioo (a := 2) (b := (11/4))
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 2) (P (11/4)) from ⟨s0, s1⟩)
  obtain ⟨v1, ⟨a1, b1⟩, c1⟩ := intermediate_value_Ioo' (a := (11/4)) (b := 3)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 3) (P (11/4)) from ⟨s2, s1⟩)
  obtain ⟨v2, ⟨a2, b2⟩, c2⟩ := intermediate_value_Ioo (a := 3) (b := 8)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 3) (P 8) from ⟨s2, s3⟩)
  obtain ⟨v3, ⟨a3, b3⟩, c3⟩ := intermediate_value_Ioo' (a := 8) (b := 20)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 20) (P 8) from ⟨s4, s3⟩)
  obtain ⟨v4, ⟨a4, b4⟩, c4⟩ := intermediate_value_Ioo (a := 20) (b := 25)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 20) (P 25) from ⟨s4, s5⟩)
  obtain ⟨v5, ⟨a5, b5⟩, c5⟩ := intermediate_value_Ioo' (a := 25) (b := 34)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 34) (P 25) from ⟨s6, s5⟩)
  obtain ⟨v6, ⟨a6, b6⟩, c6⟩ := intermediate_value_Ioo (a := 34) (b := 55)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Ioo (P 34) (P 55) from ⟨s6, s7⟩)
  let t : Set ℝ := {v0,v1,v2,v3,v4,v5,v6}
  have sub : t ⊆ roots7 := by
    intro x hx
    simp only [t,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by linarith, by assumption⟩
  have ct : t.ncard = 7 := by
    unfold t
    rw [ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_insert_of_notMem (by simp only [mem_singleton_iff]; push Not; repeat' first | constructor | linarith)]
    rw [ncard_singleton]
  exact le_antisymm upper7.2 (ct ▸ ncard_le_ncard sub upper7.1)
end Plasma
