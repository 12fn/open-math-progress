import Dual
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.RowGap
open _root_.HeightSwitch.Wide.Bounds _root_.HeightSwitch.Wide.Lattice
open Chords

def T : ℕ := (10^200)^5
def P : ℕ := 45229244012839361644160348541974954508729054990699439863825495154361395754351297060286648910702726039166925284792052520045557649739723848974486718244703811888265378357239196860713703618996293076504232290935063349520045223818472687074023375035240345520382985592847588799563576398010427557832520008661650618362407601081575552754223461331160879939678781532367550093750193749871666639402262162600126267111635231012872239411035643857951303091811101127687628288191965561420258658240453239191560553833456548136700997721867117296612284231583060839024384256508415694046072094252431696322224992763620213530270773320412277959931057355062084299409433872438683139554864816127299620043158381745200988189670298484656548571297057478059634235775904628233628770376204582775644858055290720855250372802933573574144307276812491949894202125447372948497955179186008108290477360370369671647670536745111763105784192218140235420194246465179555635722506655345010084134705076515332527862107088441808774802422735179681279197137182
def M : ℕ := 16876773390576130492057966912551550047390500469199873491815257340779862713295542825417716423017387938575115724028365993365681263646416387980988057987839085917689768910227288763059345749072318794633614329276034724745342797532154892334700246020402313965077501780052165286287260326089498677183182782137021195438191941378844800104287234758493074670394429160201114121422727250242339349621507021621763275249120774351591093515016400596280865720055429513879668186602034679576524163682089393775023303627920495687444721316149183812982023905151854701578147107908952893606508378609786752045496597318166627999857000211856213746926207220253274379475741933860531353256194912715028922346912367136258835077044457096244840835056076961074125181655645753412193766770725564129937238251077335062199685096314534077716882241206719733168936067037990786590847472908254203479537701912929417940562650054286771546389104217422713051404638112794921051306793205678412074377707672914437565768489758162483825762129716642252910180015909

set_option maxRecDepth 50000 in
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(S:ℤ) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < S := by decide +kernel

noncomputable section
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 1 := by
  obtain ⟨hl,hr⟩ := (fine_bounds hk hm).1
  obtain ⟨_,_,_,h₁,h₂⟩ := good
  have h₃ : -(S:ℝ) < 100*(T:ℝ)*((M:ℝ)*betweenS.lo-P*S) := by exact_mod_cast h₁
  have h₄ : 100*(T:ℝ)*((M:ℝ)*betweenS.hi-P*S) < S := by exact_mod_cast h₂
  rw [← abs_of_nonneg (by positivity : 0 ≤ 100*(T:ℝ)),← abs_mul,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [h₃,mul_le_mul_of_nonneg_left hl (show 0 ≤ (T:ℝ)*M by positivity)]
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [h₄,mul_le_mul_of_nonneg_left hr (show 0 ≤ (T:ℝ)*M by positivity)]

lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.4 < (T:ℝ)*|K^2*d-z| := by
  by_contra! he
  have h1 : (M:ℝ) < 2*T := by exact_mod_cast good.2.1
  have h2 : (d:ℝ) ≤ T := by exact_mod_cast hd'
  have h₃ : |(P:ℝ)*d-M*z| < 1 := by
    rw [show (P:ℝ)*d-M*z = M*(K^2*d-z)-d*(M*K^2-P) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    linarith only [he,bound hk hm,mul_le_mul_of_nonneg_right h1.le (abs_nonneg (K^2*d-z)),
      mul_le_mul_of_nonneg_right h2 (abs_nonneg (M*K^2-P))]
  have h₄ : |(P:ℤ)*d-M*z| < 1 := by exact_mod_cast h₃
  rw [abs_lt] at h₄
  have hv : M ∣ P*d := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul]
    exact ⟨z,by omega⟩
  have hu := Nat.le_of_dvd hd (good.2.2.1.dvd_of_dvd_mul_left hv)
  exact good.1.not_ge (hu.trans hd')

lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105 := by
  have hT : T < i := by
    by_contra! h
    exact hi.2 ((Local.pass_iff hi.1 _).mpr (certified_1000 hk hm i hi.1 h).2)
  have h : (T:ℝ) < i := by exact_mod_cast hT
  obtain ⟨hl,hu⟩ := Gaps.bad_residual hk hm hi
  exact ⟨mul_pos (by unfold T; positivity) hl,(mul_lt_mul_of_pos_right h hl).trans hu⟩

theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^1000 < j := by
  have ht : (10:ℕ)^1000 = T := by unfold T; rw [← pow_mul]
  rw [ht]
  by_contra! h
  have hl := lower_bound hk hm (by omega : 0 < j-i) (by omega) (Gaps.A j-Gaps.A i)
  rw [Nat.cast_sub hij.le, Int.cast_sub,
    show K^2*((j:ℝ)-i)-((Gaps.A j:ℝ)-Gaps.A i) = Gaps.R (K^2) i - Gaps.R (K^2) j by
      unfold Gaps.R; ring,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T),← abs_mul,lt_abs] at hl
  rcases hl with h₁|h₁ <;> linarith only [h₁,small hk hm hi,small hk hm hj]

theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^1000) :
    K^2 < (chord i j : ℝ) := by
  have ht : (10:ℕ)^1000 = T := by unfold T; rw [← pow_mul]
  rw [ht] at hu
  rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
  have hv := high_gt hk hm (hi.trans hij.le)
  by_contra! h
  have hw : (K^2*i+shiftQ (K^2)) < low i := by linarith only [hv,h]
  have hb : Gaps.Bad (K^2) i := ⟨hi,
    mt ((low_test hk hm hi).mp ∘ (Local.pass_iff hi _).mp) hw.not_ge⟩
  have hl := lower_bound hk hm (by omega : 0 < j-i) (by omega) ((high j:ℤ)-low i)
  rw [Nat.cast_sub hij.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    abs_of_nonneg (by linarith only [h])] at hl
  have hs := (small hk hm hb).2
  rw [← low_eq] at hs
  linarith only [hs,hl,mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg (α := ℝ) T)]

end
end HeightSwitch.RowGap
