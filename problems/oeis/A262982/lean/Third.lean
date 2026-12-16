import Second
import Kit
open OMA.S_oeis_a262982 Finset
namespace Sun262982
namespace Averages
open Products LocalCounts

lemma fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2*t) :
    u^4 ≤ d^4 + 32*t^3*(u-d) := by
  induction u,hd using Nat.le_induction with
  | base => simp
  | succ u hd ih =>
    have h := ih (by omega)
    have hs : (u+1)^4 ≤ u^4 + 4*(u+1)^3 := by nlinarith [Nat.zero_le (u^2)]
    rw [Nat.succ_sub hd,Nat.mul_succ]
    nlinarith only [h, hs, Nat.pow_le_pow_left hu 3]

lemma find_band {t n Q M R : ℕ} (hl : 2*t^4 ≤ n) (hu : n+R < (2*t)^4)
    (hq : Q ≤ t^4) (hM : 32*t^3*M ≤ R) :
    ∃ d, ∀ x, d < x → x ≤ d+M → x ∈ xs t ∧ n < x^4+Q ∧ x^4+Q ≤ n+R := by
  obtain ⟨d,hd,h₁,h₂⟩ := floor_aux (· ^ 4) (by decide)
    (fun i => Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide))
    (n-Q) (2*t) (by omega)
  have htd : t ≤ d := by
    by_contra! h
    have := Nat.pow_le_pow_left (show d+1 ≤ t from h) 4
    omega
  have good (u : ℕ) (h : d ≤ u) (h' : u ≤ d+M) (hu' : u ≤ 2*t) :
      u^4+Q ≤ n+R := by
    have := fourth_steps h hu'
    have := Nat.mul_le_mul_left (32*t^3) (show u-d ≤ M by omega)
    omega
  have hm : d+M < 2*t := by
    by_contra! h
    have := good _ hd h le_rfl
    omega
  refine ⟨d,fun x hx hx' => ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,good _ hx.le hx' (by omega)⟩⟩
  have := Nat.pow_le_pow_left (show d+1 ≤ x from hx) 4
  omega


lemma many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β)
    (b : Finset β) (k : ℕ) (hk : ∀ j ∈ b, k ≤ #{i ∈ s | f i = j}) :
    #b * k ≤ #s := by
  calc
    _ = ∑ _ ∈ b, k := by simp
    _ ≤ ∑ j ∈ b, #{i ∈ s | f i = j} := sum_le_sum hk
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

lemma count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ)
    (s : Finset α) (f : ℕ → α) (hf : Function.Injective f)
    (h : ∀ x, d < x → x ≤ d+m*X → x%m = r → f x ∈ s) :
    X ≤ #s := by
  have hm : 0 < m := by omega
  have : ∃ u, d < u ∧ u ≤ d+m ∧ u%m = r := by
    have hd := Nat.mod_add_div d m
    have hd' := Nat.mod_lt d hm
    by_cases ht : d%m < r
    · exact ⟨r + m*(d/m), by omega,by omega,by simp [Nat.mod_eq_of_lt hr]⟩
    · refine ⟨r + m*(d/m+1),?_,?_,by simp [Nat.mod_eq_of_lt hr]⟩ <;>
        rw [Nat.mul_succ] <;> omega
  obtain ⟨u,hu,hu',he⟩ := this
  rw [← card_range X]
  refine card_le_card_of_injOn (fun i => f (u+m*i)) ?_ ?_
  · intro i hi
    have h' := Nat.mul_le_mul_left m (show i+1 ≤ X from mem_range.mp hi)
    rw [Nat.mul_succ] at h'
    exact h _ (by omega) (by omega) (by simp [he])
  · exact fun i _ j _ he' => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (hf he'))

def pool (t w n L : ℕ) := (xs t ×ˢ P (t^2)).filter fun u =>
  n < value u ∧ value u ≤ n+L*w ∧ value u ≡ n [MOD w]

def ap (t m b : ℕ) := (t^2/4).primesLE.filter fun y => y ≡ b+1 [MOD m]


def label (m : ℕ) (u : Triple) := red m (u.1,u.2.1-1,u.2.2)

lemma label_prime {y m b : ℕ} (hy : y.Prime) (hb : b < m)
    (he : y ≡ b+1 [MOD m]) : (y-1)%m = b := by
  have : y-1 ≡ b [MOD m] := Nat.ModEq.add_right_cancel' 1
    (by rw [Nat.sub_add_cancel hy.pos]; exact he)
  exact Eq.trans this (Nat.mod_eq_of_lt hb)

lemma pool_mem {t w n L x y z : ℕ} (hx : x ∈ xs t) (hp : (y,z) ∈ P (t^2))
    (ho : OK n (2*w) (label (2*w) (x,y,z))) (hl : n < x^4+Q (y,z))
    (hu : x^4+Q (y,z) ≤ n+L*w) :
    (x,y,z) ∈ pool t w n L := by
  have he : value (x,y,z) = x^4+Q (y,z) := by simp [value,weight,Q,add_assoc]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hp⟩,he ▸ ?_⟩
  have h := ok_congr (x' := x) (b' := y-1) (z' := z) ho
    (Nat.mod_modEq ..).symm (Nat.mod_modEq ..).symm (Nat.mod_modEq ..).symm
  refine ⟨hl,hu, Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
  have hy := (pair_mem.mp hp).1.2.pos
  rw [show 2*(x^4+Q (y,z)) = form x (y-1) z by
    unfold form
    rw [Nat.sub_add_cancel hy]
    nlinarith only [pair_twice hp, congrArg (y*·) (Nat.sub_add_cancel hy)]]
  exact h.1

lemma small_pair {y z t : ℕ} (hy : 4*y ≤ t^2) (hz : 4*z ≤ t^2) (h : 0 < z) :
    Q (y,z) ≤ t^4 := by
  have ht : tri z ≤ z^2 := by nlinarith [tri_twice z]
  change (y^2).totient + tri z ≤ t^4
  nlinarith only [Nat.totient_le (y^2), ht, Nat.pow_le_pow_left hy 2, Nat.pow_le_pow_left hz 2]


theorem pool_bound {t w n L X Z A : ℕ} (hl : 2*t^4 ≤ n) (hu : n+L*w < (2*t)^4)
    (hp : ∀ b < 2*w, (b+1).Coprime (2*w) → A ≤ #(ap t (2*w) b))
    (hz : 4*(2*w*Z) ≤ t^2) (hx : 32*t^3*(2*w*X) ≤ L*w) :
    #(loc n (2*w)) * (A*Z*X) ≤ #(pool t w n L) := by
  apply many_fibres (label (2*w))
  rintro ⟨r,b,s⟩ ho
  obtain ⟨⟨hr,hb,hs⟩,ho'⟩ := loc_mem.mp ho
  let zz := (Icc 1 (2*w*Z)).filter fun z => z%(2*w) = s
  have hzz : Z ≤ #zz := by
    apply count_class hs 0 Z zz id Function.injective_id
    intro z h₁ h₂ h₃
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,show z ≤ 2*w*Z by omega⟩,h₃⟩
  let pairs := ap t (2*w) b ×ˢ zz
  have hc : A*Z ≤ #pairs := by
    rw [show #pairs = _ from card_product ..]
    exact Nat.mul_le_mul (hp b hb ho'.2.1) hzz
  refine (Nat.mul_le_mul_right X hc).trans (many_fibres Prod.snd pairs X ?_)
  rintro ⟨y,z⟩ hyz
  obtain ⟨hy,hz'⟩ := mem_product.mp hyz
  obtain ⟨hy,hey⟩ := mem_filter.mp hy
  obtain ⟨hy,hpy⟩ := Nat.mem_primesLE.mp hy
  obtain ⟨hz',hez⟩ := mem_filter.mp hz'
  obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz'
  have hz₄ : 4*z ≤ t^2 := by omega
  have hq := small_pair (y := y) (by omega) hz₄ hz₁
  obtain ⟨d,hd⟩ := find_band hl hu hq hx
  apply count_class hr d X _ (fun i => (i,y,z)) (by intro i j h; exact congrArg Prod.fst h)
  intro i hi hi' hir
  have ht : label (2*w) (i,y,z) = (r,b,s) := by
    simp only [label,red,hir,hez,label_prime hpy hb hey]
  obtain ⟨hm,hl',hu'⟩ := hd i hi hi'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pool_mem hm
    (pair_mem.mpr ⟨⟨by omega,hpy⟩,hz₁,by omega⟩) (ht.symm ▸ ho') hl' hu',ht⟩,rfl⟩


def count (t n : ℕ) := #{u ∈ xs t ×ˢ P (t^2) | value u = n}

lemma count_le (t n : ℕ) : count t n ≤ a n := by
  rw [count,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (reps_finite n)
  rintro ⟨x,y,z⟩ hu
  obtain ⟨hm,hv⟩ := mem_filter.mp hu
  obtain ⟨hy,hz⟩ := pair_mem.mp (mem_product.mp hm).2
  exact ⟨hy.2.pos,hz.1,hv⟩

lemma pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
    #(pool t w n L) = ∑ j ∈ Icc 1 L, count t (n+j*w) := by
  let f := fun j => n+j*w
  have hf : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hw (Nat.add_left_cancel he)
  have he : pool t w n L = (xs t ×ˢ P (t^2)).filter fun u => value u ∈ (Icc 1 L).image f := by
    ext u
    simp only [pool, mem_filter,mem_image,mem_Icc,f]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h₁.le).mp h₃.symm
      rw [mul_comm] at hj
      refine ⟨j,⟨?_,le_of_mul_le_mul_right (by omega : j*w ≤ L*w) hw⟩,by omega⟩
      by_contra! h
      rw [show j = 0 by omega, zero_mul] at hj
      omega
    · rintro ⟨j,⟨hj,hj'⟩,he⟩
      rw [← he]
      exact ⟨by have : 0 < j*w := by positivity
                omega, Nat.add_le_add_left (Nat.mul_le_mul_right w hj') _, by simp [Nat.ModEq]⟩
  rw [he, ← sum_card_fiberwise_eq_card_filter, sum_image hf.injOn]
  rfl


def amin (t m : ℕ) := ((range (m+1)).image fun b =>
  if (b+1).Coprime m then #(ap t m b) else #(ap t m 0)).min' (by simp)

lemma amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b+1).Coprime m) :
    amin t m ≤ #(ap t m b) := by
  apply min'_le
  exact mem_image.mpr ⟨b,mem_range.mpr (by omega), by simp [hc]⟩

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

lemma amin_attained (t m : ℕ) : ∃ b ∈ range (m+1), (b+1).Coprime m ∧
    amin t m = #(ap t m b) := by
  have hm : amin t m ∈ (range (m+1)).image (fun b =>
      if (b+1).Coprime m then #(ap t m b) else #(ap t m 0)) := min'_mem _ _
  obtain ⟨b,hb,he⟩ := mem_image.mp hm
  split_ifs at he with hc
  · exact ⟨b,hb,hc,he.symm⟩
  · exact ⟨0,by simp,by simp,he.symm⟩

open OMAPNT

lemma ap_bound (u m b : ℕ) :
    psiAP ((b+1:ℕ) : ZMod m) u - (Chebyshev.psi u - Chebyshev.theta u) ≤
      (#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}:ℝ)*Real.log u := by
  rw [psiAP,Icc_one_eq_Ioc_zero,Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,
    sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  have he : {p ∈ u.primesLE | p ≡ b+1 [MOD m]} =
      {p ∈ Ioc 0 u | p.Prime ∧ p ≡ b+1 [MOD m]} := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩⟩
  rw [he,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro i hi
  have h := residueClass_le ((b+1:ℕ) : ZMod m) i
  by_cases hp : i.Prime
  · rw [if_pos hp,← vonMangoldt_apply_prime hp,sub_self,sub_zero]
    by_cases hc : i ≡ b+1 [MOD m]
    · rw [if_pos ⟨hp,hc⟩]
      exact h.trans ((vonMangoldt_apply_prime hp).le.trans (Real.log_le_log
        (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)))
    · rw [if_neg (by tauto : ¬(i.Prime ∧ i ≡ b+1 [MOD m]))]
      exact (Set.indicator_of_notMem (s := {i : ℕ | (i:ZMod m) = ((b+1:ℕ):ZMod m)})
        (fun h => hc ((ZMod.natCast_eq_natCast_iff ..).mp h)) _).le
  · simp only [hp, false_and, if_false,sub_zero,sub_nonpos]
    exact h


lemma eventual_class {m b : ℕ} [NeZero m] (hb : (b+1).Coprime m) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ) ≤ 2*m.totient*
      #{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u := by
  have h := (tendsto_psiAP ((b+1:ℕ):ZMod m) ((ZMod.isUnit_iff_coprime ..).mpr hb)).sub
    (tendsto_psi_div.sub tendsto_theta_div)
  have hφ : (0:ℝ) < m.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  simp only [sub_self,sub_zero] at h
  have he := (h.comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds (show 1/(2*(m.totient:ℝ)) < (m.totient:ℝ)⁻¹ by
      rw [← one_div]; exact one_div_lt_one_div_of_lt hφ (by linarith)))
  filter_upwards [he,eventually_gt_atTop 0] with u hu hu'
  simp only [Function.comp_apply,← sub_div] at hu
  have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hu
  nlinarith only [h',mul_le_mul_of_nonneg_right (ap_bound u m b) hφ.le]

lemma amin_growth (m : ℕ) [NeZero m] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 32*m.totient*amin t m*Real.log t := by
  have he : ∀ᶠ u : ℕ in atTop, ∀ b ∈ range (m+1), (b+1).Coprime m →
      (u:ℝ) ≤ 2*m.totient*#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u := by
    rw [eventually_all_finset]
    intro b _
    by_cases hb : (b+1).Coprime m
    · exact (eventual_class hb).mono fun u h _ => h
    · exact Eventually.of_forall fun _ hc => False.elim (hb hc)
  have ht' : Tendsto (fun t : ℕ => t^2/4) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 4] with t ht
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by dsimp; nlinarith)
  filter_upwards [ht'.eventually he,eventually_ge_atTop 4] with t ht ht₄
  obtain ⟨b,hb,hc,ha⟩ := amin_attained t m
  rw [ha]
  have hp : 1 ≤ t^2/4 := by have : 16 ≤ t^2 := by nlinarith
                            omega
  have hl : Real.log ((t^2/4:ℕ):ℝ) ≤ 2*Real.log t := by
    rw [← show Real.log ((t:ℝ)^2) = 2*Real.log t by simp [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self (t^2) 4)
  have hq : (t:ℝ)^2 ≤ 8*((t^2/4:ℕ):ℝ) := by
    exact_mod_cast (show t^2 ≤ 8*(t^2/4) by omega)
  have hg : ((t^2/4:ℕ):ℝ) ≤ 2*(m.totient:ℝ)*#(ap t m b)*Real.log ((t^2/4:ℕ):ℝ) :=
    ht b hb hc
  nlinarith only [hq,hg,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (m.totient:ℝ)*#(ap t m b) by positivity)]


lemma assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hC : m^2*m.totient^48 ≤ C*m^48)
    (hA : (t:ℝ)^2 ≤ 32*m.totient*A*Real.log t)
    (hZ : t^2 ≤ 8*m*Z) (hX : L ≤ 128*t^3*X) (hS : C*(A*Z*X) ≤ S) :
    (L:ℝ)*t*(m.totient:ℝ)^47 ≤ 32768*(m:ℝ)^47*S*Real.log t := by
  have hf := Nat.totient_pos.mpr hm
  have hlog := Real.log_nonneg (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
  have hc : (m:ℝ)^2*(m.totient:ℝ)^48 ≤ C*(m:ℝ)^48 := by exact_mod_cast hC
  have hz : (t:ℝ)^2 ≤ 8*m*Z := by exact_mod_cast hZ
  have hx : (L:ℝ) ≤ 128*(t:ℝ)^3*X := by exact_mod_cast hX
  have hs : (C:ℝ)*(A*(Z:ℝ)*X) ≤ S := by exact_mod_cast hS
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^2*m.totient*(t:ℝ)^3 by positivity)
  calc
    _ = ((m:ℝ)^2*(m.totient:ℝ)^48)*t^2*t^2*L := by ring
    _ ≤ (C*(m:ℝ)^48)*(32*m.totient*A*Real.log t)*(8*m*Z)*(128*(t:ℝ)^3*X) := by
      gcongr
    _ = 32768*(m:ℝ)^47*(C*(A*(Z:ℝ)*X))*Real.log t*(m^2*m.totient*(t:ℝ)^3) := by ring
    _ ≤ _ := by gcongr

lemma twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*b*(a/b) := by
  have he := Nat.mod_add_div a b
  have ht := Nat.mod_lt a hb
  have hu := Nat.le_mul_of_pos_right b ((Nat.le_div_iff_mul_le hb).mpr
    (show 1*b ≤ a by omega))
  rw [mul_assoc]
  omega

theorem local_mean {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ n L : ℕ, 2*t^4 ≤ n → n+L*w < (2*t)^4 → 64*t^3 ≤ L →
      (L:ℝ)*t*((2*w).totient:ℝ)^47 ≤
        32768*((2*w:ℕ):ℝ)^47*(∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ))*Real.log t := by
  have hm : 0 < 2*w := by omega
  have : NeZero (2*w) := ⟨hm.ne'⟩
  filter_upwards [amin_growth (2*w),eventually_ge_atTop (4*(2*w))] with t ht ht'
  intro n L hl hu hL
  have ht₁ : 1 ≤ t := by omega
  have hz : 4*(2*w) ≤ t^2 := ht'.trans (Nat.le_self_pow (by decide) _)
  have hs := pool_bound (A := amin t (2*w)) (Z := t^2/(4*(2*w))) (X := L/(64*t^3))
    hl hu (fun _ hb hc => amin_le _ hb hc)
    (by rw [← mul_assoc]; exact Nat.mul_div_le ..)
    (by rw [show 32*t^3*(2*w*(L/(64*t^3))) = (64*t^3*(L/(64*t^3)))*w by ring]
        exact Nat.mul_le_mul_right w (Nat.mul_div_le ..))
  rw [pool_sum hw] at hs
  rw [← Nat.cast_sum]
  exact assemble hm ht₁ (uniform_density _ n hm) ht
    (by simpa only [← mul_assoc,show (2:ℕ)*4=8 by decide] using twice_floor (by omega) hz)
    (by simpa only [← mul_assoc,show (2:ℕ)*64=128 by decide] using twice_floor (by positivity) hL)
    hs

end Averages
#print axioms Averages.local_mean
end Sun262982
