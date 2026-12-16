import salvage
open OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum
variable {m p : ℕ} {a b u v : ℤ}

noncomputable def delta (m : ℕ) : ℤ := (oriented m).ncard - sigma 1 m

theorem residue (hm : m%8 = 1) (he : a^2+b^2 = m) :
    (a%2=1 ∧ b%4=0) ∨ (b%2=1 ∧ a%4=0) := by
  have hs (t : ℤ) : t^2%8 = 0 ∧ t%4 = 0 ∨ t^2%8 = 1 ∧ t%2 = 1 ∨
      t^2%8 = 4 ∧ t%4 = 2 := by
    rw [sq,Int.mul_emod]
    have h8 : t%8 < 8 := Int.emod_lt_of_pos _ (by decide)
    have h0 : 0 ≤ t%8 := Int.emod_nonneg _ (by decide)
    generalize hk : t%8=k at *
    interval_cases k <;> norm_num <;> omega
  have := hs a
  have := hs b
  omega

theorem odd_times_four (ha : a%2=1) (hb : b%4=0) : a*b%8=b%8 := by
  have h : (a-1)*b=8*( (a/2)*(b/4) ) := by
    rw [show a-1=2*(a/2) by omega]
    have e : b=4*(b/4) := by omega
    linear_combination 2*(a/2)*e
  rw [sub_mul,one_mul] at h
  omega

theorem four_times_four (ha : a%4=0) (hb : b%4=0) : a*b%8=0 := by
  rw [show a=4*(a/4) by omega,show b=4*(b/4) by omega]
  rw [show 4*(a/4)*(4*(b/4))=8*(2*(a/4)*(b/4)) by ring]
  omega

theorem odd_times_odd (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
  rw [Int.mul_emod,ha,hb]; decide

theorem bright_act (hp : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) {z : Pt} (hz : z ∈ reps 1 m) :
    bright (act 1 a b z) ↔ (bright (a,b) ↔ bright z) := by
  rcases z with ⟨u,v⟩
  change u^2+↑(1:ℕ)*v^2=(m:ℤ) at hz
  simp only [bright,act,Nat.cast_one,one_mul] at *
  rcases residue hp he with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
    rcases residue hm hz with ⟨hu,hv⟩|⟨hv,hu⟩
  · have := odd_times_odd ha hu
    have := four_times_four hb hv
    have := odd_times_four ha hv
    have := odd_times_four hu hb
    rw [mul_comm b u]
    omega
  · have := odd_times_odd ha hv
    have := four_times_four hb hu
    have := odd_times_four ha hu
    have := odd_times_four hv hb
    rw [mul_comm b v]
    omega
  · have := odd_times_odd hb hu
    have := four_times_four ha hv
    have := odd_times_four hu ha
    have := odd_times_four hb hv
    rw [mul_comm a u]
    omega
  · have := odd_times_odd hb hv
    have := four_times_four ha hu
    have := odd_times_four hv ha
    have := odd_times_four hb hu
    rw [mul_comm a v]
    omega

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

open scoped Classical
noncomputable section

def litPart (m : ℕ) (a b : ℤ) := reps 1 m ∩ act 1 a b ⁻¹' {z | bright z}

theorem litPart_size (h8 : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) :
    (litPart m a b).ncard + (oriented m).ncard * 2 =
      if bright (a,b) then 4*(oriented m).ncard else g 1 m := by
  have hs := lights_size (show m%2=1 by omega)
  split
  · rename_i hb
    have h : litPart m a b = lights m := by
      ext z
      refine and_congr_right fun hz => ?_
      change bright (act 1 a b z) ↔ bright z
      rw [bright_act h8 hm he hz,iff_true_left hb]
    rw [h]; omega
  · rename_i hb
    have h : litPart m a b = reps 1 m \ lights m := by
      ext z
      refine and_congr_right fun hz => ?_
      change bright (act 1 a b z) ↔ ¬(z ∈ reps 1 m ∧ bright z)
      rw [bright_act h8 hm he hz, and_iff_right hz]
      tauto
    rw [h, mul_comm,← hs]
    exact Set.ncard_diff_add_ncard_of_subset (fun _ h => h.1) (reps_fin (by decide) _)

theorem delta_act (hp : p.Prime) (h8 : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    delta (p*m) + (if p ∣ m then delta (m/p) else 0) =
      2*(if bright (a,b) then 1 else -1)*delta m := by
  have hf (v) : (litPart m a v).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  have he' : a^2+↑(1:ℕ)*(-b)^2 = (p:ℤ) := by rwa [neg_sq]
  have h := Set.ncard_union_add_ncard_inter (act 1 a b '' litPart m a b)
    (act 1 a (-b) '' litPart m a (-b)) ((hf b).image _) ((hf (-b)).image _)
  rw [Set.ncard_image_of_injective _ (act_inj hp.pos he),
    Set.ncard_image_of_injective _ (act_inj hp.pos he')] at h
  unfold litPart at h
  rw [Set.image_inter_preimage,Set.image_inter_preimage,
    ← Set.union_inter_distrib_right,← Set.inter_inter_distrib_right,
    split_union hp he ha,split_inter hp (by omega) he ha,light_common hp (by omega)] at h
  change (lights (p*m)).ncard + _ = (litPart m a b).ncard + (litPart m a (-b)).ncard at h
  have ho : (p*m)%2=1 := by rw [Nat.mul_mod,show p%2=1 by omega,show m%2=1 by omega]
  rw [lights_size ho] at h
  have h₁ := litPart_size h8 hm he
  have h₂ := litPart_size h8 hm he'
  rw [show bright (a,-b) ↔ bright (a,b) by simp [bright]] at h₂
  have h₃ := formula (.inl rfl) (show m%2=1 by omega)
  have h₄ := sigma_rec hp (by omega) (show m%2=1 by omega) 1
  simp [chi,valid,h8] at h₃ h₄
  unfold delta
  by_cases hd : p ∣ m
  · rw [if_pos hd,lights_size (odd_dvd (by omega : m%2=1) (Nat.div_dvd_of_dvd hd))] at h
    rw [if_pos hd] at h₄ ⊢
    split_ifs at * <;> omega
  · rw [if_neg hd] at h h₄ ⊢
    split_ifs at * <;> omega

end

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

noncomputable def eps (p : ℕ) : ℤ := delta p / 2

theorem delta_one : delta 1 = 1 := by
  have h := oriented_full 0
  norm_num [sigma, chi, valid] at h
  norm_num [delta,sigma,chi,valid,h]

open scoped Classical in
theorem prime_sign (hp : p.Prime) (h8 : p%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    eps p = if bright (a,b) then 1 else -1 := by
  have h := delta_act hp h8 (m:=1) rfl he ha
  rw [mul_one, if_neg hp.not_dvd_one,delta_one] at h
  unfold eps
  split_ifs at * <;> omega

theorem eps_sq (hp : p.Prime) (h8 : p%8=1) : eps p ^ 2 = 1 := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,h8])
  rw [prime_sign hp h8 he ha]
  split <;> norm_num

theorem one_rec (hp : p.Prime) (h8 : p%8=1) (hm : m%8=1) :
    delta (p*m) + (if p ∣ m then delta (m/p) else 0) = 2*eps p*delta m := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,h8])
  rw [prime_sign hp h8 he ha]
  exact delta_act hp h8 hm he ha

theorem inert_lights (hp : p.Prime) (hp' : p%8=3 ∨ p%8=7) (m : ℕ) :
    (lights (p*m)).ncard = if p ∣ m then (lights (m/p)).ncard else 0 := by
  have hh := inert_sign (.inl rfl) hp (by omega) (by simp [valid]; omega)
  rw [← light_common hp (by omega)]
  congr 1
  ext z
  refine ⟨fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hv : p ∣ z.1.natAbs^2 + 1*z.2.natAbs^2 := by
    rw [quad_nat hz.1]
    exact dvd_mul_right .. 
  obtain ⟨ha,hb⟩ := inert_dvd hp hh hv
  exact ⟨Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩

def usign (p : ℕ) : ℤ := if p%8=5 then -1 else 1

theorem other_rec (hp : p.Prime) (h8 : p%8≠1) (hm : (p*m)%8=1) :
    delta (p*m) = if p ∣ m then usign p * delta (m/p) else 0 := by
  have ho : (p*m)%2=1 := by omega
  have hp' : p%2=1 := odd_dvd ho (dvd_mul_right ..)
  have hm' : m%2=1 := odd_dvd ho (dvd_mul_left ..)
  have h := sigma_rec hp hp' hm' 1
  unfold delta usign
  by_cases h5 : p%8=5
  · have hm5 : m%8=5 := by rw [Nat.mul_mod,h5] at hm; omega
    have h₁ := oriented_rec hp h5 hm5
    simp [chi,valid,h5] at h ⊢
    split_ifs at * <;> omega
  · have h₁ := inert_lights hp (by omega) m
    rw [lights_size ho] at h₁
    simp [chi,valid,h5,h8] at h ⊢
    by_cases hd : p ∣ m
    · rw [if_pos hd, lights_size (odd_dvd hm' (Nat.div_dvd_of_dvd hd))] at h₁
      simp only [if_pos hd] at h ⊢
      omega
    · simp only [if_neg hd] at h h₁ ⊢
      omega

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

def euler (f : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∏ p ∈ m.primeFactors, f p (m.factorization p)

theorem peel (f : ℕ → ℕ → ℤ) (hp : p.Prime) (hd : p ∣ m) (hn : m ≠ 0) :
    euler f m = f p (m.factorization p) * euler f (m / p^m.factorization p) := by
  have he : (m / p^m.factorization p).primeFactors = m.primeFactors.erase p := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl,
      Finsupp.support_erase, Nat.support_factorization]
  unfold euler
  rw [← mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩), he]
  congr 1
  exact prod_congr rfl fun q hq => by
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne (mem_erase.mp hq).1]

theorem shorter (hp : p.Prime) (hd : p ∣ m) (hn : m ≠ 0) :
    m / p^m.factorization p < m := by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero hn)
  exact one_lt_pow₀ hp.one_lt (by
    rw [Ne, Nat.factorization_eq_zero_iff]
    tauto)

theorem split_power {f : ℕ → ℤ} {s : ℤ} (hp : 0 < p) (hd : ¬ p ∣ m)
    (hs : s^2=1)
    (hr : ∀ j : ℕ, f (p*(p^j*m)) + (if p ∣ p^j*m then f (p^j*m/p) else 0) =
      2*s*f (p^j*m)) (j : ℕ) :
    f (p^j*m) = (j+1 : ℤ)*s^j*f m := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := hr 0
    simp only [pow_zero,one_mul,if_neg hd,add_zero] at h
    rw [pow_one,h]
    push_cast
    ring
  | more j h₁ h₂ =>
    have h := hr (j+1)
    rw [if_pos (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _),
      pow_succ' p j, mul_assoc p (p^j),Nat.mul_div_cancel_left _ hp,
      ← mul_assoc p (p^j), ← pow_succ' p j, ← mul_assoc,← pow_succ',h₁,h₂] at h
    rw [pow_add s j 2,hs]
    rw [pow_succ s] at h
    push_cast at h ⊢
    linear_combination h + 2*(j+2)*s^j*f m*hs

def pairWeight (s : ℤ) (j : ℕ) : ℤ := if j%2=0 then s^(j/2) else 0

theorem pair_power {f : ℕ → ℤ} {s : ℤ} {Good : ℕ → Prop}
    (hp : 0 < p) (hd : ¬ p ∣ m)
    (hr : ∀ t : ℕ, Good (p*t) → f (p*t) = if p ∣ t then s*f (t/p) else 0)
    (hh : ∀ t, Good (p*(p*t)) → Good t)
    (j : ℕ) (hg : Good (p^j*m)) :
    f (p^j*m) = pairWeight s j * f m := by
  induction j using Nat.twoStepInduction with
  | zero => simp [pairWeight]
  | one =>
    rw [pow_one] at hg ⊢
    rw [hr _ hg,if_neg hd]
    simp [pairWeight]
  | more j h₁ _ =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at hg ⊢
    rw [hr _ hg,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hp,h₁ (hh _ hg)]
    unfold pairWeight
    rw [show (j+2)%2=j%2 by omega,show (j+2)/2=j/2+1 by omega,pow_succ]
    split <;> ring

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

noncomputable def d (p j : ℕ) : ℤ :=
  if p%8=1 then (j+1:ℤ)*eps p^j else pairWeight (usign p) j

theorem sqmod (ho : p%2=1) : p^2%8=1 := by
  have := square_cases p
  omega

theorem modpow (h : p%8=1) (j : ℕ) : p^j%8=1 := by
  rw [Nat.pow_mod,h,one_pow]; decide

theorem modtwo (ho : p%2=1) (j : ℕ) : p^j%2=1 := by
  rw [Nat.pow_mod,ho,one_pow]; decide

theorem reduce_sq (ho : p%2=1) (t : ℕ) (ht : p*(p*t)%8=1) : t%8=1 := by
  rw [← mul_assoc,← sq,Nat.mul_mod,sqmod ho,one_mul,Nat.mod_mod] at ht
  exact ht

theorem delta_powers (hp : p.Prime) (ho : p%2=1) (hd : ¬ p ∣ m)
    (j : ℕ) (he : (p^j*m)%8=1) :
    delta (p^j*m) = d p j * delta m ∧ (d p j ≠ 0 → m%8=1) := by
  unfold d
  split
  · rename_i h
    rw [Nat.mul_mod,modpow h,one_mul,Nat.mod_mod] at he
    refine ⟨split_power hp.pos hd (eps_sq hp h) ?_ j,fun _ => he⟩
    intro i
    apply one_rec hp h
    rw [Nat.mul_mod,modpow h,he]
  · rename_i h
    refine ⟨pair_power (Good := fun t => t%8=1) hp.pos hd
      (fun _ ht => other_rec hp h ht) (reduce_sq ho) j he,?_⟩
    intro hne
    have hj : j%2=0 := by
      by_contra hj
      simp [pairWeight,hj] at hne
    have h : p^j%8=1 := by
      rw [show j = 2*(j/2) by omega,pow_mul]
      exact modpow (sqmod ho) _
    rw [Nat.mul_mod,h,one_mul,Nat.mod_mod] at he
    exact he

theorem delta_formula (hm : m%8=1) : delta m = euler d m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · subst m
      simp [delta_one,euler]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have ho := odd_dvd (show m%2=1 by omega) hd
    have hh := delta_powers hp ho (Nat.not_dvd_ordCompl hp hn) (m.factorization p)
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hm)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    rw [hh.1,peel d hp hd hn]
    by_cases h : d p (m.factorization p) = 0
    · rw [h,zero_mul,zero_mul]
    · rw [ih _ (shorter hp hd hn) (hh.2 h)]

def s (c p j : ℕ) : ℤ := if valid c p then (j+1:ℤ) else pairWeight 1 j

theorem sigma_powers (hp : p.Prime) (ho : p%2=1) (hd : ¬ p ∣ m)
    (hm : m%2=1) (c j : ℕ) : sigma c (p^j*m) = s c p j * sigma c m := by
  unfold s
  split
  · rename_i h
    have hr (i : ℕ) := sigma_rec hp ho (show (p^i*m)%2=1 by rw [Nat.mul_mod,modtwo ho,hm]) c
    simp only [chi,if_pos h,one_mul,show (1:ℤ)+1=2 by norm_num] at hr
    simpa only [one_pow,mul_one] using (split_power (f:=sigma c) (s:=1) hp.pos hd (by decide)
      (by simpa using hr) j)
  · rename_i h
    refine pair_power (Good:=fun n => n%2=1) hp.pos hd ?_ ?_ j
      (by rw [Nat.mul_mod,modtwo ho,hm])
    · intro t ht
      have h₁ := sigma_rec hp ho (odd_dvd ht (dvd_mul_left ..)) c
      simp [chi,h] at h₁ ⊢
      split_ifs at * <;> omega
    · exact fun t ht => odd_dvd ht (dvd_trans (dvd_mul_left t p) (dvd_mul_left ..))

theorem sigma_formula (hm : m%2=1) (c : ℕ) : sigma c m = euler (s c) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · subst m
      simp [sigma,chi,valid,euler]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
    have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    rw [hh,peel (s c) hp hd hn,ih _ (shorter hp hd hn) hc]

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {n x : ℕ}

def edge (t : ℕ) : ℤ :=
  if t=t.sqrt^2 ∨ t=8*(t/8).sqrt^2 then 1 else 0

theorem edge_equiv (t : ℕ) : edge t = 1 ↔ 0 ∈ rows t := by
  have hs (u : ℕ) : (u^2).sqrt=u :=
    (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self u) (by decide)⟩).symm
  simp only [edge,rows,Set.mem_ofPred_eq,zero_mul,Nat.zero_div,zero_add]
  constructor
  · intro h
    split at h
    · rename_i e
      rcases e with he|he
      · exact ⟨_,.inl he.symm⟩
      · exact ⟨_,.inr he.symm⟩
    · contradiction
  · rintro ⟨z,rfl|rfl⟩
    · simp [hs]
    · rw [Nat.mul_div_cancel_left _ (by decide),hs,if_pos (Or.inr rfl)]

noncomputable def mass (r : ℕ) := euler (s 1) r + 2*euler (s 2) r + euler d r
noncomputable def weight (t : ℕ) := mass (8*t+1) - 4*edge t

theorem weight_eq (hx : x^4<n) :
    weight (n-x^4) = 4*((atX n x).ncard:ℤ) := by
  have hh : (8*(n-x^4)+1)%8=1 := by omega
  have ho : (8*(n-x^4)+1)%2=1 := by omega
  unfold weight mass
  rw [← delta_formula hh,← sigma_formula ho,← sigma_formula ho,delta]
  have h := rows_formula (n-x^4)
  have he := rows_atX hx
  have he' := edge_equiv (n-x^4)
  have hval (t : ℕ) : edge t = 0 ∨ edge t = 1 := by unfold edge; split <;> simp
  have := hval (n-x^4)
  split at he
  · rename_i ht; have := he'.mpr ht; omega
  · rename_i ht; have := mt he'.mp ht; omega

def indices (n : ℕ) := (range n).filter (fun x => x^4<n)

theorem index_iff : x ∈ indices n ↔ x^4<n := by
  simp only [indices,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => lt_of_le_of_lt (Nat.le_self_pow (by decide) x) h)

theorem atX_sum (n : ℕ) : ∑ x ∈ indices n, (atX n x).ncard = OMA.S_oeis_a262954.a n := by
  simp_rw [atX_card]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  · exact (Set.ncard_eq_toFinset_card _ _).symm
  · rintro ⟨x,y⟩ h
    obtain ⟨hy,z,hz⟩ : P n x y := (finitePairs n).mem_toFinset.mp h
    apply index_iff.mpr
    have : 2 ≤ y*(y+1) := by nlinarith
    change x^4<n
    omega

theorem exact_sum (n : ℕ) : ∑ x ∈ indices n, weight (n-x^4) = 4*(OMA.S_oeis_a262954.a n:ℤ) := by
  rw [← atX_sum, Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun _ hx => weight_eq (index_iff.mp hx))

theorem test (hn : 51334 < n) :
    GoalAt n ↔ 8 ≤ ∑ x ∈ indices n, weight (n-x^4) := by
  rw [exact_sum]
  have h : n ∉ exceptions := by
    simp only [exceptions,mem_insert,mem_singleton]
    omega
  constructor
  · rintro ⟨h₀,h₁⟩
    specialize h₀ (by omega)
    have := mt h₁ h
    omega
  · intro ht
    exact ⟨fun _ => by omega,fun _ => by omega⟩

end A262954.Twist

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

def tau (n : ℕ) : ℝ := n.divisors.card

@[simp] theorem tau_zero : tau 0 = 0 := by simp [tau]
theorem tau_pos (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_prod (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr card_mul_le

def av (D k : ℕ) := ∑ n ∈ Icc 1 D, tau n^k/n

theorem av_growth (D k : ℕ) : av D (k+1) ≤ av D k ^ 2 := by
  let T := Icc 1 D
  let P := T ×ˢ T
  let g (x : ℕ × ℕ) := x.1*x.2
  let f (x : ℕ × ℕ) := tau x.1^k/x.1 * (tau x.2^k/x.2)
  have he : av D k ^ 2 = ∑ x ∈ P, f x := by
    rw [sq,av,sum_mul,sum_product]
    exact sum_congr rfl (fun i _ => by rw [mul_sum])
  rw [he]
  have hle : ∑ n ∈ T, ∑ x ∈ P with g x=n, f x ≤ ∑ x ∈ P, f x := by
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x _ _ => ?_
    unfold f tau; positivity
  apply le_trans _ hle
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hl⟩ := mem_Icc.mp hn
  let W := P.filter fun x => g x=n
  have hc : n.divisors.card ≤ W.card := by
    apply le_trans _ (card_image_le (s:=W) (f:=Prod.fst))
    apply card_le_card
    intro a ha
    obtain ⟨⟨b,hb⟩,_⟩ := Nat.mem_divisors.mp ha
    have hh : 0 < a ∧ 0 < b := by
      have h : a*b ≠ 0 := by omega
      exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h),Nat.pos_of_ne_zero (right_ne_zero_of_mul h)⟩
    have h₁ : a ≤ n := Nat.le_of_dvd hp ⟨b,hb⟩
    have h₂ : b ≤ n := Nat.le_of_dvd hp ⟨a,by rwa [mul_comm]⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hh.1,h₁.trans hl⟩,mem_Icc.mpr ⟨hh.2,h₂.trans hl⟩⟩,hb.symm⟩,rfl⟩
  calc
    tau n^(k+1)/n = tau n * (tau n^k/n) := by rw [pow_succ',mul_div_assoc]
    _ ≤ (W.card:ℝ) * (tau n^k/n) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (by unfold tau; positivity)
    _ = ∑ _x ∈ W, tau n^k/n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have h : x.1*x.2=n := (mem_filter.mp hx).2
      unfold f
      rw [← h,div_mul_div_comm,Nat.cast_mul,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (tau_prod ..) _) (by positivity)

theorem av_le (D k : ℕ) : av D k ≤ har D ^ (2^k) := by
  induction k with
  | zero => simp [av,har_eq]
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (av_growth D k).trans (pow_le_pow_left₀
      (sum_nonneg fun i _ => by unfold tau; positivity) ih 2)

theorem tau_moment (D : ℕ) (hk : 0<k) :
    ∑ n ∈ Icc 0 D, tau n^k ≤ D * har D ^ (2^k) := by
  have he : Icc 0 D = insert 0 (Icc 1 D) := by ext; simp; omega
  rw [he,sum_insert (by simp),tau_zero,zero_pow hk.ne',zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (av_le D k) (Nat.cast_nonneg D))
  rw [av,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hl⟩ := mem_Icc.mp hn
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by unfold tau; positivity)

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem gauss_even (n : ℕ) : g 1 (2*n) ≤ g 1 n := by
  have hs : reps 1 (2*n) ⊆ act 1 1 1 '' reps 1 n := by
    rintro ⟨a,b⟩ h
    change a^2 + ↑(1:ℕ)*b^2 = ↑(2*n) at h
    push_cast at h
    rw [one_mul] at h
    have hp (t : ℤ) : t^2%2=t%2 := by
      rw [sq,Int.mul_emod]
      have : t%2=0 ∨ t%2=1 := by omega
      rcases this with ht|ht <;> rw [ht] <;> decide
    have := hp a
    have := hp b
    obtain ⟨u,hu⟩ : (2:ℤ) ∣ a+b := by omega
    obtain ⟨v,hv⟩ : (2:ℤ) ∣ b-a := by omega
    have ha : a = u-v := by omega
    have hb : b = u+v := by omega
    refine ⟨(u,v),?_,?_⟩
    · change u^2+↑(1:ℕ)*v^2=↑n
      rw [ha,hb] at h
      norm_num
      linarith
    · simp [act,ha,hb]
  have hi : Function.Injective (act 1 1 1) := act_inj (p:=2) (by decide) (by norm_num)
  have hc := Set.ncard_le_ncard hs ((reps_fin (by decide) _).image _)
  rwa [Set.ncard_image_of_injective _ hi] at hc

theorem gauss_bound (hn : 0<n) : (g 1 n : ℝ) ≤ 4*tau n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · obtain ⟨d,rfl⟩ := he
      have h := ih d (by omega) (by omega)
      have ht : tau d ≤ tau (2*d) := Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_left ..)))
      exact (Nat.cast_le.mpr (gauss_even d)).trans (h.trans (by gcongr))
    have h := formula (.inl rfl) (show n%2=1 by omega)
    have hs : sigma 1 n ≤ n.divisors.card := by
      apply le_trans (b:=∑ _ ∈ n.divisors, (1:ℤ))
      · apply sum_le_sum; intro i _
        unfold chi; split <;> norm_num
      · simp
    unfold tau
    exact_mod_cast (show (g 1 n : ℤ) ≤ 4*n.divisors.card by simp at h; omega)

def box (H : ℕ) := range H ×ˢ range H
def normSq (z : ℕ × ℕ) := z.1^2+z.2^2

theorem gauss_card (H : ℕ) (hn : 0<n) :
    ((#{z ∈ box H | normSq z = n}):ℝ) ≤ 4*tau n := by
  apply le_trans _ (gauss_bound hn)
  apply Nat.cast_le.mpr
  let f (z : ℕ × ℕ) := ((z.1:ℤ),(z.2:ℤ))
  have hi : Function.Injective f := by
    intro z w h
    simpa [f,Prod.ext_iff] using h
  have hs : f '' ↑{z ∈ box H | normSq z=n} ⊆ reps 1 n := by
    rintro _ ⟨z,h,rfl⟩
    have he : z.1^2+z.2^2=n := (mem_filter.mp h).2
    simp [reps,quad,f,← he]
  have h := Set.ncard_le_ncard hs (reps_fin (by decide) _)
  rwa [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset] at h

theorem quad_avg (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, tau (x^2+y^2)^3 ≤
      4*(2*(H:ℝ)^2*har (2*H^2)^16) := by
  have ha : ∀ z ∈ box H, normSq z ∈ Icc 0 (2*H^2) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.zero_le _,by
      unfold normSq; rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left (mem_range.mp hx).le _)
        (Nat.pow_le_pow_left (mem_range.mp hy).le _)⟩
  have hh := tau_moment (2*H^2) (k:=4) (by decide)
  push_cast at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  have eq := sum_fiberwise_of_maps_to ha (fun z => tau (normSq z)^3)
  rw [box,sum_product] at eq
  change ∑ x ∈ range H, ∑ y ∈ range H, tau (normSq (x,y))^3 ≤ _
  rw [← eq]
  apply sum_le_sum
  intro i _
  have h : ∑ z ∈ box H with normSq z=i, tau (normSq z)^3 =
      ∑ _z ∈ box H with normSq _z=i, tau i^3 := by
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← show box H=range H ×ˢ range H from rfl,h,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp
  · exact (mul_le_mul_of_nonneg_right (gauss_card H hi)
      (pow_nonneg (tau_pos _) 3)).trans_eq (by ring)

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem linear_form {f : ℕ → ℕ} (hu : ∀ y<H, f y ≤ 2*H)
    (hi : ∀ y z, y<H → z<H → f y=f z → f y ≠ 0 → y=z) :
    ∑ y ∈ range H, tau (f y)^3 ≤ 2*(H:ℝ)*har (2*H)^8 := by
  let T := {y ∈ range H | f y ≠ 0}
  have he : (∑ y ∈ range H, tau (f y)^3) = ∑ y ∈ T, tau (f y)^3 := by
    symm
    apply sum_subset (filter_subset ..)
    intro y hy hn
    have h : f y=0 := by simpa [T,hy] using hn
    simp [h]
  have hf : Set.InjOn f T := by
    intro i hi' j hj e
    obtain ⟨hi',h⟩ := mem_filter.mp hi'
    exact hi _ _ (mem_range.mp hi') (mem_range.mp (mem_filter.mp hj).1) e h
  have hs : T.image f ⊆ Icc 0 (2*H) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨Nat.zero_le _,hu _ (mem_range.mp (mem_filter.mp hy).1)⟩
  have h := tau_moment (2*H) (k:=3) (by decide)
  push_cast at h
  rw [he,← sum_image hf (f:=fun u => tau u^3)]
  exact (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => pow_nonneg (tau_pos i) _).trans h

theorem line_sum (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, (tau (Nat.dist x y)^3 + tau (x+y)^3) ≤
      6*(H:ℝ)^2*har (2*H)^8 := by
  let A := 2*(H:ℝ)*har (2*H)^8
  have he (x : ℕ) (hx : x ∈ range H) :
      ∑ y ∈ range H, (tau (Nat.dist x y)^3 + tau (x+y)^3) ≤ A+A+A := by
    rw [sum_add_distrib]
    replace hx := mem_range.mp hx
    apply add_le_add _ (linear_form (f:=fun y => x+y) (by intros;omega)
      (by intros;omega))
    have h₁ := linear_form (H:=H) (f:=fun y => x-y) (by intros; omega)
      (by intros; omega)
    have h₂ := linear_form (H:=H) (f:=fun y => y-x) (by intros; omega)
      (by intros; omega)
    apply le_trans _ (add_le_add h₁ h₂)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rcases le_total x y with h|h
    · simp [Nat.dist_eq_sub_of_le h,Nat.sub_eq_zero_of_le h]
    · simp [Nat.dist_eq_sub_of_le_right h,Nat.sub_eq_zero_of_le h]
  apply (sum_le_sum he).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold A; apply le_of_eq; ring

theorem tau_triple (i j k : ℕ) :
    tau (8*i*j*k) ≤ 4*(tau i^3+tau j^3+tau k^3) := by
  have h8 : tau 8 = 4 := by
    unfold tau
    exact_mod_cast (show (Nat.divisors 8).card=4 by decide)
  have ht : tau (8*i*j*k) ≤ 4*tau i*tau j*tau k := by
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos k)
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos j)
    rw [← h8]
    exact tau_prod ..
  have h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      4*a*b*c ≤ 4*(a^3+b^3+c^3) := by
    intro a b c ha hb hc
    let v := max a (max b c)
    have hv : 0 ≤ v := le_max_of_le_left ha
    have h₁ : a ≤ v := le_max_left ..
    have h₂ : b ≤ v := le_max_of_le_right (le_max_left ..)
    have h₃ : c ≤ v := le_max_of_le_right (le_max_right ..)
    apply le_trans (b:=4*v*v*v)
    · gcongr
    have h₄ : v=a ∨ v=b ∨ v=c := by unfold v; simp only [max_def];split_ifs <;> tauto
    rcases h₄ with h₄|h₄|h₄ <;> rw [h₄] <;>
      linarith only [pow_nonneg ha 3,pow_nonneg hb 3,pow_nonneg hc 3]
  exact ht.trans (h _ _ _ (tau_pos _) (tau_pos _) (tau_pos _))

theorem factor_diff (x y : ℕ) :
    ((8:ℤ)*y^4-8*x^4).natAbs=8*Nat.dist x y*(x+y)*(x^2+y^2) := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    zify [h]
    rw [abs_of_nonneg (by apply sub_nonneg.mpr; gcongr : (0:ℤ) ≤ 8*y^4-8*x^4)]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h]
    zify [h]
    rw [abs_sub_comm,abs_of_nonneg (by apply sub_nonneg.mpr; gcongr : (0:ℤ) ≤ 8*x^4-8*y^4)]
    ring

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem quartic_avg {L : ℝ} (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    ∑ x ∈ range H, ∑ y ∈ range H, tau ((8:ℤ)*y^4-8*x^4).natAbs ≤
      56*(H:ℝ)^2*L^16 := by
  have hl' : 0 ≤ L := by linarith
  have hp (n) : 0 ≤ har n := by rw [har_eq]; exact sum_nonneg fun _ _ => by positivity
  have ha : har (2*H)^8 ≤ L^16 :=
    (pow_le_pow_left₀ (hp _) ((har_mono (by nlinarith : 2*H ≤ 2*H^2)).trans hb) 8).trans
      (pow_le_pow_right₀ hl (by decide))
  have hq : har (2*H^2)^16 ≤ L^16 := pow_le_pow_left₀ (hp _) hb _
  have h₁ := (line_sum H).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h₂ := (quad_avg H).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity)) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 4)
  rw [← sum_add_distrib,mul_sum] at h₃
  apply le_trans _ (h₃.trans_eq (by ring))
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  rw [factor_diff]
  exact tau_triple ..

theorem meet_log {T : Finset ℕ} {L : ℝ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + 56*(H:ℝ)^2*L^16/Z := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + tau ((8:ℤ)*y^4-8*x^4).natAbs/Z))
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · rename_i hxy
      subst y
      exact (dupl_self ht x).trans (le_add_of_nonneg_right
        (div_nonneg (tau_pos _) (by positivity)))
    · rename_i hxy
      rw [zero_add]
      exact dupl_off hz hT hxy
  · simp_rw [sum_add_distrib,sum_ite_eq,← sum_div]
    apply add_le_add _ (div_le_div_of_nonneg_right (quartic_avg hl hH hb) (by positivity))
    rw [sum_congr rfl (fun _ hx => if_pos hx),sum_const,card_range,nsmul_eq_mul]

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}
def picks (J i : ℕ) := (J+12)/(i-299)+1

theorem picks_bound {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ (J+18)) :
    (J+13) + 300*picks J i ≤ (i+1)*picks J i ∧ (i+1)*picks J i ≤ (2*(J+19)) := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ (J+12) hp
  have hs := Nat.mul_div_le (J+12) (i-299)
  have hv := Nat.mul_le_mul_right ((J+12)/(i-299)) h
  have hu : (i-299)*picks J i ≤ (J+12)+(i-299) := by
    unfold picks
    rw [Nat.mul_succ]
    omega
  change (J+12) < (i-299)*picks J i at hr
  have ht : 1749*picks J i ≤ J+12+1749 := by unfold picks;omega
  have hh : (i+1)*picks J i=(i-299)*picks J i + 300*picks J i := by
    rw [show i+1=i-299+300 by omega,add_mul]
  by_cases h₁ : picks J i ≤ 2
  · have := Nat.mul_le_mul_left (i+1) h₁
    omega
  · have := Nat.mul_le_mul_left (i-299) (show 3 ≤ picks J i by omega)
    omega

theorem scale_alg {K H N : ℝ} {i r : ℕ} (hk : 64 ≤ K) (hn : 0 ≤ N)
    (hh : 0 < H) (hl : (J+13)+300*r ≤ (i+1)*r) :
    K^(J+21) * (64*N*((K^(i+1))^r*K^(2*r))) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have hr : 0 < r := by by_contra! hh; simp [show r=0 by omega] at hl
  have ha : (J+22)+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have h₁ : K^(J+22)*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have hc : K^(J+21) * (64*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have ht := mul_le_mul_of_nonneg_left h₁ hn
    rw [show K^(J+22)=K*K^(J+21) from pow_succ' K _] at ht
    apply le_trans _ ht
    rw [show N * (K * K^(J+21) * (K^(i+1))^r * K^(2*r) * (K^137)^(2*r)) =
      K^(J+21) * (K*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) by ring]
    gcongr
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem sharp_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 64 ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hHN : H^4 ≤ N) (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ (J+18))
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^(J+21)*W.card ≤ N := by
  let r := picks J i
  have hk' : 0 < K := by omega
  obtain ⟨hl,hu⟩ := picks_bound hi hi'
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by nlinarith [Nat.mul_le_mul_right 12 hu])))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by nlinarith)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast (by omega : 2 ≤ K)
  let Q := min H (K^(i+1))
  have hQ : Q^(2*r) ≤ N := by
    by_cases hr : r ≤ 2
    · apply le_trans _ hHN
      exact (Nat.pow_le_pow_left (min_le_left ..) _).trans (Nat.pow_le_pow_right hh (by omega))
    have hh' : 3*(i-299) ≤ J+12+(i-299) := by
      have hz : 2 ≤ (J+12)/(i-299) := by unfold r picks at hr; omega
      have := (Nat.mul_le_mul_left (i-299) hz).trans (Nat.mul_div_le _ _)
      omega
    have hu' : (i+1)*r ≤ 2*(J+18) := by
      have h₁ : (i-299)*r ≤ (J+12)+(i-299) := by
        unfold r picks
        rw [Nat.mul_succ]
        have := Nat.mul_div_le (J+12) (i-299)
        omega
      have h₂ := Nat.mul_le_mul_right r (show 1749 ≤ i-299 by omega)
      rw [show i+1=i-299+300 by omega,add_mul]
      omega
    apply (Nat.pow_le_pow_left (min_le_right ..) _).trans
    rw [← pow_mul,mul_left_comm (i+1) 2 r]
    exact (Nat.pow_le_pow_right hk' (by omega : 2*((i+1)*r) ≤ (4*J+73))).trans hn
  have hsQ : S ⊆ Icc 1 Q := fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp (hs hd)).1,
    le_min (hs' d hd) (mem_Icc.mp (hs hd)).2⟩
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hu' := completed hn' hQ (by positivity) hm hsQ (fun d h => (hb d h).2) hv'
  have hr' := scale_alg (by exact_mod_cast hk : (64:ℝ) ≤ K)
    (by positivity : (0:ℝ) ≤ N) (by positivity : (0:ℝ) < H) hl
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^(J+21)))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc


def slots (J : ℕ) := Icc 2048 (J+18)
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q < K^(J+19)) :
    Nat.log K q ∈ slots J := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
      Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hk (show q ≠ 0 from (lt_of_lt_of_le (by positivity) hl).ne')).mpr hu)⟩

theorem slice_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^128*height q) (hq : q ∈ sliceAt K S i) :
    q ∈ Icc 1 (K^(i+1)) ∧ K^i ≤ K^128*height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk q).le
  refine ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.pow_log_le_self _ hp.ne').trans (hs _ h).2,?_⟩
  exact (height_le hp hp (dvd_pow_self _ (by decide))).trans hh


theorem slots_card {K : ℕ} (hk : (J+19) ≤ K) : (slots J).card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multibig (hj : 1000000000 ≤ J) {K H N : ℕ} {S : Finset ℕ}
    (hk : (J+19) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hHN : H^4 ≤ N) (hp : 0 < H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q < K^(J+19)) (hg : ∀ q ∈ S, q ≤ K^128*height q) (hsH : ∀ q ∈ S, q ≤ H) :
    ∃ W : Finset ℕ, K^(J+20)*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hb (i : ℕ) (hi : i ∈ slots J) : K^(J+21)*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply sharp_rare (S:=sliceAt K S i) (by omega) hx hn hHN hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => hsH _ (mem_filter.mp h).1
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨(slots J).biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (slots_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ slots J) : |band H (sliceAt K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ slots J, band H (sliceAt K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K q)
      (fun q h => slot_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show ((slots J).card:ℝ) ≤ K by exact_mod_cast slots_card hk) (by positivity))
  apply le_of_eq
  field_simp



end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem lift_medium {n Y : ℕ} {S : Finset ℕ} (hn : 2*H^4 ≤ n) (hh : 0<H)
    (hy : 1 ≤ Y) (hk : Y ≤ K) (hr : R*Y ≤ H) (hs : S ⊆ Icc 1 R)
    (ht : |band H S n| ≤ 2*(H:ℝ)/K^4) : |Arc.part H n S| ≤ 6*(H:ℝ)/Y := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hy.trans hk
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hy₀ : 0 < Y := hy
  have h₁ := unweight hn hh hs
  have h₂ := mul_le_mul ht (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(R:ℝ)^2/H ≤ 2*(H:ℝ)/Y := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr' : (R:ℝ)*Y ≤ H := by exact_mod_cast hr
    have hr₁ : (R:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hy').trans hr'
    rw [show 2*(R:ℝ)^2*Y=2*R*(R*Y:ℝ) by ring]
    gcongr
  have h₄ : (2:ℝ)*H/(K:ℝ)^4 ≤ 2*(H:ℝ)/Y :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((show (Y:ℝ) ≤ K by exact_mod_cast hk).trans (le_self_pow₀ hk' (by decide)))
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc] at h₃ h₄ ⊢
  rw [mul_div_assoc] at h₃ h₄
  rw [mul_div_assoc] at h₁ h₂
  constructor <;> linarith

theorem medium {Y : ℕ} (hj : 1000000000 ≤ J) (hh' : H ≤ K^(J+19)) {S : Finset ℕ}
    (hk : (J+19) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N) (hn' : N ≤ K^(4*J+74))
    (hHN : H^4 ≤ N) (hr : Mesh.har R ≤ (K:ℝ)) (hR : R < H) (hy : 1 ≤ Y)
    (hy' : Y ≤ K) (hry : R*Y ≤ H) (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ R) :
    ∃ W : Finset ℕ, H*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(Y:ℝ) := by
  have hp : 0 < K := by omega
  have hS : S ⊆ Icc 1 R := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  have hA {q : ℕ} (h : q ∈ A) := hs q (mem_filter.mp h).1
  obtain ⟨W,hW,h₁⟩ := multibig (S:=A) hj hk hx hn hHN (by omega)
    (fun q h => ⟨(hA h).1, ((hA h).2.trans_lt hR).trans_le hh'⟩)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (hA h).2.trans hR.le)
  refine ⟨W,(Nat.mul_le_mul_right _ (hh'.trans (Nat.pow_le_pow_right hp
    (show J+19 ≤ J+20 by omega)))).trans hW,?_⟩
  intro n hN hw h
  have ht : B ⊆ Icc 1 R := (filter_subset ..).trans hS
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht (fun _ h => (mem_filter.mp h).2) hr hR.le hh')
  have he : band H A n + band H B n = band H S n :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  apply lift_medium h (by omega) hy hy' hry hS
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add (h₁ n hN hw) h₃).trans_eq (by ring))

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem meet_scaled {H L R z : ℝ} (hl : 1 ≤ L) (hh : 0 < H) (hr : 0 < R)
    (hc : H ≤ 2*R*L^128) (hz : z ≤ H*L+56*H^2*L^16/R) :
    z ≤ 113*H*L^144 := by
  have ht : H*L ≤ H*L^144 := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hh.le
  have ht' : 56*H^2*L^16/R ≤ 112*H*L^144 := by
    rw [div_le_iff₀ hr]
    apply le_trans (b:=56*H*L^16*(2*R*L^128))
    · rw [show 56*H^2*L^16=56*H*L^16*H by ring]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    exact le_of_eq (by ring)
  linarith

theorem outer_alg {H L N z t b : ℝ} (hl : 2 ≤ L) (hb : 0 ≤ b) (hb' : b+3 ≤ L)
    (hh : 0 < H) (hn : 0 ≤ N) (hz : z ≤ 113*H*L^144)
    (he : t*(H/L^128)^2 ≤ b^2*(64*(16*N)*(4*(b+3)*z))) :
    H*t ≤ N*L^422 := by
  have hl₀ : 0 < L := by linarith
  have hl₁ : b ≤ L := by linarith
  have hu : b^2*(64*(16*N)*(4*(b+3)*z)) ≤
      L^2*(64*(16*N)*(4*L*(113*H*L^144))) := by
    apply le_trans (b:=b^2*(64*(16*N)*(4*(b+3)*(113*H*L^144))))
    · gcongr
    gcongr
  have h : (64:ℝ)*16*4*113 ≤ L^19 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) hl 19)
    norm_num
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = t*(H/L^128)^2*L^256 := by field_simp
    _ ≤ L^2*(64*(16*N)*(4*L*(113*H*L^144)))*L^256 :=
      mul_le_mul_of_nonneg_right (he.trans hu) (by positivity)
    _ = N*L^403*H*(64*16*4*113) := by ring
    _ ≤ N*L^403*H*L^19 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem outer {L : ℕ} {S W : Finset ℕ} (hn : 0<N) (hh : 0<H) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ L) (hh' : 2*H^2 ≤ 2^b) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hr : 0 < R) (hc : H ≤ 2*R*L^128)
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, R ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/L^128 ≤ |Arc.part H n S|) :
    H*W.card ≤ N*L^422 := by
  have he : (W.card:ℝ)*((H:ℝ)/L^128)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have ha := meet_log hs hr hs' (by exact_mod_cast (show 1 ≤ L by omega) : (1:ℝ) ≤ L) hh
    ((Mesh.har_mono hh').trans ((Mesh.har_pow b).trans (by exact_mod_cast (show b+1 ≤ L by omega))))
  have hD : Mesh.har D ≤ (L:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ L by omega)))
  have h₁ := meet_scaled (show (1:ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))
    (by positivity : (0:ℝ) < H) (by positivity : (0:ℝ) < R) (by exact_mod_cast hc)
    (ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (H:ℝ))) _))
  have h₂ := he.trans hd₁
  push_cast at h₂
  have h := outer_alg (show (2:ℝ) ≤ L by exact_mod_cast (by omega : 2 ≤ L))
    (by positivity : (0:ℝ) ≤ b) (by exact_mod_cast hb) (by positivity)
    (by positivity : (0:ℝ) ≤ N) h₁ h₂
  exact_mod_cast h

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem initiate (hj' : 1000000000 ≤ J) (hb : 2000000*w ≤ b) (hu' : 2^b ≤ 32*H^4) (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : K^(J+18) ≤ H) :
    ∃ T : Finset ℕ, ∃ E ≤ (b+3)^120, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → 2^b ≤ 2*n → n < 2^b → smallCount n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((Moment.size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Plenty.thin_tail (j+12)
  have hel : 2^(120*(j+12)+1) ≤ (b+3)^120 := by
    rw [pow_succ',mul_comm 120,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 120 ≠ 0) 2)).trans
    rw [← mul_pow,pow_add]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨T,_,hel,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [← pow_mul,← pow_mul,← sq K,← pow_add]
    exact (Nat.pow_le_pow_right hp (show 2+4096*65260*2 ≤ J+18 by omega)).trans hh
  intro n D hn hd hl' hn' hf
  push_cast
  exact ht' n H D hn hsize hd (Loss.threshold hl hb hl' hn' hu' hf)

theorem tails {H L E s t : ℝ} (hl : 3 ≤ L) (hp : 0<H) (he : E ≤ L^120) (he' : 0 ≤ E)
    (hs : |s| ≤ 6*H/L^128) (ht : |t| ≤ H/L^128) : -H < 8*E*(s+t) := by
  have hl₀ : 0 < L := by linarith
  have h₁ : -(s+t) ≤ 7*H/L^128 := by
    rw [abs_le] at hs ht
    rw [mul_div_assoc] at hs ⊢
    linarith
  have h₂ : (56:ℝ)*L^120 < L^128 := by
    rw [show (128:ℕ)=8+120 from rfl,pow_add]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) hl 8)
    norm_num
  have hc : 8*L^120*(7*H/L^128) < H := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h₂ hp]
  have hh := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*E)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ 7*H/L^128)
  linarith

theorem cut {L : ℕ} (hl : 2 ≤ L) (hh : L^128 ≤ H) :
    0 < H/L^128 ∧ H/L^128 < H ∧ H/L^128*L^128 ≤ H ∧ H ≤ 2*(H/L^128)*L^128 := by
  have hp : 1 < L^128 := one_lt_pow₀ (by omega : 1<L) (by decide)
  refine ⟨Nat.div_pos hh (by omega),Nat.div_lt_self (by omega) hp,Nat.div_mul_le_self ..,?_⟩
  have h := Nat.div_add_mod H (L^128)
  rw [mul_comm] at h
  have hm := Nat.mod_lt H (by omega : 0<L^128)
  have hh' : L^128 ≤ H/L^128*L^128 := Nat.le_mul_of_pos_left _ (Nat.div_pos hh (by omega))
  rw [mul_assoc]
  omega

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}
theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : (J+19) ≤ K) (hx : ample J K)
    (hj : 1000000000 ≤ J) (hbw : 2000000*w ≤ b)
    (hh : K^(J+18) ≤ H) (hh' : H ≤ K^(J+19)) (h₁₄ : 4*H^4 ≤ N) (h₃₂ : N ≤ 32*H^4)
    (hn : K^(4*J+73) ≤ N) (hNe : N = 2^b)
    (hshort : N ≤ K^(4*J+74)) (hb : (b+3)^128 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ smallCount n) : H*F.card ≤ N*(b+3)^423 := by
  have hn' := hNe.le
  obtain ⟨T,E,he,ht,hT⟩ := initiate hj hbw (hNe ▸ h₃₂) hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := lt_of_lt_of_le (pow_pos hp _) hh
  have hn₀ : 0 < N := lt_of_lt_of_le (pow_pos hp _) hn
  let B := b+3
  have hB : 3 ≤ B := by unfold B; omega
  have hbk : B ≤ K := (Nat.le_self_pow (by decide : 128≠0) B).trans hb
  have hkh : K ≤ H := (Nat.le_self_pow (by omega : J+18 ≠ 0) K).trans hh
  let R := H/B^128
  obtain ⟨hr,hr',hr₁,hr₂⟩ := cut (by omega : 2 ≤ B) (hb.trans hkh)
  have hh₂ : 2*H^2 ≤ 2^b := by
    have hs : H^2 ≤ H^4 := Nat.pow_le_pow_right hp' (by decide)
    omega
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ R := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, R ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har R ≤ (K:ℝ) := by
    have hu : R ≤ 2^b := by have := Nat.le_self_pow (by decide : 2≠0) H; omega
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by unfold B at hbk; omega)))
  obtain ⟨W,hW,h₁⟩ := medium hj hh' hk hx hn hshort (by omega) hR hr'
    (Nat.one_le_pow 128 B (by omega)) hb hr₁ hS
  let V := {n ∈ range N | (H:ℝ)/(B:ℝ)^128 ≤ |Arc.part H n L|}
  have hv : H*V.card ≤ N*B^422 := outer hn₀ hp' hn' (le_refl B) hh₂ hd hd'
    hr hr₂ hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have join : ∀ n ∈ F, n ∉ W → n ∉ V → False := by
    intro n hf' hnW hnV
    obtain ⟨hn₁,hn₂⟩ := hf n hf'
    have h : 2*H^4 ≤ n := by have := hl n hf';omega
    have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
    push_cast at h₂
    have h₃ : |Arc.part H n L| ≤ (H:ℝ)/(B:ℝ)^128 :=
      le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
    have h₄ := tails (by exact_mod_cast hB : (3:ℝ) ≤ B) (Nat.cast_pos.mpr hp')
      (by exact_mod_cast he : (E:ℝ) ≤ (B:ℝ)^120) (Nat.cast_nonneg E) h₂ h₃
    have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
      sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
    rw [h₅] at h₄
    have hd₁ : (8*n).sqrt ≤ D := by
      have hh' := Nat.sqrt_le (8*n)
      by_contra! hlt
      have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      rw [sq (8*n).sqrt] at hlt'
      omega
    exact h₄.not_ge (hT n D (by omega) hd₁ (by have := hl n hf'; omega) (by omega) hn₂)
  have hu : F ⊆ W ∪ V := by
    intro n h
    rw [mem_union]
    by_contra! he
    exact join n h he.1 he.2
  have hcard := (card_le_card hu).trans (card_union_le ..)
  have htop : N ≤ N*B^422 := Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < B) _)
  apply (Nat.mul_le_mul_left H hcard).trans
  rw [mul_add]
  apply (add_le_add (hW.trans htop) hv).trans
  change N*B^422 + N*B^422 ≤ N*B^423
  rw [← mul_two,pow_succ B 422,← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}
theorem dyadic {F : Finset ℕ} {w b T : ℕ} (hj : 1000000000 ≤ J) (ht : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T)
    (hw : (4*J+73) ≤ w) (htb : (b+3)^128 ≤ 2^w) (ht' : T ≤ w)
    (hb : (4*J+73)*w ≤ b) (hb' : b < (4*J+73)*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ smallCount n) :
    F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  let H := 2^((b-2)/4)
  obtain ⟨h₀,_⟩ := Loss.shell_size hw hb'
  have hbw := (Nat.mul_le_mul_right w (show 2000000 ≤ 4*J+73 by omega)).trans hb
  have hh : K^(J+18) ≤ H := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : 4*(w*(J+18))+w ≤ b := by nlinarith
      omega)
  have hh' : H ≤ K^(J+19) := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : b ≤ 4*(w*(J+19)) := by nlinarith
      omega)
  have h₁₄ : 4*H^4 ≤ N := by
    change 2^2*(2^((b-2)/4))^4 ≤ 2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃₂ : N ≤ 32*H^4 := by
    change 2^b ≤ 2^5*(2^((b-2)/4))^4
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : (J+19) ≤ K := by unfold K; exact le_trans (by omega : J+19 ≤ w) Nat.lt_two_pow_self.le
  have ht'' : ample J K := Loss.ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^(4*J+73) ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^(4*J+74) := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) h₀
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := count_shell (by omega) (show K=2^w from rfl) hk ht'' hj hbw hh hh' h₁₄ h₃₂ h₁ rfl
    hN htb h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by unfold H; positivity : 0<H^4)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h 4).trans
  rw [mul_pow, pow_succ' N 3]
  have hl' := Nat.mul_le_mul_right (N^3*((b+3)^423)^4) h₃₂
  rw [mul_assoc N, mul_assoc 32 (N^3), ← mul_assoc (H^4), mul_comm (H^4) 32]
  exact hl'

theorem for_shells (J : ℕ) (hj : 1000000000 ≤ J) :
    ∃ B : ℕ, ∀ b ≥ B, ∀ F : Finset ℕ,
      (∀ n ∈ F, 2^b ≤ 2*n) → (∀ n ∈ F, n < 2^b ∧ smallCount n) →
      F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 256 (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let T := Mesh.tax ((4*J+74+1+1)*(J+19)+1)
  let L := 4*J+73
  refine ⟨L*(L+10+T+C),?_⟩
  intro b hb F hl hf
  let w := b/L
  have hL : 0 < L := by unfold L; omega
  have hw : L+10+T+C ≤ w := (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])
  have h₁ : L*w ≤ b := Nat.mul_div_le b L
  have h₂ : b < L*(w+1) := Nat.lt_mul_div_succ _ hL
  have hv : w^256 ≤ 2^w := by
    have h := hC w (by omega)
    change (w:ℝ)^256/2^w<1 at h
    rw [div_lt_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h.le
  apply dyadic (J:=J) (w:=w) (T:=T) hj le_rfl (show L ≤ w by omega) _ (by omega) h₁ h₂ hl hf
  have hs : b+3 ≤ w^2 := by
    have := Nat.mul_le_mul_right (w+1) (show L+10 ≤ w by omega)
    nlinarith
  exact (Nat.pow_le_pow_left hs 128).trans (by rwa [← pow_mul])

end
end A262954.LogBound

namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

variable {X U B A : ℕ}

theorem uniform_shell {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ smallCount n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hU : ∀ n ≥ U, ¬smallCount n → GoalAt n) (hX : (2^(A+U+2))^4 ≤ X)
    (hB : 2^B ≤ 2*X) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ (smallCount n ∨ ¬GoalAt n)) :
    F.card^4 ≤ 256*X^3*((B+3)^423)^4 := by
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  by_cases hh : A+U+2 ≤ b
  · have hv (n) (hn : n ∈ F) : n < 2^b ∧ smallCount n := by
      refine ⟨(hf n hn).1,?_⟩
      rcases (hf n hn).2 with h|h
      · exact h
      have hu : 2*U ≤ 2^b := by
        apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=U)).le).trans
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Classical.byContradiction fun he => h (hU n (by have := hl n hn;omega) he)
    apply (hsm b (by omega) F hl hv).trans
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) _) _)
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hB
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hx 3)).trans
    rw [mul_pow,← mul_assoc]; exact le_rfl
  have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
  have hs : F.card ≤ 2^(A+U+2) := ((card_le_card he).trans_eq (card_range _)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply ((Nat.pow_le_pow_left hs 4).trans hX).trans
  exact ((Nat.le_self_pow (by decide : 3≠0) X).trans (Nat.le_mul_of_pos_left _ (by decide))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem all {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ smallCount n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hU : ∀ n ≥ U, ¬smallCount n → GoalAt n) (hX : (2^(A+U+2))^4 ≤ X)
    (hF : ∀ n ∈ F, 0<n ∧ n ≤ X ∧ (smallCount n ∨ ¬GoalAt n)) :
    F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  let B := Nat.log 2 X+1
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  have hB : 2^B ≤ 2*X := by
    unfold B;rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')
  let P := fun i => {n ∈ F | Nat.log 2 n=i}
  obtain ⟨i,hi,hh⟩ := exists_max_image (range B) (fun i => (P i).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hs := sum_le_sum hh
  unfold P at hs
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hF n hn).2.1))),
    sum_const,card_range,smul_eq_mul] at hs
  have he : (P i).card^4 ≤ 256*X^3*((B+3)^423)^4 := by
    apply uniform_shell hsm hU hX hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (hF n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(hF n hn).2.2⟩
  apply (Nat.pow_le_pow_left hs 4).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right B 3) 4) he).trans
  rw [mul_left_comm,← mul_pow,← pow_succ']
  
theorem bound :
    ∃ N, ∀ X ≥ N, ∀ F : Finset ℕ, (∀ n ∈ F, 0<n ∧ n ≤ X ∧ (smallCount n ∨ ¬GoalAt n)) →
      F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  obtain ⟨U,hU⟩ := Spectrum.eventual
  obtain ⟨A,hA⟩ := for_shells 1000000000 (by decide)
  refine ⟨(2^(A+U+2))^4,fun X hX F hF => all hA ?_ hX hF⟩
  intro n hn
  obtain ⟨hb,hl⟩ := hU n hn
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · exact fun _ => ⟨fun h => False.elim (by omega),fun h => by
      exfalso
      have := Twist.atX_sum 0
      simp [Twist.indices] at this
      omega⟩
  exact Remaining.of_many hn' hb hl

end
end A262954.LogBound

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v : ℕ}

def plain (c v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → ¬ valid c p

theorem plain_sq (hv : v%2=1) (h : plain c v) : sigma c (v^2)=1 := by
  rw [sigma_formula (modtwo hv _)]
  apply prod_eq_one
  intro p hp
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have : ¬valid c p := h p hr (hr.dvd_of_dvd_pow hd)
  simp [s, this, pairWeight, Nat.factorization_pow, Finsupp.smul_apply]

theorem plain_of_pos (hm : m%2=1) (h : plain c m) (hs : sigma c m ≠ 0) :
    ∃ v, m=v^2 ∧ plain c v := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · exact ⟨1,by rw [h₁,one_pow],fun p hp hd => (hp.not_dvd_one hd).elim⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
    have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    have ht : ¬ valid c p := h p hp hd
    rw [hh] at hs
    have hj : m.factorization p % 2=0 := by
      by_contra hz
      simp [s,ht,pairWeight,hz] at hs
    obtain ⟨w,hw,_⟩ := ih _ (shorter hp hd hn) hc
      (fun q hq hdq => h q hq (hdq.trans (Nat.ordCompl_dvd m p))) (right_ne_zero_of_mul hs)
    have he : m=(p^(m.factorization p/2)*w)^2 := by
      rw [mul_pow, ← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega,
        ← hw, Nat.ordProj_mul_ordCompl_eq_self]
    exact ⟨_,he,fun q hq hdq => h q hq (he ▸ dvd_pow hdq (by decide : 2 ≠ 0))⟩

theorem peel_pos (hm : m%2=1) (hs : 1 < sigma c m) :
    ∃ p j r : ℕ, p.Prime ∧ valid c p ∧ 0 < j ∧ ¬p ∣ r ∧ m=p^j*r ∧
      sigma c m = (j+1:ℤ) * sigma c r := by
  have h : ¬plain c m := by
    intro ht
    obtain ⟨v,rfl,hv⟩ := plain_of_pos hm ht (by omega)
    rw [plain_sq (odd_dvd hm (dvd_pow_self _ (by decide : 2 ≠ 0))) hv] at hs
    omega
  unfold plain at h
  push Not at h
  obtain ⟨p,hp,hd,hv⟩ := h
  have hn : m ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
  have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos hv] at hh
  exact ⟨p,_,_,hp,hv,Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto),
    Nat.not_dvd_ordCompl hp hn,(Nat.ordProj_mul_ordCompl_eq_self m p).symm,hh⟩

theorem plain_of_one (hm : m%2=1) (hs : sigma c m=1) : ∃ v, m=v^2 ∧ plain c v := by
  apply plain_of_pos hm _ (by omega)
  intro p hp hd hv
  have hn : m ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
  have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos hv,hs] at hh
  have hj : 0 < m.factorization p := Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto)
  have : (1:ℤ) < m.factorization p + 1 := by omega
  exact (not_lt.mpr (Int.le_of_dvd (by decide : (0:ℤ)<1) ⟨_,hh⟩)) this
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v q r j : ℕ}

theorem two_shape (hm : m%2=1) (hs : sigma c m=2) :
    ∃ p v : ℕ, p.Prime ∧ valid c p ∧ plain c v ∧ m=p*v^2 := by
  obtain ⟨p,j,r,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma c m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<2 by decide) (show (j+1:ℤ) ∣ 2 from ⟨_,he⟩)
  have : j=1 := by omega
  subst j
  norm_num at he
  obtain ⟨v,rfl,hh⟩ := plain_of_one (odd_dvd hm (dvd_mul_left ..)) (show sigma c r = 1 by omega)
  exact ⟨p,v,hp,hv,hh,by rw [pow_one]⟩

theorem monomial (hp : p.Prime) (hv : valid c p) (ht : v%2=1) (hh : plain c v)
    (j : ℕ) : sigma c (p^j*v^2) = j+1 := by
  have ho : p%2=1 := by unfold valid at hv; split at hv <;> omega
  rw [sigma_powers hp ho (fun hd => hh _ hp (hp.dvd_of_dvd_pow hd) hv) (modtwo ht _),
    s,if_pos hv,plain_sq ht hh,mul_one]

theorem mixed_value (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : valid c p) (hw : valid c q) (ht : v%2=1) (hh : plain c v)
    (j : ℕ) : sigma c (p^j*q*v^2) = (j+1:ℤ)*2 := by
  have ho : p%2=1 := by unfold valid at hv; split at hv <;> omega
  have hr : q%2=1 := by unfold valid at hw; split at hw <;> omega
  have hd : ¬p ∣ q*v^2 := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    exact hh _ hp (hp.dvd_of_dvd_pow h) hv
  have he := monomial hq hw ht hh 1
  norm_num at he
  rw [mul_assoc,sigma_powers hp ho hd (by rw [Nat.mul_mod,hr,modtwo ht]),
    s,if_pos hv,he]

theorem four_shape (hm : m%2=1) (hs : sigma c m=4) :
    (∃ p v : ℕ, p.Prime ∧ valid c p ∧ plain c v ∧ m=p^3*v^2) ∨
    (∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ valid c p ∧ valid c q ∧
      plain c v ∧ m=p*q*v^2) := by
  obtain ⟨p,j,r,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma c m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<4 by decide) (show (j+1:ℤ) ∣ 4 from ⟨_,he⟩)
  have : j≤3 := by omega
  have hr := odd_dvd hm (dvd_mul_left ..)
  interval_cases j <;> norm_num at he
  · obtain ⟨q,v,hq,hw,hh,rfl⟩ := two_shape hr (show sigma c r=2 by omega)
    exact .inr ⟨p,q,v,hp,hq,fun h => hd (h ▸ dvd_mul_right ..),hv,hw,hh,by rw [pow_one,mul_assoc]⟩
  · omega
  · obtain ⟨v,rfl,hh⟩ := plain_of_one hr (show sigma c r=1 by omega)
    exact .inl ⟨p,v,hp,hv,hh,rfl⟩

def allSplit (c m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → valid c p

theorem no_plain (hm : allSplit c m) (hd : v ∣ m) (hh : plain c v) : v=1 := by
  by_contra h
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd h
  exact hh q hq hdq (hm q hq (hdq.trans hd))

theorem prime_two (hm : m%2=1) (ha : allSplit c m) (hs : sigma c m=2) : m.Prime := by
  obtain ⟨p,v,hp,_,hh,rfl⟩ := two_shape hm hs
  have := no_plain ha ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) hh
  simpa [this] using hp

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v q r j : ℕ}

theorem zero_witness (hm : m%2=1) (hs : sigma c m=0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬valid c p ∧ m.factorization p % 2=1 := by
  rw [sigma_formula hm, euler,prod_eq_zero_iff] at hs
  obtain ⟨p,hp,he⟩ := hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p,hp,hd,?_⟩
  unfold s pairWeight at he
  split_ifs at he <;> simp_all <;> omega

theorem split_times_sq (hk : allSplit c k) (hm : (k*v^2)%2=1) :
    sigma c (k*v^2) ≠ 0 := by
  intro h
  obtain ⟨p,hp,hd,hn,he⟩ := zero_witness hm h
  have hkd : ¬p ∣ k := fun e => hn (hk p hp e)
  have hn' : k*v^2 ≠ 0 := by omega
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hkd,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
  omega

theorem split_nonzero (hm : m%2=1) (ha : allSplit c m) : sigma c m ≠ 0 := by
  intro h
  obtain ⟨p,hp,hd,hn,_⟩ := zero_witness hm h
  exact hn (ha p hp hd)

theorem zero_odd (hp : p.Prime) (hn : ¬valid c p) (ho : p%2=1)
    (hm : m%2=1) (hd : ¬p ∣ m) (hj : j%2=1) : sigma c (p^j*m)=0 := by
  rw [sigma_powers hp ho hd hm]
  simp [s,hn,pairWeight,hj]

theorem two_mod (hm : (p*v^2)%8=1) : p%8=1 ∧ v%2=1 := by
  have ho := odd_dvd (show (p*v^2)%2=1 by omega)
    ((dvd_pow_self v (by decide : 2 ≠ 0)).trans (dvd_mul_left ..))
  rw [Nat.mul_mod,sqmod ho,mul_one,Nat.mod_mod] at hm
  exact ⟨hm,ho⟩

theorem four_mod (hm : (p*q*v^2)%8=1) : p%8=q%8 ∧ v%2=1 := by
  obtain ⟨h,hv⟩ := two_mod hm
  have hp := odd_dvd (show (p*q)%2=1 by omega) (dvd_mul_right ..)
  have hd : (p*(p*q))%8=p%8 := by rw [Nat.mul_mod p (p*q),h,mul_one,Nat.mod_mod]
  rw [← mul_assoc, ← sq, Nat.mul_mod,sqmod hp,one_mul,Nat.mod_mod] at hd
  exact ⟨hd.symm,hv⟩

theorem primepow_split (hp : p.Prime) (hv : valid c p) (j : ℕ) :
    allSplit c (p^j) := by
  intro q hq hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

theorem pair_split (hp : p.Prime) (hq : q.Prime) (hv : valid c p) (hw : valid c q) :
    allSplit c (p*q) := by
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h|h
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp h]

theorem four_zero (hm : m%8=1) (hs : sigma c m=4) (hz : sigma k m=0) :
    ∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=(if c=1 then 5 else 3) ∧
      q%8=(if c=1 then 5 else 3) ∧ plain c v ∧ m=p*q*v^2 := by
  have ho : m%2=1 := by omega
  rcases four_shape ho hs with ⟨p,v,hp,hv,_,rfl⟩|⟨p,q,v,hp,hq,hn,hv,hw,ht,rfl⟩
  · have h := (two_mod hm).1
    rw [show p^3=p^2*p by ring,Nat.mul_mod,sqmod (by unfold valid at hv; split at hv <;> omega),
      one_mul,Nat.mod_mod] at h
    exact (split_times_sq (primepow_split hp (show valid k p from .inl h) _) ho hz).elim
  · have h := (four_mod hm).1
    rcases hv with h₁|h₁
    · exact (split_times_sq (pair_split hp hq (.inl h₁) (.inl (h.symm.trans h₁))) ho hz).elim
    · exact ⟨p,q,v,hp,hq,hn,h₁,h.symm.trans h₁,ht,rfl⟩
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c v q : ℕ}
open SquareSlice

theorem seven_plain (hv : sevens v) (c : ℕ) : plain c v := by
  intro p hp hd
  have := hv p hp hd
  unfold valid
  split <;> omega

theorem square_sevens (hv : v%2=1) (h : plain 2 v) (hs : sigma 1 (v^2)=1) :
    sevens v := by
  obtain ⟨w,hw,hh⟩ := plain_of_one (modtwo hv _) hs
  have : v=w := Nat.pow_left_injective (by decide : 2 ≠ 0) hw
  subst w
  intro p hp hd
  have := h p hp hd
  have := hh p hp hd
  simp only [valid, if_true, show ¬(2:ℕ)=1 by decide,if_false] at *
  have := odd_dvd hv hd
  omega

theorem seven_delta (hv : sevens v) (ho : v%2=1) (hm : m%8=1) :
    delta (m*v^2)=delta m := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases he : v=1
    · simp [he]
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    have h7 := hv q hq hd
    obtain ⟨r,rfl⟩ := hd
    have hr : r%2=1 := odd_dvd ho (dvd_mul_left ..)
    have hl : r<q*r := by nlinarith [hq.two_le, show 0<r by omega]
    have hh : (m*(q*r)^2)%8=1 := by rw [Nat.mul_mod,hm,sqmod ho]
    rw [show m*(q*r)^2=q*(q*(m*r^2)) by ring] at hh ⊢
    rw [other_rec hq (by omega) hh,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hq.pos,
      usign,if_neg (by omega),one_mul]
    exact ih r hl (fun p hp hd => hv p hp (hd.trans (dvd_mul_left ..))) hr

theorem delta_prime (hp : p.Prime) (h : p%8=1) : delta p=2*eps p := by
  simpa [hp.not_dvd_one, delta_one] using one_rec hp h (m:=1) rfl

theorem two_other (hm : m%8=1) (hs : sigma 2 m=2) (ht : sigma 1 m ≤ 2) :
    ∃ p v : ℕ, p.Prime ∧ p%8=1 ∧ sevens v ∧ m=p*v^2 ∧ sigma 1 m=2 ∧ delta m=2*eps p := by
  obtain ⟨p,v,hp,_,hv,rfl⟩ := two_shape (by omega : m%2=1) hs
  obtain ⟨h₁,ho⟩ := two_mod hm
  have hd : ¬p ∣ v^2 := fun h => hv p hp (hp.dvd_of_dvd_pow h) (.inl h₁)
  have he := sigma_powers hp (by omega) hd (modtwo ho _) 1 1
  norm_num [s,valid,h₁] at he
  have hn := sigma_nonneg (.inl rfl) (modtwo ho 2)
  have hh : sigma 1 (v^2) ≠ 0 := by
    simpa using split_times_sq (c:=1) (k:=1) (v:=v)
      (fun p hp h => (hp.not_dvd_one h).elim) (by rw [one_mul,modtwo ho])
  have hv' := square_sevens ho hv (by omega)
  exact ⟨p,v,hp,h₁,hv',rfl,by omega,(seven_delta hv' ho h₁).trans (delta_prime hp h₁)⟩

theorem pair_values (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (h₁ : valid c p)
    (h₂ : valid c q) (hv : v%2=1) (ht : plain c v) {k : ℕ} (h₃ : ¬valid k p) :
    sigma c (p*q*v^2)=4 ∧ sigma k (p*q*v^2)=0 := by
  constructor
  · simpa using mixed_value hp hq hne h₁ h₂ hv ht 1
  · have hpo : p%2=1 := by unfold valid at h₁; split at h₁ <;> omega
    have hqo : q%2=1 := by unfold valid at h₂; split at h₂ <;> omega
    have hd : ¬p ∣ q*v^2 := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      exact ht _ hp (hp.dvd_of_dvd_pow h) h₁
    rw [mul_assoc]
    simpa using zero_odd hp h₃ hpo (show (q*v^2)%2=1 by rw [Nat.mul_mod,hqo,modtwo hv]) hd
      (by decide : 1%2=1)

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c v q : ℕ}
open SquareSlice

def ordinary (m : ℕ) :=
  (∃ p v : ℕ, p.Prime ∧ p%8=1 ∧ eps p = -1 ∧ sevens v ∧ m=p*v^2) ∨
  (∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=5 ∧ q%8=5 ∧
     plain 1 v ∧ m=p*q*v^2)

theorem mass_eq (hm : m%8=1) : mass m = sigma 1 m + 2*sigma 2 m + delta m := by
  have ho : m%2=1 := by omega
  rw [mass,← sigma_formula ho,← sigma_formula ho,← delta_formula hm]

theorem bounds (hm : m%8=1) :
    0 ≤ sigma 2 m ∧ 2*sigma 2 m ≤ mass m ∧ |delta m| ≤ sigma 2 m := by
  refine ⟨sigma_nonneg (.inr rfl) (by omega),?_,oriented_sharp hm⟩
  rw [mass_eq hm,delta]
  omega

theorem unsq (hn : ¬∃ v : ℕ, m=v^2) (hm : m%2=1) (c : ℕ) : sigma c m ≠ 1 := by
  intro h
  obtain ⟨v,hv,_⟩ := plain_of_one hm h
  exact hn ⟨v,hv⟩

theorem simple_iff (hm : m%8=1) (hn : ¬∃ v : ℕ, m=v^2) :
    mass m=4 ↔ ordinary m := by
  have ho : m%2=1 := by omega
  obtain ⟨h₁,h₂,h₃⟩ := bounds hm
  rw [abs_le] at h₃
  have he := mass_eq hm
  constructor
  · intro h
    have := unsq hn ho 2
    by_cases hz : sigma 2 m = 0
    · right
      exact four_zero hm (show sigma 1 m=4 by omega) hz
    obtain ⟨p,v,hp,hv,ht,rfl,h₄,h₅⟩ := two_other hm (by omega) (by omega)
    exact .inl ⟨p,v,hp,hv,by omega,ht,rfl⟩
  · rintro (⟨p,v,hp,hv,heps,ht,rfl⟩|⟨p,q,v,hp,hq,hne,hp5,hq5,ht,rfl⟩)
    · have hv' := (two_mod hm).2
      have h (c : ℕ) : sigma c (p*v^2)=2 := by
        simpa using monomial hp (.inl hv) hv' (seven_plain ht c) 1
      rw [he,h,h,seven_delta ht hv' hv,delta_prime hp hv,heps]
      norm_num
    · obtain ⟨hu,hw⟩ := pair_values (c:=1) hp hq hne (.inr hp5) (.inr hq5) (four_mod hm).2 ht
        (show ¬valid 2 p by simp [valid,hp5])
      omega

def squareEdge (m : ℕ) := m.Prime ∨
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=3 ∧ q%8=3 ∧ m=p*q

theorem sigma_at_prime (hp : p.Prime) (h1 : p%8=1) (c : ℕ) : sigma c p=2 := by
  simp [sigma_prime hp,chi,valid,h1]

theorem square_iff (t : ℕ) (hn : ¬∃ v : ℕ, 8*t^2+1=v^2) :
    mass (8*t^2+1)=8 ↔ squareEdge (8*t^2+1) := by
  suffices ∀ m : ℕ, m=8*t^2+1 → (mass m=8 ↔ squareEdge m) from this _ rfl
  intro m he
  rw [← he] at hn
  have hm : m%8=1 := by omega
  have ho : m%2=1 := by omega
  have ha : allSplit 2 m := by rw [he]; exact split_of_square
  have hu := split_nonzero ho ha
  have hv := unsq hn ho 2
  have hw := unsq hn ho 1
  have hx := sigma_nonneg (.inl rfl) ho
  have hy := sigma_nonneg (.inr rfl) ho
  have hs := oriented_full t
  rw [← he] at hs
  rw [mass_eq hm,delta]
  constructor
  · intro h
    by_cases hz : sigma 1 m=0
    · obtain ⟨p,q,v,hp,hq,hne,h₁,h₂,ht,rfl⟩ := four_zero hm (show sigma 2 m=4 by omega) hz
      have : v=1 := no_plain ha ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      exact .inr ⟨p,q,hp,hq,hne,h₁,h₂,by simp [this]⟩
    exact .inl (prime_two ho ha (by omega))
  · rintro (hp|⟨p,q,hp,hq,hne,h₁,h₂,rfl⟩)
    · rw [sigma_at_prime hp hm] at hs
      rw [sigma_at_prime hp hm,sigma_at_prime hp hm]
      omega
    · have hh := pair_values (c:=2) hp hq hne (.inr h₁) (.inr h₂) (v:=1) rfl
        (show plain 2 1 from fun p hp hd => (hp.not_dvd_one hd).elim)
        (show ¬valid 1 p by simp [valid,h₁])
      simp only [one_pow,mul_one] at hh
      omega
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {v q r : ℕ}

theorem card_one (hm : m%2=1) (hs : sigma 1 m=1) (ha : allSplit 1 m) : m=1 := by
  obtain ⟨v,rfl,h⟩ := plain_of_one hm hs
  have := no_plain ha (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  simp [this]

theorem eight_shape (hm : m%2=1) (hs : sigma 1 m=8) (ha : allSplit 1 m) :
    (∃ p : ℕ, p.Prime ∧ valid 1 p ∧ m=p^7) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ valid 1 p ∧ valid 1 q ∧ m=p^3*q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      valid 1 p ∧ valid 1 q ∧ valid 1 r ∧ m=p*q*r) := by
  obtain ⟨p,j,k,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma 1 m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<8 by decide) (show (j+1:ℤ) ∣ 8 from ⟨_,he⟩)
  have : j≤7 := by omega
  have hk : allSplit 1 k := fun q hq hd => ha q hq (hd.trans (dvd_mul_left ..))
  have ho := odd_dvd hm (dvd_mul_left ..)
  interval_cases j <;> norm_num at he <;> try omega
  · rcases four_shape ho (show sigma 1 k=4 by omega) with
      ⟨q,v,hq,hw,ht,rfl⟩|⟨q,r,v,hq,hr,hne,hw,hu,ht,rfl⟩
    · have := no_plain hk ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      have hd' : q ≠ p := by
        rintro rfl
        exact hd ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (dvd_mul_right ..))
      exact .inr (.inl ⟨q,p,hq,hp,hd',hw,hv,by simp [this,mul_comm]⟩)
    · have := no_plain hk ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      have hd' : p ≠ q := by rintro rfl; exact hd ((dvd_mul_right ..).trans (dvd_mul_right ..))
      have hd'' : p ≠ r := by rintro rfl; exact hd ((dvd_mul_left ..).trans (dvd_mul_right ..))
      exact .inr (.inr ⟨p,q,r,hp,hq,hr,hd',hd'',hne,hv,hw,hu,by simp [this,mul_assoc]⟩)
  · have hq := prime_two ho hk (by omega)
    exact .inr (.inl ⟨p,k,hp,hq,fun h => hd (dvd_of_eq h),hv,hk k hq (dvd_refl _),rfl⟩)
  · exact .inl ⟨p,hp,hv,by rw [card_one ho (by omega) hk,mul_one]⟩

def eightComposite (m : ℕ) :=
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=5 ∧ q%8=5 ∧ m=p^3*q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p%8=1 ∧ q%8=5 ∧ r%8=5 ∧ m=p*q*r)

theorem eight_zero (hm : m%8=1) (hs : sigma 1 m=8) (ha : allSplit 1 m)
    (hz : sigma 2 m=0) : eightComposite m := by
  have ho : m%2=1 := by omega
  obtain ⟨u,hu,hd,hb,_⟩ := zero_witness ho hz
  have hf := ha u hu hd
  simp [valid] at hf hb
  have hu5 : u%8=5 := by omega
  rcases eight_shape ho hs ha with
    ⟨p,hp,hv,rfl⟩ | ⟨p,q,hp,hq,hne,hv,hw,rfl⟩ | ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
  · have := (Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow hd)
    subst u
    rw [Nat.pow_mod,hu5] at hm
    contradiction
  · rw [Nat.mul_mod,Nat.pow_mod] at hm
    simp [valid] at hv hw
    left
    refine ⟨p,q,hp,hq,hne,?_⟩
    have hu' : u=p ∨ u=q := (hu.dvd_mul.mp hd).imp
      (fun h => (Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow h))
      (Nat.prime_dvd_prime_iff_eq hu hq).mp
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> rw [hv,hw] at hm <;> try contradiction
    · grind
    · exact ⟨hv,hw,rfl⟩
  · rw [Nat.mul_mod,Nat.mul_mod p q] at hm
    have hu' : (u=p ∨ u=q) ∨ u=r := by
      rw [hu.dvd_mul,hu.dvd_mul,Nat.prime_dvd_prime_iff_eq hu hp,
        Nat.prime_dvd_prime_iff_eq hu hq,Nat.prime_dvd_prime_iff_eq hu hr] at hd
      exact hd
    right
    simp [valid] at hv hw ht
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> rcases ht with ht|ht <;>
      rw [hv,hw,ht] at hm <;> try contradiction
    · grind
    · exact ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
    · exact ⟨q,p,r,hq,hp,hr,h₁.symm,h₃,h₂,hw,hv,ht,by ring⟩
    · exact ⟨r,p,q,hr,hp,hq,h₂.symm,h₃.symm,h₁,ht,hv,hw,by ring⟩
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {t q v : ℕ}

theorem eight_point (he : m=8*(8*t^2)+1) : ((1,8*t) : Pt) ∈ oriented m := by
  constructor
  · change (1:ℤ)^2+↑(1:ℕ)*(8*t)^2 = m
    rw [he]; push_cast; ring
  · exact dvd_mul_right ..

theorem oriented_pos (he : m=8*(8*t^2)+1) : 0 < (oriented m).ncard :=
  (Set.ncard_pos ((reps_fin (by decide : 0<1) m).subset fun _ hz => hz.1)).mpr
    ⟨_,eight_point he⟩

theorem scale_less (hq : q.Prime) (he : p*q^2=8*(8*t^2)+1) :
    (oriented p).ncard < (oriented (p*q^2)).ncard := by
  rw [← Set.ncard_image_of_injective _ (scale_inj hq.pos)]
  refine Set.ncard_lt_ncard ?_ ((reps_fin (by decide : 0<1) _).subset fun _ hz => hz.1)
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,dvd_mul_of_dvd_right hz.2 _⟩
    change ((q:ℤ)*z.1)^2 + ↑(1:ℕ)*((q:ℤ)*z.2)^2 = ↑(p*q^2)
    have hu : z.1^2 + ↑(1:ℕ)*z.2^2 = (p:ℤ) := hz.1
    push_cast at hu ⊢
    linear_combination (q:ℤ)^2*hu
  · intro h
    obtain ⟨z,_,hz⟩ := h (eight_point he)
    have hh : (q:ℤ)*z.1=1 := (Prod.mk.inj hz).1
    exact hq.not_dvd_one (Int.natCast_dvd.mp (show (q:ℤ) ∣ (1:ℤ) from ⟨_,hh.symm⟩))

theorem no_odd (hm : m%2=1) (hs : sigma 2 m=3) : ∃ v : ℕ, m=v^2 := by
  obtain ⟨p,j,k,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma 2 m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<3 by decide) (show (j+1:ℤ) ∣ 3 from ⟨_,he⟩)
  have : j≤2 := by omega
  interval_cases j <;> norm_num at he
  · omega
  · obtain ⟨v,rfl,_⟩ := plain_of_one (odd_dvd hm (dvd_mul_left ..)) (show sigma 2 k=1 by omega)
    exact ⟨p*v,(mul_pow ..).symm⟩

theorem no_double (hp : p.Prime) (hp1 : p%8=1) (hq : q.Prime) (hq5 : q%8=5)
    (he : p*q^2=8*(8*t^2)+1) (hs : mass (p*q^2)=8)
    (h₂ : sigma 2 (p*q^2)=2) : False := by
  have hm : (p*q^2)%8=1 := by omega
  have hne : p ≠ q := by rintro rfl; omega
  have hd : ¬q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; exact hne.symm
  have h₁ := sigma_powers hq (by omega) hd (show p%2=1 by omega) 1 2
  rw [mul_comm (q^2),sigma_at_prime hp hp1] at h₁
  norm_num [s,valid,hq5] at h₁
  have hδ := (delta_powers hq (by omega) hd 2 (by rwa [mul_comm])).1
  rw [mul_comm (q^2)] at hδ
  norm_num [d,hq5,pairWeight,usign] at hδ
  have h := scale_less hq he
  have hh := sigma_at_prime hp hp1 1
  rw [mass_eq hm] at hs
  unfold delta at hδ hs
  omega

end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {t q v : ℕ}

theorem small_sq (hv : v%2=1) (ha : allSplit 1 (v^2)) (hs : sigma 1 (v^2) ≤ 3)
    (h : v≠1) : v.Prime := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  have hd' : q ∣ v^2 := dvd_pow hd (by decide)
  have hm := modtwo hv 2
  have hn : v^2 ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd (v^2) q)
  have hh := sigma_powers hq (odd_dvd hv hd) (Nat.not_dvd_ordCompl hq hn) hc 1 ((v^2).factorization q)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos (ha q hq hd')] at hh
  have hk : allSplit 1 (v^2/q^((v^2).factorization q)) :=
    fun p hp hd => ha p hp (hd.trans (Nat.ordCompl_dvd _ _))
  have hk' := split_nonzero hc hk
  have h₀ := sigma_nonneg (.inl rfl) hc
  have hn' : v ≠ 0 := by omega
  have h₁ : 0 < v.factorization q := Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto)
  have h₂ : 2 ≤ (v^2).factorization q := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]; omega
  generalize he : (v^2).factorization q=k at hh h₂ hk hk' h₀ hc
  have hx : k=2 ∧ sigma 1 (v^2/q^k)=1 := by
    have hq' : (1:ℤ) ≤ sigma 1 (v^2/q^k) := by omega
    have hh' : (k:ℤ)+1 ≤ sigma 1 (v^2) := by rw [hh]; exact le_mul_of_one_le_right (by omega) hq'
    have : k=2 := by omega
    rw [this] at hh ⊢
    norm_num at hh
    omega
  have ha' := Nat.ordProj_mul_ordCompl_eq_self (v^2) q
  rw [he,card_one hc hx.2 hk,mul_one,hx.1] at ha'
  rwa [← Nat.pow_left_injective (by decide : 2 ≠ 0) ha']

theorem eight_two (he : m=8*(8*t^2)+1) (hs : mass m=8)
    (ha : allSplit 1 m) (h₂ : sigma 2 m=2) : m.Prime := by
  have hm : m%8=1 := by omega
  obtain ⟨p,v,hp,_,hv,rfl⟩ := two_shape (by omega : m%2=1) h₂
  obtain ⟨h₁,ho⟩ := two_mod hm
  by_cases hv' : v=1
  · simpa [hv'] using hp
  have hd : ¬p ∣ v^2 := fun h => hv p hp (hp.dvd_of_dvd_pow h) (.inl h₁)
  have hh := sigma_powers hp (by omega) hd (modtwo ho _) 1 1
  norm_num [s,valid,h₁] at hh
  have hs' := mass_eq hm
  have hl := (abs_le.mp (bounds hm).2.2).1
  have hq := small_sq ho (fun r hr hd => ha r hr (hd.trans (dvd_mul_left ..))) (by omega) hv'
  have hu := ha v hq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..))
  have hw := hv v hq (dvd_refl _)
  have hq5 : v%8=5 := hu.resolve_left (fun h => hw (.inl h))
  exact (no_double hp h₁ hq hq5 he hs h₂).elim
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {q r t : ℕ}

theorem two_primes (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp5 : p%8=5) (hq5 : q%8=5)
    {j : ℕ} (hj : j%2=1) : sigma 1 (p^j*q)=(j+1:ℤ)*2 ∧ sigma 2 (p^j*q)=0 := by
  constructor
  · simpa using mixed_value hp hq hne (Or.inr hp5 : valid 1 p) (.inr hq5) (v:=1) rfl
      (fun p hp hd => (hp.not_dvd_one hd).elim) j
  · exact zero_odd hp (by simp [valid,hp5]) (by omega) (by omega)
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) hj

theorem composite_values (h : eightComposite m) : sigma 1 m=8 ∧ sigma 2 m=0 := by
  rcases h with ⟨p,q,hp,hq,hne,hp5,hq5,rfl⟩|⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
  · simpa using two_primes hp hq hne hp5 hq5 (by decide : 3%2=1)
  · have hh := two_primes hq hr h₃ hw ht (by decide : 1%2=1)
    norm_num at hh
    have hd : ¬p ∣ q*r := by
      rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,Nat.prime_dvd_prime_iff_eq hp hr]
      tauto
    have ho : (q*r)%2=1 := by
      rw [Nat.mul_mod,show q%2=1 by omega,show r%2=1 by omega]
    have hh' (c : ℕ) := sigma_powers hp (by omega) hd ho c 1
    norm_num [s,valid,hv] at hh'
    rw [mul_assoc,hh',hh',hh.1,hh.2]
    decide

theorem eight_iff' (he : m=8*(8*t^2)+1) (hn : ¬∃ v : ℕ, m=v^2) :
    mass m=8 ↔ m.Prime ∨ eightComposite m := by
  have hm : m%8=1 := by omega
  have ho : m%2=1 := by omega
  have ha : allSplit 1 m := by rw [he,show 8*(8*t^2)+1=1+(8*t)^2 by ring]; exact split_of_eight
  obtain ⟨h₁,h₂,h₃⟩ := bounds hm
  have hx := oriented_pos he
  have hy := mass_eq hm
  rw [abs_le] at h₃
  have hw := hy
  unfold delta at hw
  constructor
  · intro h
    by_cases hz : sigma 2 m=0
    · exact .inr (eight_zero hm (by omega) ha hz)
    have := unsq hn ho 2
    have : sigma 2 m ≠ 3 := fun h => hn (no_odd ho h)
    exact .inl (eight_two he h ha (by omega))
  · rintro (hp|hc)
    · have hd := delta_prime hp hm
      have h₅ := eps_sq hp hm
      have hh := sigma_at_prime hp hm 1
      have hk := sigma_at_prime hp hm 2
      unfold delta at hd
      have : eps m = 1 ∨ eps m = -1 := by
        have hh : (eps m-1)*(eps m+1)=0 := by nlinarith
        rcases mul_eq_zero.mp hh with h|h <;> omega
      omega
    · obtain ⟨hu,hw⟩ := composite_values hc
      omega
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

open SquareSlice
variable {n x u : ℕ}

theorem square_card (hu : 3 < u) (he : 8*m+1=u^2) :
    weight m=4 ↔ thin u := by
  have hm : 0< m := by nlinarith
  have hh := weight_eq (by simpa using hm : (0:ℕ)^4< m)
  change weight m = 4*((atX m 0).ncard:ℤ) at hh
  have hp : 0 < (atX m 0).ncard :=
    (Set.ncard_pos (atX_fin m 0)).mpr ⟨_,trivial_pair (by omega) he⟩
  rw [← unique_zero hu he,extra]
  omega

theorem weight_one : weight 1=4 := by
  have hh := weight_eq (by decide : (0:ℕ)^4<1)
  have he : atX 1 0 = {1} := by
    ext y
    change P 1 0 y ↔ y=1
    constructor
    · rintro ⟨hy,z,hz⟩
      have : 2*y ≤ y*(y+1) := by nlinarith
      omega
    · rintro rfl; exact ⟨by decide,0,.inl rfl⟩
  simpa [he] using hh

open scoped Classical in
def singleton (m : ℕ) : Prop :=
  if ∃ v : ℕ, 8*m+1=v^2 then m=1 ∨ ∃ v, 8*m+1=v^2 ∧ thin v
  else if ∃ t : ℕ, m=t^2 then squareEdge (8*m+1)
  else if ∃ t : ℕ, m=8*t^2 then (8*m+1).Prime ∨ eightComposite (8*m+1)
  else ordinary (8*m+1)

theorem singleton_iff (hm : 0< m) : weight m=4 ↔ singleton m := by
  unfold singleton
  split
  · rename_i hu
    obtain ⟨u,he⟩ := hu
    by_cases ht : 3 < u
    · rw [square_card ht he]
      refine ⟨fun h => .inr ⟨u,he,h⟩,?_⟩
      rintro (rfl | ⟨v,hv,h⟩)
      · nlinarith
      rwa [Nat.pow_left_injective (by decide : 2 ≠ 0) (he.symm.trans hv)]
    · have : m=1 := by nlinarith
      subst m
      simp [weight_one]
  rename_i hn
  unfold weight
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    have he : edge (t^2)=1 := (edge_equiv _).mpr ⟨t,.inl (by simp)⟩
    rw [he, ← square_iff t hn]
    omega
  rename_i h₁
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    have he : edge (8*t^2)=1 := (edge_equiv _).mpr ⟨t,.inr (by simp)⟩
    rw [he, ← eight_iff' rfl hn]
    omega
  rename_i h₂
  have he : edge m=0 := by
    unfold edge
    rw [if_neg]
    exact fun h => h.elim (fun e => h₁ ⟨_,e⟩) (fun e => h₂ ⟨_,e⟩)
  rw [he,mul_zero,sub_zero]
  exact simple_iff (by omega) hn

theorem one_at (hx : x^4<n) : (atX n x).ncard = 1 ↔ singleton (n-x^4) := by
  rw [← singleton_iff (by omega),weight_eq hx]
  omega

theorem zero_at (hx : x^4<n) : (atX n x).ncard = 0 ↔ Remaining.obstruction n x := by
  rw [Remaining.obs hx,← not_iff_not,← ne_eq,← Nat.pos_iff_ne_zero,Set.ncard_pos (atX_fin n x),not_not]
  rfl
end A262954.Twist

open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {n x : ℕ}
open Remaining

def emptyCase (n : ℕ) := ∀ x : ℕ, x^4<n → obstruction n x
def loneCase (n : ℕ) := ∃ x : ℕ, x^4<n ∧ singleton (n-x^4) ∧
    ∀ u : ℕ, u^4<n → u ≠ x → obstruction n u

theorem none_iff : OMA.S_oeis_a262954.a n = 0 ↔ emptyCase n := by
  rw [← atX_sum,Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  exact ⟨fun h x hx => (zero_at hx).mp (h x (index_iff.mpr hx)),
    fun h x hx => (zero_at (index_iff.mp hx)).mpr (h x (index_iff.mp hx))⟩

theorem lone_iff : OMA.S_oeis_a262954.a n = 1 ↔ loneCase n := by
  have he (x : ℕ) (hx : x^4<n) (hu : ∀ u : ℕ, u^4<n → u ≠ x → obstruction n u) :
      OMA.S_oeis_a262954.a n = (atX n x).ncard := by
    rw [← atX_sum]
    exact sum_eq_single_of_mem x (index_iff.mpr hx)
      fun u h hne => (zero_at (index_iff.mp h)).mpr (hu u (index_iff.mp h) hne)
  constructor
  · intro ha
    have hh : ¬emptyCase n := fun h => by have := none_iff.mpr h; omega
    unfold emptyCase at hh
    push Not at hh
    obtain ⟨x,hx,h⟩ := hh
    have hu (u : ℕ) (hv : u^4<n) (hd : u ≠ x) : obstruction n u := by
      by_contra hz
      have h₁ := mt (zero_at hx).mp h
      have h₂ := mt (zero_at hv).mp hz
      have ht : (atX n u).ncard + (atX n x).ncard ≤ OMA.S_oeis_a262954.a n := by
        rw [← atX_sum]
        have hsub : ({u,x} : Finset ℕ) ⊆ indices n := by
          intro z hz
          rcases mem_insert.mp hz with rfl|hz
          · exact index_iff.mpr hv
          rwa [mem_singleton.mp hz,index_iff]
        simpa [hd] using sum_le_sum_of_subset_of_nonneg (f:=fun t => (atX n t).ncard)
          hsub (by intros;omega)
      omega
    exact ⟨x,hx,(one_at hx).mp ((he x hx hu).symm.trans ha),hu⟩
  · rintro ⟨x,hx,hh,hu⟩
    exact (he x hx hu).trans ((one_at hx).mpr hh)

theorem failure_iff (hn : 51334 < n) : ¬GoalAt n ↔ emptyCase n ∨ loneCase n := by
  have h : n ∉ exceptions := by
    simp only [exceptions,mem_insert,mem_singleton]
    omega
  rw [← none_iff,← lone_iff,GoalAt]
  simp [h,show 0<n by omega]
  omega

theorem equivalent :
    (∀ n : ℕ, 3000 < n → GoalAt n) ↔
    ∀ n : ℕ, 40000000 < n → admissible n → ¬(emptyCase n ∨ loneCase n) := by
  constructor
  · intro h n hn _
    exact fun he => (failure_iff (by omega)).mpr he (h n (by omega))
  intro h n
  suffices ∀ t : ℕ, 0<t → GoalAt t from fun ht => this n (by omega)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hb : t ≤ 40000000
    · exact Pack.million40 ht hb
    by_contra hf
    exact h t (by omega) (Fourth.least_33 hf ih) ((failure_iff (by omega)).mp hf)
end A262954.Twist

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

def pivot (n Z : ℕ) := 500*unit (8*n+1) - Real.log Z/20

theorem pivot_range (g : Setup n Z Y K L) (hl : 10 ≤ L) :
    Real.log Z ≤ pivot n Z ∧ 499*unit (8*n+1) ≤ pivot n Z ∧
    pivot n Z+width Z L ≤ 501*unit (8*n+1) ∧
    pivot n Z+width Z L ≤ K*Real.log Z := by
  have he := g.short hl
  rw [Nat.cast_ofNat] at he
  have hv := RedLog.log_bound (by omega) g.big
  have h₁ := g.logs
  have h₂ := g.log
  unfold pivot unit at *
  constructor <;> [skip;constructor <;> [skip;constructor]] <;> linarith


structure Factor (n Z p : ℕ) : Prop where
  prime : p.Prime
  red : p%4=3
  large : Z < p
  two : 2 ≤ (blocked n p).card
  sharp : 500*unit (8*n+1) - Real.log Z/20 ≤ Real.log p
  lo : 499*unit (8*n+1) ≤ Real.log p
  hi : Real.log p ≤ 501*unit (8*n+1)

theorem first (g : Setup n Z Y K L) (hl : 10 ≤ L)
    (hv : 2*(50+2*surplus) ≤ width Z L) :
    (∃ p, Factor n Z p) ∨ Test 1 n Z (root n) (8*n+1) (gain K L / 2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pivot_range g hl
  have ht := le_trans (by linarith only [g.log] : 0 ≤ Real.log Z) h₁
  have hu (p) (hp : p ∈ fieldP (pivot n Z) (width Z L)) : Z < p := by
    have he := (Real.log_lt_log_iff (by exact_mod_cast (Nat.zero_lt_of_lt g.fine.1) : (0:ℝ)<Z)
      (by exact_mod_cast (inP hp).1.pos)).mp (h₁.trans_lt (inP hp).2.2.1)
    exact_mod_cast he
  rcases prime_or _ ht g.fine.1 g.posK g.posL h₄ hv n with ⟨p,hp,he⟩ | he
  · obtain ⟨h₅,h₆,h₇,h₈⟩ := inP hp
    exact Or.inl ⟨p,h₅,h₆,hu p hp,he,h₇.le,h₂.trans h₇.le,h₈.trans h₃⟩
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  refine Or.inr ⟨hr,?_⟩
  intro A i hi
  obtain ⟨ha,hb,hc,hd⟩ := MainWeight.ends g.small hi
  refine ⟨ha,hb,hc,hd,?_⟩
  let X := leftEnd (root n) A i
  have ht₁ := Real.log_le_log (by exact_mod_cast hr : (0:ℝ)<root n)
    (by exact_mod_cast (left_box hr hi).1 : (root n:ℝ)≤X)
  have ht₂ := Real.log_le_log (by exact_mod_cast ha : (0:ℝ)<X)
    (by exact_mod_cast hb : (X:ℝ)≤↑(4*root n:ℕ))
  have hw := g.short hl
  rw [Nat.cast_ofNat] at hw
  have hf : (10:ℕ)*(pivot n Z + width Z L) ≤ Real.log X := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₁,(log_root n).1,hw,g.log]
  have hf' : Real.log X ≤ (10:ℕ)*pivot n Z + Real.log Z := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₂,(log_root n).2,g.log]
  have hs : fieldP (pivot n Z) (width Z L) ⊆ ps Z X := by
    intro p hp
    have hh := (Real.log_le_log_iff (by exact_mod_cast (inP hp).1.pos : (0:ℝ)<p)
      (by exact_mod_cast ha : (0:ℝ)<X)).mp ((inP hp).2.2.2.trans (by
        rw [Nat.cast_ofNat] at hf;linarith only [hf,ht,width_pos g.fine.1 g.posL]))
    exact mem_ps.mpr ⟨hu p hp,by exact_mod_cast hh,(inP hp).1⟩
  have hv' := (MainWeight.root_bound g.small).trans g.big
  have h₅ := gain_bound g.posK g.fine ha g.big (hb.trans hv') g.posL hl hs
    (fun p h => ⟨(inP h).2.2.1.le,(inP h).2.2.2⟩) ht he g.cells hf hf'
  linarith only [h₅,pos_one g.posK g.fine hc g.big (hd.trans hv'),g.power]



theorem Factor.interval (f : Factor n Z p) (hn : 500000 ≤ unit (8*n+1)) :
    root n ≤ top n p ∧ top n p ≤ 8*n+1 ∧
      Real.log (top n p) ≤ 9002*unit (8*n+1) := by
  have hp := f.prime.pos
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  have hu : Real.log (root n) ≤ Real.log (4*root n:ℕ) := Real.log_le_log
    (by positivity) (by exact_mod_cast (show root n ≤ 4*root n by omega))
  have hh : root n ≤ top n p := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have he : (root n:ℝ)*p^2 ≤ ↑(8*n+1:ℕ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity),Real.log_pow,Nat.cast_ofNat]
      have hv := (log_root n).2
      have h := f.hi
      unfold unit at *
      linarith only [hu,h,hv,hn]
    exact_mod_cast he
  refine ⟨hh,Nat.div_le_self ..,?_⟩
  have : 0 < top n p := hr.trans_le hh
  have hv : (top n p:ℝ)*p^2 ≤ ↑(8*n+1:ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (8*n+1) (p^2)
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at he
  have hf := f.lo
  unfold unit at *
  linarith only [he,hf]

def zone (z t : ℝ) := 4010*z ≤ t ∧ t ≤ 4990*z

theorem chooseR (g : Setup n Z Y K L) (ha : zone (unit (8*n+1)) t)
    (hv : 0 ≤ v) (hv' : v ≤ Real.log Z / 4) :
    ∃ R : ℕ, 0 < R ∧ 2*R ≤ root n ∧ 4010*unit (8*n+1) ≤ Real.log R ∧
      ∀ X : ℕ, R ≤ X → X ≤ 2*R → t+v ≤ Real.log X ∧ Real.log X ≤ t + Real.log Z := by
  have hz := g.log
  have hm' := g.logs
  have hh := g.min
  have h₀ : 0 < root n := Nat.le_sqrt.mpr (by omega)
  obtain ⟨ht,ht'⟩ := ha
  let R := ⌈Real.exp (t+v)⌉₊
  have hv₀ : 0 ≤ t+v := by linarith
  have hr : 0 < R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hr' : 0 < (R:ℝ) := by positivity
  have he : t+v ≤ Real.log R := (Real.le_log_iff_exp_le hr').mpr (Nat.le_ceil _)
  have hg : (R:ℝ) ≤ 2*Real.exp (t+v) := by
    have h : (R:ℝ) < Real.exp (t+v)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,Real.one_le_exp hv₀]
  have hx : Real.log (2*R:ℕ) ≤ t+v+4 := by
    have hp := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*R:ℕ))
      (show ((2*R:ℕ):ℝ) ≤ 4*Real.exp (t+v) by push_cast;linarith only [hg])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hp
    linarith only [hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have hl : 2*R ≤ root n := by
    have h := (Real.log_le_log_iff (by positivity : (0:ℝ)<↑(2*R:ℕ))
      (by positivity : (0:ℝ)<root n)).mp (by linarith only [hx,hv',ht',hm',hh,(log_root n).1])
    exact_mod_cast h
  refine ⟨R,hr,hl,by linarith,?_⟩
  intro X hl' hu'
  exact ⟨he.trans (Real.log_le_log hr' (by exact_mod_cast hl')),
    (Real.log_le_log (by exact_mod_cast hr.trans_le hl') (by exact_mod_cast hu' :
      (X:ℝ) ≤ ↑(2*R:ℕ))).trans (by linarith)⟩


theorem right_small (hm : 0 < M) (hr : 0 < R)
    (ha : 2*R ≤ M) (ht : 4010*unit (8*n+1) ≤ Real.log R)
    (hh : Real.log M ≤ 9002*unit (8*n+1)) (hn : 500000 ≤ unit (8*n+1)) (hi : i < A) :
    0 < rightEnd M R A i ∧ rightEnd M R A i ≤ root n := by
  have hp : 0 < A := by omega
  have h₁ : 1 ≤ rightEnd M R A i := by
    rw [Bands.rightEnd_iff hm hr hp,mul_one]
    exact (Nat.mul_lt_mul_of_pos_right (show A+i < A*2 by omega) hr).trans_le
      (by rw [mul_assoc,mul_comm M]; exact Nat.mul_le_mul_left _ ha)
  have hu := (Bands.rightEnd_iff hm hr hp).mp (le_refl (rightEnd M R A i))
  have h₂ : R*(rightEnd M R A i) < M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [← mul_assoc,mul_comm A M]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) hu
  have h₃ := Real.log_le_log (by exact_mod_cast Nat.mul_pos hr h₁ : (0:ℝ) < ↑(R*rightEnd M R A i:ℕ))
    (by exact_mod_cast h₂.le : ((R*rightEnd M R A i:ℕ):ℝ) ≤ M)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h₃
  have hv : 0 < root n := Nat.le_sqrt.mpr (by omega)
  have he := (Real.log_le_log_iff (by positivity : (0:ℝ)<rightEnd M R A i)
    (by positivity : (0:ℝ)<root n)).mp (by linarith only [ht,hh,h₃,hn,(log_root n).1])
  exact ⟨h₁,by exact_mod_cast he⟩

theorem conditioned (g : Setup n Z Y K L) (f : Factor n Z p)
    (ht : Active n Z Y K L t) (hk : 1 ≤ k) (hl : k ≤ L) (ha : zone (unit (8*n+1)) (k*t)) :
    ∃ R, Test 1 n Z R (top n p) (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  obtain ⟨R,hr,hf,hl₁,hx⟩ := chooseR g ha (by positivity) (g.short hl)
  obtain ⟨hd,_,he⟩ := f.interval g.min
  refine ⟨R,hr,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂⟩ := left_box hr hi
  obtain ⟨h₃,h₄⟩ := right_small (hr.trans_le (by omega)) hr (hf.trans hd) hl₁ he g.min hi
  have h₀ : root n ≤ 4*root n := by omega
  have h₅ := h₂.trans (hf.trans h₀)
  have h₆ := h₄.trans h₀
  refine ⟨hr.trans_le h₁,h₅,h₃,h₆,?_⟩
  obtain ⟨hu,hu'⟩ := hx _ h₁ h₂
  rw [← mul_add] at hu
  have hv := (le_mul_of_one_le_left (add_pos hp hw).le (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hu
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht hv (hr.trans_le h₁)
  have hz := (MainWeight.root_bound g.small).trans g.big
  have hh := gain_bound g.posK g.fine (hr.trans_le h₁) g.big (h₅.trans hz) g.posL hl hb hs hp.le hm g.cells hu hu'
  linarith only [hh,g.power,pos_one g.posK g.fine h₃ g.big (h₆.trans hz)]


end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)


theorem band2494 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 2494 4012, rate p ≤ 725/1000 := by
  have ht : charge 2494 ((4012-2494)/16) 16 ≤ 725/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 2494)
    (by norm_num : (0:ℚ) < (4012-2494)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band2983 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 2983 4012, rate p ≤ 449/1000 := by
  have ht : charge 2983 ((4012-2983)/16) 16 ≤ 449/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 2983)
    (by norm_num : (0:ℚ) < (4012-2983)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1662 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1662 2007, rate p ≤ 285/1000 := by
  have ht : charge 1662 ((2007-1662)/16) 16 ≤ 285/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1662)
    (by norm_num : (0:ℚ) < (2007-1662)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1246 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1246 1338, rate p ≤ 108/1000 := by
  have ht : charge 1246 ((1338-1246)/16) 16 ≤ 108/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1246)
    (by norm_num : (0:ℚ) < (1338-1246)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band997 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 997 1005, rate p ≤ 13/1000 := by
  have ht : charge 997 ((1005-997)/16) 16 ≤ 13/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 997)
    (by norm_num : (0:ℚ) < (1005-997)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h


def broad (P : Finset ℕ) (z : ℝ) :=
  (band P z 2494 4012 ∪ band P z 1246 1338) ∪ band P z 997 1005
def narrow (P : Finset ℕ) (z : ℝ) :=
  (band P z 2983 4012 ∪ band P z 1662 2007) ∪ band P z 1246 1338 ∪ band P z 997 1005

theorem broad_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ broad P z, rate p ≤ 0.96 := by
  unfold broad
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band997 hz hp)).trans
  linarith only [band2494 hz hp,band1246 hz hp]

theorem narrow_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ narrow P z, rate p ≤ 0.96 := by
  unfold narrow
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band997 hz hp)).trans
  apply (add_le_add_left (add_le_add_left (union_rate ..) _) _).trans
  linarith only [band2983 hz hp,band1662 hz hp,band1246 hz hp]

def aim (z t : ℝ) := 4010*z ≤ t ∧ t ≤ 4990*z

def slot (z t : ℝ) :=
  (2495*z < t ∧ t < 4010*z) ∨ (1663*z < t ∧ t < 2006*z) ∨
  (1247*z < t ∧ t < 1337*z) ∨ (998*z < t ∧ t < 1003*z)

theorem miss_slots (hz : 0 < z) (ht : 0 < t) (hu : t ≤ 4990*z)
    (hv : 10000*z ≤ L*t) (h : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬aim z (k*t)) : slot z t := by
  let k := ⌈4010*z/t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ L := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hi : 4010*z ≤ k*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hh : (k:ℝ) < 4010*z/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ ht,sub_mul,one_mul] at hh
  have he : 4990*z < k*t := lt_of_not_ge fun he => h k hk hk' ⟨hi,he⟩
  have hb : k < 6 := by
    by_contra! h₁
    have h₂ : (6:ℝ) ≤ k := by exact_mod_cast h₁
    nlinarith
  unfold slot
  interval_cases k <;> norm_num at he hh
  · linarith
  · left;constructor <;> linarith
  · right;left;constructor <;> linarith
  · right;right;left;constructor <;> linarith
  · right;right;right;constructor <;> linarith




theorem avoid (hz : 0 < z) (hv : v ≤ z) {Hot : ℝ → Prop}
    (hh : ∀ t, Hot t → slot z t)
    (ha : ∀ t u, Hot t → Hot u → ¬ aim z (t+u))
    (hp : ∀ p ∈ P, p.Prime) (hl : 500000 ≤ z) :
    ∃ S : Finset ℕ, (∑ p ∈ S, rate p) ≤ 0.96 ∧
      ∀ t, Hot t → ∀ p ∈ P, t ≤ Real.log p → Real.log p ≤ t+v → p ∈ S := by
  by_cases h : ∃ u, Hot u ∧ 1663*z < u ∧ u < 2006*z
  · obtain ⟨u,hu,hu₁,hu₂⟩ := h
    refine ⟨narrow P z,narrow_le hl hp,?_⟩
    intro t ht p hpp ht₁ ht₂
    simp only [narrow,mem_union,Tight.band,mem_filter,hpp,true_and]
    rcases hh t ht with h|h|h|h
    · left;left;left
      have h₁ : 2983*z < t := lt_of_not_ge fun h' =>
        ha t u ht hu ⟨by linarith,by linarith⟩
      constructor <;> linarith
    · left;left;right;constructor <;> linarith
    · left;right;constructor <;> linarith
    · right;constructor <;> linarith
  refine ⟨broad P z,broad_le hl hp,?_⟩
  intro t ht p hpp ht₁ ht₂
  simp only [broad,mem_union,Tight.band,mem_filter,hpp,true_and]
  rcases hh t ht with he|he|he|he
  · left;left;constructor <;> linarith
  · exact (h ⟨t,ht,he⟩).elim
  · left;right;constructor <;> linarith
  · right;constructor <;> linarith

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

theorem paired (g : Setup n Z Y K L) (f : Factor n Z p)
    (ht : Active n Z Y K L t) (hu : Active n Z Y K L u)
    (ha : aim (unit (8*n+1)) (t+u)) :
    ∃ R, Test 1 n Z R (top n p) (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  have hq := active_pos g hu
  have hl := g.short g.orderL
  rw [Nat.cast_ofNat] at hl
  obtain ⟨R,hr,hf,hl₁,hx⟩ := chooseR g (show zone _ (t+u) from ha) (by positivity) hl
  obtain ⟨hd,_,he⟩ := f.interval g.min
  refine ⟨R,hr,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂⟩ := left_box hr hi
  obtain ⟨h₃,h₄⟩ := right_small (hr.trans_le (by omega)) hr (hf.trans hd) hl₁ he g.min hi
  have h₀ : root n ≤ 4*root n := by omega
  have h₅ := h₂.trans (hf.trans h₀)
  have h₆ := h₄.trans h₀
  refine ⟨hr.trans_le h₁,h₅,h₃,h₆,?_⟩
  obtain ⟨hv,hv'⟩ := hx _ h₁ h₂
  let X := leftEnd R A i
  have hh : 0 < X := hr.trans_le h₁
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht (by linarith : t+width Z L ≤ Real.log X) hh
  obtain ⟨T,hb',hs',hm'⟩ := active_bin g hu (by linarith : u+width Z L ≤ Real.log X) hh
  have hz := (MainWeight.root_bound g.small).trans g.big
  have he := mixed g.posK g.fine hh (h₅.trans hz) g.orderL hp.le hq.le hw.le
    (gauss_valid g.fine.1 X n) hb hs hb' hs' hm hm' g.cells hv hv'
  have hh' : -cost Z K ≤ pred 1 n Z X - part (ps Z X) (gauss n) (Real.log X) :=
    (abs_le.mp (pred_error g.fine (h₅.trans hz) hh g.big 1)).1
  unfold X at *
  linarith only [he,hh',g.power,pos_one g.posK g.fine h₃ g.big (h₆.trans hz)]

theorem last_band (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ Tight.band P z 4990 5002, Tight.rate p ≤ 0.02 := by
  have hz' : 0 < z := by linarith
  have he := interval_upper (P:=Tight.band P z 4990 5002) (by positivity : 0 ≤ 4990*z)
    (by linarith : 4990*z ≤ 5002*z) (by
      intro p h
      exact ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4990*z)
  linarith only [he,hz]

theorem second (g : Setup n Z Y K L) (f : Factor n Z p) :
    (∃ R, Test 1 n Z R (top n p) (gain K L / 2)) ∨ Test 2 n Y (root n) (8*n+1) 0.008 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have h₀ : 0 < unit (8*n+1) := by linarith only [g.min]
  let Hot := fun t => Active n Z Y K L t ∧ t ≤ 4990*unit (8*n+1)
  have hh (t : ℝ) (ha : Hot t) : slot (unit (8*n+1)) t := by
    obtain ⟨ht,hi⟩ := ha
    apply miss_slots (L:=L) h₀ (active_pos g ht) hi
    · unfold unit
      have hv := (RedLog.log_bound (by omega) g.small_scale).trans
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _))
      linarith only [hv]
    exact fun k hk hl ha => h (conditioned g f ht hk hl ha)
  have hv : width Z L ≤ unit (8*n+1) := by
    have ht := g.short (show 1 ≤ L from g.posL)
    rw [Nat.cast_one,one_mul] at ht
    linarith only [ht,g.logs,h₀]
  let P := ps Y (4*root n)
  have hP : ∀ p ∈ P, p.Prime := fun p h => (mem_ps.mp h).2.2
  obtain ⟨T,hT,hsub⟩ := avoid h₀ hv hh (fun t u ht hu ha =>
    h (paired g f ht.1 hu.1 ha)) hP g.min
  let S := T ∪ Tight.band P (unit (8*n+1)) 4990 5002
  have hS : ∑ p ∈ S, Tight.rate p ≤ 0.987 := by
    apply (union_rate ..).trans
    linarith only [hT,last_band g.min hP]
  have hp : ∀ t, Active n Z Y K L t → ∀ p ∈ ps Y (4*root n), t ≤ Real.log p →
      Real.log p ≤ t+width Z L → p ∈ S := by
    intro t ht p hp hl hu
    by_cases hv' : t ≤ 4990*unit (8*n+1)
    · exact mem_union_left _ (hsub t ⟨ht,hv'⟩ p hp hl hu)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,by linarith,by
      linarith only [hu,ht.2.1,(log_root n).2,hv,g.min]⟩)
  have hu := cool g.fine.1 g.order g.posL ((MainWeight.root_bound g.small).trans g.big) hp
  have hm := low_dec g.ready.fine.1 hS hu
  have hr : 0 < root n := Nat.le_sqrt.mpr (by have := g.small;omega)
  have hf : fits (8*n+1) (4*root n) := fits.log (by omega) (by positivity)
    (by linarith only [g.root,h₀])
  refine ⟨hr,?_⟩
  intro A i hi
  obtain ⟨h₂,h₃,h₄,h₅⟩ := MainWeight.ends g.small hi
  have ha := hf.le.trans g.small_scale
  exact ⟨h₂,h₃,h₄,h₅,by
    linarith only [two_near g.ready g.steady g.small_scale h₂ h₃ ha hm,
      two_near g.ready g.steady g.small_scale h₄ h₅ ha hm]⟩

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem Factor.coprime (f : Factor n Z p) : ¬p ∣ 8*n+1 := by
  intro h
  have hp := f.prime
  have hv := f.red
  have he : blocked n p ⊆ {0} := by
    intro x hx
    obtain ⟨hl,hh⟩ := mem_filter.mp hx
    have ha := (hh.dvd_iff (dvd_refl p)).mpr h
    have ht : ¬p ∣ 8 := by
      rw [show 8=2^3 by decide]
      exact fun h => (show p ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h))
    have hs := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ha).resolve_left ht)
    exact mem_singleton.mpr (by
      have hh := mem_range.mp hl
      exact Nat.eq_zero_of_dvd_of_lt hs hh)
  have hh := card_le_card he
  rw [card_singleton] at hh
  have := f.two
  omega



theorem Factor.lift (f : Factor n Z p) (hn : (2*H)^4 ≤ n) : ∃ r, works n H p r := by
  have hr := f.red
  have hp := f.prime
  have hh : 2 ≤ (blocked n (p^2)).card := by
    rw [sq,Local.unique_lift hp (by omega) f.coprime (dvd_refl _) hp.pos]
    exact f.two
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (blocked n (p^2)).card)
  obtain ⟨hl,he⟩ := mem_filter.mp hx
  have hc := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : p%2=1))).pow_left 2
  obtain ⟨r,hr',hs⟩ := index_residue (a:=phase n) hc (mem_range.mp hl)
  refine ⟨r,hr',?_⟩
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  have h₁ := (phase_spec hn (mem_range.mp hi)).1
  have h₂ : phase n + 2*i ≡ x [MOD p^2] :=
    ((hs i).mpr hq).trans (Nat.mod_eq_of_lt (mem_range.mp hl)).symm
  have h₃ := (Nat.modEq_iff_dvd' (by omega : 8*(phase n + 2*i)^4 ≤ 8*n+1)).mp
    (((h₂.pow 4).mul_left 8).trans he)
  rwa [Sift.residual,show 8*(n-(phase n+2*i)^4)+1 = 8*n+1-8*(phase n+2*i)^4 by omega]

def branch (c n Z p : ℕ) := p=1 ∨ c=1 ∧ Factor n Z p
theorem branch.pos (f : branch c n Z p) : 0 < p := by
  rcases f with rfl|⟨_,f⟩
  · decide
  exact f.prime.pos

theorem branch.free (f : branch c n Z p) : Bands.Free (p^2) (primesTo Z) := by
  intro q hq
  obtain ⟨hl,hp,_⟩ := mem_primesTo.mp hq
  rcases f with rfl|⟨_,f⟩
  · simp
  exact ((Nat.coprime_primes hp f.prime).mpr (hl.trans_lt f.large).ne).pow_right 2

theorem branch.odd (f : branch c n Z p) : p^2%8=1 := by
  rcases f with rfl|⟨_,f⟩
  · decide
  have h := f.red
  rw [sq,Nat.mul_mod]
  rcases show p%8=3 ∨ p%8=7 by omega with h|h <;> rw [h]


theorem out_odd (f : branch c n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r) :
    quotient n p i%8=1 := by
  have he := congrArg (· % 8) (g.eq hi)
  rw [Nat.mul_mod,f.odd,one_mul,Nat.mod_mod,Sift.residual] at he
  omega

theorem out_equal (f : branch c n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r) :
    DivSum.sigma c (quotient n p i) = DivSum.sigma c (residual n i) := by
  have ht := out_odd f g hi
  rcases f with rfl|⟨rfl,f⟩
  · simp [quotient]
  have hp := f.red
  have ho := DivSum.odd_dvd (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
    (show p*quotient n p i ∣ Sift.residual n i by rw [← g.eq hi,sq,mul_assoc];exact dvd_mul_left ..)
  have he := DivSum.sigma_rec f.prime (by omega) ho 1
  have hh : DivSum.chi 1 p = -1 := by simp [DivSum.chi,DivSum.valid];omega
  rw [hh,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ f.prime.pos,← mul_assoc,← sq,g.eq hi] at he
  linarith

theorem small_score (hc : c=1 ∨ c=2) (hn : (2*H)^4 ≤ n)
    (f : branch c n Z p) (g : works n H p r) (hf : ¬GoalAt n) :
    ∑ i ∈ survivorsP n H Z p r, (DivSum.sigma c (quotient n p i):ℝ) ≤ 8 := by
  rw [sum_congr rfl (fun i hi => congrArg (Int.cast (R:=ℝ)) (out_equal f g (member hi).2))]
  apply le_trans _ (sum_bound c hc hn hf Z)
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => (member hi).1) ?_
  intro i _ _
  exact_mod_cast DivSum.sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)


open DivSum (sigma)

theorem upper (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hr : 0 < R) (ha : 0 < A) (ha' : A ≤ Z)
    (f : branch c n Z p) (g : works n H p r) (hf : ¬ GoalAt n) :
    ∑ k ∈ range A, (measured c n Z H p r (leftEnd R A k) +
      measured c n Z H p r (rightEnd (top n p) R A k)) ≤
      (survivorsP n H Z p r).card*(2:ℝ)^K + A*8 := by
  have h₁ := MainWeight.size_of_gap hz hn
  let P := survivorsP n H Z p r
  have h₂ (i) (hi : i ∈ P) :
      ∑ k ∈ range A, (near c (leftEnd R A k) (quotient n p i) +
        near c (rightEnd (top n p) R A k) (quotient n p i)) ≤
        (2:ℝ)^K + A*(sigma c (quotient n p i):ℝ) := by
    have h₆ := (member hi).2
    have h₇ := out_odd f g h₆
    have h₃ : 0 < quotient n p i := by omega
    have h₄ := q_le n p i
    have hh := paired_sum c hr ha h₃ h₄ (qgap g h₆ hn ha') h₇
    have hv := rdiv_card hz h₃ (h₄.trans ((Nat.div_le_self ..).trans hu))
    rw [qdiv h₁ g hi] at hv
    have h₅ := (sum_le_sum (fun k _ => le_abs_self _)).trans hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h₅
    exact sub_le_iff_le_add.mp (h₅.trans (by exact_mod_cast hv))
  have hv := sum_le_sum h₂
  rw [sum_comm,sum_add_distrib (s:=P),sum_const,nsmul_eq_mul,← mul_sum] at hv
  simp only [measured,← sum_add_distrib]
  apply hv.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (small_score hc h₁ f g hf) (by positivity))

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem lower_line (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    H/(↑(p^2:ℕ):ℚ)*density (blocked n) (primesTo (cutoff j)) ≤
    4*(survivorsP n H (cutoff j) p r).card :=
  Refine.lower (Subset.refl _) f.free g.1 h.long n

theorem enough (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    32 ≤ (survivorsP n H (cutoff j) p r).card*tol s := by
  have hu : 4*2^(120*j)*(32*2^s) ≤ cutoff j^498 := by
    have hw := h.wide
    rw [fan,cutoff] at hw
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
    rw [cutoff,← pow_mul,show (32:ℕ)=2^5 by decide,show (4:ℕ)=2^2 by decide,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j);omega)
  have hp := f.pos
  have ht : (4:ℚ)*2^(120*j)*(32*2^s) ≤ H/(↑(p^2:ℕ):ℚ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left (p^2) hu).trans h.long
  have hd := density_lower j (Straight.sieve_primes n (cutoff j))
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ H/(↑(p^2:ℕ):ℚ))
  have hl := mul_le_mul_of_nonneg_left (lower_line h f g) (by positivity : (0:ℚ) ≤ 2^(120*j))
  have hh : (32:ℚ)*2^s ≤ (survivorsP n H (cutoff j) p r).card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<4*2^(120*j))
    linarith only [ht,he,hl]
  rw [tol,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem small_sum (h : Room n H p j K s) (f : branch c n (cutoff j) p)
    (g : works n H p r) (hx : X ≤ cutoff j^K)
    (hg : Flat H (cutoff j) (p^2) (4*s) (masked c n (cutoff j) X p r s) (Bands.small j)) :
    |((∑ i ∈ survivorsP n H (cutoff j) p r, masked c n (cutoff j) X p r s i:ℚ):ℝ)| ≤
      ((survivorsP n H (cutoff j) p r).card:ℝ)/8 := by
  have h₁ := Refine.flat_line (by unfold Bands.small; positivity)
    (by positivity : (0:ℚ) ≤ 2^(s+(8*(K+7)+2))) (fun i _ => masked_bound h.ready h.roof
      hx c p r s i) hg h.length h.moment n f.free g.1
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Flex.amount_flat n h.budget) (by positivity))
  rw [← mul_assoc] at h₂
  have hv := h₂.trans (mul_le_mul_of_nonneg_right (lower_line h f g) (by positivity))
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs] at he
  apply he.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (survivorsP n H (cutoff j) p r).card]

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
theorem panel_low' (f : branch c n Z p) (hw : works n H p r) (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hp : Test c n Z R (top n p) h) (hh : tol s ≤ h)
    (ha : fan K s ≤ Z) (hs : 32 ≤ (survivorsP n H Z p r).card*tol s) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, 
      measured c n Z H p r X < (survivorsP n H Z p r).card*(pred c n Z X - tol s/4) := by
  by_contra! h₀
  let A := fan K s
  have h₁ := upper hc hn hu hz hp.pos (fan_pos K s) ha f hw hf
  have h₂ (k) (hk : k ∈ range A) :
      (survivorsP n H Z p r).card*(tol s/2) ≤ measured c n Z H p r (leftEnd R A k) +
        measured c n Z H p r (rightEnd (top n p) R A k) := by
    obtain ⟨_,h₃,_,h₄,h₅⟩ := hp.spec A k (mem_range.mp hk)
    apply le_trans _ (add_le_add (h₀ _ h₃) (h₀ _ h₄))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₅]) (by positivity)
  have hh' := (sum_le_sum h₂).trans h₁
  rw [sum_const,card_range,nsmul_eq_mul] at hh'
  exact (gap_numeric hs K).not_ge hh'

theorem force (f : branch c n (cutoff j) p) (hw : works n H p r) (hn : 2 ≤ n)
    (g : Room n H p j K s) (hc : c=1 ∨ c=2)
    (hp : Test c n (cutoff j) R (top n p) h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X ≤ 4*root n,  ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| := by
  obtain ⟨X,hx,hl⟩ := panel_low' f hw hc g.space g.roof (cutoff_le j) hp hh g.wide (enough g f hw) hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := small_sum g f hw (hx.trans ((MainWeight.root_bound hn).trans g.roof)) hg
  rw [mask_sum (MainWeight.size_of_gap (cutoff_le j) g.space) hw] at hv
  have ht : 0 < ((survivorsP n H (cutoff j) p r).card:ℝ) := by
    have := (enough g f hw)
    have h : 0 < (survivorsP n H (cutoff j) p r).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((survivorsP n H (cutoff j) p r).card*(tol s/4)) =
      ((survivorsP n H (cutoff j) p r).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]


open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem transfer (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, works n H p r ∧ line H m k ⊆ line H (p^2) r ∧
      H/(m:ℚ)/2^(240*j+124+s) <
        |∑ i ∈ line H m k, (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X)| := by
  obtain ⟨X,hx,m,hm,hs,k,hk,hv⟩ := force f g hn h hc hp hh hf
  have hl : 0 < |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| :=
    lt_of_le_of_lt (by unfold Bands.small;positivity) hv
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (abs_pos.mp hl)
  have ha : i%p^2=r := by
    by_contra hn
    rw [masked,if_neg hn] at he
    contradiction
  have hd : p^2 ∣ m := by obtain ⟨a,_,h⟩ := hs;exact ⟨a,h⟩
  have ht : line H m k ⊆ line H (p^2) r := by
    intro l hl
    obtain ⟨hl,hq⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hl,?_⟩
    rw [← Nat.mod_mod_of_dvd l hd,hq,← (mem_filter.mp hi).2,Nat.mod_mod_of_dvd _ hd,ha]
  refine ⟨X,hx,m,hm,hs,k,hk,g,ht,?_⟩
  have hw (i) (hi : i ∈ line H m k) :
      masked c n (cutoff j) X p r s i =
        2^s * (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X) :=
    if_pos (mem_filter.mp (ht hi)).2
  rw [sum_congr rfl hw,← mul_sum,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s)] at hv
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^s)
  apply lt_of_eq_of_lt _ hv
  rw [Bands.small,pow_add]
  field_simp


end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem Factor.fifth (f : Factor n Z p) (hz : 1 < Z) (hs : (4*(Z*H))^4 ≤ n) :
    2*H ≤ p^5 := by
  have hp := f.prime.pos
  have hz' : 0 < Z := by omega
  have he : (↑(8*n+1:ℕ):ℝ) ≤ ((Z:ℝ)*p^5)^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have hlo := f.sharp
    unfold unit at hlo
    linarith only [hlo,Real.log_nonneg (by exact_mod_cast hz.le : (1:ℝ) ≤ Z)]
  have hh : 8*n+1 ≤ (Z*p^5)^4 := by exact_mod_cast he
  have h₀ := (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp (hs.trans ((show n ≤ 8*n+1 by omega).trans hh))
  apply Nat.le_of_mul_le_mul_left _ hz'
  nlinarith

theorem Factor.count (f : Factor n Z p) :
    (blocked n (p^3)).card ≤ 4 := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red; omega
  rw [pow_succ,Local.unique_lift hp ho f.coprime (dvd_pow_self _ (by decide)) (pow_pos hp.pos _),
    sq,Local.unique_lift hp ho f.coprime (dvd_refl _) hp.pos]
  exact (block_valid hp ho).2.1


theorem Factor.few (f : Factor n Z p) (hz : 1 < Z)
    (hs : (4*(Z*H))^4 ≤ n) (m k : ℕ) :
    #{i ∈ line H m k | p^3 ∣ residual n i} ≤ 4*p^2 := by
  have hn := MainWeight.size_of_gap hz hs
  have hp := f.prime.pos
  let B := blocked n (p^3) ×ˢ range (p^2)
  have hc : B.card ≤ 4*p^2 := by
    unfold B
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ f.count
  apply le_trans _ hc
  refine card_le_card_of_injOn (fun i => (point n i % p^3,point n i / p^3)) ?_ ?_
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    refine mem_product.mpr ⟨(block_iff (by positivity : 0 < p^3) (phase_spec hn hh).1).mpr hd,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_)⟩
    rw [← pow_add]
    exact lt_of_lt_of_le (by unfold point phase;split <;> omega) (f.fifth hz hs)
  intro i _ l _ h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have he := Nat.mod_add_div (point n i) (p^3)
  rw [ha,hb,Nat.mod_add_div] at he
  unfold point at he
  omega

theorem Factor.grow (f : Factor n Z p) (hd : 0 < d) :
    (blocked n (d*p)).card ≤ 4*(blocked n d).card := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red;omega
  by_cases hh : p ∣ d
  · rw [Local.unique_lift hp ho f.coprime hh hd]
    omega
  rw [Local.blocked_mul hd hp.pos (hp.coprime_iff_not_dvd.mpr hh).symm,mul_comm]
  exact Nat.mul_le_mul_right _ (block_valid hp ho).2.1

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem on_spec (f : Factor n Z p) (hd : d ∈ on Z p X) :
    d/p ∈ roughSet Z X ∧ d/p*p=d := by
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  obtain ⟨h₁,h₂,h₃⟩ := mem_rough.mp hd
  have hv : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr h)
  exact ⟨mem_rough.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hv) f.prime.pos,
    (Nat.div_le_self ..).trans h₂,rough_of_dvd h₃ (Nat.div_dvd_of_dvd hv)⟩,Nat.div_mul_cancel hv⟩


theorem Factor.lines (f : Factor n Z p) (hz : 1 < Z) (hs : (4*(Z*H))^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) : (line H m k).card ≤ p^3 := by
  have hl := f.fifth hz hs
  rw [show p^5=p^2*p^3 by ring] at hl
  have ht := Nat.mul_le_mul_right (p^3) (Nat.le_of_dvd (show 0 < m by omega) hm)
  have hc := (abs_le.mp (line_error H hk)).2
  have hp : 2 ≤ p^3 := f.prime.two_le.trans (Nat.le_self_pow (by decide) _)
  have hv : H/(m:ℚ) ≤ (p:ℚ)^3/2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) (by norm_num)]
    exact_mod_cast (by rw [mul_comm (p^3),mul_comm H];omega : H*2 ≤ p^3*m)
  have h : ((line H m k).card:ℚ) ≤ (p:ℚ)^3 := by
    linarith only [hc,hv,show (2:ℚ) ≤ (p:ℚ)^3 by exact_mod_cast hp]
  exact_mod_cast h

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem model_one (f : Factor n Z p) (hg : Fine K Z) (hsz : (4*(Z*H))^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) (hd : d ∈ on Z p X) :
    (line H m k).card*|cf 1 n d| ≤ 4*(p:ℝ)^2*|gauss n (d/p)| := by
  have hv := (on_spec f hd).1
  have hw := (on_spec f hd).2
  rw [abs_cf 1 n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp hv).2.2)]
  have h₁ : ((line H m k).card:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast f.lines hg.1 hsz hm hk
  have h₂ : ((blocked n d).card:ℝ) ≤ 4*((blocked n (d/p)).card:ℝ) := by
    have h₃ := f.grow (mem_rough.mp hv).1
    rw [hw] at h₃
    exact_mod_cast h₃
  have ht : (0:ℝ) < p := by exact_mod_cast f.prime.pos
  let a : ℝ := (line H m k).card
  have hl : a/(p:ℝ)^2 ≤ p := by
    rw [div_le_iff₀ (by positivity)]
    simpa [pow_succ',a] using h₁
  have h := alg (d:=↑(d/p:ℕ)) (e:=↑d) (by exact_mod_cast (mem_rough.mp hv).1) ht hl
    (Nat.cast_nonneg _) h₂ (by exact_mod_cast hw)
  apply le_trans (le_of_eq (show a * (((blocked n d).card:ℝ) / d) =
       ((p:ℝ)^2) * ((a/(p:ℝ)^2) * ((blocked n d).card / (d:ℝ))) by field_simp))
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem model_error (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hsz : (4*(Z*H))^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m) :
    ((line H m k).card:ℚ) * |modelQ c n Z X - mainOff c n Z X p| ≤ 4*(p:ℚ)^2*(cap K:ℚ) := by
  have he : modelQ c n Z X - mainOff c n Z X p =
      ∑ d ∈ on Z p X, (Short.single c n d:ℚ) :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (sum_filter_add_sum_filter_not (roughSet Z X) (fun d => p.Coprime d) (fun d => (Short.single c n d:ℚ))).symm)
  rw [he]
  rcases f with rfl|⟨rfl,f⟩
  · have he : on Z 1 X = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun d hd => (mem_filter.mp hd).2 (Nat.coprime_one_left d))
    rw [he,sum_empty,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  rw [mul_sum]
  have hpos : (0:ℝ) ≤ 4*(p:ℝ)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h : ∑ d ∈ on Z p X, ((line H m k).card:ℝ)*|cf 1 n d| ≤ 4*(p:ℝ)^2*(cap K:ℝ) := by
    let S := (on Z p X).image (· / p)
    have hs : S ⊆ roughSet Z X := image_subset_iff.mpr fun _ hd => (on_spec f hd).1
    have he := (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => abs_nonneg (gauss n d))).trans
      (MainWeight.absolute_cap hg ht hx)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hpos)
    unfold S
    rw [sum_image (by
      intro a ha b hb hab
      exact ((on_spec f ha).2.symm.trans (congrArg (· * p) hab)).trans (on_spec f hb).2),mul_sum]
    exact sum_le_sum fun _ hd => model_one f hg hsz hm hk hd
  unfold cf at h
  exact_mod_cast h

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem absent (f : Factor n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r)
    (hv : ¬ p^3 ∣ residual n i) (X c : ℕ) : skip c n Z X p i = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  have ht := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hp : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr hc)
  exact (hv (by rw [← g.eq hi,pow_succ];exact Nat.mul_dvd_mul_left _ (hp.trans ht))).elim

theorem obs_error (f : branch c n Z p) (hz : 1 < Z) (ht : 8*n+1 ≤ Z^K)
    (hsz : (4*(Z*H))^4 ≤ n) (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r)
    (X : ℕ) : |∑ i ∈ line H m k, (observe c n Z X p i-seen c n Z X p i)| ≤ 4*(p:ℚ)^2*(cap K:ℚ) := by
  have hn := MainWeight.size_of_gap hz hsz
  have he (i) (hi : i ∈ line H m k) :
      observe c n Z X p i-seen c n Z X p i = skip c n Z X p i := by
    rw [seen_eq hn g (hs hi),sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not ((rdiv Z (quotient n p i)).filter (· ≤ X))
      (fun d => p.Coprime d) (fun d => (chi c d:ℚ))).symm
  rw [sum_congr rfl he]
  rcases f with rfl|⟨rfl,f⟩
  · have hv (i) : skip c n Z X 1 i = 0 := sum_eq_zero
      (fun d hd => ((mem_filter.mp hd).2 (Nat.coprime_one_left d)).elim)
    simp only [hv,sum_const_zero,abs_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [← sum_filter_of_ne fun i hi hh => Classical.byContradiction fun h => hh (absent f g (hs hi) h X 1)]
  apply (abs_sum_le_sum_abs ..).trans
  have h₁ (i) (hi : i ∈ (line H m k).filter fun i => p^3 ∣ residual n i) :
      |skip 1 n Z X p i| ≤ 2^K := by
    have h := out_odd (c:=1) (Or.inr ⟨rfl,f⟩) g (hs (mem_filter.mp hi).1)
    exact skip_le hz ht (by omega) X 1
  apply (sum_le_sum h₁).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast f.few hz hsz m k)
    (by rw [MainWeight.cap,Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) (by positivity)

theorem approximate (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hsz : (4*(Z*H))^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m)
    (g : works n H p r) (hs : line H m k ⊆ line H (p^2) r) :
    |∑ i ∈ line H m k, (observe c n Z X p i-modelQ c n Z X)| ≤
      |sumD c n H m k p Z X| + 8*(p:ℚ)^2*(cap K:ℚ) := by
  have h₁ := obs_error f hg.1 ht hsz g hs X
  have h₂ := model_error f hg ht hx hsz hm hk
  rw [← as_terms hg.1]
  have h₃ := abs_nonneg (α:=ℚ) (modelQ c n Z X-mainOff c n Z X p)
  rw [sum_sub_distrib] at h₁
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (line H m k).card),← abs_mul,mul_sub] at h₂
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,
    le_abs_self ((∑ i ∈ line H m k, seen c n Z X p i)-(line H m k).card*mainOff c n Z X p),
    neg_le_abs ((∑ i ∈ line H m k, seen c n Z X p i)-(line H m k).card*mainOff c n Z X p)]

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem late_sum (hj : Flex.atLeast K s ≤ j) (hg : Fine K (cutoff j))
    (ht : 8*n+1 ≤ cutoff j^K) (hz : cutoff j ≤ 8*n+1) (hx : X ≤ cutoff j^K)
    (hm : Refine.extendsBy (cutoff j) (p^2) m) (hk : k < m)
    (hw : 16*p^2 ≤ start H m K s j)
    (hv : H/(m:ℚ)/2^(240*j+124+s) < |sumD c n H m k p (cutoff j) X| + 8*(p:ℚ)^2*(cap K:ℚ)) :
    start H m K s j < X ∧ Big c n H (cutoff j) p m k (start H m K s j) X := by
  let W := start H m K s j
  let δ := H/(m:ℚ)/2^(240*j+124+s+1)
  have hp : 0 < m := by omega
  have hd := start_bound hp s j H K
  have hb : 16*(p:ℚ)^2*(cap K:ℚ) ≤ (W:ℚ)*cap K := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hw) (Nat.cast_nonneg _)
  have h₁ : 2*δ < |sumD c n H m k p (cutoff j) X| + 8*(p:ℚ)^2*(cap K:ℚ) := by
    apply lt_of_eq_of_lt _ hv
    unfold δ
    rw [pow_succ];field_simp
  have h₂ : 32*(p:ℚ)^2*(cap K:ℚ) ≤ δ := by unfold W at hb;unfold δ;linarith only [hb,hd]
  have hs (Y) (ha : Y ≤ X) (hb : Y ≤ W) : |sumD c n H m k p (cutoff j) Y| ≤ δ :=
    (small_sumD hg ht (ha.trans hx) hm hk H c).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)) (by norm_num)).trans hd)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have hw' : W < X := lt_of_not_ge fun he => by linarith only [hs X le_rfl he,h₁,h₂,hδ]
  refine ⟨hw',?_⟩
  rw [Divide.split hw'.le] at h₁
  have he : Flex.errorSize n H m ≤ δ := div_le_div_of_nonneg_left
    (by positivity) (by positivity) (by exact_mod_cast Flex.log_le hj hz)
  unfold Big
  change Flex.errorSize n H m / 2 < |∑ d ∈ interval (cutoff j) p W X, term c n H m k d|
  linarith only [he,h₁,h₂,hs W hw'.le le_rfl,abs_add_le (sumD c n H m k p (cutoff j) W)
    (∑ d ∈ interval (cutoff j) p W X, term c n H m k d),hδ]


theorem branch.le (f : branch c n Z p) : (p^2)^1000 ≤ (8*n+1)^101 := by
  rcases f with rfl|⟨_,f⟩
  · rw [one_pow,one_pow]; exact Nat.one_le_pow _ _ (by omega)
  have hp := f.prime.pos
  rw [← pow_mul]
  have h : (p:ℝ)^2000 ≤ (↑(8*n+1:ℕ):ℝ)^101 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have ht := f.hi
    unfold unit at ht
    linarith only [ht,Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)]
  exact_mod_cast h

theorem total_step (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) :
    (p^2 * Z^(4*s+498))^1000 ≤ (8*n+1)^135 := by
  rw [mul_pow,← pow_mul Z,show 135=101+34 by rfl,pow_add (8*n+1) 101 34]
  refine Nat.mul_le_mul f.le (le_trans ?_ (Nat.pow_le_pow_left hn 34))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem room_length (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) (hh : (8*n+1)^249 ≤ H^1000) :
    p^2*Z^(4*s+498) ≤ H := by
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  exact (total_step f hs hz hn).trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans hh)

set_option maxHeartbeats 500000 in
theorem bound_start (g : Room n H p j K s) (f : branch c n (cutoff j) p)
    (hj : Flex.atLeast K s ≤ j) (hs : 10000 ≤ s) (hn : cutoff j^(120*s) ≤ 8*n+1)
    (hh : (8*n+1)^249 ≤ H^1000) (hp : 0 < m) (hm : m ≤ p^2*cutoff j^(4*s)) :
    16 ≤ start H m K s j ∧ (8*n+1)^114 ≤ (start H m K s j)^1000 := by
  have hb : 0 < Joint.budget K s j := by unfold Joint.budget MainWeight.cap; positivity
  have ht := adjusted hj hm
  have hw : 16 ≤ start H m K s j :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hp hb)).mpr (ht.trans g.length)
  refine ⟨hw,?_⟩
  let W := start H m K s j
  have hu : H ≤ W * (p^2*cutoff j^(4*s+498)) := by
    apply le_trans (Nat.lt_mul_div_succ H (Nat.mul_pos hp hb)).le
    change _*(W+1) ≤ _
    apply le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [mul_comm W,mul_comm 16,mul_assoc (m*_)]
    exact Nat.mul_le_mul_left _ (by unfold W;omega)
  have he := hh.trans (Nat.pow_le_pow_left hu 1000)
  rw [mul_pow] at he
  have h₁ := he.trans (Nat.mul_le_mul_left _ (total_step f hs (cutoff_le j) hn))
  rw [show 249 = 114+135 by rfl,pow_add] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pow_pos (Nat.succ_pos (8*n)) 135)


end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
open Divide (Spec lower_power)
def Peak (n c : ℕ) := ∃ H Z p m k D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ k < m ∧
  (∀ i ∈ line H m k, p^2 ∣ residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧ (∃ K, Fine K Z ∧ 8*n+1 ≤ Z^K ∧ cap K ≤ Nat.log 2 (8*n+1)+1) ∧ Big c n H Z p m k D X

theorem roomP (h : Spec n H j K s) (f : branch c n (cutoff j) p) : Room n H p j K s :=
  ⟨h.toBase,room_length f h.momentum.min (cutoff_le j) h.scale h.len_min,h.momentum,
    by have := h.momentum.min;have := h.exactK;omega,h.valid⟩
theorem induce (h : Spec n H j K s) (f : branch c n (cutoff j) p)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) : Peak n c := by
  have hz := cutoff_le j
  have ht := MainWeight.size_of_gap hz h.space
  have hw : ∃ r, works n H p r := by
    rcases f with rfl|⟨_,f⟩
    · exact ⟨0,by decide,fun _ _ => by rw [one_pow];apply one_dvd⟩
    exact f.lift ht
  obtain ⟨r,g⟩ := hw
  have h' := roomP h f
  obtain ⟨X,hx,m,hm,he,k,hk,_,hs,hv⟩ := transfer h' f g hn hc hp hh hf
  have hc : p^2 ∣ m := by obtain ⟨a,_,ha⟩ := he;exact ⟨a,ha⟩
  have h₁ := hx.trans ((MainWeight.root_bound hn).trans h.roof)
  have h₂ := hv.trans_le (approximate f h.valid h.roof h₁ h.space hc hk g hs)
  have hp : 0 < m := Nat.zero_lt_of_lt hk
  obtain ⟨hw,hw'⟩ := bound_start h' f h.late h.momentum.min h.scale h.len_min hp hm
  have hz' : cutoff j ≤ 8*n+1 :=
    (Nat.le_self_pow (by have := h.momentum.min; omega) _).trans h.scale
  have hs₁ : 16^1000 ≤ 8*n+1 := by
    have hu : 16 ≤ cutoff j ^ 4 := Nat.pow_le_pow_left hz 4
    apply (Nat.pow_le_pow_left hu 1000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by have := h.momentum.min;omega)).trans h.scale
  have hw₀ : 16*p^2 ≤ start H m K s j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul hs₁ f.le).trans
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hw'
  obtain ⟨hd,hv'⟩ := late_sum h.late h.valid h.roof hz' h₁ he hk hw₀ h₂
  have he₁ : 2^j ≤ Nat.log 2 (8*n+1) := Nat.le_log_of_pow_le (by decide) hz'
  have he₂ : cap K ≤ Nat.log 2 (8*n+1)+1 := by
    have ht := h.late
    unfold Flex.atLeast at ht
    apply le_trans _ (he₁.trans (Nat.le_succ _))
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*(K+7)+1 ≤ j)
  refine ⟨H,cutoff j,p,m,k,start H m K s j,X,h.space,h.len_min,hz,f,he,hk,
    fun i hi => g.2 i (hs hi),?_,hw',hd,hx,⟨K,h.valid,h.roof,he₂⟩,hv'⟩
  apply le_trans _ (total_step f h.momentum.min hz h.scale)
  exact Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) (by omega)))) _
theorem decide_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : Peak n 1 ∨ Peak n 2 := by
  have hl : 10 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
  rcases first g hl hv with ⟨p,hp⟩|hR
  · rcases second g hp with ⟨R,hR⟩|hR
    · exact Or.inl (induce ga (Or.inr ⟨rfl,hp⟩) g.small (Or.inl rfl) hR hh hf)
    have ht : tol q ≤ 0.008 := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
        (pow_le_pow_right₀ (by norm_num) (by have := gb.momentum.min;omega : 7 ≤ q)))
      norm_num
    rw [← show top n 1 = 8*n+1 by simp [top]] at hR
    exact Or.inr (induce gb (Or.inl rfl) g.small (Or.inr rfl) hR ht hf)
  rw [← show top n 1 = 8*n+1 by simp [top]] at hR
  exact Or.inl (induce ga (Or.inl rfl) g.small (Or.inl rfl) hR hh hf)

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
open Divide (Spec lower_power)
variable {b₀ : ℕ}
theorem shell (e : deep b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀))
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) (241*b₀)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    Peak n 1 ∨ Peak n 2 := by
  have hb := e.hi
  have h₁ := base_step hb hn hn' hz.wide
  have h₂ := base_second hb hn hn' hy.wide
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  have hg : Stage n (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨by have h := h₁.len; have := MainWeight.size_of_gap hz.ready.fine.1 h₁.space
        exact le_trans (by omega) ((Nat.le_self_pow (by decide : 4≠0) _).trans this),
      hz.log,fit hb hn,order ..,hz.ready.fine,hy.ready,by positivity,by positivity,
      h₁.roof,h₂.roof,hz.cells,hz.small⟩
  have hrel := relative hb hn
  have g : Setup (n) (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨hg,hrel,hlog.trans hrel,hstab,by omega⟩
  obtain ⟨H,hH,hn₁,hn₂⟩ := Flex.maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := Flex.near (h₂.len.trans_le hH) hn₂
  have hs := lower_power hn
  have he := e.min
  have h₀ := large_H (cutoff_le _) ((Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (cutoff_le _)) (by omega : 10000 ≤ 120*b₀)).trans hs) hn₃
  have gs : Spec n H (j+d) (241*b₀) b₀ :=
    ⟨Flex.enlarge h₂ le_rfl hH hn₁,h₀,hs,hy.ready.fine,e,rfl,hj.trans (Nat.le_add_right _ d)⟩
  have ht : cutoff j^(120*(2^d*b₀)) ≤ 8*n+1 := scale_shift hs
  have ge : Spec n H j (2^d*(241*b₀)) (2^d*b₀) :=
    ⟨Flex.enlarge h₁ (order j d) hH hn₁,h₀,ht,hz.ready.fine,
      le_trans e (Nat.le_mul_of_pos_left _ (by positivity)),by ring,hj'⟩
  have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
  exact decide_peak g ge gs hv (hh.trans hd) hf

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem asymptotic {b₀ : ℕ} (e : deep b₀) :
    ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 := by
  have hb := e.hi
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  obtain ⟨j₅,h₅⟩ := big_width (by positivity : 0 < 241*b₀)
  let J := j₅+ j₁+j₂+j₃+j₄+Flex.atLeast (241*b₀) b₀+Flex.atLeast (2^d*(241*b₀)) (2^d*b₀)
  refine ⟨threshold b₀ (J+d),?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₅ _ (le_trans (by omega) (Bands.index_le j))) hf (by omega) (by omega)

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 :=
  asymptotic (b₀:=120*2^2305+124) le_rfl


end
end A262954.LongLine

namespace A262954.Strong
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (interval)
open LongLine (branch)
open Spectrum
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 1200
theorem width_ok (hb : wide B) (hl : B^246000 ≤ M) (hm : m^1000 ≤ M^135)
    (hh : M^249 ≤ H^1000) (hp : 0 < m) (hn : 0 < M) (r : ℕ) :
    M^112 ≤ mesh B (len m H r)^1000 := by
  let W := mesh B (len m H r)
  have hb' := hb.1
  have h : 0 < W := (mesh_spec hb (span_ok hl
    (hm.trans (Nat.pow_le_pow_right hn (by decide))) hh hp hn r)).1
  have h₀ : 2^1000 ≤ M := (Nat.pow_le_pow_left (by omega : 2 ≤ B) 1000).trans
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans hl)
  have he : H ≤ m*(2*W*B^246) := by
    by_contra! hv
    have hu : 2*W*B^246 ≤ len m H r := len_lower hp hv.le
    have ht : 2*W ≤ W := (Nat.le_div_iff_mul_le (by positivity : 0 < B^246)).mpr hu
    omega
  have he' := hh.trans (Nat.pow_le_pow_left he 1000)
  simp only [mul_pow,← pow_mul B] at he'
  have ht := he'.trans (Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₀) hl))
  have hu : M^137*M^112 ≤ M^137*W^1000 := by
    rw [← pow_add]
    exact ht.trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_left hu (pow_pos hn _)

def Burst (n c : ℕ) := ∃ H Z p m r D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ r < m ∧
  (∀ i ∈ line H m r, p^2 ∣ Sift.residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧
  let S := interval Z p D X
  let W := mesh (bits n) (len m H r)
  (8*n+1)^112 ≤ W^1000 ∧ ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖

theorem fromPeak (hn : 2 ≤ n) (hb : wide (bits n)) (hl : bits n^246000 ≤ 8*n+1)
    (h : LongLine.Peak n c) : Burst n c := by
  obtain ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,⟨K,hg,hk,hc⟩,hv⟩ := h
  have ha := span_ok hl (hm.trans (Nat.pow_le_pow_right (by omega) (by decide))) h₂ (Nat.zero_lt_of_lt hr) (by omega) r
  refine ⟨H,Z,p,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,width_ok hb hl hm h₂ (Nat.zero_lt_of_lt hr) (by omega) r,?_⟩
  have ht : interval Z p D X ⊆ roughSet Z X := by
    intro d h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    exact mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hg⟩
  exact launch (good hz he D X) ht hg hk (hx.trans (root_bound hn)) hr
    (size_of_gap hz h₁) hb hc ha hv

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Burst n 1 ∨ Burst n 2 := by
  obtain ⟨N,hN⟩ := LongLine.main
  obtain ⟨M,hM⟩ := eventual
  refine ⟨N+M+2,?_⟩
  intro n hn hf
  obtain ⟨hb,hl⟩ := hM n (by omega)
  exact (hN n (by omega) hf).imp
    (fromPeak (by omega) hb hl) (fromPeak (by omega) hb hl)

end
end A262954.Strong

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem price_small (hk : 0 < K) (hl : 0 < L) (hz : 1 < Z) :
    Joint.price K L * (K*Real.log Z) ≤ width Z L / 8 := by
  have hw := width_pos hz hl
  have ht : 4*(L:ℝ)*K ≤ cells K L := by unfold Joint.cells;push_cast;linarith
  have hp : 0 < (cells K L:ℝ) := by exact_mod_cast cells_pos K L
  have hh : spare L * (4*L*K:ℝ) ≤ (cells K L:ℝ)/8 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (spare_small L)
      (by positivity : (0:ℝ) ≤ 4*L*K),hp]
  rw [Joint.price,width,div_mul_eq_mul_div,div_le_iff₀ hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (x:=(Z:ℝ)) (by exact_mod_cast (show 1 ≤ Z by omega)))]

open Divide (field_lower nonrich)

theorem pivot_sum (ht : 0 ≤ t) (hz : 1 < Z) (hk : 0 < K) (hl : 0 < L)
    (hu : t+width Z L ≤ K*Real.log Z) (hv : 2*(50+2*surplus) ≤ width Z L) :
    2*Joint.price K L ≤ ∑ p ∈ fieldP t (width Z L), 1/(p:ℝ) := by
  have hh : 0 < K*Real.log Z := mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hz))
  apply le_of_mul_le_mul_right _ hh
  have he := field_lower ht (width_pos hz hl) hv
  rw [sum_mul]
  have hh' := sum_le_sum (s:=fieldP t (width Z L)) (fun p hp =>
    mul_le_mul_of_nonneg_left ((inP hp).2.2.2.trans hu)
      (by positivity : (0:ℝ) ≤ 1/(p:ℝ)))
  apply le_trans _ hh'
  rw [show (∑ p ∈ fieldP t (width Z L), 1/(p:ℝ)*Real.log p) =
      (∑ p ∈ fieldP t (width Z L), g p*Real.log p)/2 by
        rw [sum_div]
        apply sum_congr rfl
        intro p _
        unfold g
        ring]
  linarith only [he,price_small hk hl hz]

theorem rich_subset (hh : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ Z<p)
    (hz : 1 < Z) (hl : 2*Joint.price K L ≤ ∑ p ∈ P, 1/(p:ℝ))
    (he : (∑ p ∈ P, Joint.excess (gauss n) p) < Joint.price K L) :
    ∃ T ⊆ P, (∀ p ∈ T, 2 ≤ (blocked n p).card) ∧ Joint.price K L ≤ ∑ p ∈ T, 1/(p:ℝ) := by
  let T := P.filter (fun p => 2 ≤ (blocked n p).card)
  have ht : T ⊆ P := filter_subset ..
  have hsub : (∑ p ∈ P \ T, 1/(p:ℝ)) ≤ ∑ p ∈ P, Joint.excess (gauss n) p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=P) (t:=T)) ?_)
    · refine sum_le_sum fun p hp => nonrich (hh p (mem_sdiff.mp hp).1).2.1 ?_
      by_contra! h
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    · intro p hp _
      obtain ⟨hp,h₁,h₂⟩ := hh p hp
      exact Joint.e_nn (gauss_valid hz p n) (mem_ps.mpr ⟨h₂,le_rfl,hp⟩)
  refine ⟨T,ht,fun _ hp => (mem_filter.mp hp).2,?_⟩
  rw [sum_sdiff_eq_sub ht] at hsub
  linarith

theorem many_size (g : Setup n Z Y K L) {T : Finset ℕ}
    (hf : ∀ p ∈ T, Factor n Z p) (ht : Joint.price K L ≤ ∑ p ∈ T, 1/(p:ℝ)) :
    (8*n+1)^498 ≤ T.card^10000 := by
  have hz : 0 < Z := Nat.zero_lt_of_lt g.fine.1
  have hc : 1 ≤ Joint.price K L * Z := le_trans
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) g.cells
  have h₁ : 1 ≤ ∑ p ∈ T, (Z:ℝ)/p := by
    have h := hc.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [sum_mul] at h
    simpa only [one_div,inv_mul_eq_div] using h
  have hT : T.Nonempty := by
    by_contra! hh
    norm_num [hh] at h₁
  let a := T.min' hT
  have hf' := hf a (min'_mem _ _)
  have ha := hf'.prime.pos
  have h₂ : 1 ≤ (T.card:ℝ)*(Z/a:ℝ) := by
    apply h₁.trans
    simpa using sum_le_card_nsmul T (fun p => (Z:ℝ)/p) ((Z:ℝ)/a) (fun p hp =>
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast min'_le _ _ hp))
  have hc' : (a:ℝ) ≤ T.card*Z := by
    rwa [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (a:ℝ)),one_mul] at h₂
  have htc := card_pos.mpr hT
  have hh := Real.log_le_log (by positivity) hc'
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  have he : (↑(8*n+1:ℕ):ℝ)^498 ≤ (T.card:ℝ)^10000 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    have hl := hf'.lo
    have hu := g.logs
    unfold unit at hl hu
    linarith only [hh,hl,hu]
  exact_mod_cast he

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem many_first (g : Setup n Z Y K L) (hl : 10 ≤ L)
    (hv : 2*(50+2*surplus) ≤ width Z L) :
    (∃ T : Finset ℕ, (8*n+1)^498 ≤ T.card^10000 ∧ ∀ p ∈ T, Factor n Z p) ∨ Test 1 n Z (root n) (8*n+1) (gain K L / 2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pivot_range g hl
  have ht := le_trans (by linarith only [g.log] : 0 ≤ Real.log Z) h₁
  have hu (p) (hp : p ∈ fieldP (pivot n Z) (width Z L)) : Z < p := by
    have he := (Real.log_lt_log_iff (by exact_mod_cast (Nat.zero_lt_of_lt g.fine.1) : (0:ℝ)<Z)
      (by exact_mod_cast (inP hp).1.pos)).mp (h₁.trans_lt (inP hp).2.2.1)
    exact_mod_cast he
  rcases lt_or_ge (∑ p ∈ fieldP (pivot n Z) (width Z L), Joint.excess (gauss n) p)
      (Joint.price K L) with he|he
  · obtain ⟨T,hT,hf,hs⟩ := rich_subset
      (fun p hp => ⟨(inP hp).1,(inP hp).2.1,hu p hp⟩)
      g.fine.1 (pivot_sum ht g.fine.1 g.posK g.posL h₄ hv) he
    have hF (p) (hp : p ∈ T) : Factor n Z p := by
      obtain ⟨h₅,h₆,h₇,h₈⟩ := inP (hT hp)
      exact ⟨h₅,h₆,hu p (hT hp),hf p hp,h₇.le,h₂.trans h₇.le,h₈.trans h₃⟩
    exact .inl ⟨T,many_size g hF hs,hF⟩
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  refine Or.inr ⟨hr,?_⟩
  intro A i hi
  obtain ⟨ha,hb,hc,hd⟩ := MainWeight.ends g.small hi
  refine ⟨ha,hb,hc,hd,?_⟩
  let X := leftEnd (root n) A i
  have ht₁ := Real.log_le_log (by exact_mod_cast hr : (0:ℝ)<root n)
    (by exact_mod_cast (left_box hr hi).1 : (root n:ℝ)≤X)
  have ht₂ := Real.log_le_log (by exact_mod_cast ha : (0:ℝ)<X)
    (by exact_mod_cast hb : (X:ℝ)≤↑(4*root n:ℕ))
  have hw := g.short hl
  rw [Nat.cast_ofNat] at hw
  have hf : (10:ℕ)*(pivot n Z + width Z L) ≤ Real.log X := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₁,(log_root n).1,hw,g.log]
  have hf' : Real.log X ≤ (10:ℕ)*pivot n Z + Real.log Z := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₂,(log_root n).2,g.log]
  have hs : fieldP (pivot n Z) (width Z L) ⊆ ps Z X := by
    intro p hp
    have hh := (Real.log_le_log_iff (by exact_mod_cast (inP hp).1.pos : (0:ℝ)<p)
      (by exact_mod_cast ha : (0:ℝ)<X)).mp ((inP hp).2.2.2.trans (by
        rw [Nat.cast_ofNat] at hf;linarith only [hf,ht,width_pos g.fine.1 g.posL]))
    exact mem_ps.mpr ⟨hu p hp,by exact_mod_cast hh,(inP hp).1⟩
  have hv' := (MainWeight.root_bound g.small).trans g.big
  have h₅ := gain_bound g.posK g.fine ha g.big (hb.trans hv') g.posL hl hs
    (fun p h => ⟨(inP h).2.2.1.le,(inP h).2.2.2⟩) ht he g.cells hf hf'
  linarith only [h₅,pos_one g.posK g.fine hc g.big (hd.trans hv'),g.power]



open Divide (Spec lower_power)
def atPrime (n c p : ℕ) := ∃ H Z m k D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ k < m ∧
  (∀ i ∈ line H m k, p^2 ∣ residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧ (∃ K, Fine K Z ∧ 8*n+1 ≤ Z^K ∧ cap K ≤ Nat.log 2 (8*n+1)+1) ∧ Big c n H Z p m k D X

theorem line_induce (h : Spec n H j K s) (f : branch c n (cutoff j) p)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) : atPrime n c p := by
  have hz := cutoff_le j
  have ht := MainWeight.size_of_gap hz h.space
  have hw : ∃ r, works n H p r := by
    rcases f with rfl|⟨_,f⟩
    · exact ⟨0,by decide,fun _ _ => by rw [one_pow];apply one_dvd⟩
    exact f.lift ht
  obtain ⟨r,g⟩ := hw
  have h' := roomP h f
  obtain ⟨X,hx,m,hm,he,k,hk,_,hs,hv⟩ := transfer h' f g hn hc hp hh hf
  have hc : p^2 ∣ m := by obtain ⟨a,_,ha⟩ := he;exact ⟨a,ha⟩
  have h₁ := hx.trans ((MainWeight.root_bound hn).trans h.roof)
  have h₂ := hv.trans_le (approximate f h.valid h.roof h₁ h.space hc hk g hs)
  have hp : 0 < m := Nat.zero_lt_of_lt hk
  obtain ⟨hw,hw'⟩ := bound_start h' f h.late h.momentum.min h.scale h.len_min hp hm
  have hz' : cutoff j ≤ 8*n+1 :=
    (Nat.le_self_pow (by have := h.momentum.min; omega) _).trans h.scale
  have hs₁ : 16^1000 ≤ 8*n+1 := by
    have hu : 16 ≤ cutoff j ^ 4 := Nat.pow_le_pow_left hz 4
    apply (Nat.pow_le_pow_left hu 1000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by have := h.momentum.min;omega)).trans h.scale
  have hw₀ : 16*p^2 ≤ start H m K s j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul hs₁ f.le).trans
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hw'
  obtain ⟨hd,hv'⟩ := late_sum h.late h.valid h.roof hz' h₁ he hk hw₀ h₂
  have he₁ : 2^j ≤ Nat.log 2 (8*n+1) := Nat.le_log_of_pow_le (by decide) hz'
  have he₂ : cap K ≤ Nat.log 2 (8*n+1)+1 := by
    have ht := h.late
    unfold Flex.atLeast at ht
    apply le_trans _ (he₁.trans (Nat.le_succ _))
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*(K+7)+1 ≤ j)
  refine ⟨H,cutoff j,m,k,start H m K s j,X,h.space,h.len_min,hz,f,he,hk,
    fun i hi => g.2 i (hs hi),?_,hw',hd,hx,⟨K,h.valid,h.roof,he₂⟩,hv'⟩
  apply le_trans _ (total_step f h.momentum.min hz h.scale)
  exact Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) (by omega)))) _

def batch (F : ℕ → ℕ → ℕ → Prop) (n : ℕ) := F n 1 1 ∨ F n 2 1 ∨
  ∃ T : Finset ℕ, (8*n+1)^498 ≤ T.card^10000 ∧ ∀ p ∈ T, p.Prime ∧ p%4=3 ∧
    499*unit (8*n+1) ≤ Real.log p ∧ Real.log p ≤ 501*unit (8*n+1) ∧ F n 1 p

theorem many_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : batch atPrime n := by
  have hl : 10 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
  by_cases h₀ : Test 2 n (cutoff i) (root n) (8*n+1) 0.008
  · have ht : tol q ≤ 0.008 := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
        (pow_le_pow_right₀ (by norm_num) (by have := gb.momentum.min;omega : 7 ≤ q)))
      norm_num
    rw [← show top n 1 = 8*n+1 by simp [top]] at h₀
    exact .inr (.inl (line_induce gb (.inl rfl) g.small (.inr rfl) h₀ ht hf))
  rcases many_first g hl hv with ⟨T,ht,hT⟩|hR
  · refine .inr (.inr ⟨T,ht,?_⟩)
    intro p hp
    have h := hT p hp
    obtain ⟨R,hR⟩ := (second g h).resolve_right h₀
    exact ⟨h.prime,h.red,h.lo,h.hi,line_induce ga (.inr ⟨rfl,h⟩) g.small (.inl rfl) hR hh hf⟩
  rw [← show top n 1 = 8*n+1 by simp [top]] at hR
  exact Or.inl (line_induce ga (Or.inl rfl) g.small (Or.inl rfl) hR hh hf)

end
end A262954.LongLine

namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
open Divide (Spec lower_power)
variable {b₀ : ℕ}
theorem batch_shell (e : deep b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀))
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) (241*b₀)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    batch atPrime n := by
  have hb := e.hi
  have h₁ := base_step hb hn hn' hz.wide
  have h₂ := base_second hb hn hn' hy.wide
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  have hg : Stage n (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨by have h := h₁.len; have := MainWeight.size_of_gap hz.ready.fine.1 h₁.space
        exact le_trans (by omega) ((Nat.le_self_pow (by decide : 4≠0) _).trans this),
      hz.log,fit hb hn,order ..,hz.ready.fine,hy.ready,by positivity,by positivity,
      h₁.roof,h₂.roof,hz.cells,hz.small⟩
  have hrel := relative hb hn
  have g : Setup (n) (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨hg,hrel,hlog.trans hrel,hstab,by omega⟩
  obtain ⟨H,hH,hn₁,hn₂⟩ := Flex.maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := Flex.near (h₂.len.trans_le hH) hn₂
  have hs := lower_power hn
  have he := e.min
  have h₀ := large_H (cutoff_le _) ((Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (cutoff_le _)) (by omega : 10000 ≤ 120*b₀)).trans hs) hn₃
  have gs : Spec n H (j+d) (241*b₀) b₀ :=
    ⟨Flex.enlarge h₂ le_rfl hH hn₁,h₀,hs,hy.ready.fine,e,rfl,hj.trans (Nat.le_add_right _ d)⟩
  have ht : cutoff j^(120*(2^d*b₀)) ≤ 8*n+1 := scale_shift hs
  have ge : Spec n H j (2^d*(241*b₀)) (2^d*b₀) :=
    ⟨Flex.enlarge h₁ (order j d) hH hn₁,h₀,ht,hz.ready.fine,
      le_trans e (Nat.le_mul_of_pos_left _ (by positivity)),by ring,hj'⟩
  have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
  exact many_peak g ge gs hv (hh.trans hd) hf

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem batch_asymptotic {b₀ : ℕ} (e : deep b₀) :
    ∃ N, ∀ n ≥ N, ¬GoalAt n → batch atPrime n := by
  have hb := e.hi
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  obtain ⟨j₅,h₅⟩ := big_width (by positivity : 0 < 241*b₀)
  let J := j₅+ j₁+j₂+j₃+j₄+Flex.atLeast (241*b₀) b₀+Flex.atLeast (2^d*(241*b₀)) (2^d*b₀)
  refine ⟨threshold b₀ (J+d),?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact batch_shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₅ _ (le_trans (by omega) (Bands.index_le j))) hf (by omega) (by omega)

theorem batch_main : ∃ N, ∀ n ≥ N, ¬GoalAt n → batch atPrime n :=
  batch_asymptotic (b₀:=120*2^2305+124) le_rfl


end
end A262954.LongLine

namespace A262954.Strong
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (interval)
open LongLine (branch)
open Spectrum
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 1200
def Event (n c p : ℕ) := ∃ H Z m r D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ r < m ∧
  (∀ i ∈ line H m r, p^2 ∣ Sift.residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧
  let S := interval Z p D X
  let W := mesh (bits n) (len m H r)
  (8*n+1)^112 ≤ W^1000 ∧ ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖

theorem fromLine (hn : 2 ≤ n) (hb : wide (bits n)) (hl : bits n^246000 ≤ 8*n+1)
    (h : LongLine.atPrime n c p) : Event n c p := by
  obtain ⟨H,Z,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,⟨K,hg,hk,hc⟩,hv⟩ := h
  have ha := span_ok hl (hm.trans (Nat.pow_le_pow_right (by omega) (by decide))) h₂ (Nat.zero_lt_of_lt hr) (by omega) r
  refine ⟨H,Z,m,r,D,X,h₁,h₂,hz,f,he,hr,hs,hm,hd,hd',hx,width_ok hb hl hm h₂ (Nat.zero_lt_of_lt hr) (by omega) r,?_⟩
  have ht : interval Z p D X ⊆ roughSet Z X := by
    intro d h
    obtain ⟨h,_⟩ := mem_filter.mp h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    exact mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2,hg⟩
  exact launch (good hz he D X) ht hg hk (hx.trans (root_bound hn)) hr
    (size_of_gap hz h₁) hb hc ha hv

theorem simultaneous : ∃ N, ∀ n ≥ N, ¬GoalAt n → LongLine.batch Event n := by
  obtain ⟨N,hN⟩ := LongLine.batch_main
  obtain ⟨M,hM⟩ := eventual
  refine ⟨N+M+2,?_⟩
  intro n hn hf
  obtain ⟨hb,hl⟩ := hM n (by omega)
  have h (c p) := fromLine (n:=n) (c:=c) (p:=p) (by omega) hb hl
  rcases hN n (by omega) hf with ht|ht|⟨T,ht,hT⟩
  · exact .inl (h _ _ ht)
  · exact .inr (.inl (h _ _ ht))
  refine .inr (.inr ⟨T,ht,?_⟩)
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hT p hp
  exact ⟨h₁,h₂,h₃,h₄,h _ _ h₅⟩

end
end A262954.Strong

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def tilt (p n : ℕ) : ℝ := (DivSum.chi 2 p:ℝ) * RootMoment.bias p n

theorem tilt_le (hp : p ∈ primesTo Q) (n : ℕ) : |tilt p n| ≤ 4/(p:ℝ) := by
  obtain ⟨_,h₁,h₂⟩ := mem_primesTo.mp hp
  have ht : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid h₁ h₂).2.1
  have hh : |(DivSum.chi 2 p:ℝ)|=1 := by unfold DivSum.chi;split <;> norm_num
  rw [tilt,abs_mul,hh,one_mul,RootMoment.bias,abs_div,abs_of_nonneg (a:=(p:ℝ)) (Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card],by linarith⟩) (Nat.cast_nonneg _)

theorem tilt_congr {a b : ℕ} (he : a ≡ b [MOD p]) : tilt p a = tilt p b := by
  rw [tilt,tilt,RootMoment.bias_congr he]

theorem prime_odd (hp : p ∈ primesTo Q) : p.Coprime 2 :=
  (Nat.coprime_primes (mem_primesTo.mp hp).2.1 Nat.prime_two).mpr (mem_primesTo.mp hp).2.2

theorem count_root (hp : p ∈ primesTo Q) (hs : p.Coprime s) (u r : ℕ) :
    ∑ j ∈ range p, (if 8*r^4 ≡ 8*(u+s*j)+1 [MOD p] then (1:ℝ) else 0) = 1 := by
  have h₈ : p.Coprime 8 := by
    simpa using (prime_odd hp).pow_right 3
  have hl := Nat.mod_lt (8*r^4) (mem_primesTo.mp hp).2.1.pos
  obtain ⟨a,ha,he⟩ := index_residue (a:=8*u+1) (Nat.coprime_mul_iff_right.mpr ⟨h₈,hs⟩) hl
  have ho (j : ℕ) (hj : j ∈ range p) :
      8*r^4 ≡ 8*(u+s*j)+1 [MOD p] ↔ j = a := by
    rw [Nat.ModEq,show 8*(u+s*j)+1=8*u+1+8*s*j by ring,eq_comm,he j,
      Nat.mod_eq_of_lt (mem_range.mp hj)]
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · exact if_pos ((ho a (mem_range.mpr ha)).mpr rfl)
  exact fun j hj he => if_neg (fun h => he ((ho j hj).mp h))

theorem zero_prog (hp : p ∈ primesTo Q) (hs : p.Coprime s) (u : ℕ) :
    ∑ j ∈ range p, tilt p (u+s*j) = 0 := by
  have he : ∑ j ∈ range p, ((blocked (u+s*j) p).card:ℝ) = p := by
    simp only [blocked,← sum_boole]
    rw [sum_comm]
    simp only [count_root hp hs,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp only [tilt,← mul_sum,RootMoment.bias,← sum_div,sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul,
    mul_one,sub_self,zero_div,mul_zero]


open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)

def drift (S : Finset ℕ) (n : ℕ) := ∑ p ∈ S, tilt p n

def piece (f : Fin k → ℕ) (n : ℕ) := ∏ i, tilt (f i) n

theorem expand (S : Finset ℕ) (k n : ℕ) :
    drift S n ^ k = ∑ f ∈ tuples k S, piece f n := by
  simpa only [drift,tuples,piece,prod_const,card_univ,Fintype.card_fin] using
    (prod_univ_sum (fun _ : Fin k => S) (fun _ q => tilt q n))

theorem piece_congr {f : Fin k → ℕ} (he : a ≡ b [MOD ∏ i, f i]) :
    piece f a = piece f b :=
  prod_congr rfl fun _ hi => tilt_congr (he.of_dvd (dvd_prod_of_mem f hi))

theorem zero_piece (hp : p ∈ primesTo Q) {f : Fin k → ℕ} (hs : p.Coprime (∏ i, f i)) :
    ∑ n ∈ range ((∏ i, f i)*p), piece f n * tilt p n = 0 := by
  rw [rect]
  refine sum_eq_zero fun u _ => ?_
  have he (j : ℕ) : piece f (u+(∏ i, f i)*j) = piece f u :=
    piece_congr (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])
  simp_rw [he,← mul_sum,zero_prog hp hs,mul_zero]

theorem joint_zero (hg : Grid Q U m) (hk : k+1 ≤ m) (hp : p ∈ primesTo Q)
    (hs : S ⊆ primesTo Q) (he : p ∉ S) {f : Fin k → ℕ} (hf : f ∈ tuples k S) :
    ∑ n ∈ range (points U), weight (points U) U.factorial n *
      (piece f n * tilt p n) = 0 := by
  have ht (i : Fin k) := hs (tuples_mem.mp hf i)
  have hc : p.Coprime (∏ i, f i) := Nat.Coprime.prod_right fun i _ =>
    (Nat.coprime_primes (mem_primesTo.mp hp).2.1 (mem_primesTo.mp (ht i)).2.1).mpr
      (fun h => he (h.symm ▸ tuples_mem.mp hf i))
  have hl := (mem_primesTo.mp hp).2.1.pos
  have hq := (mem_primesTo.mp hp).1
  have hd : 0 < (∏ i, f i)*p := mul_pos (prod_pos fun i _ => (mem_primesTo.mp (ht i)).2.1.pos) hl
  have hv : (∏ i, f i)*p ≤ U := by
    have ha : (∏ i, f i) ≤ Q^k := by
      simpa using (prod_le_prod' (s:=univ) (fun i _ => (mem_primesTo.mp (ht i)).1))
    apply (Nat.mul_le_mul ha hq).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (hl.trans_le hq) hk).trans hg.large
  have hu : (∏ i, f i)*p ≤ 16*U := by omega
  exact weight_zero hd ((Nat.dvd_factorial hd hv).trans (dvd_mul_left ..))
    (Nat.mul_le_mul_right U.factorial hu) (points_pos hg.pos) _
    (fun _ _ h => congrArg₂ (· * ·) (piece_congr (h.of_dvd (dvd_mul_right ..)))
      (tilt_congr (h.of_dvd (dvd_mul_left ..)))) (zero_piece hp hc)

theorem linear_zero (hg : Grid Q U m) (hk : k+1 ≤ m) (hp : p ∈ primesTo Q)
    (hs : S ⊆ primesTo Q) (he : p ∉ S) :
    ∑ n ∈ range (points U), weight (points U) U.factorial n *
      (drift S n ^ k * tilt p n) = 0 := by
  simp_rw [expand,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun _ hf => joint_zero hg hk hp hs he hf


end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem sub_pow (x y : ℝ) (k : ℕ) :
    |x^(k+1)-y^(k+1)| ≤ (k+1:ℝ)*|x-y| *(max |x| |y|)^k := by
  let z := max |x| |y|
  have hx : |x| ≤ z := le_max_left _ _
  have hy : |y| ≤ z := le_max_right _ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1+1)-y^(k+1+1) = (x-y)*x^(k+1) + y*(x^(k+1)-y^(k+1)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (abs_nonneg _))
      (mul_le_mul hy ih (abs_nonneg _) ((abs_nonneg _).trans hy))).trans
    unfold z; push_cast; exact le_of_eq (by ring)

theorem drop (x y : ℝ) (k : ℕ) (h : |x-y| ≤ 4/(p:ℝ)) :
    x^(2*k+1)*(x-y) - y^(2*k+1)*(x-y) ≤
      (2*k+1:ℝ)*16*entry p*(x^(2*k)+y^(2*k)) := by
  have h₀ : |x-y|^2 ≤ 16*entry p := by
    apply (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq
    rw [entry,div_pow,div_pow]; ring
  have ha : (max |x| |y|)^(2*k) ≤ x^(2*k)+y^(2*k) := by
    have hx := (even_two_mul k).pow_nonneg x
    have hy := (even_two_mul k).pow_nonneg y
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h,(even_two_mul k).pow_abs];linarith
    · rw [max_eq_left h,(even_two_mul k).pow_abs];linarith
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (sub_pow x y (2*k)) (abs_nonneg _)).trans
  push_cast
  calc
    _ = (2*k+1:ℝ)*|x-y|^2*(max |x| |y|)^(2*k) := by ring
    _ ≤ (2*k+1:ℝ)*(16*entry p)*(x^(2*k)+y^(2*k)) := by
      have := entry_nn p
      have hnn := (abs_nonneg x).trans (le_max_left |x| |y|)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity)) ha (by positivity) (by positivity)
    _ = _ := by ring

def moment (U k : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ range (points U), weight (points U) U.factorial n * drift S n ^ (2*k)

theorem erase_step (hg : Grid Q U (2*(k+1))) (hp : p ∈ S)
    (hs : S ⊆ primesTo Q) :
    (∑ n ∈ range (points U), weight (points U) U.factorial n *
      (drift S n^(2*k+1)*tilt p n)) ≤
      (2*k+1:ℝ)*16*entry p*(moment U k S + moment U k (S.erase p)) := by
  have hz := linear_zero hg (by omega : 2*k+1+1 ≤ 2*(k+1)) (hs hp)
    ((erase_subset p S).trans hs) (notMem_erase p S)
  rw [← sub_zero (∑ n ∈ _, _),← hz,moment,moment,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun n _ => ?_
  have he : tilt p n = drift S n - drift (S.erase p) n := by
    unfold drift
    rw [← add_sum_erase S _ hp,add_sub_cancel_right]
  rw [← mul_sub,← mul_add,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (drop _ _ _ (by rw [← he];exact tilt_le (hs hp) _))
    (weight_nonneg ..)
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem moment_step (hg : Grid Q U (2*(k+1))) (hs : S ⊆ primesTo Q) :
    moment U (k+1) S ≤ ∑ p ∈ S, (2*k+1:ℝ)*16*entry p*(moment U k S + moment U k (S.erase p)) := by
  apply le_trans _ (sum_le_sum (fun p hp => erase_step hg hp hs))
  rw [sum_comm]
  apply le_of_eq
  unfold moment
  apply sum_congr rfl
  intro n _
  rw [← mul_sum,← mul_sum,show 2*(k+1)=2*k+1+1 by omega,pow_succ]
  rfl

theorem moment_le (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) :
    moment U k S ≤ overall U * (64*B/(P:ℝ))^k := by
  induction k generalizing S with
  | zero => simp [moment,all_weight hg.pos]
  | succ k ih =>
    have h' := hg.down hq
    have hB := ih h' hs (by omega) ht
    have hB' (p : ℕ) := ih h' ((erase_subset p S).trans hs) (by omega)
      ((erase_subset p S).trans ht)
    have hz := overall_nn U
    have hl : 2*(k:ℝ)+1 ≤ 2*B := by exact_mod_cast (by omega : 2*k+1 ≤ 2*B)
    let A := overall U * (64*B/(P:ℝ))^k
    have ha : 0 ≤ A := by unfold A; positivity
    apply (moment_step hg hs).trans
    calc
      _ ≤ ∑ p ∈ S, ((2*B:ℝ)*16*(A+A))*entry p := by
        apply sum_le_sum
        intro p _
        have hv := entry_nn p
        apply (mul_le_mul_of_nonneg_left (add_le_add hB (hB' p)) (by positivity :
          0 ≤ (2*k+1:ℝ)*16*entry p)).trans
        change (2*k+1:ℝ)*16*entry p*(A+A) ≤ _
        rw [mul_right_comm _ (entry p)]
        gcongr
      _ ≤ ((2*B:ℝ)*16*(A+A))*(1/P) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (var_max hp ht) (by positivity)
      _ = _ := by unfold A; ring

theorem major (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) :
    ∑ n ∈ range U, drift S n ^ (2*k) ≤ 64*U*(64*B/(P:ℝ))^k := by
  have hl := Nat.factorial_pos U
  have ht' := weighted_major hg.pos hl (show points U=16*U*U.factorial from rfl)
    (fun n => drift S n ^ (2*k)) (fun _ => (even_two_mul k).pow_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U.factorial:ℝ)^2)
  apply (ht'.trans (mul_le_mul_of_nonneg_left (moment_le hg hs hk ht hp hq) (by norm_num))).trans
  unfold overall points
  push_cast
  exact le_of_eq (by ring)

theorem count_bad (hg : Grid Q U (2*k)) (hs : S ⊆ primesTo Q) (hk : k ≤ B)
    (ht : S ⊆ Ioc P Q) (hp : 0<P) (hq : 0<Q) (hb : 0<B)
    (hf : T ⊆ range U) (hd : ∀ n ∈ T, 1/(B:ℝ) ≤ |drift S n|) :
    P^k*T.card ≤ 64*U*(64*B^3)^k := by
  have hl : (T.card:ℝ)*(1/B:ℝ)^(2*k) ≤ ∑ n ∈ range U, drift S n ^ (2*k) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf fun i _ _ => (even_two_mul k).pow_nonneg (drift S i))
    exact sum_le_sum fun n h => by
      rw [← (even_two_mul k).pow_abs (drift S n)]
      exact pow_le_pow_left₀ (by positivity) (hd n h) _
  have he := mul_le_mul_of_nonneg_left (hl.trans (major hg hs hk ht hp hq))
    (show (0:ℝ) ≤ ((P:ℝ)*B^2)^k by positivity)
  have hh : (P:ℝ)^k*T.card ≤ 64*U*(64*(B:ℝ)^3)^k := by
    convert he using 1
    · rfl
    · rw [mul_pow,← pow_mul (B:ℝ),one_div,inv_pow]
      field_simp
    · rw [mul_pow,div_pow,mul_pow,mul_pow]
      field_simp
      <;> ring
  exact_mod_cast hh
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem rate_num (hb : 64 ≤ B) (hj : 8 ≤ j) (hp : B^32 ≤ 2^j)
    (hk : 4 ≤ k) (hl : b < 2*(j+1)*(k+1)) (hh : H^4 ≤ 2^b) :
    H*(64*B^3)^k ≤ (2^j)^k := by
  have ha : (64*B^3)^4 ≤ 2^j := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) 4).trans
    rw [← pow_succ',← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hp
  have he : b+j*k ≤ j*k*4 := by
    nlinarith [Nat.mul_le_mul_right k hj, Nat.mul_le_mul_left j hk]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [mul_pow,pow_right_comm (64*B^3)]
  apply (Nat.mul_le_mul hh (Nat.pow_le_pow_left ha k)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) he

def slice (i j : ℕ) := allP (2^j) \ allP (2^i)
theorem in_slice : p ∈ slice i j ↔ p.Prime ∧ 2^i < p ∧ p ≤ 2^j := by
  simp only [slice,mem_sdiff,mem_allP]
  by_cases hp : p.Prime <;> simp [hp] <;> omega

def bad (B N j : ℕ) := (range N).filter fun n =>
  1/(B:ℝ) ≤ |drift (slice j (j+1)) n|

theorem bad_le (hb : 64 ≤ B) (hb' : b ≤ B) (hj : 8 ≤ j) (hp : B^32 ≤ 2^j)
    (hu : 8*(j+1) ≤ b) (hh : H^4 ≤ 2^b) :
    H*(bad B (2^b) j).card ≤ 64*2^b := by
  let k := b/(2*(j+1))
  have hk : 4 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(j+1))).mpr (by omega)
  have hl : b < 2*(j+1)*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₀ : k ≤ B := (Nat.div_le_self ..).trans hb'
  have hg : Grid (2^(j+1)) (2^b) (2*k) := by
    refine ⟨by positivity,?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : k*(2*(j+1)) ≤ b := Nat.div_mul_le_self _ _
      nlinarith)
  have ht : slice j (j+1) ⊆ primesTo (2^(j+1)) := by
    intro p he
    obtain ⟨h₁,h₂,h₃⟩ := in_slice.mp he
    have : 2 ≤ 2^j := Nat.le_self_pow (by omega) _
    exact mem_primesTo.mpr ⟨h₃,h₁,by omega⟩
  have hs : slice j (j+1) ⊆ Ioc (2^j) (2^(j+1)) :=
    fun _ h => mem_Ioc.mpr (in_slice.mp h).2
  have he := count_bad (T:=bad B (2^b) j) hg ht h₀ hs
    (by positivity) (by positivity) (by omega) (filter_subset ..) (fun n h => (mem_filter.mp h).2)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (64*B^3)^k)
  rw [mul_right_comm H]
  exact (Nat.mul_le_mul_right _ (rate_num hb hj hp hk hl hh)).trans he

theorem drift_next (hi : i ≤ j) (n : ℕ) :
    drift (slice i (j+1)) n = drift (slice i j) n + drift (slice j (j+1)) n := by
  have he : slice i (j+1) = slice i j ∪ slice j (j+1) := by
    ext p
    simp only [in_slice,mem_union]
    have := Nat.pow_le_pow_right (by decide : 0<2) hi
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)
    by_cases hp : p.Prime <;> simp only [hp] <;> simp <;> omega
  rw [he,drift,sum_union]
  · rfl
  · exact disjoint_left.mpr fun p hp hq => (in_slice.mp hq).2.1.not_ge (in_slice.mp hp).2.2

theorem drift_bound (hi : i ≤ j) (hv : ∀ k ∈ Ico i j, n ∉ bad B N k) (hn : n<N) :
    |drift (slice i j) n| ≤ ((j-i:ℕ):ℝ)*(1/B) := by
  induction j,hi using Nat.le_induction with
  | base => simp [drift,slice]
  | succ j hj ih =>
    have hh : |drift (slice j (j+1)) n| ≤ 1/(B:ℝ) :=
      le_of_not_ge fun h => hv j (mem_Ico.mpr ⟨hj,j.lt_succ_self⟩)
        (mem_filter.mpr ⟨mem_range.mpr hn,h⟩)
    specialize ih fun k hk => hv k (mem_Ico.mpr
      ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans j.lt_succ_self⟩)
    rw [drift_next hj,show j+1-i=j-i+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add ih hh)
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem tilt_eq (hp : p ∈ primesTo Q) (n : ℕ) :
    ((Local.b n p:ℚ):ℝ) = tilt p n := by
  obtain ⟨_,h₁,h₂⟩ := mem_primesTo.mp hp
  have he := b_succ h₁ h₂ n 0
  simp only [zero_add,pow_one,ratio_zero] at he
  rw [he,ratio,tilt,RootMoment.bias]
  push_cast
  rw [sub_div,pow_one,pow_one]

theorem plain_factor (hp : p ∈ primesTo Q) (hd : ¬p ∣ 8*n+1) (hk : 1 ≤ k) :
    (factor n p k:ℝ) = 1+tilt p n := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_primesTo.mp hp
  induction k,hk using Nat.le_induction with
  | base =>
    rw [factor_succ,factor_zero,pow_one]
    push_cast
    rw [tilt_eq hp]
  | succ k hk ih =>
    have he := unique_lift h₁ h₂ hd (dvd_pow_self p (by omega : k≠0)) (pow_pos h₁.pos k)
    have ha : ratio n p (k+1)=ratio n p k/p := by
      rw [ratio,ratio,pow_succ,he,pow_succ,div_div]
    rw [factor_succ,b_succ h₁ h₂,ha,sub_self,mul_zero,add_zero,ih]

theorem log_floor (h : -1/2 ≤ x) : x-2*x^2 ≤ Real.log (1+x) := by
  have h₀ : 0<1+x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at he
  apply le_trans _ (by linarith only [he] : 1-(1+x)⁻¹ ≤ Real.log (1+x))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

theorem log_bound (hp : p ∈ primesTo Q) (hl : 8 ≤ p) (hk : 1 ≤ k) (n : ℕ) :
    tilt p n - 32*entry p - (if p ∣ 8*n+1 then 16/(p:ℝ) else 0) ≤
      Real.log (factor n p k) := by
  have hl' : (8:ℝ) ≤ p := by exact_mod_cast hl
  have hv : (0:ℝ) < p := by linarith
  have he : 4/(p:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hv];linarith
  have ht := tilt_le hp n
  have hs : (4/(p:ℝ))^2 = 16*entry p := by rw [entry,div_pow,div_pow];ring
  split
  · have hz : 1-4/(p:ℝ) ≤ factor n p k := by
      have ht := (factor_lower (mem_primesTo.mp hp).2.1 n k).2
      have hx : (((1-4/(p:ℚ)):ℚ):ℝ) ≤ (factor n p k:ℝ) := Rat.cast_le.mpr ht
      push_cast at hx
      exact hx
    apply le_trans _ (Real.log_le_log (by linarith) hz)
    have hu := log_floor (by linarith : -1/2 ≤ -(4/(p:ℝ)))
    rw [neg_sq,hs,← sub_eq_add_neg] at hu
    linarith only [hu,(abs_le.mp ht).2,show 16/(p:ℝ)=4*(4/(p:ℝ)) by ring,show 0 ≤ 4/(p:ℝ) by positivity]
  · rename_i hd
    have h := log_floor (by linarith [(abs_le.mp ht).1] : -1/2 ≤ tilt p n)
    have h' := (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq hs
    rw [sq_abs] at h'
    rw [plain_factor hp hd hk]
    linarith

theorem size_factors (h : n<2^b) : (8*n+1).primeFactors.card ≤ b+3 := by
  have hh : (∏ _p ∈ (8*n+1).primeFactors, 2) ≤ ∏ p ∈ (8*n+1).primeFactors, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
  rw [prod_const] at hh
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [pow_add]
  exact hh.trans ((Nat.le_of_dvd (by omega : 0<8*n+1) (Nat.prod_primeFactors_dvd _)).trans (by omega))

end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem loss_sum (hn : n < 2^b) (hi : 8 ≤ i) (j : ℕ) :
    (∑ p ∈ slice i j, if p ∣ 8*n+1 then 16/(p:ℝ) else 0) ≤
      (b+3:ℝ)*(16/(2^i:ℕ)) := by
  let T := (slice i j).filter (· ∣ 8*n+1)
  have ht : T ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(in_slice.mp hs).1,hd,by omega⟩
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card ht).trans (size_factors hn) : (T.card:ℝ) ≤ b+3)
    (by positivity : 0 ≤ 16/(↑(2^i:ℕ):ℝ)))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast (in_slice.mp (mem_filter.mp hp).1).2.1.le)

theorem log_sum (hn : n < 2^b) (hi : 8 ≤ i) (hP : 32+16*(b+3) ≤ 2^i)
    (hs : |drift (slice i j) n| ≤ 1)
    (f : ℕ → ℕ) (hf : ∀ p ∈ slice i j, 1 ≤ f p) :
    -2 ≤ ∑ p ∈ slice i j, Real.log (factor n p (f p)) := by
  have hp : 0 < 2^i := by positivity
  have hv := var_max (Q:=2^j) hp (show slice i j ⊆ Ioc (2^i) (2^j) from
    fun p h => mem_Ioc.mpr (in_slice.mp h).2)
  have ht (p) (h : p ∈ slice i j) := in_slice.mp h
  have hl (p) (h : p ∈ slice i j) : 8 ≤ p :=
    (hi.trans (Nat.le_of_lt (Nat.lt_two_pow_self))).trans (ht p h).2.1.le
  have hh (p) (h : p ∈ slice i j) : p ∈ primesTo (2^j) :=
    mem_primesTo.mpr ⟨(ht p h).2.2,(ht p h).1,by have := hl p h;omega⟩
  apply le_trans _ (sum_le_sum fun p h => log_bound (hh p h) (hl p h) (hf p h) n)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
  have he : 32 * (1/(↑(2^i:ℕ):ℝ))+(b+3:ℝ)*(16/(2^i:ℕ)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),one_mul,mul_one,mul_comm (b+3:ℝ)]
    exact_mod_cast hP
  unfold drift at hs
  unfold variance at hv
  linarith only [he,loss_sum hn hi j,hv,(abs_le.mp hs).1]

theorem product_floor (hn : n < 2^b) (hi : 8 ≤ i) (hP : 32+16*(b+3) ≤ 2^i)
    (hs : |drift (slice i j) n| ≤ 1)
    (f : ℕ → ℕ) (hf : ∀ p ∈ slice i j, 1 ≤ f p) :
    (1:ℚ) ≤ 16*mass (primitiveWeight n) (slice i j) f := by
  let g (p : ℕ) := (factor n p (f p):ℝ)
  have hg (p) (h : p ∈ slice i j) : 0 < g p := by
    have hh : (0:ℚ) < factor n p (f p) := lt_of_lt_of_le
      (by norm_num : (0:ℚ)<1/5) (factor_lower (in_slice.mp h).1 _ _).1
    exact Rat.cast_pos.mpr hh
  have hp := prod_pos hg
  have he : -2 ≤ Real.log (∏ p ∈ slice i j,g p) := by
    rw [Real.log_prod (fun p h => (hg p h).ne')]
    exact log_sum hn hi hP hs f hf
  have hl := Real.exp_le_exp.mpr he
  rw [Real.exp_log hp,Real.exp_neg] at hl
  have hb : Real.exp 2 ≤ 16 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hu := (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hl
  rw [mul_comm] at hu
  have ht : (1:ℝ) ≤ 16*∏ p ∈ slice i j,g p :=
    hu.trans (mul_le_mul_of_nonneg_right hb hp.le)
  change (1:ℚ) ≤ 16*(∏ p ∈ slice i j,factor n p (f p))
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ht
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open ArithmeticFunction SplitSieve

def price (p : ℕ) : ℝ := if p%8=5 then 3 else 1
def score (p : ℕ) := price p / p
def loss (p : ℕ) := score p * Real.log p
def main (p : ℕ) := 1.5*(Λ p/p)+0.5*(sign4 p*Λ p/p) -
  0.5*(Eight.symb true p*Λ p/p) - 0.5*(Eight.symb false p*Λ p/p)

theorem price_nn (p : ℕ) : 0 ≤ price p := by unfold price;split <;> norm_num

theorem main_ge (p : ℕ) : price p * Λ p / p ≤ main p := by
  have he : price p ≤ 1.5+0.5*sign4 p-0.5*Eight.symb true p-0.5*Eight.symb false p := by
    have h₁ : p%4=p%8%4 := by omega
    have h₂ := Nat.mod_lt p (by decide : 0 < 8)
    unfold price Eight.symb sign4
    rw [h₁]
    interval_cases (p%8) <;> norm_num
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he vonMangoldt_nonneg)
    (Nat.cast_nonneg p)).trans_eq (by unfold main;ring)

theorem log_upper (hn : 0<n) :
    ∑ p ∈ allP n, loss p ≤ 1.5 * Real.log n + 140 := by
  have hu : (∑ p ∈ allP n, loss p) ≤ ∑ p ∈ Icc 1 n, main p := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show allP n ⊆ Icc 1 n from filter_subset ..)
      (fun p _ _ => (div_nonneg (mul_nonneg (price_nn p) vonMangoldt_nonneg)
        (Nat.cast_nonneg _)).trans (main_ge p)))
    apply sum_le_sum
    intro p hp
    have h := main_ge p
    rw [vonMangoldt_apply_prime (mem_allP.mp hp).1] at h
    rwa [loss,score,div_mul_eq_mul_div]
  apply hu.trans
  unfold main
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  have h₁ := abs_le.mp (Eight.twisted_le true hn)
  have h₂ := abs_le.mp (Eight.twisted_le false hn)
  have h₃ := abs_le.mp (twisted_le hn)
  unfold Eight.twisted at h₁ h₂
  unfold twisted at h₃
  linarith only [mertens_le hn,h₁,h₂,h₃]

theorem change (hx : 0<x) (h : x≤y) (ht : t ≤ 1.5*x+140) :
    t*(1/x - 1/y) ≤ 1.5*(Real.log y - Real.log x)+140*(1/x-1/y) := by
  have hy := hx.trans_le h
  have hv := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hv
  have he : x*(1/x - 1/y) = 1 - x/y := by field_simp
  have hm := mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr (one_div_le_one_div_of_le hx h))
  linarith only [hm,he,hv]

theorem jump (f : ℕ → ℝ) (hn : 1≤n) :
    ∑ p ∈ allP (n+1), f p = (∑ p ∈ allP n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  by_cases h : (n+1).Prime
  · have hh : allP (n+1) = insert (n+1) (allP n) := by
      ext p
      simp only [mem_allP,mem_insert]
      have : p=n+1 → p.Prime := fun e => e.symm ▸ h
      by_cases ht : p.Prime <;> simp [ht] at this ⊢ <;> omega
    rw [hh,sum_insert (by simp [mem_allP]),if_pos h,add_comm]
  · have hh : allP (n+1) = allP n := by
      ext p
      simp only [mem_allP]
      have : p.Prime → p≠n+1 := fun hp e => h (e ▸ hp)
      by_cases ht : p.Prime <;> simp [ht] at this ⊢ <;> omega
    rw [hh,if_neg h,add_zero]
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem balance (hn : 2 ≤ n) :
    (∑ p ∈ allP n, score p) - (∑ p ∈ allP n,loss p)*(1/Real.log n) ≤
      1.5*Real.log (Real.log n)+300-140*(1/Real.log n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h₂ : allP 2 = {2} := by decide
    rw [h₂,sum_singleton,sum_singleton,loss,mul_assoc]
    have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht : -1 ≤ Real.log (Real.log 2) := by
      have h := log_floor (le_refl (-(1:ℝ)/2))
      norm_num at h
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<1/2) hh]
    push_cast
    rw [mul_one_div_cancel (by linarith : Real.log 2 ≠ 0),mul_one,sub_self]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hh]
  | succ n hn ih =>
    have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
    have hxy : Real.log n ≤ Real.log ↑(n+1:ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
    have he := change hx hxy (log_upper (by omega : 0<n))
    have hh := hx.trans_le hxy
    rw [jump score (by omega),jump loss (by omega)]
    split
    · rw [add_mul,loss,mul_assoc (score _),mul_one_div_cancel hh.ne',mul_one]
      linarith only [he,ih]
    · linarith only [he,ih]

theorem reciprocal (hn : 2 ≤ n) :
    ∑ p ∈ allP n, score p ≤ 1.5*Real.log (Real.log n)+302 := by
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have hl := mul_le_mul_of_nonneg_right (log_upper (by omega : 0<n))
    (by positivity : 0 ≤ 1/Real.log n)
  rw [add_mul,mul_assoc,mul_one_div_cancel hx.ne',mul_one] at hl
  linarith only [hl,balance hn]

theorem rate_floor (hp : p.Prime) (hl : 8 ≤ p) (k n : ℕ) :
    1 - score p - 4 * entry p ≤ (factor n p k:ℝ) := by
  have hh : 1 ≤ price p := by unfold price;split <;> norm_num
  have hv : 0 ≤ score p := div_nonneg (price_nn p) (Nat.cast_nonneg _)
  have he := entry_nn p
  cases k with
  | zero => rw [factor_zero];push_cast;linarith
  | succ k =>
    by_cases hs : DivSum.valid 2 p
    · have hu := split_factor hp (by omega) hs n k
      have hz : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
      have ht : (((1-1/(p:ℚ)):ℚ):ℝ) ≤ (factor n p (k+1):ℝ) :=
        Rat.cast_le.mpr (by linarith only [hu,hz])
      push_cast at ht
      have : 1/(p:ℝ) ≤ score p := div_le_div_of_nonneg_right hh (by positivity)
      linarith
    have hi : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
    have hi' : 0 ≤ ratio n p (k+1)/p := div_nonneg hi (by positivity)
    have hq : (1+1/(p:ℚ))*(1-ratio n p 1) ≤ factor n p (k+1) := by
      rcases inert_factor hp (by omega) hs n k with ⟨_,h⟩|⟨_,h⟩ <;> linarith
    have ht : (((1+1/(p:ℚ))*(1-ratio n p 1):ℚ):ℝ) ≤ (factor n p (k+1):ℝ) :=
      Rat.cast_le.mpr hq
    rw [ratio,pow_one,pow_one] at ht
    push_cast at ht
    have h₁ : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid hp (by omega)).2.1
    have h₂ : ((blocked n p).card:ℝ) ≤ price p+1 := by
      unfold price
      split
      · linarith
      · rename_i h
        have hp' := hp.eq_two_or_odd.resolve_left (by omega)
        simp [DivSum.valid] at hs
        norm_num
        exact_mod_cast SplitSieve.bad_roots hp (by omega) n
    apply le_trans _ ht
    unfold score entry
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ hp'.le]
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem cost_prime (hp : p.Prime) (k n : ℕ) :
    -(score p)-256*entry p ≤ Real.log (factor n p k) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hs : 0 ≤ score p := div_nonneg (price_nn p) hpos.le
  by_cases hl : 8 ≤ p
  · have hr : (8:ℝ) ≤ p := by exact_mod_cast hl
    let x := -(score p) - 4*entry p
    have hx : x ≤ 0 := by unfold x;linarith [entry_nn p]
    have hh : -(4/(p:ℝ)) ≤ x := by
      have hh : price p ≤ 3 := by unfold price; split <;> norm_num
      unfold x score entry
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]
    have hy : -1/2 ≤ x := by apply le_trans _ hh;field_simp;linarith
    have hv : x^2 ≤ 16*entry p := by
      apply le_trans (b:= (4/(p:ℝ))^2)
      · nlinarith
      rw [entry,div_pow,div_pow];exact le_of_eq (by ring)
    apply le_trans _ (Real.log_le_log (by linarith : 0 < 1+x) (by
      unfold x
      linarith only [rate_floor hp hl k n] : 1+x ≤ (factor n p k:ℝ)))
    have he := log_floor hy
    unfold x at he hv
    linarith only [he,hv,entry_nn p]
  have ht : (1:ℝ)/5 ≤ factor n p k := by
    have hv : (((1/5:ℚ)):ℝ) ≤ factor n p k := Rat.cast_le.mpr (factor_lower hp n k).1
    norm_num at hv
    exact hv
  have hh : (4:ℝ) ≤ 256*entry p := by
    have h : (p:ℝ) ≤ 8 := by exact_mod_cast le_of_not_ge hl
    unfold entry; field_simp; nlinarith
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1/5) ht
  rw [one_div, Real.log_inv] at h
  linarith only [h,hh,hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

theorem small_prod (hy : 2 ≤ Y) (f : ℕ → ℕ) (n : ℕ) :
    -558 - 1.5*Real.log (Real.log Y) ≤ Real.log (mass (primitiveWeight n) (allP Y) f) := by
  change _ ≤ Real.log ((∏ p ∈ allP Y,factor n p (f p):ℚ):ℝ)
  have hp (p : ℕ) (h : p ∈ allP Y) : (factor n p (f p):ℝ) ≠ 0 := by
    have hh : (0:ℚ) < factor n p (f p) := lt_of_lt_of_le
      (by norm_num : (0:ℚ)<1/5) (factor_lower (mem_allP.mp h).1 _ _).1
    exact (Rat.cast_pos.mpr hh).ne'
  push_cast
  rw [Real.log_prod hp]
  apply le_trans _ (sum_le_sum fun p h => cost_prime (mem_allP.mp h).1 (f p) n)
  rw [sum_sub_distrib,sum_neg_distrib,← mul_sum]
  have he := var_max (by decide : 0<1) (show allP Y ⊆ Ioc 1 Y by
    intro p h
    exact mem_Ioc.mpr ⟨(mem_allP.mp h).1.one_lt,(mem_allP.mp h).2⟩)
  norm_num [variance] at he
  linarith only [reciprocal hy,he]
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def length (B : ℕ) := Nat.log 2 B + 1
def aux (B : ℕ) := 32*length B
def size (L : ℕ) := (L^3).sqrt+1
def E (B : ℕ) := 2^1200*size (length B)

theorem size_lower (hL : 0<L) : 3*Real.log L ≤ 2*Real.log (size L) := by
  have hs : 0<size L := Nat.succ_pos _
  have ht : (L:ℝ)^3 ≤ (size L:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' (L^3)).le
  have h := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem small_value (hL : 0<L) (f : ℕ → ℕ) (n : ℕ) :
    (1:ℚ) ≤ (2^1195*size L:ℕ)*mass (primitiveWeight n) (allP (2^(32*L))) f := by
  let Y := 2^(32*L)
  have hy : 2 ≤ Y := Nat.le_self_pow (by positivity) _
  have h₁ : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  have h₂ : Real.log Y ≤ (32:ℝ)*L := by
    unfold Y
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    apply mul_le_of_le_one_right (by positivity)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ := Real.log_le_log h₁ h₂
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  let M := mass (primitiveWeight n) (allP Y) f
  have hm : 0 < (M:ℝ) := Rat.cast_pos.mpr (mass_pos (fun _ h => (mem_allP.mp h).1) f (primitiveWeight n))
  have hs : 0<size L := Nat.succ_pos _
  have ht : (1:ℝ) ≤ 2^1195*(size L:ℝ)*M := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by positivity) hm.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Nat.cast_ofNat]
    unfold M
    linarith only [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),
      h₃,size_lower hL,small_prod hy f n]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ht

theorem full_value (hn : n < 2^b) (hB : B=b+3) (hi : 8 ≤ aux B)
    (hp : 32+16*B ≤ 2^aux B) (hj : aux B ≤ j)
    (hs : |drift (slice (aux B) j) n| ≤ 1) :
    (1:ℚ) ≤ (E B:ℚ)/2 * mass (primitiveWeight n) (allP (2^j)) (fun p => Nat.log p (2^j)) := by
  let f (p : ℕ) := Nat.log p (2^j)
  have hf (p) (h : p ∈ slice (aux B) j) : 1 ≤ f p := by
    obtain ⟨ht,_,hd⟩ := in_slice.mp h
    exact Nat.le_log_of_pow_le ht.one_lt (by rwa [pow_one])
  have hl : 0 < length B := Nat.succ_pos _
  have h := small_value hl f n
  have ht := product_floor hn hi (by rw [← hB];exact hp) hs f hf
  have hd : allP (2^aux B) ⊆ allP (2^j) := by
    intro p hh
    obtain ⟨h₁,h₂⟩ := mem_allP.mp hh
    exact mem_allP.mpr ⟨h₁,h₂.trans (Nat.pow_le_pow_right (by decide) hj)⟩
  have he : mass (primitiveWeight n) (slice (aux B) j) f *
      mass (primitiveWeight n) (allP (2^aux B)) f =
      mass (primitiveWeight n) (allP (2^j)) f := prod_sdiff hd
  change _ ≤ _ * mass (primitiveWeight n) (allP (2^j)) f
  rw [← he]
  apply (one_le_mul_of_one_le_of_one_le ht h).trans_eq
  unfold E aux
  push_cast
  rw [show (1200:ℕ)=1195+5 by decide,pow_add];ring
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem finite_mass (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : Weight, mass n (allP (cutoff j)) (fun p => Nat.log p (cutoff j)) ≤ 2 * ∑ d ∈ t, n.val d := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have hz : 1 ≤ Z := (cutoff_le j).le
  have hs (p : ℕ) (hp : p ∈ allP Z) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2,Nat.pow_log_le_self _ (by omega)⟩
  obtain ⟨t,ht,hf,hl,he⟩ := fits_exists hz j hs Z 1
  refine ⟨t,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_Icc.mp hd
    exact hf d (pack_full hd h) h
  · intro d hd
    have hh := hl d hd
    rw [max_eq_right hz,← pow_succ',← pow_add] at hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (ht hd),hh⟩
  · intro n
    have h₁ := he n
    rw [pow_one] at h₁
    have h₂ := neg_le_abs ((∑ d ∈ t, n.val d)-mass n (allP Z) K)
    change mass n (allP Z) K ≤ _
    linarith only [h₁,h₂]

def stray (B b i j : ℕ) := (Ico i j).biUnion (bad B (2^b))

theorem stray_bound (hb : 64 ≤ B) (hb' : b ≤ B) (hi : 8 ≤ i) (hp : B^32 ≤ 2^i)
    (hu : 8*j ≤ b) (hh : H^4 ≤ 2^b) :
    H*(stray B b i j).card ≤ 64*2^b*B := by
  apply (Nat.mul_le_mul_left H card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=Ico i j) (g:=fun _ => 64*2^b) ?_).trans
  · rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro k hk
    obtain ⟨hl,ht⟩ := mem_Ico.mp hk
    exact bad_le hb hb' (by omega) (hp.trans (Nat.pow_le_pow_right (by decide) hl)) (by omega) hh

theorem aux_bounds (hb : 64 ≤ B) (hu : B^128 ≤ 2^k) :
    8 ≤ aux B ∧ B^32 ≤ 2^(aux B) ∧ aux B ≤ k ∧ 32+16*B ≤ 2^(aux B) := by
  have ht : 1 ≤ length B := Nat.succ_pos _
  have hs : B^32 ≤ 2^(aux B) := by
    rw [aux,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
  have he : 2^length B ≤ B^2 := by
    rw [length,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  have hh : aux B ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [aux,mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left he 32).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hu
  refine ⟨by unfold aux;omega,hs,hh,?_⟩
  have h₁ := Nat.pow_le_pow_right (by omega : 0<B) (by decide : 2≤32)
  nlinarith

theorem short_floor (hb : 64 ≤ B) (hB : B=b+3) (hu : B^128 ≤ cutoff j) (hl : 8*2^j≤b) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n < 2^b, n ∉ stray B b (aux B) (2^j) → (1:ℚ) ≤ E B * ∑ d ∈ t, Local.b n d := by
  obtain ⟨t,h₁,h₂,h₃⟩ := finite_mass j
  refine ⟨t,h₁,h₂,?_⟩
  intro n hn hf
  obtain ⟨hi,_,hj,hp⟩ := aux_bounds hb hu
  have hw : ∀ k ∈ Ico (aux B) (2^j), n ∉ bad B (2^b) k :=
    fun k hk h => hf (mem_biUnion.mpr ⟨k,hk,h⟩)
  have ht : |drift (slice (aux B) (2^j)) n| ≤ 1 := by
    apply (drift_bound hj hw hn).trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : 2^j-aux B ≤ B)
  have hx := full_value hn hB hi hp hj ht
  have hf' := mul_le_mul_of_nonneg_left (h₃ (primitiveWeight n)) (div_nonneg (Nat.cast_nonneg _) (by norm_num) : (0:ℚ) ≤ E B /2)
  rw [← mul_assoc,div_mul_cancel₀ _ (by decide : (2:ℚ)≠0)] at hf'
  exact hx.trans hf'
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open OMA.S_oeis_a262954 (a)
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000

def rare (n : ℕ) := 2^5000 * length (Nat.log 2 n+4)^6 * (OMA.S_oeis_a262954.a n)^4 ≤ n ∨ ¬GoalAt n

theorem E_bound (hb : 2^16 ≤ B) : E B ≤ B^120 := by
  have h₀ : 0<B := by omega
  have hl : length B ≤ B :=
    (Nat.lt_two_pow_self (n:=Nat.log 2 B)).trans_le (Nat.pow_log_le_self _ h₀.ne')
  have hs : size (length B) ≤ B^4 := by
    unfold size
    have := (Nat.sqrt_le_self _).trans (Nat.pow_le_pow_left hl 3)
    have h : 0 < B^3 := by positivity
    rw [pow_succ B 3]
    nlinarith
  have h₁ : 2^1200 ≤ B^75 := by
    apply le_trans _ (Nat.pow_le_pow_left hb 75)
    rw [← pow_mul]
  apply (Nat.mul_le_mul h₁ hs).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right h₀ (by decide)

theorem size_sq (hl : 1 ≤ L) : size L ^ 2 ≤ 4*L^3 := by
  have h₁ : 1 ≤ (L^3).sqrt := Nat.le_sqrt.mpr (by simpa using Nat.one_le_pow 3 L hl)
  have h₂ : (L^3).sqrt ^ 2 ≤ L^3 := by rw [sq]; exact Nat.sqrt_le _
  unfold size
  nlinarith

theorem cost_size (B : ℕ) : (160*E B)^4 ≤ 2^5000*length B ^ 6 := by
  have h₀ := size_sq (show 1 ≤ length B from Nat.succ_pos _)
  have h : size (length B)^4 ≤ 2^4*length B ^ 6 := by
    have hh := Nat.pow_le_pow_left h₀ 2
    rw [mul_pow,← pow_mul,← pow_mul] at hh
    exact hh
  unfold E
  rw [← mul_assoc,mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (2^1200) (by decide : 160 ≤ 2^8)) _) h).trans
  rw [← mul_assoc,← pow_add,← pow_mul,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

theorem threshold (hn : 2^b ≤ 2*n) (hn' : n < 2^b) (hu : 2^b ≤ 32*H^4)
    (he : 40*E (b+3) ≤ H) (hf : rare n) :
    40*E (b+3)*OMA.S_oeis_a262954.a n ≤ H := by
  rcases hf with hf|hf
  · have h₁ : b ≤ Nat.log 2 n + 1 := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hs : 2^b < 2^(Nat.log 2 n+1+1) := by
        rw [pow_succ']
        exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by decide))
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs)
    have h₂ : length (b+3) ≤ length (Nat.log 2 n+4) :=
      Nat.succ_le_succ (Nat.log_mono_right (by omega))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    rw [← mul_assoc,← mul_assoc]
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow,mul_pow 4 H]
    apply (Nat.mul_le_mul_right _ (cost_size (b+3))).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 6))).trans
    exact (hf.trans hn'.le).trans (hu.trans (Nat.mul_le_mul_right _ (by decide)))
  · have h : OMA.S_oeis_a262954.a n ≤ 1 := by
      by_contra! h
      exact hf ⟨fun _ => by omega,fun _ => by omega⟩
    exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_one];exact he)

end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open Mesh DivSum
open Loss (ample repeat_bound)
open LogBound (cut tails outer medium)
variable {J R : ℕ}
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000
variable {w : ℕ}
theorem initiate (hj' : 1000000000 ≤ J) (hb : 2000000*w ≤ b) (hu' : 2^b ≤ 32*H^4) (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : K^(J+18) ≤ H) (hbig : (b+3)^128 ≤ K) (hH : H^4 ≤ 2^b) :
    ∃ T : Finset ℕ, ∃ V : Finset ℕ, H*V.card ≤ 64*2^b*(b+3) ∧ Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → 2^b ≤ 2*n → n < 2^b → rare n → n ∉ V →
        8*(E (b+3):ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  have hc₀ : K ≤ cutoff (j+12) := (Nat.le_self_pow (by decide : 2048≠0) _).trans hc
  have hu'': 8*2^(j+12) ≤ b := by rw [pow_add];omega
  obtain ⟨T,ht,hT,ht'⟩ := short_floor (by omega) (show b+3=b+3 from rfl) (hbig.trans hc₀) hu''
  obtain ⟨hi,hp',_,_⟩ := aux_bounds (by omega) (hbig.trans hc₀)
  have he : E (b+3) ≤ K := (E_bound (by omega)).trans
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans hbig)
  refine ⟨T,_,stray_bound (by omega) (by omega) hi hp' hu'' hH,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*E (b+3)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [← pow_mul,← pow_mul,← sq K,← pow_add]
    exact (Nat.pow_le_pow_right hp (show 2+4096*65260*2 ≤ J+18 by omega)).trans hh
  intro n D hn hd hl' hn' hf hv
  have hel : 40*E (b+3) ≤ H :=
    (Nat.mul_le_mul (by omega : 40 ≤ K) he).trans
      (by rw [← sq];exact (Nat.pow_le_pow_right hp (by omega)).trans hh)
  have hH₀ : 0<H := lt_of_lt_of_le (pow_pos hp _) hh
  have hy : 1 ≤ cutoff (j+12)^65260 := Nat.one_le_pow _ _ (cutoff_le _).le
  exact Plenty.tail_bound hn hH₀ hT (ht' n hn' hv) hsize hy hd
    (threshold hl' hn' hu' hel hf)

end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open Mesh DivSum
open Loss (ample repeat_bound)
open LogBound (cut tails outer medium)
variable {J R : ℕ}
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000
theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : (J+19) ≤ K) (hx : ample J K)
    (hj : 1000000000 ≤ J) (hbw : 2000000*w ≤ b)
    (hh : K^(J+18) ≤ H) (hh' : H ≤ K^(J+19)) (h₁₄ : 4*H^4 ≤ N) (h₃₂ : N ≤ 32*H^4)
    (hn : K^(4*J+73) ≤ N) (hNe : N = 2^b)
    (hshort : N ≤ K^(4*J+74)) (hb : (b+3)^128 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ rare n) : H*F.card ≤ N*(b+3)^423 := by
  have hn' := hNe.le
  obtain ⟨T,G,hG,ht,hT⟩ := initiate hj hbw (hNe ▸ h₃₂) hw hK (by omega) hh hb
    (by omega)
  have he : E (b+3) ≤ (b+3)^120 := E_bound (by omega)
  have hp : 0 < K := by omega
  have hp' : 0 < H := lt_of_lt_of_le (pow_pos hp _) hh
  have hn₀ : 0 < N := lt_of_lt_of_le (pow_pos hp _) hn
  let B := b+3
  have hB : 3 ≤ B := by unfold B; omega
  have hbk : B ≤ K := (Nat.le_self_pow (by decide : 128≠0) B).trans hb
  have hkh : K ≤ H := (Nat.le_self_pow (by omega : J+18 ≠ 0) K).trans hh
  let R := H/B^128
  obtain ⟨hr,hr',hr₁,hr₂⟩ := cut (by omega : 2 ≤ B) (hb.trans hkh)
  have hh₂ : 2*H^2 ≤ 2^b := by
    have hs : H^2 ≤ H^4 := Nat.pow_le_pow_right hp' (by decide)
    omega
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ R := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, R ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har R ≤ (K:ℝ) := by
    have hu : R ≤ 2^b := by have := Nat.le_self_pow (by decide : 2≠0) H; omega
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by unfold B at hbk; omega)))
  obtain ⟨W,hW,h₁⟩ := medium hj hh' hk hx hn hshort (by omega) hR hr'
    (Nat.one_le_pow 128 B (by omega)) hb hr₁ hS
  let V := {n ∈ range N | (H:ℝ)/(B:ℝ)^128 ≤ |Arc.part H n L|}
  have hv : H*V.card ≤ N*B^422 := outer hn₀ hp' hn' (le_refl B) hh₂ hd hd'
    hr hr₂ hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have join : ∀ n ∈ F, n ∉ W → n ∉ V → n ∉ G → False := by
    intro n hf' hnW hnV hnG
    obtain ⟨hn₁,hn₂⟩ := hf n hf'
    have h : 2*H^4 ≤ n := by have := hl n hf';omega
    have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
    push_cast at h₂
    have h₃ : |Arc.part H n L| ≤ (H:ℝ)/(B:ℝ)^128 :=
      le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
    have h₄ := tails (by exact_mod_cast hB : (3:ℝ) ≤ B) (Nat.cast_pos.mpr hp')
      (by exact_mod_cast he : (E (b+3):ℝ) ≤ (B:ℝ)^120) (Nat.cast_nonneg _) h₂ h₃
    have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
      sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
    rw [h₅] at h₄
    have hd₁ : (8*n).sqrt ≤ D := by
      have hh' := Nat.sqrt_le (8*n)
      by_contra! hlt
      have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      rw [sq (8*n).sqrt] at hlt'
      omega
    exact h₄.not_ge (hT n D (by omega) hd₁ (by have := hl n hf'; omega) (by omega) hn₂ hnG)
  have hu : F ⊆ W ∪ V ∪ G := by
    intro n h
    simp only [mem_union]
    by_contra! he
    exact join n h he.1.1 he.1.2 he.2
  have hcard := (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) G.card))
  have htop : N ≤ N*B^422 := Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < B) _)
  have hG' : H*G.card ≤ N*B^422 := by
    rw [← hNe] at hG
    apply hG.trans
    rw [mul_comm 64, mul_assoc]
    apply Nat.mul_le_mul_left
    change 64*B ≤ _
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 64 ≤ B).trans (Nat.le_self_pow (by decide) _))
  apply (Nat.mul_le_mul_left H hcard).trans
  rw [mul_add,mul_add]
  apply (add_le_add (add_le_add (hW.trans htop) hv) hG').trans
  change N*B^422 + N*B^422 + N*B^422 ≤ N*B^423
  rw [← mul_two,← Nat.mul_succ,pow_succ B 422,← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
end
end A262954.Typical

namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open Mesh DivSum
open Loss (ample repeat_bound)
open LogBound (cut tails outer medium)
variable {J R : ℕ}
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000
theorem dyadic {F : Finset ℕ} {w b T : ℕ} (hj : 1000000000 ≤ J) (ht : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T)
    (hw : (4*J+73) ≤ w) (htb : (b+3)^128 ≤ 2^w) (ht' : T ≤ w)
    (hb : (4*J+73)*w ≤ b) (hb' : b < (4*J+73)*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ rare n) :
    F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  let H := 2^((b-2)/4)
  obtain ⟨h₀,_⟩ := Loss.shell_size hw hb'
  have hbw := (Nat.mul_le_mul_right w (show 2000000 ≤ 4*J+73 by omega)).trans hb
  have hh : K^(J+18) ≤ H := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : 4*(w*(J+18))+w ≤ b := by nlinarith
      omega)
  have hh' : H ≤ K^(J+19) := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : b ≤ 4*(w*(J+19)) := by nlinarith
      omega)
  have h₁₄ : 4*H^4 ≤ N := by
    change 2^2*(2^((b-2)/4))^4 ≤ 2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃₂ : N ≤ 32*H^4 := by
    change 2^b ≤ 2^5*(2^((b-2)/4))^4
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : (J+19) ≤ K := by unfold K; exact le_trans (by omega : J+19 ≤ w) Nat.lt_two_pow_self.le
  have ht'' : ample J K := Loss.ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^(4*J+73) ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^(4*J+74) := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) h₀
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := count_shell (by omega) (show K=2^w from rfl) hk ht'' hj hbw hh hh' h₁₄ h₃₂ h₁ rfl
    hN htb h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by unfold H; positivity : 0<H^4)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h 4).trans
  rw [mul_pow, pow_succ' N 3]
  have hl' := Nat.mul_le_mul_right (N^3*((b+3)^423)^4) h₃₂
  rw [mul_assoc N, mul_assoc 32 (N^3), ← mul_assoc (H^4), mul_comm (H^4) 32]
  exact hl'

theorem for_shells (J : ℕ) (hj : 1000000000 ≤ J) :
    ∃ B : ℕ, ∀ b ≥ B, ∀ F : Finset ℕ,
      (∀ n ∈ F, 2^b ≤ 2*n) → (∀ n ∈ F, n < 2^b ∧ rare n) →
      F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 256 (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let T := Mesh.tax ((4*J+74+1+1)*(J+19)+1)
  let L := 4*J+73
  refine ⟨L*(L+10+T+C),?_⟩
  intro b hb F hl hf
  let w := b/L
  have hL : 0 < L := by unfold L; omega
  have hw : L+10+T+C ≤ w := (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])
  have h₁ : L*w ≤ b := Nat.mul_div_le b L
  have h₂ : b < L*(w+1) := Nat.lt_mul_div_succ _ hL
  have hv : w^256 ≤ 2^w := by
    have h := hC w (by omega)
    change (w:ℝ)^256/2^w<1 at h
    rw [div_lt_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h.le
  apply dyadic (J:=J) (w:=w) (T:=T) hj le_rfl (show L ≤ w by omega) _ (by omega) h₁ h₂ hl hf
  have hs : b+3 ≤ w^2 := by
    have := Nat.mul_le_mul_right (w+1) (show L+10 ≤ w by omega)
    nlinarith
  exact (Nat.pow_le_pow_left hs 128).trans (by rwa [← pow_mul])

variable {X U B A : ℕ}

theorem uniform_shell {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ rare n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hX : (2^(A+2))^4 ≤ X)
    (hB : 2^B ≤ 2*X) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ rare n) :
    F.card^4 ≤ 256*X^3*((B+3)^423)^4 := by
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  by_cases hh : A+2 ≤ b
  · apply (hsm b (by omega) F hl hf).trans
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) _) _)
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hB
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hx 3)).trans
    rw [mul_pow,← mul_assoc]; exact le_rfl
  have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
  have hs : F.card ≤ 2^(A+2) := ((card_le_card he).trans_eq (card_range _)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply ((Nat.pow_le_pow_left hs 4).trans hX).trans
  exact ((Nat.le_self_pow (by decide : 3≠0) X).trans (Nat.le_mul_of_pos_left _ (by decide))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem all {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ rare n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hX : (2^(A+2))^4 ≤ X)
    (hF : ∀ n ∈ F, 0<n ∧ n ≤ X ∧ rare n) :
    F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  let B := Nat.log 2 X+1
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  have hB : 2^B ≤ 2*X := by
    unfold B;rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')
  let P := fun i => {n ∈ F | Nat.log 2 n=i}
  obtain ⟨i,hi,hh⟩ := exists_max_image (range B) (fun i => (P i).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hs := sum_le_sum hh
  unfold P at hs
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hF n hn).2.1))),
    sum_const,card_range,smul_eq_mul] at hs
  have he : (P i).card^4 ≤ 256*X^3*((B+3)^423)^4 := by
    apply uniform_shell hsm hX hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (hF n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(hF n hn).2.2⟩
  apply (Nat.pow_le_pow_left hs 4).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right B 3) 4) he).trans
  rw [mul_left_comm,← mul_pow,← pow_succ']
  
theorem bound :
    ∃ N, ∀ X ≥ N, ∀ F : Finset ℕ, (∀ n ∈ F, 0<n ∧ n ≤ X ∧ rare n) →
      F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  obtain ⟨A,hA⟩ := for_shells 1000000000 (by decide)
  exact ⟨(2^(A+2))^4,fun X hX F hF => all hA hX hF⟩

end
end A262954.Typical

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def block (f : ℕ → ℝ) (a b : ℕ) := ∑ d ∈ Ioc a b, f d

theorem block_step (f : ℕ → ℝ) (h : a ≤ b) :
    block f a (b+1) = block f a b + f (b+1) := by
  rw [block,block,show Ioc a (b+1)=insert (b+1) (Ioc a b) by ext; simp;omega,
    sum_insert (by simp),add_comm]

theorem block_split (f : ℕ → ℝ) (ha : a ≤ b) (hb : b ≤ d) :
    block f a d = block f a b + block f b d := by
  unfold block
  have hd : Disjoint (Ioc a b) (Ioc b d) := disjoint_left.mpr fun i h k =>
    (mem_Ioc.mp k).1.not_ge (mem_Ioc.mp h).2
  rw [← sum_union hd,show Ioc a b ∪ Ioc b d=Ioc a d by ext; simp; omega]

theorem abel (h : a< b) (hn : 0 ≤ B)
    (hb : ∀ i, a < i → i ≤ b → |block f a i| ≤ B)
    (hg : ∀ i, a< i → i≤b → 0 ≤ g i)
    (ha : ∀ i, a< i → i< b → g (i+1) ≤ g i) :
    |block (fun d => g d * f d) a b| ≤ g (a+1)*B := by
  let F := block f a
  have he (i) (h₁ : a< i) (h₂ : i≤b) :
      |block (fun d => g d*f d) a i - g i * F i| ≤ (g (a+1)-g i)*B := by
    induction i,h₁ using Nat.le_induction with
    | base =>
      rw [block_step _ le_rfl,show F (a+1)=_ from block_step f le_rfl]
      simp [block]
    | succ i hi ih =>
      have ht := ha i hi h₂
      specialize ih (by omega)
      have hh := mul_le_mul_of_nonneg_left (hb i hi (by omega)) (sub_nonneg.mpr ht)
      have hc := abs_add_le (block (fun d => g d*f d) a i - g i * F i)
        ((g i-g (i+1))*F i)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
      rw [block_step _ (by omega),show F (i+1)=F i+f (i+1) from block_step f (by omega),
        show block (fun d => g d*f d) a i + g (i+1)*f (i+1)-g (i+1)*(F i+f (i+1)) =
          block (fun d => g d*f d) a i - g i * F i + (g i-g (i+1))*F i by ring]
      exact hc.trans ((add_le_add ih hh).trans_eq (by ring))
  have hu := abs_sub_abs_le_abs_sub (block (fun d => g d*f d) a b) (g b*F b)
  have hh := mul_le_mul_of_nonneg_left (hb b h le_rfl) (hg b h le_rfl)
  rw [abs_mul,abs_of_nonneg (hg b h le_rfl)] at hu
  unfold F at *
  linarith only [hu,he b h le_rfl,hh]
end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def W (T R d : ℕ) : ℝ := ↑(min R (2*T*d)-T*d:ℕ)/d

def piece (T v d : ℕ) : ℝ := if T*d ≤ v ∧ v < 2*T*d then 1/d else 0

theorem W_step (h : 0 < d) (T v : ℕ) :
    W T (v+1) d = W T v d + piece T v d := by
  unfold W piece
  split
  · rw [show min (v+1) (2*T*d)-T*d = min v (2*T*d)-T*d+1 by omega,Nat.cast_add,
      Nat.cast_one,add_div]
  · rw [show min (v+1) (2*T*d)-T*d = min v (2*T*d)-T*d by omega,add_zero]

theorem W_low (hd : 0 < d) (h : 2*T*d ≤ R) : W T R d = T := by
  rw [W,min_eq_right h,show 2*T*d-T*d=T*d by rw [mul_assoc];omega,Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem W_high (h : R ≤ T*d) : W T R d = 0 := by
  simp [W,Nat.sub_eq_zero_of_le ((min_le_left ..).trans h)]

theorem W_mid (hd : 0 < d) (ha : T*d ≤ R) (hb : R ≤ 2*T*d) :
    W T R d = R/(d:ℝ)-T := by
  rw [W,min_eq_left hb,Nat.cast_sub ha,Nat.cast_mul,sub_div,
    mul_div_cancel_right₀ _ (by positivity)]

theorem W_clamp (hd : 0 < d) :
    W T R d = max 0 (min (T:ℝ) (R/(d:ℝ)-T)) := by
  rcases le_total R (T*d) with h|h
  · have hh : (R:ℝ)/d ≤ T := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    rw [W_high h,max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hh))]
  rcases le_total R (2*T*d) with hh|hh
  · have h₁ : (T:ℝ) ≤ R/(d:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    have h₂ : (R:ℝ)/d ≤ 2*T := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
    rw [W_mid hd h hh,min_eq_right (by linarith),max_eq_right (by linarith)]
  · have h₁ : 2*(T:ℝ) ≤ R/(d:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
    rw [W_low hd hh,min_eq_left (by linarith),max_eq_right (by positivity)]

theorem W_anti (hd : 0 < d) (T R : ℕ) : W T R (d+1) ≤ W T R d := by
  rw [W_clamp (by omega),W_clamp hd]
  gcongr
  exact Nat.le_succ _

theorem W_diff (hd : 0 < d) (T A R : ℕ) (h : A ≤ R) :
    W T R d = W T A d + ∑ v ∈ Ico A R, piece T v d := by
  induction R,h using Nat.le_induction with
  | base => simp
  | succ R h ih =>
    rw [W_step hd,ih, sum_Ico_succ_top h, add_assoc]

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

theorem flat_abel (h : 0 < a) (h' : a ≤ b)
    (flat : ∀ i, 0 < i → i ≤ a → g i = g a)
    (hb : ∀ i, a ≤ i → i ≤ b → |block f 0 i| ≤ B)
    (hg : ∀ i, a ≤ i → i≤b → 0 ≤ g i)
    (ha : ∀ i, a ≤ i → i< b → g (i+1) ≤ g i) :
    |block (fun d => g d * f d) 0 b| ≤ g (a)*B := by
  let F := block f 0
  have he (i) (h₁ : a ≤ i) (h₂ : i≤b) :
      |block (fun d => g d*f d) 0 i - g i * F i| ≤ (g (a)-g i)*B := by
    induction i,h₁ using Nat.le_induction with
    | base =>
      have he : block (fun d => g d * f d) 0 a = g a * F a := by
        unfold F block
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by dsimp;rw [flat i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2]
      simp [he]
    | succ i hi ih =>
      have ht := ha i hi h₂
      specialize ih (by omega)
      have hh := mul_le_mul_of_nonneg_left (hb i hi (by omega)) (sub_nonneg.mpr ht)
      have hc := abs_add_le (block (fun d => g d*f d) 0 i - g i * F i)
        ((g i-g (i+1))*F i)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
      rw [block_step _ (by omega),show F (i+1)=F i+f (i+1) from block_step f (by omega),
        show block (fun d => g d*f d) 0 i + g (i+1)*f (i+1)-g (i+1)*(F i+f (i+1)) =
          block (fun d => g d*f d) 0 i - g i * F i + (g i-g (i+1))*F i by ring]
      exact hc.trans ((add_le_add ih hh).trans_eq (by ring))
  have hu := abs_sub_abs_le_abs_sub (block (fun d => g d*f d) 0 b) (g b*F b)
  have hh := mul_le_mul_of_nonneg_left (hb b h' le_rfl) (hg b h' le_rfl)
  rw [abs_mul,abs_of_nonneg (hg b h' le_rfl)] at hu
  unfold F at *
  linarith only [hu,he b h' le_rfl,hh]
theorem base_bound (ht : 0 < T)
    (hb : ∀ i, T ≤ i → i ≤ 5*T → |block f 0 i| ≤ B) :
    |block (fun d => W T (2*T^2) d*f d) 0 (5*T)| ≤ T*B := by
  have hh : W T (2*T^2) T = T := W_low ht (by nlinarith)
  conv_rhs => rw [← hh]
  apply flat_abel ht (by omega)
  · intro i hi hl
    rw [hh,W_low hi (by nlinarith)]
  · exact hb
  · intro i hi hl
    unfold W; positivity
  · exact fun i hi _ => W_anti (by omega) _ _

theorem interval_bound (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ i, T ≤ i → i ≤ 5*T → |block f 0 i| ≤ B)
    (hl : 2*T^2 ≤ v) (hu : v < 5*T^2) :
    |block (fun d => piece T v d*f d) 0 (5*T)| ≤ 2*B/T := by
  let a := v/(2*T)
  let b := v/T
  have ha : T ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 2*T)).mpr (by nlinarith)
  have hh : b ≤ 5*T := by
    unfold b
    by_contra! h
    have := (Nat.le_div_iff_mul_le ht).mp (show 5*T+1 ≤ v/T by omega)
    nlinarith
  have he : block (fun d => piece T v d*f d) 0 (5*T) = block (fun d => (1/(d:ℝ))*f d) a b := by
    have hsub : Ioc a b ⊆ Ioc 0 (5*T) := fun d h =>
      mem_Ioc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2.trans hh⟩
    have hx (d) : (T*d ≤ v ∧ v < 2*T*d) ↔ d ∈ Ioc a b := by
      rw [mem_Ioc]
      unfold a b
      rw [Nat.div_lt_iff_lt_mul (by omega),Nat.le_div_iff_mul_le ht,mul_comm d,mul_comm d]
      tauto
    rw [block,block,← sum_subset hsub]
    · exact sum_congr rfl fun d hd => by rw [piece,if_pos ((hx d).mpr hd)]
    · exact fun d _ hd => by rw [piece,if_neg (mt (hx d).mp hd),zero_mul]
  rw [he]
  by_cases h : a < b
  · apply (abel (B:=2*B) h (by positivity) ?_ (fun _ _ _ => by positivity)
      (fun i hi _ => one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0< i))
        (by exact_mod_cast Nat.le_succ i))).trans
    · rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (by omega : T ≤ a+1))
    · intro i hi hu
      have he := block_split f (Nat.zero_le a) hi.le
      rw [show block f a i = block f 0 i-block f 0 a by linarith only [he]]
      apply (abs_sub _ _).trans
      rw [two_mul]
      exact add_le_add (hb i (by omega) (by omega)) (hb _ ha (by omega))
  rw [block,Ioc_eq_empty_of_le (le_of_not_gt h),sum_empty,abs_zero]
  positivity

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

variable {A : ℕ → ℕ → ℝ} {r : ℕ → ℕ}

def partialD (A : ℕ → ℕ → ℝ) (l d : ℕ) := ∑ x ∈ range l, A x d
def rect (A : ℕ → ℕ → ℝ) (l X : ℕ) := block (partialD A l) 0 X
def weighted (A : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (H T : ℕ) :=
  ∑ x ∈ range H, block (fun d => W T (r x) d * A x d) 0 (5*T)

theorem initial (ha : Antitone r) (H v : ℕ) :
    ∃ L ≤ H, ((range H).filter fun x => v < r x) = range L := by
  let S := (range H).filter fun x => v < r x
  by_cases he : S.Nonempty
  · let a := S.max' he
    obtain ⟨hh,hk⟩ := mem_filter.mp (show a ∈ S from max'_mem S he)
    refine ⟨a+1,mem_range.mp hh,?_⟩
    ext x
    rw [mem_range,Nat.lt_succ_iff]
    refine ⟨fun hx => le_max' S x hx,?_⟩
    intro hx
    exact mem_filter.mpr ⟨mem_range.mpr (hx.trans_lt (mem_range.mp hh)),hk.trans_le (ha hx)⟩
  exact ⟨0,Nat.zero_le _,by rw [range_zero];exact not_nonempty_iff_eq_empty.mp he⟩

theorem decompose (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (A : ℕ → ℕ → ℝ) :
    ∃ l : ℕ → ℕ, (∀ v, l v ≤ H) ∧ weighted A r H T =
      block (fun d => W T (2*T^2) d * partialD A H d) 0 (5*T) +
      ∑ v ∈ Ico (2*T^2) (5*T^2),
        block (fun d => piece T v d * partialD A (l v) d) 0 (5*T) := by
  choose l hh he using initial ha H
  refine ⟨l,hh,?_⟩
  let V := Ico (2*T^2) (5*T^2)
  have hw (d : ℕ) (hd : d ∈ Ioc 0 (5*T)) (x : ℕ) (hx : x ∈ range H) :
      W T (r x) d*A x d = W T (2*T^2) d*A x d +
        ∑ v ∈ V, if v < r x then piece T v d * A x d else 0 := by
    rw [W_diff (mem_Ioc.mp hd).1 _ _ _ (hl x (mem_range.mp hx)),add_mul,sum_mul,← sum_filter]
    have h₀ := hu x (mem_range.mp hx)
    rw [show V.filter (fun v => v < r x)=Ico (2*T^2) (r x) by ext; simp [V]; omega]
  unfold weighted block
  rw [sum_comm,sum_comm (s:=Ico (2*T^2) (5*T^2)),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl (hw d hd),sum_add_distrib,partialD,mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,he v,partialD,mul_sum]

theorem weighted_le (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ l ≤ H, ∀ i, T ≤ i → i ≤ 5*T → |rect A l i| ≤ B) :
    |weighted A r H T| ≤ 7*T*B := by
  obtain ⟨l,hh,he⟩ := decompose ha hl hu A
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add (base_bound ht (hb H le_rfl))
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun v hv =>
      interval_bound ht hn (hb (l v) (hh v)) (mem_Ico.mp hv).1 (mem_Ico.mp hv).2)))).trans
  rw [sum_const,Nat.card_Ico,show 5*T^2-2*T^2=3*T^2 by omega,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by field_simp;ring)
end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def coef (R d : ℕ) := if d ∣ R then char2 d else 0

theorem W_div (hd : d ∣ R) (hR : 0<R) (T : ℕ) :
    W T R d = (↑(min (R/d) (2*T) - T:ℕ):ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos hd hR
  have he : min R (2*T*d) - T*d = (min (R/d) (2*T)-T)*d := by
    rw [Nat.sub_mul,show min (R/d) (2*T)*d = min (R/d*d) (2*T*d) by
      rcases le_total (R/d) (2*T) with h|h
      · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_right _ h)]
      · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_right _ h)],Nat.div_mul_cancel hd]
  rw [W,he,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

theorem W_count (hd : d ∣ R) (hR : 0<R) (T : ℕ) :
    (∑ t ∈ Ico T (2*T), if R/d ≤ t then (1:ℝ) else 0) + W T R d = T := by
  rw [W_div hd hR,← sum_filter,show {t ∈ Ico T (2*T) | R/d ≤ t} =
    Ico (max T (R/d)) (2*T) by ext;simp,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : 2*T - max T (R/d) + (min (R/d) (2*T)-T)=T)

theorem W_support (ht : 0<T) (hu : R ≤ 5*T^2) (hd : 5*T < d) :
    W T R d = 0 :=
  W_high (by nlinarith)

theorem sum_on (h : 0<R) (g : ℕ → ℝ) (h₀ : ∀ d, X < d → g d=0) :
    block (fun d => g d * coef R d) 0 X = ∑ d ∈ R.divisors,g d * char2 d := by
  have he : {d ∈ Ioc 0 X | d ∣ R}=R.divisors.filter (fun d => d≤X) := by
    ext d
    rw [mem_filter,mem_filter,Nat.mem_divisors,mem_Ioc]
    exact ⟨fun ⟨⟨_,hl⟩,hd⟩ => ⟨⟨hd,h.ne'⟩,hl⟩,fun ⟨⟨hd,_⟩,hl⟩ =>
      ⟨⟨Nat.pos_of_dvd_of_pos hd h,hl⟩,hd⟩⟩
  unfold block coef
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,he]
  apply sum_subset (filter_subset ..)
  intro d hd hh
  rw [h₀ d (lt_of_not_ge (fun hl => hh (mem_filter.mpr ⟨hd,hl⟩))),zero_mul]

theorem left_row (h : 0<R) (t : ℕ) :
    block (coef R) 0 t = ∑ d ∈ R.divisors, (if d ≤ t then (1:ℝ) else 0)*char2 d := by
  rw [← sum_on (X:=t) h _ (fun d hd => if_neg hd.not_ge)]
  exact sum_congr rfl fun d hd => by dsimp;rw [if_pos (mem_Ioc.mp hd).2,one_mul]

theorem complementary (hm : R%8=1) (t : ℕ) :
    block (coef R) 0 t = ∑ d ∈ R.divisors,(if R/d ≤ t then (1:ℝ) else 0)*char2 d := by
  have h : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,h.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 h.ne'
  rw [left_row h]
  symm
  refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
  intro d hd
  rw [char_complement hm (Nat.mem_divisors.mp hd).1]

theorem combined (hm : R%8=1) (ht : 0<T) (hu : R ≤ 5*T^2) :
    (∑ t ∈ Ico T (2*T),block (coef R) 0 t) +
    block (fun d => W T R d * coef R d) 0 (5*T) = (T:ℝ)*sigma 2 R := by
  have h : 0<R := by omega
  have he : (sigma 2 R:ℝ) = ∑ d ∈ R.divisors,char2 d := by
    rw [sigma,Int.cast_sum]
    exact sum_congr rfl fun d hd => by
      rw [char2,if_pos (odd_dvd (by omega : R%2=1) (Nat.mem_divisors.mp hd).1)]
  simp_rw [complementary hm]
  rw [sum_on h _ (fun d hd => W_support ht hu hd),sum_comm,← sum_add_distrib,he,mul_sum]
  exact sum_congr rfl fun d hd => by
    rw [← sum_mul,← add_mul,W_count (Nat.mem_divisors.mp hd).1 h]
end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


def shift (r : ℕ → ℕ) (c : ℝ) (x d : ℕ) := coef (r x) d - if d=1 then c else 0

variable {r : ℕ → ℕ}
theorem shift_left (ht : 0<T) (x : ℕ) :
    block (shift r c x) 0 T = block (coef (r x)) 0 T - c := by
  unfold block shift
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_Ioc.mpr ⟨by decide,ht⟩)]

theorem shift_right (ht : 0<T) (hl : 2*T^2 ≤ r x) :
    block (fun d => W T (r x) d * shift r c x d) 0 (5*T) =
      block (fun d => W T (r x) d * coef (r x) d) 0 (5*T) - T*c := by
  unfold block shift
  simp_rw [mul_sub,mul_ite,mul_zero]
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_Ioc.mpr ⟨by decide,by omega⟩),
    W_low (by decide) (by nlinarith)]

theorem shift_row (ht : 0<T) (hl : 2*T^2 ≤ r x) (hu : r x ≤ 5*T^2) (hm : r x%8=1) :
    (∑ t ∈ Ico T (2*T),block (shift r c x) 0 t) +
    block (fun d => W T (r x) d * shift r c x d) 0 (5*T) =
      T*((sigma 2 (r x):ℝ)-2*c) := by
  rw [sum_congr rfl (fun t h => shift_left (r:=r) (c:=c)
    (ht.trans_le (mem_Ico.mp h).1) x),sum_sub_distrib,sum_const,Nat.card_Ico,
    show 2*T-T=T by omega,nsmul_eq_mul,shift_right ht hl]
  linarith only [combined hm ht hu]

theorem rect_eq (A : ℕ → ℕ → ℝ) (l X : ℕ) :
    rect A l X = ∑ x ∈ range l, block (A x) 0 X := by
  unfold rect block partialD
  rw [sum_comm]

theorem shift_rect (ht : 0<T) (L : ℕ) :
    rect (shift r c) L T = (∑ x ∈ range L, block (coef (r x)) 0 T) - L*c := by
  rw [rect_eq]
  simp_rw [shift_left ht]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]

theorem transfer (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (hm : ∀ x < H, r x%8=1)
    (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ l ≤ H, ∀ i, T ≤ i → i ≤ 5*T → |rect (shift r c) l i| ≤ B) :
    |(∑ x ∈ range H, (sigma 2 (r x):ℝ))-2*H*c| ≤ 8*B := by
  have he : (∑ t ∈ Ico T (2*T),rect (shift r c) H t) + weighted (shift r c) r H T =
      T*((∑ x ∈ range H, (sigma 2 (r x):ℝ))-2*H*c) := by
    simp_rw [rect_eq]
    rw [sum_comm,weighted,← sum_add_distrib,sum_congr rfl (fun x hx =>
      shift_row (c:=c) ht (hl x (mem_range.mp hx)) (hu x (mem_range.mp hx))
      (hm x (mem_range.mp hx))),← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  have hs : |∑ t ∈ Ico T (2*T),rect (shift r c) H t| ≤ T*B := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun t h => hb H le_rfl t (mem_Ico.mp h).1
      (by have := (mem_Ico.mp h).2; omega))).trans
    rw [sum_const,Nat.card_Ico,show 2*T-T=T by omega,nsmul_eq_mul]
  have hi := (abs_add_le ..).trans (add_le_add hs (weighted_le ha hl hu ht hn hb))
  rw [he,abs_mul,Nat.abs_cast] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<T by positivity)
  exact hi.trans_eq (by ring)

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open OMA.S_oeis_a262954

def scale (n : ℕ) := Nat.sqrt (2*n)
def size (n : ℕ) := Nat.sqrt (Nat.sqrt (n/2))

theorem size_spec (n : ℕ) : 2*(size n)^4 ≤ n := by
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide)]
  simpa [size,← pow_mul] using
    (Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl (size n))))

theorem size_min (hn : 40000000<n) : 64 ≤ size n := by
  rw [size,Nat.le_sqrt',Nat.le_sqrt',Nat.le_div_iff_mul_le (by decide)]
  omega

theorem scale_size (n : ℕ) : 2*(size n)^2 ≤ scale n := by
  rw [scale,Nat.le_sqrt']
  nlinarith [size_spec n]

theorem bounds (hn : 40000000<n) (hx : x<size n) :
    2*scale n^2 ≤ res n x ∧ res n x ≤ 5*scale n^2 := by
  have ha := size_spec n
  have hb := Nat.pow_le_pow_left hx.le 4
  have hc : scale n^2 ≤ 2*n := Nat.le_sqrt'.mp le_rfl
  have hd : 2*n < (scale n+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have he : 20 ≤ scale n := by have := scale_size n; have := size_min hn; nlinarith
  unfold res
  constructor
  · omega
  · nlinarith [show n-x^4 ≤ n by omega]

theorem sig_bound (hh : H^4 ≤ n) :
    (∑ x ∈ range H, (sigma 2 (res n x):ℝ)) ≤ 8*(OMA.S_oeis_a262954.a n:ℝ) := by
  have hs (x : ℕ) (hx : x ∈ range H) :
      (sigma 2 (res n x):ℝ) ≤ 8*((atX n x).ncard:ℝ) := by
    have hp := atX_lower ((Nat.pow_lt_pow_left (mem_range.mp hx) (by decide : 4≠0)).trans_le hh)
    have h₁ := sigma_nonneg (Or.inl rfl) (show res n x%2 = 1 by unfold res; omega)
    by_cases ht : (atX n x).ncard = 0
    · have h₀ : sigma 2 (res n x) = 0 := by
        by_contra he
        exact (Set.ncard_pos (atX_fin n x) |>.mpr (of_sigma
          ((Nat.pow_lt_pow_left (mem_range.mp hx) (by decide : 4≠0)).trans_le hh) he)).ne' ht
      simp [h₀,ht]
    exact_mod_cast (show sigma 2 (res n x) ≤ 8*((atX n x).ncard:ℤ) by split at hp <;> omega)
  apply (sum_le_sum hs).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_atX n (range H)) (by norm_num)

theorem center_le (hn : 40000000<n) (hb : 0 ≤ B)
    (h : ∀ l ≤ size n, ∀ i, scale n ≤ i → i ≤ 5*scale n →
      |rect (shift (res n) c) l i| ≤ B) :
    2*size n*c ≤ 8*OMA.S_oeis_a262954.a n+8*B := by
  have ha : Antitone (res n) := by
    intro x y hxy
    have := Nat.pow_le_pow_left hxy 4
    unfold res
    omega
  have ht : 0 < scale n := by have := size_min hn; have := scale_size n; nlinarith
  have h₁ := transfer ha (fun _ hx => (bounds hn hx).1) (fun _ hx => (bounds hn hx).2)
    (fun _ _ => by unfold res;omega) ht hb h
  have h₂ := sig_bound (show (size n)^4 ≤ n by have := size_spec n;omega)
  linarith only [h₂,(abs_le.mp h₁).1]

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


def raw (n L q : ℕ) := ∑ x ∈ range L, trace n q x
def sumQ (n L X : ℕ) (J : Finset ℕ) := ∑ q ∈ J, raw n L q * series (X/q)
def center (n T : ℕ) (J : Finset ℕ) := (∑ q ∈ J, (Local.b n q:ℝ)) * series (5*T)

theorem unfold_row (hx : x^4 ≤ n) (X : ℕ) :
    block (coef (res n x)) 0 X = ∑ q ∈ Icc 1 X,trace n q x * series (X/q) := by
  have he := hyp_sum X (fun q k => trace n q x * kernelL k)
  simp_rw [← mul_sum] at he
  unfold series block
  rw [← he,show Ioc 0 X=Icc 1 X by ext; simp; omega]
  refine sum_congr rfl fun d hd => ?_
  rw [expand_div (mem_Icc.mp hd).1]
  simp only [Nat.modEq_iff_dvd' (show 8*x^4 ≤ 8*n+1 by omega),coef,
    show res n x=8*n+1-8*x^4 by unfold res; omega]

theorem unfold_rect (hl : L ≤ size n) (hx : 0<X) (c : ℝ) :
    rect (shift (res n) c) L X = sumQ n L X (Icc 1 X) - L*c := by
  have he (x : ℕ) (h : x ∈ range L) : x^4 ≤ n := by
    have := Nat.pow_le_pow_left ((mem_range.mp h).le.trans hl) 4
    have := size_spec n
    omega
  rw [shift_rect hx,sum_congr rfl (fun x h => unfold_row (he x h) X),sum_comm]
  unfold sumQ raw
  simp_rw [sum_mul]

theorem raw_close {q : ℕ} (hl : L ≤ T) (hq : 0<q)
    (hx : T ≤ X) (hu : X ≤ 5*T) :
    |raw n L q * series (X/q) - L * (Local.b n q:ℝ) * series (5*T)| ≤ 6*q := by
  have ha : |raw n L q| ≤ L := by
    simpa only [raw,mul_one] using (abs_range (L:=L) (f:=trace n q) (fun i _ => trace_abs n q i))
  have he := mul_le_mul ha (series_diff ((Nat.div_le_self X q).trans hu)) (abs_nonneg _)
    (Nat.cast_nonneg _)
  rw [← abs_mul,mul_sub,abs_sub_comm] at he
  have hh := mul_le_mul (trace_err hq L n) (series_abs (5*T)) (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at hh
  have hd : (L:ℝ)*(2/(↑(X/q:ℕ)+1:ℝ)) ≤ 2*q := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have : (L:ℝ) < q*(↑(X/q:ℕ)+(1:ℝ)) :=
      by exact_mod_cast (hl.trans hx).trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  rw [abs_le] at hh he ⊢
  unfold raw at *
  constructor <;> linarith only [hh,he,hd]

theorem sumQ_close {J : Finset ℕ} (hj : J ⊆ Icc 1 Y) (hl : L ≤ T) (ht : 0<T)
    (hx : T ≤ X) (hu : X ≤ 5*T) :
    |sumQ n L X J - L * center n T J| ≤ 6*(Y:ℝ)^2 := by
  rw [sumQ,center,← mul_assoc,mul_sum,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _q ∈ J, 6*(Y:ℝ))
  · apply sum_le_sum
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hj hq)
    apply le_trans (raw_close hl hq₁ hx hu)
    gcongr
  · rw [sum_const,nsmul_eq_mul,sq,mul_left_comm (J.card:ℝ)]
    have h : J.card ≤ Y := by simpa using card_le_card hj
    gcongr

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


variable {J : Finset ℕ} {E : ℕ}
theorem size_scale (n : ℕ) : size n ≤ scale n := by
  have := scale_size n
  nlinarith

theorem center_bound (ht : 0<T) (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) :
    1 ≤ 2*(E:ℝ)*center n T J := by
  have h₂ := series_pos (u:=5*T) (by omega)
  have h₃ : (1:ℝ) ≤ E * ∑ q ∈ J, (Local.b n q:ℝ) := by exact_mod_cast hb
  have h₄ := mul_le_mul h₃ h₂ (by norm_num) (by linarith)
  unfold center
  linarith only [h₄]

theorem outside (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hf : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ L ≤ size n, ∃ X, scale n ≤ X ∧ X ≤ 5*scale n ∧
      (size n:ℝ)/(128*E) < |sumQ n L X (Icc 1 X \ J)| := by
  have he : 0 < E := by
    by_contra! h
    simp [show E=0 by omega] at hb
    norm_num at hb
  have ht : 0 < scale n := by have := size_scale n; have := size_min hn;omega
  have hyy : Y ≤ size n := by
    apply le_trans _ hs
    exact le_trans (Nat.le_self_pow (by decide : 2≠0) Y)
      (Nat.le_mul_of_pos_left _ (by positivity))
  by_contra! h
  have hu : 2*size n*center n (scale n) J ≤
      8*(OMA.S_oeis_a262954.a n:ℝ)+8*(size n/(128*E)+6*(Y:ℝ)^2) := by
    apply center_le hn (by positivity)
    intro l hl i hi hk
    have hj' : J ⊆ Icc 1 i :=
      hj.trans (Icc_subset_Icc_right (hyy.trans ((size_scale n).trans hi)))
    have hh := (abs_add_le ..).trans (add_le_add (h l hl i hi hk)
      (sumQ_close (n:=n) hj (hl.trans (size_scale n)) ht hi hk))
    rw [unfold_rect hl (ht.trans_le hi),sumQ,← sum_sdiff hj' (f:=fun q => raw n l q * series (i/q))]
    unfold sumQ at hh
    rwa [add_sub_assoc]
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) E)
  have hp := mul_le_mul_of_nonneg_left (center_bound ht hb) (Nat.cast_nonneg (α:=ℝ) (size n))
  have hq : 64*(E:ℝ)*Y^2 ≤ size n := by exact_mod_cast hs
  have hr : (E:ℝ) ≤ E*(Y:ℝ)^2 := by
    exact_mod_cast Nat.le_mul_of_pos_right E (pow_pos hy 2)
  have hz : 0 < (size n:ℝ) := by exact_mod_cast (show 0<size n by have := size_min hn;omega)
  have hw := mul_le_mul_of_nonneg_left
    (show (OMA.S_oeis_a262954.a n:ℝ) ≤ 1 by exact_mod_cast hf) (Nat.cast_nonneg (α:=ℝ) E)
  have hw' : (E:ℝ)*(size n/(128*(E:ℝ))) = size n/128 := by field_simp
  linarith only [hv,hp,hq,hr,hz,hw,hw']

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open Mesh
variable {J : Finset ℕ} {E : ℕ}

def bare (n L X : ℕ) (J : Finset ℕ) := ∑ q ∈ Icc 1 X \ J, raw n L q

theorem hyper (X q : ℕ) (hq : 0<q) :
    Icc 1 (X/q) = (Icc 1 X).filter (fun k => k*q ≤ X) := by
  ext k
  rw [mem_filter,mem_Icc,mem_Icc,← Nat.le_div_iff_mul_le hq]
  exact ⟨fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self X q)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem peel (n L X : ℕ) (J : Finset ℕ) :
    sumQ n L X (Icc 1 X \ J) = ∑ k ∈ Icc 1 X, bare n L (X/k) J * kernelL k := by
  have he (q) (h : q ∈ Icc 1 X \ J) : raw n L q * series (X/q) =
      ∑ k ∈ Icc 1 X, if k*q ≤ X then raw n L q * kernelL k else 0 := by
    rw [series,hyper X q (mem_Icc.mp (mem_sdiff.mp h).1).1,mul_sum,sum_filter]
  rw [sumQ,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← sum_filter,bare,hyper X k (mem_Icc.mp hk).1,sum_mul]
  congr 1
  ext q
  simp only [mem_filter,mem_sdiff,mul_comm k q,and_left_comm,and_comm]

theorem peel_bound (h : ∀ u ≤ X, |bare n L u J| ≤ B) (hb : 0 ≤ B) :
    |sumQ n L X (Icc 1 X \ J)| ≤ B * har X := by
  rw [peel,har_eq,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul,kernelL,abs_div,Nat.abs_cast]
  exact mul_le_mul (h _ (Nat.div_le_self ..))
    (div_le_div_of_nonneg_right (char_abs _) (by positivity)) (by positivity) hb

theorem har_pos (hx : 0<X) : 0<har X := by
  have he : har 1 = 1 := by simp [har]
  exact lt_of_lt_of_le (by rw [he]; norm_num) (har_mono (show 1≤X from hx))

theorem force_bare (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hf : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ L ≤ size n, ∃ X ≤ 5*scale n,
      (size n:ℝ)/(128*E*har (5*scale n)) < |bare n L X J| := by
  obtain ⟨l,hl,i,_,hi,h⟩ := outside hn hj hb hy hs hf
  have hd := har_pos (show 0<5*scale n by have := size_scale n; have := size_min hn; omega)
  by_contra! h'
  have hh := peel_bound (fun u hu => h' l hl u (hu.trans hi)) (by positivity)
  have hu := hh.trans (mul_le_mul_of_nonneg_left (har_mono hi) (by positivity))
  rw [← div_div,div_mul_cancel₀ _ hd.ne'] at hu
  exact h.not_ge hu

end
end A262954.BoxSum

namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


open Mesh Remaining
variable {J : Finset ℕ} {E : ℕ}

def cancellation (n E : ℕ) (J : Finset ℕ) : Prop :=
  ∀ L ≤ size n, ∀ X ≤ 5*scale n, |bare n L X J| ≤
    (size n:ℝ)/(128*E*har (5*scale n))

theorem large_count (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hc : cancellation n E J) :
    2 ≤ OMA.S_oeis_a262954.a n := by
  by_contra! h
  obtain ⟨l,hl,i,hi,he⟩ := force_bare hn hj hb hy hs (by omega)
  exact he.not_ge (hc l hl i hi)

theorem first (hn : 40000000<n) (hc : cancellation n 1 {1}) :
    2 ≤ OMA.S_oeis_a262954.a n :=
  large_count (Y:=1) hn (by simp) (by simp) le_rfl (by simpa using size_min hn) hc

open Sift (cutoff cutoff_le)
theorem improve (j : ℕ) :
    ∃ J : Finset ℕ, Icc 1 (cutoff j) ⊆ J ∧ J ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n, 40000000<n → 64*2^(120*j+1)*((cutoff j)^65260)^2 ≤ size n →
        cancellation n (2^(120*j+1)) J → 2 ≤ OMA.S_oeis_a262954.a n := by
  obtain ⟨J,hj,ha,hb⟩ := short_positive j
  refine ⟨J,hj,ha,fun n hn hs hc => large_count hn ha ?_ ?_ hs hc⟩
  · exact_mod_cast hb n
  · exact Nat.one_le_pow _ _ (cutoff_le j).le

end
end A262954.BoxSum

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def clip (u : ℝ) := min 1 (max (-1) u)
def wt (M U d : ℕ) := 1 + clip ((M/(d:ℝ)-d)/U)

theorem clip_neg (u : ℝ) : clip (-u) = -clip u := by
  unfold clip
  simp only [min_def,max_def] <;> split_ifs <;> linarith

theorem clip_le (u : ℝ) : -1 ≤ clip u ∧ clip u ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem clip_lip (u v : ℝ) : |clip u - clip v| ≤ |u-v| := by
  simp only [clip,min_def,max_def,abs_le]
  have := le_abs_self (u-v)
  have := neg_le_abs (u-v)
  split_ifs <;> constructor <;> linarith

theorem wt_bounds (M U d : ℕ) : 0 ≤ wt M U d ∧ wt M U d ≤ 2 := by
  unfold wt
  have := clip_le (((M:ℝ)/d-d)/U)
  constructor <;> linarith

theorem wt_zero (ht : M < (T+1)^2) (hu : 0<U) (hd : T+U < d) :
    wt M U d = 0 := by
  have hp : 0<d := by omega
  have hv : M+U*d ≤ d*d := by
    have hh := Nat.mul_le_mul_left d (show T+1+U ≤ d by omega)
    have hj := Nat.mul_le_mul_right (T+1) (show T+1 ≤ d by omega)
    nlinarith only [hh,hj,ht]
  have he : ((M:ℝ)/d-d)/U ≤ -1 := by
    rw [div_le_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [show (M:ℝ)+U*d ≤ d*d by exact_mod_cast hv]
  rw [wt,clip,max_eq_left he,min_eq_right (by norm_num)]
  norm_num

theorem wt_two (ht : T^2 ≤ 2*R) (hu : 0<U) (hv : U≤T) (hd : 0<d) (hl : 4*d<T) :
    wt R U d = 2 := by
  have hh : (U+d)*d ≤ R := by
    nlinarith [Nat.mul_le_mul_right d hv]
  have he : 1 ≤ ((R:ℝ)/d-d)/U := by
    rw [le_div_iff₀ (by positivity),one_mul,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  rw [wt,clip,min_eq_left (he.trans (le_max_right ..))]
  norm_num

theorem wt_diff (ht : T^2 ≤ 2*R) (hm : R≤M)
    (hu : 0<U) (hv : U≤T) (hd : 0<d) :
    |wt M U d-wt R U d| ≤ 4*(↑(M-R:ℕ):ℝ)/(U*T) := by
  by_cases hl : 4*d<T
  · rw [wt_two ht hu hv hd hl,wt_two (by omega) hu hv hd hl,sub_self,abs_zero]
    positivity
  unfold wt
  rw [add_sub_add_left_eq_sub]
  apply (clip_lip ..).trans
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_div,← Nat.cast_sub hm,abs_of_nonneg (by positivity),
    div_div,div_le_div_iff₀ (by positivity) (by have : 0<T := (hu.trans_le hv); positivity)]
  have h : (T:ℝ) ≤ 4*d := by exact_mod_cast (le_of_not_gt hl)
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (↑(M-R:ℕ):ℝ)*U by positivity)]

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def row (c M U R : ℕ) := ∑ d ∈ R.divisors, wt M U d * (chi c d:ℝ)

theorem wt_pair (hd : d ∣ R) (hr : 0<R) (U : ℕ) :
    wt R U d + wt R U (R/d) = 2 := by
  have hp := Nat.pos_of_dvd_of_pos hd hr
  have he := Nat.div_pos (Nat.le_of_dvd hr hd) hp
  have h₁ : (R:ℝ)/d = ↑(R/d:ℕ) := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have h₂ : (R:ℝ)/↑(R/d:ℕ) = d := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [wt,wt,h₁,h₂,← neg_sub (↑(R/d:ℕ):ℝ) d,neg_div,clip_neg]
  ring

theorem row_exact (hm : R%8=1) (c U : ℕ) : row c R U R = sigma c R := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c R U R = ∑ d ∈ R.divisors, wt R U (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  suffices row c R U R + row c R U R = 2*(sigma c R:ℝ) by linarith
  nth_rw 2 [h]
  rw [row,← sum_add_distrib,sigma,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun d hd => by rw [← add_mul,wt_pair (Nat.mem_divisors.mp hd).1 hr]

theorem row_diff (ht : T^2 ≤ 2*R) (hm : R≤M) (hr : R%8=1)
    (hu : 0<U) (hv : U≤T) (c : ℕ) :
    |row c M U R - sigma c R| ≤ R.divisors.card*(4*(↑(M-R:ℕ):ℝ)/(U*T)) := by
  rw [← row_exact hr c U,row,row,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi; split <;> norm_num,mul_one]
  exact wt_diff ht hm hu hv (Nat.pos_of_mem_divisors hd)

def cost (H V T U : ℕ) : ℝ := 32*(2*(H:ℝ))^4*V/(U*T)

theorem row_le (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hi : i<H) (c : ℕ) :
    row c (8*n+1) U (Sift.residual n i) ≤ sigma c (Sift.residual n i) + cost H V T U := by
  have he := Nat.pow_le_pow_left (show phase n+2*i ≤ 2*H by unfold phase; split <;> omega) 4
  have hd : 8*n+1-Sift.residual n i ≤ 8*(2*H)^4 := by unfold Sift.residual;omega
  have ha : Sift.residual n i ≤ 8*n+1 := by unfold Sift.residual;omega
  have hb : T^2 ≤ 2*Sift.residual n i := by omega
  have hh := row_diff hb ha (by unfold Sift.residual;omega) hu hv c
  rw [add_comm _ (cost H V T U),← sub_le_iff_le_add]
  apply (le_abs_self _).trans (hh.trans _)
  have hx := hV _ ha
  unfold cost
  rw [show 32*(2*(H:ℝ))^4*V/(U*T) = V*(4*↑(8*(2*H)^4:ℕ)/(U*T)) by push_cast; ring]
  gcongr

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def signal (c n U i : ℕ) : ℂ := row c (8*n+1) U (Sift.residual n i)

theorem all_sigma (hc : c=1 ∨ c=2) (hn : (2*H)^4≤n) (hf : ¬GoalAt n) :
    ∑ i ∈ range H, (sigma c (Sift.residual n i):ℝ) ≤ 8 := by
  have hp : primesTo 0 = ∅ := by decide
  simpa only [Straight.pool,candidates,hp,survivors,notMem_empty,IsEmpty.forall_iff,
    forall_const,filter_true] using Joint.sum_bound c hc hn hf 0

theorem smear_upper {f : ℕ → ℂ} (hw : 0<W) (hh : b+A+q*W ≤ H)
    (hf : ∀ j, j+A ≤ H → ∑ i ∈ range A, (f (j+i)).re ≤ u) :
    (smear W A q f b).re ≤ u := by
  induction q generalizing b with
  | zero =>
    rw [smear,Complex.re_sum]
    exact hf b (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hh
    have hh' : (∑ i ∈ range W, (smear W A q f (b+i)).re) ≤ W*u := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range W) (fun i hi => ih (b:=b+i) (by have := mem_range.mp hi;omega)))
    rw [smear,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,
      div_le_iff₀ (by positivity),mul_comm]
    exact hh'

theorem observed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hw : 0<W) (ha : A+q*W ≤ H) :
    (smear W A q (signal c n U) 0).re ≤ 8+A*cost H V T U := by
  let f (i) := (sigma c (Sift.residual n i):ℝ)
  have hp (i) : 0 ≤ f i := by
    unfold f
    exact_mod_cast sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
  have h₀ := all_sigma hc (show (2*H)^4≤n by omega) hf
  apply smear_upper hw (by omega : 0+A+q*W≤H)
  intro j hj
  have hs : ∑ i ∈ range A, f (j+i) ≤ 8 := by
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono hj) (fun i _ _ => hp i)).trans h₀
    rw [sum_range_add] at hs
    exact (le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i))).trans hs
  have he (i) (hi : i ∈ range A) : (signal c n U (j+i)).re ≤ f (j+i) + cost H V T U := by
    rw [signal,Complex.ofReal_re]
    exact row_le hn ht hu hv hV (by have := mem_range.mp hi;omega) c
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left hs _

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def factorR (n U d : ℕ) : ℂ := wt (8*n+1) U d

def forecast (c n T U : ℕ) := ∑ d ∈ roughSet 2 (T+U),
  wt (8*n+1) U d * (Short.single c n d:ℝ)

def sound (F : ℕ → Finset ℕ) (c n T U i : ℕ) :=
  ∑ d ∈ roughSet 2 (T+U), factorR n U d * Spectrum.tone F c n 1 0 d i

def modes (F : ℕ → Finset ℕ) (c n T U W A q : ℕ) :=
  ∑ d ∈ roughSet 2 (T+U), factorR n U d * Spectrum.piece F c n 1 0 W A q d

theorem weight_filter (hr : R%8=1) (ht : M<(T+1)^2) (hu : 0<U) (c : ℕ) :
    row c M U R = ∑ d ∈ roughSet 2 (T+U), wt M U d *
      (if d ∣ R then (chi c d:ℝ) else 0) := by
  have hf : {d ∈ roughSet 2 (T+U) | d ∣ R} = R.divisors.filter (fun d => d≤T+U) := by
    ext d
    rw [mem_filter,mem_filter,mem_rough,Nat.mem_divisors]
    refine ⟨fun ⟨⟨_,hl,_⟩,h⟩ => ⟨⟨h,by omega⟩,hl⟩,?_⟩
    rintro ⟨⟨h,hh⟩,hl⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),hl,?_⟩,h⟩
    intro p hp hd
    have := hp.two_le
    have := hd.trans h
    by_contra! hv
    have : p=2 := by omega
    subst p
    omega
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,hf,row]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  rw [wt_zero ht hu (lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hd,h⟩))),zero_mul]

theorem signal_eq (hx : (point n i)^4 < n) (ht : 8*n+1<(T+1)^2) (hu : 0<U) (c : ℕ) :
    signal c n U i = sound nonzero c n T U i + forecast c n T U := by
  rw [signal,weight_filter (by unfold Sift.residual; omega) ht hu,Complex.ofReal_sum,sound,
    forecast,Complex.ofReal_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,_,hr⟩ := mem_rough.mp hd
  have hm : d.Coprime (2*1) := by
    rw [mul_one,Nat.coprime_two_right,Nat.odd_iff]
    exact Straight.rough_odd le_rfl hr
  rw [Spectrum.tone_eq (by decide : 1<2) hm hr hp,one_mul,zero_add,factorR,
    Complex.ofReal_mul,Complex.ofReal_mul,← mul_add]
  simp only [Straight.block_iff hp hx,Complex.ofReal_ratCast,sub_add_cancel]
  split <;> simp

theorem transform (F : ℕ → Finset ℕ) (c n T U W A q : ℕ) :
    smear W A q (sound F c n T U) 0 = modes F c n T U W A q := by
  unfold sound modes
  rw [smear_sum]
  apply sum_congr rfl
  intro d _
  rw [smear_mul,Spectrum.apply_tone]

theorem constant (hw : 0<W) (z : ℂ) (A q b : ℕ) :
    smear W A q (fun _ => z) b = A*z := by
  induction q generalizing b with
  | zero => simp [smear]
  | succ q ih =>
    simp only [smear,ih,sum_const,card_range,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hw.ne' : (W:ℂ) ≠ 0)]

theorem spectrum_eq (hn : (2*H)^4≤n) (ht : 8*n+1<(T+1)^2) (hu : 0<U)
    (hw : 0<W) (ha : A+q*W ≤ H) (c : ℕ) :
    smear W A q (signal c n U) 0 =
      modes nonzero c n T U W A q + A*(forecast c n T U:ℂ) := by
  have he (i) (hi : i<H) := signal_eq (i:=i) (phase_spec hn hi).1 ht hu c
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add,transform,constant hw]

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def low (c n T U W A q : ℕ) := modes (fun d => band d W) c n T U W A q
def loss (T U q : ℕ) : ℝ := 2*((T:ℝ)+U)^2*(1/2)^q

theorem low_eq (c n T U W A q : ℕ) :
    low c n T U W A q = ∑ d ∈ roughSet 2 (T+U) with W < 2*d,
      factorR n U d * Spectrum.piece (fun k => band k W) c n 1 0 W A q d := by
  symm
  apply sum_subset (filter_subset ..)
  intro d hd h
  have hb := band_empty (le_of_not_gt (fun hh => h (mem_filter.mpr ⟨hd,hh⟩)))
  simp [Spectrum.piece,hb]

theorem split_modes (c n T U W A q : ℕ) :
    modes nonzero c n T U W A q - low c n T U W A q =
      modes (highBand W) c n T U W A q := by
  rw [low,modes,modes,modes,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sub,Spectrum.piece,Spectrum.piece,Spectrum.piece,← mul_sub,← sum_sub_distrib]
  exact congrArg _ (congrArg _ (sum_congr rfl fun a _ =>
    (sum_sdiff_eq_sub (show band d W ⊆ nonzero d from filter_subset ..)).symm))

theorem high_le (hw : 0<W) (c n T U A q : ℕ) :
    ‖modes (highBand W) c n T U W A q‖ ≤ A*loss T U q := by
  let S := roughSet 2 (T+U)
  have hc : S.card ≤ T+U := by
    have hh : S ⊆ Icc 1 (T+U) := filter_subset ..
    simpa using card_le_card hh
  have hh (d) (hd : d ∈ S) :
      ‖factorR n U d * Spectrum.piece (highBand W) c n 1 0 W A q d‖ ≤
        2*((T:ℝ)+U)*(A*(1/2)^q) := by
    have ha := (wt_bounds (8*n+1) U d)
    rw [_root_.norm_mul,factorR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1,mul_assoc]
    apply mul_le_mul ha.2 _ (norm_nonneg _) (by positivity)
    apply (Spectrum.high_piece hw (mem_rough.mp hd).1 _ _ _ _ _ _).trans
    have hb : (blocked n d).card ≤ T+U :=
      (card_filter_le ..).trans ((card_range d).le.trans (mem_rough.mp hd).2.1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,loss]
  exact (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ T+(U:ℝ) by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

theorem necessary (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1) (ht' : 8*n+1<(T+1)^2)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hw : 0<W) (ha : A+q*W ≤ H) :
    (low c n T U W A q).re + A*forecast c n T U ≤ 8+A*(cost H V T U+loss T U q) := by
  have he := observed hc hf hn ht hu hv hV hw ha
  rw [spectrum_eq (by omega : (2*H)^4≤n) ht' hu hw ha,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,mul_zero,sub_zero] at he
  have hh := (Complex.abs_re_le_norm _).trans (high_le hw c n T U A q)
  rw [← split_modes,Complex.sub_re] at hh
  linarith only [he,(abs_le.mp hh).1]

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

variable {B l : ℕ}

structure Choice (n B k : ℕ) : Prop where
  lo : 8200 ≤ B
  min : B^(4*k+8) ≤ 8*n+1
  max : 8*n+1 ≤ B^(4*k+9)
  tax : Mesh.tax (4*k+10) ≤ B
  fit : B^(4*k+11) ≤ 2^B

theorem choose (k : ℕ) : ∃ N, ∀ n ≥ N, ∃ B, Choice n B k := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (4*k+11) (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let D := 8200 + 2^(4*k+8) + Mesh.tax (4*k+10) + b
  refine ⟨D^(4*k+8),fun n hn => ?_⟩
  obtain ⟨B,hB,h₁,h₂⟩ := greedy_step (fun t => t^(4*k+8))
    (fun t => Nat.le_self_pow (by omega) _) (show D^(4*k+8) ≤ 8*n+1 by omega)
  have aux (a b c d e : ℕ) (h : a+b+c+d ≤ e) : a≤e ∧ b≤e ∧ c≤e ∧ d≤e := by omega
  obtain ⟨hlo,hp,ht,hb'⟩ := aux 8200 (2^(4*k+8)) (Mesh.tax (4*k+10)) b B hB
  have he : (B:ℝ)^(4*k+11) / 2^B < 1 := hb B hb'
  refine ⟨B,hlo,h₁,?_,ht,?_⟩
  · apply le_trans h₂.le
    refine (Nat.pow_le_pow_left (by omega : B+1 ≤ 2*B) _).trans ?_
    rw [mul_pow,show 4*k+9=4*k+8+1 by omega,pow_succ' B (4*k+8)]
    exact Nat.mul_le_mul_right _ hp
  · exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<2^B)).mp he).le

theorem Choice.pos (e : Choice n B k) : 0 < B := lt_of_lt_of_le (by decide) e.lo

theorem Choice.divisors (e : Choice n B k) : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ B := by
  intro r hr
  have hh := (Mesh.tau_bound (by omega : 0<4*k+10) r).trans (Nat.mul_le_mul e.tax (hr.trans e.max))
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by omega : 4*k+10≠0)).not_ge hh

theorem Choice.height (e : Choice n B k) : 2*(2*(2*B^(k+1)))^4 ≤ n := by
  have h₀ : 4096 < B^4 := lt_of_lt_of_le (by have := e.lo;omega) (Nat.le_self_pow (by decide) _)
  have h₁ := e.min
  rw [show 4*k+8=4+(k+1)*4 by omega,pow_add,pow_mul] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos (pow_pos e.pos (k+1)) 4)
  rw [mul_pow,mul_pow]
  omega

theorem Choice.sqrt (e : Choice n B k) : B^(2*k+4) ≤ root n := by
  rw [root,Nat.le_sqrt',← pow_mul,show (2*k+4)*2=4*k+8 by omega]
  exact e.min

theorem Choice.width (e : Choice n B (9*l)) :
    (8*n+1)^l ≤ (B^(9*l))^(4*l+1) := by
  rw [← pow_mul,show 9*l*(4*l+1)=(4*(9*l)+9)*l by ring,pow_mul]
  exact Nat.pow_le_pow_left e.max _

end
end A262954.Taper

namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

variable {B l : ℕ}

theorem Choice.cost (e : Choice n B k) (hu : B^(2*k+3) ≤ U) :
    Taper.cost (2*B^(k+1)) B (root n) U ≤ 8192/(B:ℝ)^2 := by
  have hp := e.pos
  have h₁ : (B:ℝ)^(2*k+3) ≤ U := by exact_mod_cast hu
  have h₂ : (B:ℝ)^(2*k+4) ≤ root n := by exact_mod_cast e.sqrt
  have h₃ : 0 < U := lt_of_lt_of_le (by positivity) hu
  have h₄ : 0 < root n := lt_of_lt_of_le (by positivity) e.sqrt
  unfold Taper.cost
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 8192))
  rw [← pow_add,show 2*k+3+(2*k+4)=(k+1)*4+3 by omega,pow_add (B:ℝ) ((k+1)*4) 3,pow_mul]
  exact le_of_eq (by ring)

theorem Choice.loss (e : Choice n B k) (hv : U ≤ root n) (hq : B^(4*k+11) ≤ 2^q) :
    Taper.loss (root n) U q ≤ 8/(B:ℝ)^2 := by
  have hp := e.pos
  have h₁ : ((root n:ℝ)+U)^2 ≤ 4*(B:ℝ)^(4*k+9) := by
    have hh : (root n)^2 ≤ 8*n+1 := Nat.le_sqrt'.mp le_rfl
    have hl : (root n+U)^2 ≤ 4*B^(4*k+9) := by
      apply le_trans (Nat.pow_le_pow_left (show root n+U ≤ 2*root n by omega) 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (hh.trans e.max)
    exact_mod_cast hl
  have h₂ : (B:ℝ)^(4*k+9)*B^2 ≤ 2^q := by
    rw [← pow_add]
    exact_mod_cast hq
  rw [Taper.loss,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (B:ℝ))]

def signed (c n B k U q : ℕ) := forecast c n (root n) U +
  (low c n (root n) U (B^k) (B^(k+1)) q).re / (B:ℝ)^(k+1)

theorem Choice.bound (e : Choice n B k) (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hu : B^(2*k+3) ≤ U) (hv : U ≤ root n) (hq : B^(4*k+11) ≤ 2^q) (hq' : q≤B) :
    signed c n B k U q ≤ 9/(B:ℝ) := by
  have hp := e.pos
  have ha : B^(k+1)+q*B^k ≤ 2*B^(k+1) := by
    rw [pow_succ',two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hq') _
  have hh := necessary hc hf e.height (Nat.le_sqrt'.mp (le_refl (root n)))
    (Nat.lt_succ_sqrt' _) (lt_of_lt_of_le (by positivity) hu) hv e.divisors (by positivity) ha
  have ho : (8200:ℝ) ≤ B := by exact_mod_cast e.lo
  have h₁ : 8200/(B:ℝ)^2 ≤ 1/B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq]
    gcongr
  have h₂ : 8/(B:ℝ)^(k+1) ≤ 8/B := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast Nat.le_self_pow (by omega : k+1≠0) B
  have h₃ : signed c n B k U q ≤ 8/(B:ℝ)^(k+1)+Taper.cost (2*B^(k+1)) B (root n) U +
      Taper.loss (root n) U q := by
    unfold signed
    push_cast at hh
    field_simp
    linarith only [hh]
  have h₄ := e.cost hu
  have h₅ := e.loss hv hq
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₃,h₂,h₁,h₄,h₅]

end
end A262954.Taper

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def N (m : ℕ) := 2*m+1

def term (m j : ℕ) (u : ℝ) := u^j * (1-u)^(N m-j) * (N m).choose j
def vote (m : ℕ) (u : ℝ) := 2*∑ j ∈ range (N m+1), if m<j then term m j u else 0

theorem swap (hj : j ≤ N m) (u : ℝ) : term m (N m-j) (1-u) = term m j u := by
  rw [term,term,Nat.sub_sub_self hj,Nat.choose_symm hj,sub_sub_cancel,mul_comm ((1-u)^_)]

theorem complementary (m : ℕ) (u : ℝ) : vote m u + vote m (1-u) = 2 := by
  rw [vote,vote,← mul_add,← sum_range_reflect
    (fun j => if m < j then term m j (1-u) else 0),← sum_add_distrib]
  have he (j) (hj : j ∈ range (N m+1)) : (if m<j then term m j u else 0) +
      (if m<N m+1-1-j then term m (N m+1-1-j) (1-u) else 0) = term m j u := by
    rw [Nat.add_sub_cancel,swap (Nat.le_of_lt_succ (mem_range.mp hj))]
    have he : m<N m-j ↔ ¬ m<j := by unfold N;omega
    simp only [he]
    by_cases h : m<j <;> simp [h]
  rw [sum_congr rfl he]
  unfold term
  rw [← add_pow,add_sub_cancel,one_pow,mul_one]

theorem tail_term (hu : 0 ≤ u) (ht : u ≤ 1/4) (hj : m<j) (hj' : j≤N m) :
    term m j u ≤ (3/16:ℝ)^m * (1/4) * (N m).choose j := by
  have hp : u*(1-u) ≤ 3/16 := by nlinarith
  have h₁ : u^2 ≤ 3/16 := by nlinarith
  let r := j-(m+1)
  have he : m=r+(N m-j) := by simp only [r,N] at *;omega
  have ha : j=r*2+(N m-j)+1 := by simp only [r,N] at *;omega
  unfold term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht' := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h₁ r)
    (pow_le_pow_left₀ (mul_nonneg hu (by linarith : 0≤1-u)) hp (N m-j))
    (by have : 0≤1-u := by linarith
        positivity) (by positivity)
  rw [← pow_add,← he,← pow_mul,mul_pow,mul_comm 2 r,← mul_assoc,← pow_add] at ht'
  apply le_trans _ (mul_le_mul ht' ht hu (by positivity))
  rw [show u^j = u^(r*2+(N m-j))*u by rw [← pow_succ,← ha]]
  exact le_of_eq (by ring)

theorem vote_small (hu : 0≤u) (ht : u≤1/4) (m : ℕ) :
    0 ≤ vote m u ∧ vote m u ≤ 2*(3/4:ℝ)^m := by
  have h : 0≤1-u := by linarith
  constructor
  · unfold vote term
    positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (b := ∑ j ∈ range (N m+1), (3/16:ℝ)^m * (1/4) * (N m).choose j)
  · apply sum_le_sum
    intro j hj
    split
    · exact tail_term hu ht (by assumption) (Nat.le_of_lt_succ (mem_range.mp hj))
    · positivity
  rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  rw [N,pow_succ,pow_mul]
  have he : (3/16:ℝ)^m * 4^m = (3/4:ℝ)^m := by rw [← mul_pow];norm_num
  norm_num
  nlinarith [show (0:ℝ) ≤ (3/4:ℝ)^m by positivity]

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def pos (T R d : ℕ) : ℝ := (1+((R:ℝ)/d-d)/(2*T))/2
def weight (T m R d : ℕ) : ℝ :=
  if 2*d<T then 2 else if d≤2*T then vote m (pos T R d) else 0

theorem pos_pair (hp : 0<d) (hr : 0<r) (T : ℕ) :
    pos T (d*r) r = 1-pos T (d*r) d := by
  unfold pos
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem small (ht : 0<T) (hl : 3*T^2 ≤ 4*(d*r)) (hd : 2*d<T) (m : ℕ) :
    |weight T m (d*r) d + weight T m (d*r) r - 2| ≤ 2*(3/4:ℝ)^m := by
  have hh : 3*T < 2*r := by
    by_contra! hh
    have : 4*(d*r) < 3*T^2 := by
      nlinarith only [Nat.mul_le_mul_left (2*d) hh,Nat.mul_lt_mul_of_pos_right hd (by omega : 0<3*T)]
    omega
  rw [weight,weight,if_pos hd,if_neg (by omega : ¬2*r<T),add_comm,add_sub_cancel_right]
  split
  · rename_i h
    have he : pos T (d*r) r = (1+((d:ℝ)-r)/(2*T))/2 := by
      rw [pos,Nat.cast_mul,mul_div_cancel_right₀ _ (by have : 0<r := (by omega);positivity)]
    have h₁ : 0 ≤ pos T (d*r) r := by
      rw [he]
      apply div_nonneg _ (by norm_num)
      rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (by positivity)]
      linarith only [show (r:ℝ) ≤ 2*T by exact_mod_cast h,Nat.cast_nonneg (α:=ℝ) d]
    have h₂ : pos T (d*r) r ≤ 1/4 := by
      rw [he,div_le_iff₀ (by positivity),← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
      linarith only [show 2*(d:ℝ)<T by exact_mod_cast hd,show 3*(T:ℝ)<2*r by exact_mod_cast hh]
    have h₃ := vote_small h₁ h₂ m
    rw [abs_of_nonneg h₃.1]
    exact h₃.2
  · rw [abs_zero]
    positivity

theorem pair (ht : 0<T) (hl : 3*T^2 ≤ 4*(d*r)) (hu : d*r ≤ T^2) (m : ℕ) :
    |weight T m (d*r) d + weight T m (d*r) r - 2| ≤ 2*(3/4:ℝ)^m := by
  by_cases hd : 2*d<T
  · exact small ht hl hd m
  by_cases hr : 2*r<T
  · rw [mul_comm d r,add_comm]
    exact small ht (by rwa [mul_comm r d]) hr m
  have hd' : d≤2*T := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d (show T≤2*r by omega)]
  have hr' : r≤2*T := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left r (show T≤2*d by omega)]
  rw [weight,weight,if_neg hd,if_neg hr,if_pos hd',if_pos hr',
    pos_pair (by omega) (by omega),complementary,sub_self,abs_zero]
  positivity

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def row (c T m R : ℕ) := ∑ d ∈ R.divisors,weight T m R d * (chi c d:ℝ)
def tax (M m : ℕ) := 2*(M:ℝ)*(3/4)^m

theorem row_diff (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (hM : R ≤ M) (c m : ℕ) :
    row c T m R ≤ sigma c R + tax M m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have hc : R.divisors.card ≤ M := by
    have hh : R.divisors ⊆ Icc 1 M := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hM⟩
    simpa using card_le_card hh
  have ha (d) (hd : d ∈ R.divisors) :
      weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ) ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := sum_le_sum ha
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb
  have hh := mul_le_mul_of_nonneg_right (show (R.divisors.card:ℝ) ≤ M by exact_mod_cast hc)
    (show 0≤2*(3/4:ℝ)^m by positivity)
  unfold tax
  linarith only [hb,hh,show 0≤(M:ℝ)*(3/4)^m by positivity]

def signal (c n T m i : ℕ) : ℂ := row c T m (Sift.residual n i)


structure Box (n H T : ℕ) : Prop where
  pos : 0 < T
  upper : 8*n+1 ≤ T^2
  lower : 3*T^2+32*(2*H)^4 ≤ 4*(8*n+1)
  small : 8*(2*H)^4 ≤ 8*n+1

theorem Box.le (e : Box n H T) : (2*H)^4 ≤ n := by have := e.small;omega

theorem Box.fit (e : Box n H T) (hi : i < H) :
    3*T^2 ≤ 4*Sift.residual n i ∧ Sift.residual n i ≤ 8*n+1 := by
  have := Nat.pow_le_pow_left (show phase n+2*i ≤ 2*H by unfold phase;split <;> omega) 4
  have := e.lower
  unfold Sift.residual
  omega

theorem observed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (e : Box n H T) (hw : 0<W) (ha : A+q*W ≤ H) :
    (smear W A q (signal c n T m) 0).re ≤ 8+A*tax (8*n+1) m := by
  let f (i) := (sigma c (Sift.residual n i):ℝ)
  have hp (i) : 0 ≤ f i := by
    unfold f
    exact_mod_cast sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
  have h₀ := Taper.all_sigma hc e.le hf
  apply Taper.smear_upper hw (by omega : 0+A+q*W≤H)
  intro j hj
  have hs : ∑ i ∈ range A, f (j+i) ≤ 8 := by
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono hj) (fun i _ _ => hp i)).trans h₀
    rw [sum_range_add] at hs
    exact (le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i))).trans hs
  have he (i) (hi : i ∈ range A) : (signal c n T m (j+i)).re ≤ f (j+i) + tax (8*n+1) m := by
    rw [signal,Complex.ofReal_re]
    have h := e.fit (show j+i<H by have := mem_range.mp hi;omega)
    exact row_diff e.pos h.1 (h.2.trans e.upper) (by unfold Sift.residual;omega) h.2 c m
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left hs _

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def coord (n H i : ℕ) : ℝ := (point n i:ℝ)/(2*H)
variable {f g : ℕ → ℝ}
inductive Poly (n H : ℕ) : ℕ → ℝ → (ℕ → ℝ) → Prop where
  | single (j : ℕ) (u : ℝ) : Poly n H j |u| (fun i => u*(coord n H i)^j)
  | add {f g : ℕ → ℝ} {j : ℕ} {u v : ℝ} : Poly n H j u f → Poly n H j v g → Poly n H j (u+v) (fun i => f i+g i)
  | up {f : ℕ → ℝ} {j k : ℕ} {u v : ℝ} : Poly n H j u f → j≤k → u≤v → Poly n H k v f

theorem Poly.nn (hf : Poly n H j u f) : 0 ≤ u := by
  induction hf with
  | single => exact abs_nonneg _
  | add _ _ hf hg => exact add_nonneg hf hg
  | up _ _ h ih => exact ih.trans h

theorem Poly.const (hu : |u| ≤ v) : Poly n H j v (fun _ => u) := by
  simpa only [pow_zero,mul_one] using (Poly.single (n:=n) (H:=H) 0 u).up (Nat.zero_le j) hu

theorem Poly.left (hg : Poly n H k v g) (u : ℝ) (j : ℕ) :
    Poly n H (j+k) (|u| * v) (fun i => u*(coord n H i)^j*g i) := by
  induction hg with
  | single k w =>
    have he (i : ℕ) : u*coord n H i^j*(w*coord n H i^k) = (u*w)*coord n H i^(j+k) := by
      rw [pow_add];ring
    simp_rw [he,← abs_mul]
    exact single _ _
  | add _ _ hf hg =>
    simp_rw [mul_add]
    exact hf.add hg
  | up _ h₁ h₂ ih =>
    exact ih.up (by omega) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

theorem Poly.mul (hf : Poly n H j u f) (hg : Poly n H k v g) :
    Poly n H (j+k) (u*v) (fun i => f i*g i) := by
  induction hf with
  | single => exact hg.left _ _
  | add _ _ hf hh =>
    simp_rw [add_mul]
    exact hf.add hh
  | up _ h₁ h₂ ih =>
    exact ih.up (by omega) (mul_le_mul_of_nonneg_right h₂ hg.nn)

theorem Poly.pow (hf : Poly n H j u f) (k : ℕ) :
    Poly n H (j*k) (u^k) (fun i => f i^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact const (by norm_num)
  | succ k ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem Poly.sum {α : Type} (S : Finset α) {w : α → ℝ} {F : α → ℕ → ℝ}
    (h : ∀ x ∈ S, Poly n H j (w x) (F x)) :
    Poly n H j (∑ x ∈ S,w x) (fun i => ∑ x ∈ S,F x i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact const (by simp)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun x hx => h x (mem_insert_of_mem hx))

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {f g : ℕ → ℝ}

theorem coord_le (hi : i<H) : |coord n H i| ≤ 1 := by
  have hh : 0<H := by omega
  rw [coord,abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact_mod_cast (show point n i ≤ 2*H by unfold point phase;split <;> omega)

theorem Poly.le (hf : Poly n H j u f) (hi : i<H) : |f i| ≤ u := by
  induction hf with
  | single k a =>
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (coord_le hi))
  | add _ _ ih ig => exact (abs_add_le ..).trans (add_le_add ih ig)
  | up _ _ h ih => exact ih.trans h

theorem coord_shift (n H i s : ℕ) :
    coord n H (s+i) = coord n H i + s/(H:ℝ) := by
  unfold coord point
  push_cast
  by_cases hH : H=0
  · simp [hH]
  field_simp
  ring

theorem single_coord (n H : ℕ) : Poly n H 1 1 (coord n H) := by
  simpa using Poly.single (n:=n) (H:=H) 1 1

theorem shifted_coord (n H s : ℕ) : Poly n H 1 (1+s/(H:ℝ)) (fun i => coord n H (s+i)) := by
  simp_rw [coord_shift]
  exact (single_coord n H).add (Poly.const (by rw [abs_of_nonneg (by positivity)]))

theorem jump_pow (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) (n : ℕ) :
    Poly n H j (2*j*(W/(H:ℝ))) (fun i => coord n H (s+i)^j - coord n H i^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,sub_self,Nat.cast_zero,mul_zero,zero_mul]
    exact Poly.const (by simp)
  | succ j ih =>
    have hk : 8*j*W ≤ H := le_trans
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 (Nat.le_succ _))) hj
    have he (i) : coord n H (s+i)^(j+1) - coord n H i^(j+1) =
        (coord n H (s+i)^j - coord n H i^j)*coord n H (s+i) +
          s/(H:ℝ)*coord n H i^j := by rw [coord_shift];ring
    simp_rw [he]
    have ha := (ih hk).mul (shifted_coord n H s)
    have hb := (Poly.single (n:=n) (H:=H) j (s/(H:ℝ))).up (Nat.le_succ _)
      (abs_of_nonneg (by positivity)).le
    apply (ha.add hb).up le_rfl
    have hh : (8:ℝ)*j*(W/(H:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hk
    have hw : s/(H:ℝ) ≤ W/(H:ℝ) := by gcongr
    push_cast
    nlinarith only [hw,mul_le_mul_of_nonneg_right hh (show 0≤ s/(H:ℝ) by positivity),
      show (0:ℝ)≤ s/(H:ℝ) by positivity]

theorem Poly.jump (hf : Poly n H j u f) (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) :
    Poly n H j (u/4) (fun i => f (s+i)-f i) := by
  induction hf with
  | single k a =>
    simp_rw [← mul_sub]
    have he := (Poly.const (n:=n) (H:=H) (j:=0) (le_refl |a|)).mul (jump_pow hH hs hj n)
    apply he.up (by omega)
    have hh : (2:ℝ)*k*(W/(H:ℝ)) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show (8:ℝ)*k*W ≤ H by exact_mod_cast hj]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  | @add f g k u v _ _ ih ig =>
    simp_rw [add_sub_add_comm (f _) (g _),add_div]
    exact (ih hj).add (ig hj)
  | up _ h₁ h₂ ih =>
    exact (ih ((Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 h₁)).trans hj)).up h₁
      (div_le_div_of_nonneg_right h₂ (by norm_num))

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {f : ℕ → ℝ}
def price (m : ℕ) : ℝ := 2*4^(N m)

theorem poly_vote (ha : Poly n H 4 2 f) (hb : Poly n H 4 2 (fun i => 1-f i)) (m : ℕ) :
    Poly n H (4*N m) (price m) (fun i => vote m (f i)) := by
  let w (j) := (2:ℝ)^(N m)*(N m).choose j
  have hp (j) (hj : j ∈ range (N m+1)) : Poly n H (4*N m) (w j)
      (fun i => if m<j then term m j (f i) else 0) := by
    by_cases h : m<j
    · simp only [if_pos h,term]
      have hh := ((ha.pow j).mul (hb.pow (N m-j))).mul
        (Poly.const (j:=0) (abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) ((N m).choose j))).le)
      rw [← mul_add,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))] at hh
      exact hh
    · simp only [if_neg h]
      exact Poly.const (by unfold w;rw [abs_zero];positivity)
  have hh := (Poly.const (j:=0) (n:=n) (H:=H) (by norm_num : |(2:ℝ)|≤2)).mul
    (Poly.sum _ hp)
  have he : ∑ j ∈ range (N m+1),w j = 4^(N m) := by
    unfold w
    rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [he,zero_add] at hh
  exact hh

def slope (T d H : ℕ) := (8:ℝ)*(2*(H:ℝ))^4/(4*d*T)
def chart (n H T d i : ℕ) := pos T (8*n+1) d + (-slope T d H)*(coord n H i)^4
def panel (n H T m d i : ℕ) :=
  if 2*d<T then (2:ℝ) else if d≤2*T then vote m (chart n H T d i) else 0

theorem chart_eq (e : Box n H T) (hi : i<H) (hd : 0<d) :
    chart n H T d i = pos T (Sift.residual n i) d := by
  have hh : 0<H := by omega
  have ht := e.pos
  have ha := (phase_spec e.le hi).1.le
  simp only [chart,pos,coord,slope,Sift.residual,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_sub ha,Nat.cast_pow,point]
  field_simp
  ring

theorem panel_eq (e : Box n H T) (hi : i<H) (hd : 0<d) :
    panel n H T m d i = weight T m (Sift.residual n i) d := by
  simp only [weight,panel,chart_eq e hi hd]

theorem poly_chart (e : Box n H T) (hd : T≤2*d) (hd' : d≤2*T) :
    Poly n H 4 2 (chart n H T d) ∧ Poly n H 4 2 (fun i => 1-chart n H T d i) := by
  have ht := e.pos
  have hp : 0<d := by omega
  have ha : 0 ≤ (8*(n:ℝ)+1)/d := by positivity
  have hb : ((8*n+1:ℕ):ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show 8*n+1 ≤ 2*T*d by nlinarith [e.upper])
  have hc : |((↑(8*n+1:ℕ):ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast hd',
      show (0:ℝ) ≤ (↑(8*n+1:ℕ):ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  have h₁ : |pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have h₂ : |1-pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hs : |slope T d H| ≤ 1 := by
    unfold slope
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact_mod_cast (show 8*(2*H)^4 ≤ 4*d*T by nlinarith [e.upper,e.small])
  constructor
  · exact ((Poly.const (j:=4) h₁).add (Poly.single 4 (-slope T d H))).up le_rfl
      (by rw [abs_neg];linarith only [hs])
  · have he (i) : 1-chart n H T d i =
        (1-pos T (8*n+1) d)+slope T d H*(coord n H i)^4 := by unfold chart;ring
    simp_rw [he]
    exact ((Poly.const (j:=4) h₂).add (Poly.single 4 (slope T d H))).up le_rfl
      (by linarith only [hs])

theorem poly_panel (e : Box n H T) (d m : ℕ) :
    Poly n H (4*N m) (price m) (panel n H T m d) := by
  have he : 2 ≤ price m := by
    unfold price
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold panel
  by_cases hd : 2*d<T
  · simp only [if_pos hd]
    exact Poly.const (by rw [abs_of_pos (by norm_num)]; exact he)
  simp only [if_neg hd]
  by_cases h : d≤2*T
  · simp only [if_pos h]
    exact poly_vote (poly_chart e (by omega) h).1 (poly_chart e (by omega) h).2 m
  simp only [if_neg h]
  exact Poly.const (by rw [abs_zero];linarith)

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Wave
variable {f : ℕ → ℝ}

def wave (f : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℂ := f i * e (i*t)

theorem translate (W A q b s : ℕ) (g : ℕ → ℂ) :
    smear W A q g (s+b) = smear W A q (fun i => g (s+i)) b := by
  induction q generalizing b with
  | zero => simp only [smear,add_assoc]
  | succ q ih => simp only [smear,add_assoc,ih]

theorem split_shift (W A q s : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    smear W A q (wave f t) s = e (s*t)*smear W A q (wave f t) 0 +
      e (s*t)*smear W A q (wave (fun i => f (s+i)-f i) t) 0 := by
  have he : (fun i => wave f t (s+i)) = fun i => e (s*t)*
      (wave f t i + wave (fun i => f (s+i)-f i) t i) := by
    funext i
    simp only [wave,Nat.cast_add,add_mul,e_add,Complex.ofReal_sub]
    ring
  have ht := translate W A q 0 s (wave f t)
  rw [add_zero,he,smear_mul,Spectrum.smear_add,mul_add] at ht
  exact ht

theorem shrink (hw : 0<W) (ht : ‖G W t / W‖ ≤ 1/2)
    (hj : 8*j*W ≤ H) (ha : A+q*W≤H) (hf : Poly n H j u f) :
    ‖smear W A q (wave f t) 0‖ ≤ A*u*(3/4:ℝ)^q := by
  have hp : 0≤u := hf.nn
  induction q generalizing f u with
  | zero =>
    rw [smear,pow_zero,mul_one]
    apply LowFreq.range_norm
    intro i hi
    simp only [wave,zero_add,_root_.norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hf.le (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    have hH : 0<H := by omega
    have ha' : A+q*W≤H := by omega
    let R := fun (s : ℕ) => e (s*t)*smear W A q (wave (fun i => f (s+i)-f i) t) 0
    have hv : ‖∑ s ∈ range W,R s‖ ≤ W*(A*(u/4)*(3/4:ℝ)^q) := by
      apply LowFreq.range_norm
      intro s hs
      unfold R
      rw [_root_.norm_mul,e_norm,one_mul]
      exact ih ha' (hf.jump hH hs.le hj) (by positivity)
    have he : smear W A (q+1) (wave f t) 0 =
        G W t / W * smear W A q (wave f t) 0 + (∑ s ∈ range W,R s)/W := by
      rw [smear]
      simp only [zero_add]
      rw [sum_congr rfl (fun s _ => split_shift W A q s f t),sum_add_distrib,← sum_mul,add_div]
      unfold G R
      ring
    rw [he]
    apply (norm_add_le ..).trans
    rw [_root_.norm_mul,norm_div (∑ s ∈ range W,R s),Complex.norm_natCast]
    apply (add_le_add (mul_le_mul ht (ih ha' hf hp) (norm_nonneg _) (by norm_num))
      (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _))).trans
    rw [mul_div_cancel_left₀ _ (by positivity),pow_succ]
    exact le_of_eq (by ring)

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Wave
def chan (F : ℕ → Finset ℕ) (c n H T m d i : ℕ) :=
  (panel n H T m d i:ℂ)*Spectrum.tone F c n 1 0 d i

def layer (F : ℕ → Finset ℕ) (c n H T m i : ℕ) :=
  ∑ d ∈ roughSet 2 (2*T),chan F c n H T m d i

def toll (T m q : ℕ) := (2*(T:ℝ))^2*price m*(3/4)^q

theorem damped (g : Box n H T) (hw : 0<W) (hd : 0<d)
    (hh : h ∈ highBand W d) (hW : 8*(4*N m)*W ≤ H) (ha : A+q*W≤H) (a : ℕ) :
    ‖smear W A q (fun i => (panel n H T m d i:ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ)))) 0‖ ≤
      A*price m*(3/4:ℝ)^q := by
  have ht : 2*d ≤ W*((h:ℤ).bmod d).natAbs :=
    le_of_not_gt (fun he => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩))
  have he (i : ℕ) : (panel n H T m d i:ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ))) =
      e (-(a:ℝ)*(h/(d:ℝ)))*wave (panel n H T m d) (h/(d:ℝ)) i := by
    rw [wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]
  simp_rw [he]
  rw [smear_mul,_root_.norm_mul,e_norm,one_mul]
  exact shrink hw (LowFreq.high_le hw hd ht) hW ha (poly_panel g d m)

theorem channel (g : Box n H T) (hw : 0<W) (hd : 0<d)
    (hW : 8*(4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (chan (highBand W) c n H T m d) 0‖ ≤
      (blocked n d).card*(A*price m*(3/4:ℝ)^q) := by
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (highBand W d).card ≤ d :=
    (card_le_card (show highBand W d ⊆ range d from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  let f (a h i : ℕ) := (panel n H T m d i:ℂ)*e (((i:ℝ)-offset n 1 0 d a)*(h/(d:ℝ)))
  have he : chan (highBand W) c n H T m d = fun i =>
      ((chi c d:ℂ)/d)*∑ a ∈ blocked n d,∑ h ∈ highBand W d,f a h i := by
    funext i
    rw [chan,Spectrum.tone,mul_left_comm]
    simp only [mul_sum,f]
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [he,smear_mul,smear_sum,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  have hh := sum_le_sum (s:=highBand W d) fun h hh =>
    damped g hw hd hh hW ha (offset n 1 0 d a)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem discard (g : Box n H T) (hw : 0<W)
    (hW : 8*(4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (layer (highBand W) c n H T m) 0‖ ≤ A*toll T m q := by
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (roughSet 2 (2*T)).card ≤ 2*T := by
    have hh : roughSet 2 (2*T) ⊆ Icc 1 (2*T) := filter_subset ..
    simpa using card_le_card hh
  unfold layer
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d ∈ roughSet 2 (2*T), 2*(T:ℝ)*(A*price m*(3/4:ℝ)^q))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hl,_⟩ := mem_rough.mp hd
    have hh : (blocked n d).card ≤ 2*T := (card_filter_le ..).trans ((card_range d).le.trans hl)
    exact (channel g hw hd hW ha c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))
  rw [sum_const,nsmul_eq_mul,toll]
  exact (mul_le_mul_of_nonneg_right (show ((roughSet 2 (2*T)).card:ℝ) ≤ 2*T by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def avg (c n H T m i : ℕ) := ∑ d ∈ roughSet 2 (2*T),
    (panel n H T m d i:ℂ)*(Short.single c n d:ℂ)

def kept (c n H T m W i : ℕ) :=
  layer (fun d => band d W) c n H T m i + avg c n H T m i

def test (c n H T m W A q : ℕ) :=
  (smear W A q (kept c n H T m W) 0).re

theorem weight_filter (hr : R%8=1) (T m c : ℕ) :
    row c T m R = ∑ d ∈ roughSet 2 (2*T), weight T m R d *
      (if d ∣ R then (chi c d:ℝ) else 0) := by
  have hf : {d ∈ roughSet 2 (2*T) | d ∣ R} = R.divisors.filter (fun d => d≤2*T) := by
    ext d
    rw [mem_filter,mem_filter,mem_rough,Nat.mem_divisors]
    refine ⟨fun ⟨⟨_,hl,_⟩,h⟩ => ⟨⟨h,by omega⟩,hl⟩,?_⟩
    rintro ⟨⟨h,hh⟩,hl⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),hl,?_⟩,h⟩
    intro p hp hd
    have := hp.two_le
    have := hd.trans h
    by_contra! hv
    have : p=2 := by omega
    subst p
    omega
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,hf,row]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have h : 2*T < d := lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hd,h⟩))
  rw [weight,if_neg (by omega),if_neg h.not_ge,zero_mul]

theorem signal_eq (g : Box n H T) (hi : i<H) (c m : ℕ) :
    signal c n T m i = layer nonzero c n H T m i + avg c n H T m i := by
  have hx : (point n i)^4<n := (phase_spec g.le hi).1
  rw [signal,weight_filter (by unfold Sift.residual;omega),Complex.ofReal_sum,layer,
    avg,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,_,hr⟩ := mem_rough.mp hd
  have hm : d.Coprime (2*1) := by
    rw [mul_one,Nat.coprime_two_right,Nat.odd_iff]
    exact Straight.rough_odd le_rfl hr
  rw [chan,Spectrum.tone_eq (by decide : 1<2) hm hr hp,one_mul,zero_add,
    ← mul_add,panel_eq g hi hp,Complex.ofReal_mul]
  simp only [Straight.block_iff hp hx,Complex.ofReal_ratCast,sub_add_cancel]
  split <;> simp


theorem ribbon (g : Box n H T) (hi : i<H) (c m W : ℕ) :
    signal c n T m i = kept c n H T m W i + layer (highBand W) c n H T m i := by
  rw [signal_eq g hi,kept,add_right_comm]
  congr 1
  rw [layer,layer,layer,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [chan,chan,chan,← mul_add,Spectrum.tone,Spectrum.tone,Spectrum.tone,← mul_add,
    ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun a _ => by
    rw [add_comm,highBand,sum_sdiff (show band d W ⊆ nonzero d from filter_subset ..)]

theorem required (hc : c=1 ∨ c=2) (hf : ¬GoalAt n) (g : Box n H T)
    (hw : 0<W) (hW : 8*(4*N m)*W ≤ H) (ha : A+q*W≤H) :
    test c n H T m W A q ≤ 8+A*(tax (8*n+1) m+toll T m q) := by
  have hh := observed (m:=m) hc hf g hw ha
  rw [smear_congr (fun i hi => ribbon g hi c m W) (by omega : 0+A+q*W ≤ H),
    Spectrum.smear_add,Complex.add_re] at hh
  have hh' := (Complex.abs_re_le_norm _).trans (discard g hw hW ha c)
  unfold test
  linarith only [hh,(abs_le.mp hh').1]

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def lenA (n : ℕ) := n.sqrt.sqrt/8
def spanT (n : ℕ) := (8*n+1).sqrt + 1

theorem length_four (n : ℕ) : (8*lenA n)^4 ≤ n := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.le_sqrt',← Nat.le_sqrt',mul_comm]
  exact Nat.div_mul_le_self _ _

theorem length_upper (n : ℕ) : n < (8*(lenA n+1))^4 := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
  exact Nat.lt_mul_div_succ _ (by decide)

theorem length_pos (hn : 40000000<n) : 9 ≤ lenA n := by
  rw [lenA,Nat.le_div_iff_mul_le (by decide),Nat.le_sqrt',Nat.le_sqrt']
  omega

theorem box (hn : 40000000<n) : Box n (2*lenA n) (spanT n) := by
  have h₁ := Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)
  have h₂ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  have h₃ : 100 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  have h₄ : 16*(2*(2*lenA n))^4 ≤ n := by
    convert length_four n using 1
    ring
  refine ⟨Nat.succ_pos _,h₁.le,?_,by omega⟩
  unfold spanT
  nlinarith only [h₂,h₃,h₄]

theorem span_upper (hn : 40000000<n) : spanT n ≤ 8*n+1 := by
  have h₁ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  unfold spanT
  have h₂ : 2 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  nlinarith

theorem decay (b : ℕ) : (3/4:ℝ)^(3*b) ≤ 1/2^b := by
  rw [pow_mul,← show (1:ℝ)^b=1 by rw [one_pow],← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem precision (n : ℕ) : 8*n+1 ≤ 2^(bits n) :=
  (Nat.lt_pow_succ_log_self (by decide) _).le

theorem length_le (n : ℕ) : 2*lenA n ≤ 8*n+1 := by
  have hh : 8*lenA n ≤ (8*lenA n)^4 := Nat.le_self_pow (by decide) _
  have := length_four n
  omega

theorem tax_le (n : ℕ) : lenA n*tax (8*n+1) (6*bits n) ≤ 1 := by
  let B := bits n
  have h₁ : 2*(lenA n:ℝ) ≤ 2^B := by exact_mod_cast (length_le n).trans (precision n)
  have h₂ : (↑(8*n+1:ℕ):ℝ) ≤ 2^B := by exact_mod_cast precision n
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₃ (decay (2*B)) (by positivity) (by positivity)
  rw [show 2*B=B+B by omega,pow_add (2:ℝ),mul_one_div,div_self (by positivity)] at h₄
  unfold tax
  rw [show 6*bits n=3*(B+B) by unfold B;omega]
  linarith only [h₄]

theorem toll_le (hn : 40000000<n) : lenA n*toll (spanT n) (6*bits n) (216*bits n) ≤ 1 := by
  let B := bits n
  have hp : 1 ≤ B := Nat.succ_pos _
  have h₁ : (lenA n:ℝ) ≤ 2^B := by
    exact_mod_cast le_trans (by have := length_le n;omega : lenA n ≤ 8*n+1) (precision n)
  have h₂ : (spanT n:ℝ) ≤ 2^B := by exact_mod_cast (span_upper hn).trans (precision n)
  have h₃ : (lenA n:ℝ)*((2*(spanT n:ℝ))^2*price (6*bits n)) ≤ 2^(72*B) := by
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)^B*((2*2^B)^2*(2*2^(2*N (6*bits n)))))
    · gcongr
    rw [← pow_succ',← pow_mul,← pow_succ',← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    unfold B at *
    omega
  have h₄ := mul_le_mul h₃ (decay (72*B)) (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at h₄
  unfold toll
  rw [← mul_assoc,show 216*bits n=3*(72*B) by unfold B;omega]
  exact h₄

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def steps (n : ℕ) := 216*bits n
def width (n : ℕ) := max 1 (lenA n/steps n)
def count (n : ℕ) := if steps n ≤ lenA n then steps n else 0
def probe (n c : ℕ) := test c n (2*lenA n) (spanT n) (6*bits n) (width n) (lenA n) (count n)

theorem width_pos (n : ℕ) : 0<width n := le_max_left 1 (lenA n/steps n)
theorem steps_pos (n : ℕ) : 0<steps n := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem width_large (n : ℕ) : n < (3456*bits n*width n)^4 := by
  have hp := width_pos n
  have h₁ : lenA n+1 ≤ steps n*(lenA n/steps n+1) := Nat.lt_mul_div_succ _ (steps_pos n)
  have h₂ : lenA n/steps n ≤ width n := le_max_right _ _
  have h₃ := h₁.trans (Nat.mul_le_mul_left (steps n) (by omega : lenA n/steps n+1 ≤ 2*width n))
  apply (length_upper n).trans_le
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_left 8 h₃).trans_eq
  unfold steps
  ring

theorem narrow (d : ℕ) : highBand 1 d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hh
  apply hb
  refine mem_filter.mpr ⟨ha,?_⟩
  have ht := mem_range.mp (mem_erase.mp ha).2
  rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast ht)]
  split <;> omega

theorem unsmoothed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n) (g : Box n H T) (ha : A≤H) :
    test c n H T m 1 A 0 ≤ 8+A*tax (8*n+1) m := by
  have hh := observed (m:=m) (q:=0) hc hf g (by decide : 0<1) (by simpa using ha : A+0*1≤H)
  have he (i) (hi : i<H) : signal c n T m i = kept c n H T m 1 i := by
    rw [ribbon g hi c m 1]
    simp [layer,chan,Spectrum.tone,narrow]
  rw [smear_congr he (by omega : 0+A+0*1≤H)] at hh
  exact hh

theorem both (hn : 40000000<n) (hf : ¬GoalAt n) (hc : c=1 ∨ c=2) :
    probe n c ≤ 10 := by
  by_cases h : steps n ≤ lenA n
  · have hw := Nat.div_pos h (steps_pos n)
    have he : width n = lenA n/steps n := max_eq_right hw
    have hv : steps n*width n ≤ lenA n := by rw [he,mul_comm]; exact Nat.div_mul_le_self .. 
    have h₁ : 8*(4*N (6*bits n))*width n ≤ 2*lenA n := by
      have hp : 1≤bits n := Nat.succ_pos _
      have hl : 8*(4*N (6*bits n)) ≤ 2*steps n := by unfold N steps;omega
      apply (Nat.mul_le_mul_right _ hl).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hv
    have hh := required hc hf (box hn) (width_pos n) h₁
      (by omega : lenA n + steps n*width n ≤ 2*lenA n)
    rw [probe,count,if_pos h]
    unfold steps at *
    linarith only [hh,tax_le n,toll_le hn]
  · have he : width n = 1 := by simp [width,Nat.div_eq_of_lt (lt_of_not_ge h)]
    rw [probe,count,if_neg h,he]
    exact (unsmoothed hc hf (box hn) (by omega)).trans (by linarith only [tax_le n])

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Wave
variable {P : ℕ → ℝ}

def mask (P : ℕ → ℝ) (g : ℕ → ℂ) (i : ℕ) := (P i:ℂ)*g i
theorem damped_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W) (hd : 0<d)
    (hh : h ∈ highBand W d) (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (a : ℕ) :
    ‖smear W A q (fun i => (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ)))) 0‖ ≤
      A*(u*price m)*(3/4:ℝ)^q := by
  have ht : 2*d ≤ W*((h:ℤ).bmod d).natAbs :=
    le_of_not_gt (fun he => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩))
  have he (i : ℕ) : (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(d:ℝ))) =
      e (-(a:ℝ)*(h/(d:ℝ)))*wave (fun i => P i*panel n H T m d i) (h/(d:ℝ)) i := by
    rw [wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]
  simp_rw [he]
  rw [smear_mul,_root_.norm_mul,e_norm,one_mul]
  exact shrink hw (LowFreq.high_le hw hd ht) hW ha (hP.mul (poly_panel g d m))

theorem channel_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W) (hd : 0<d)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (chan (highBand W) c n H T m d)) 0‖ ≤
      (blocked n d).card*(A*(u*price m)*(3/4:ℝ)^q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (highBand W d).card ≤ d :=
    (card_le_card (show highBand W d ⊆ range d from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  let f (a h i : ℕ) := (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-offset n 1 0 d a)*(h/(d:ℝ)))
  have he : mask P (chan (highBand W) c n H T m d) = fun i =>
      ((chi c d:ℂ)/d)*∑ a ∈ blocked n d,∑ h ∈ highBand W d,f a h i := by
    funext i
    rw [mask,chan,Spectrum.tone,← mul_assoc,mul_left_comm]
    simp only [mul_sum,f,Complex.ofReal_mul]
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [he,smear_mul,smear_sum,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  have hh := sum_le_sum (s:=highBand W d) fun h hh =>
    damped_mul g hP hw hd hh hW ha (offset n 1 0 d a)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem discard_mul (g : Box n H T) (hP : Poly n H j u P) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (layer (highBand W) c n H T m)) 0‖ ≤ u*(A*toll T m q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (roughSet 2 (2*T)).card ≤ 2*T := by
    have hh : roughSet 2 (2*T) ⊆ Icc 1 (2*T) := filter_subset ..
    simpa using card_le_card hh
  rw [show mask P (layer (highBand W) c n H T m) = (fun i => ∑ d ∈ roughSet 2 (2*T),
      mask P (chan (highBand W) c n H T m d) i) by funext i; simp only [mask,layer,mul_sum]]
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d ∈ roughSet 2 (2*T), 2*(T:ℝ)*(A*(u*price m)*(3/4:ℝ)^q))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hl,_⟩ := mem_rough.mp hd
    have hh : (blocked n d).card ≤ 2*T := (card_filter_le ..).trans ((card_range d).le.trans hl)
    exact (channel_mul g hP hw hd hW ha c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))
  rw [sum_const,nsmul_eq_mul,toll]
  exact (mul_le_mul_of_nonneg_right (show ((roughSet 2 (2*T)).card:ℝ) ≤ 2*T by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}

def blank (n H r : ℕ) := ∀ i<H, i≠r → ∀ c, c=1 ∨ c=2 → sigma c (Sift.residual n i)=0

theorem one_blank (hf : ¬GoalAt n) (g : Box n H T) (hp : 0<H) :
    ∃ r<H, blank n H r := by
  have he (i) (hi : i<H) (h : ¬∃ y, OMA.S_oeis_a262954.P n (point n i) y)
      (c) (hc : c=1 ∨ c=2) : sigma c (Sift.residual n i)=0 := by
    rcases hc with rfl|rfl
    · exact miss_zero hf g.le hi h
    · by_contra hh
      exact h (of_sigma (phase_spec g.le hi).1 hh)
  by_cases hh : ∃ i<H, ∃ y, OMA.S_oeis_a262954.P n (point n i) y
  · obtain ⟨r,hr,y,hy⟩ := hh
    refine ⟨r,hr,fun i hi hne => he i hi ?_⟩
    rintro ⟨z,hz⟩
    exact hf (ofTwo hy hz (.inl (by unfold point;omega)))
  exact ⟨0,hp,fun i hi _ => he i hi fun h => hh ⟨i,hi,h⟩⟩

theorem row_abs (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (hM : R ≤ M) (c m : ℕ) :
    |row c T m R - sigma c R| ≤ tax M m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have hc : R.divisors.card ≤ M := by
    have hh : R.divisors ⊆ Icc 1 M := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hM⟩
    simpa using card_le_card hh

  have ha (d) (hd : d ∈ R.divisors) :
      |weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ)| ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum ha)
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb
  have hh := mul_le_mul_of_nonneg_right (show (R.divisors.card:ℝ) ≤ M by exact_mod_cast hc)
    (show 0≤2*(3/4:ℝ)^m by positivity)
  unfold tax

  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb,hh,show 0≤(M:ℝ)*(3/4)^m by positivity]

theorem mask_small (g : Box n H T) (hr : blank n H r) (hf : P r=0)
    (hP : Poly n H j u P) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask P (signal c n T m) i‖ ≤ u*tax (8*n+1) m := by
  have hu := hP.nn
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    unfold tax
    positivity
  obtain ⟨hl,hM⟩ := g.fit hi
  have hh := row_abs g.pos hl (hM.trans g.upper) (by unfold Sift.residual;omega) hM c m
  rw [hr i hi he c hc,Int.cast_zero,sub_zero] at hh
  rw [mask,signal,_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (hP.le hi) hh (abs_nonneg _) hu

theorem smear_norm {F : ℕ → ℂ} (h : ∀ i<H, ‖F i‖ ≤ u) (hw : 0<W) (ha : b+A+q*W≤H) :
    ‖smear W A q F b‖ ≤ A*u := by
  induction q generalizing b with
  | zero =>
    rw [smear]
    exact LowFreq.range_norm _ fun i hi => h _ (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [smear,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
    exact LowFreq.range_norm _ fun i hi => ih (by omega)

theorem masked_le (g : Box n H T) (hr : blank n H r) (hf : P r=0)
    (hP : Poly n H j u P) (hc : c=1 ∨ c=2) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) :
    ‖smear W A q (mask P (kept c n H T m W)) 0‖ ≤
      u*(A*tax (8*n+1) m+A*toll T m q) := by
  have hh := smear_norm (fun i hi => mask_small g hr hf hP hc hi m) hw
    (by omega : 0+A+q*W≤H)
  have he (i) (hi : i<H) : mask P (signal c n T m) i =
      mask P (kept c n H T m W) i + mask P (layer (highBand W) c n H T m) i := by
    rw [mask,mask,mask,ribbon g hi c m W,mul_add]
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add] at hh
  have ht := (norm_sub_le ..).trans (add_le_add hh (discard_mul g hP hw hW ha c))
  rw [add_sub_cancel_right] at ht
  exact ht.trans_eq (by ring)

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
variable {B : ℕ}

theorem mass_bound (h : 2 ≤ B) (hm : M≤2^B) (ha : A≤2^B) :
    2*(M:ℝ)*(A*tax M (12*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(A*(2*M)) ≤ 2^(4*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    apply le_trans (b:=(2:ℝ)*2^B*(2^B*(2*2^B)))
    · gcongr
    rw [← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh := mul_le_mul hv (decay (4*B)) (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [tax,show 12*B=3*(4*B) by omega]
  exact le_trans (le_of_eq (by ring)) hh

theorem wave_bound (h : 2 ≤ B) (hm : M≤2^B) (ha : A≤2^B) (ht : T≤2^B) :
    2*(M:ℝ)*(A*toll T (12*B) (512*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(A*((2*(T:ℝ))^2*price (12*B))) ≤ 2^(60*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    have h₃ : (T:ℝ) ≤ 2^B := by exact_mod_cast ht
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)*2^B*(2^B*((2*2^B)^2*(2*2^(2*N (12*B)))) ))
    · gcongr
    rw [← pow_succ' (2:ℝ) B,← pow_mul,← pow_succ',← pow_add,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    omega
  have hp : (3/4:ℝ)^(512*B) ≤ 1/2^(60*B) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
      (show 3*(60*B)≤512*B by omega)).trans (decay (60*B))
  have hh := mul_le_mul hv hp (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [toll]
  exact le_trans (le_of_eq (by ring)) hh

theorem budget (hn : 40000000<n) :
    lenA n*tax (8*n+1) (12*bits n)+lenA n*toll (spanT n) (12*bits n) (512*bits n)
      ≤ 1/(↑(8*n+1:ℕ):ℝ) := by
  have h : 2≤bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))
  have ha : lenA n ≤ 2^bits n := le_trans (by have := length_le n;omega) (precision n)
  have h₁ := mass_bound h (precision n) ha
  have h₂ := wave_bound h (precision n) ha ((span_upper hn).trans (precision n))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
variable {P : ℕ → ℝ}

def span (n : ℕ) := 512*bits n
def win (n : ℕ) := max 1 (lenA n/span n)
def repsCount (n : ℕ) := if span n ≤ lenA n then span n else 0
def filtered (n c : ℕ) (P : ℕ → ℝ) :=
  smear (win n) (lenA n) (repsCount n)
    (mask P (kept c n (2*lenA n) (spanT n) (12*bits n) (win n))) 0

theorem win_pos (n : ℕ) : 0<win n := le_max_left 1 _
theorem span_pos (n : ℕ) : 0<span n := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem win_large (n : ℕ) : n < (8192*bits n*win n)^4 := by
  have hp := win_pos n
  have h₁ : lenA n+1 ≤ span n*(lenA n/span n+1) := Nat.lt_mul_div_succ _ (span_pos n)
  have h₂ : lenA n/span n ≤ win n := le_max_right _ _
  have h₃ := h₁.trans (Nat.mul_le_mul_left (span n) (by omega : lenA n/span n+1 ≤ 2*win n))
  apply (length_upper n).trans_le
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_left 8 h₃).trans_eq
  unfold span
  ring

theorem filtered_bound (hn : 40000000<n) (hr : blank n (2*lenA n) r)
    (hc : c=1 ∨ c=2) (hP : Poly n (2*lenA n) j u P) (hj : j ≤ bits n) (hf : P r = 0) :
    ‖filtered n c P‖ ≤ u/(↑(8*n+1:ℕ):ℝ) := by
  have hb := mul_le_mul_of_nonneg_left (budget hn) hP.nn
  rw [mul_one_div] at hb
  apply le_trans _ hb
  by_cases h : span n ≤ lenA n
  · have hw := Nat.div_pos h (span_pos n)
    have he : win n = lenA n/span n := max_eq_right hw
    have hv : span n*win n ≤ lenA n := by rw [he,mul_comm]; exact Nat.div_mul_le_self ..
    have h₁ : 8*(j+4*N (12*bits n))*win n ≤ 2*lenA n := by
      have hp : 1≤bits n := Nat.succ_pos _
      have hl : 8*(j+4*N (12*bits n)) ≤ 2*span n := by unfold N span;omega
      apply (Nat.mul_le_mul_right _ hl).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hv
    rw [filtered,repsCount,if_pos h]
    exact masked_le (box hn) hr hf hP hc (win_pos n) h₁
      (by omega : lenA n + span n*win n ≤ 2*lenA n)
  · have he : win n = 1 := by simp [win,Nat.div_eq_of_lt (lt_of_not_ge h)]
    have hh (i) (hi : i<2*lenA n) :
        ‖mask P (kept c n (2*lenA n) (spanT n) (12*bits n) 1) i‖ ≤
        u*tax (8*n+1) (12*bits n) := by
      have ho := mask_small (box hn) hr hf hP hc hi (12*bits n)
      have h₁ := ribbon (box hn) hi c (12*bits n) 1
      rw [show layer (highBand 1) c n (2*lenA n) (spanT n) (12*bits n) i = 0 by
        simp [layer,chan,Spectrum.tone,narrow],add_zero] at h₁
      rw [mask,h₁] at ho
      exact ho
    rw [filtered,repsCount,if_neg h,he]
    apply (smear_norm hh (by decide : 0<1) (by omega : 0+lenA n+0*1≤2*lenA n)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hP.nn
    apply le_add_of_nonneg_right
    unfold toll price
    positivity

end
end A262954.Majority

namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def trial (n r j i : ℕ) :=
  (coord n (2*lenA n) i - coord n (2*lenA n) r)*(coord n (2*lenA n) i)^j

def moment (n c j : ℕ) := filtered n c (fun i => (coord n (2*lenA n) i)^j)

theorem trial_poly (hr : r < 2*lenA n) (j : ℕ) :
    Poly n (2*lenA n) (j+1) 2 (trial n r j) := by
  have h₁ : |-coord n (2*lenA n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord n (2*lenA n)).add (Poly.const h₁)).mul
    ((single_coord n (2*lenA n)).pow j)
  rw [one_mul,add_comm 1 j,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num] at h₂
  unfold trial
  simpa only [sub_eq_add_neg] using h₂

theorem trial_eq (n c r j : ℕ) :
    filtered n c (trial n r j) =
      moment n c (j+1) - (coord n (2*lenA n) r:ℂ) * moment n c j := by
  let H := 2*lenA n
  let V := kept c n H (spanT n) (12*bits n) (win n)
  have he : mask (trial n r j) V = fun i =>
      mask (fun l => coord n H l^(j+1)) V i +
        (-(coord n H r:ℂ))*mask (fun l => coord n H l^j) V i := by
    funext i
    simp only [mask,trial,H,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,pow_succ]
    ring
  unfold moment filtered
  rw [he,Spectrum.smear_add,smear_mul,neg_mul,sub_eq_add_neg]

def locked (n r : ℕ) := ∀ c : ℕ, c=1 ∨ c=2 → ∀ j<bits n,
  ‖moment n c (j+1) - (coord n (2*lenA n) r:ℂ)*moment n c j‖ ≤ 2/(↑(8*n+1:ℕ):ℝ)

theorem recurrence (hn : 40000000<n) (hr : blank n (2*lenA n) r) (ht : r<2*lenA n) :
    locked n r := by
  intro c hc j hj
  rw [← trial_eq]
  exact filtered_bound hn hr hc (trial_poly ht j) hj (by simp [trial])

theorem aligned (hn : 40000000<n) (hf : ¬GoalAt n) :
    ∃ r<2*lenA n, locked n r := by
  obtain ⟨r,hr,h⟩ := one_blank hf (box hn) (by have := length_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr⟩

def suspect (n : ℕ) :=
  probe n 1 ≤ 10 ∧ probe n 2 ≤ 10 ∧ ∃ r<2*lenA n, locked n r

theorem forced (hn : 40000000<n) (hf : ¬GoalAt n) : suspect n :=
  ⟨both hn hf (.inl rfl),both hn hf (.inr rfl),aligned hn hf⟩

theorem sufficient (hs : ∀ n : ℕ, 40000000<n → Remaining.admissible n →
    suspect n → 2 ≤ OMA.S_oeis_a262954.a n) :
    ∀ n : ℕ, 3000<n → GoalAt n := by
  apply Twist.equivalent.mpr
  intro n hn ha hf
  have h := hs n hn ha (forced hn ((Twist.failure_iff (by omega)).mpr hf))
  rw [← Twist.lone_iff,← Twist.none_iff] at hf
  omega

end
end A262954.Majority

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def safe (c n i : ℕ) := c=2 ∨ ∀ t : ℕ, ¬n ≡ i^4+8*t^2 [MOD 56]
def sites (c n d : ℕ) := {i ∈ range (56*d) | safe c n i ∧ 8*i^4 ≡ 8*n+1 [MOD d]}

theorem occurs (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    i%(56*d) ∈ sites c n d ↔ safe c n i ∧ d ∣ res n i := by
  have h : i%(56*d) ≡ i [MOD 56*d] := Nat.mod_mod _ _
  have hs := (h.of_dvd (dvd_mul_right 56 d)).pow 4
  have he := ((h.of_dvd (dvd_mul_left d 56)).pow 4).mul_left 8
  have h₁ : safe c n (i%(56*d)) ↔ safe c n i := by
    unfold safe
    exact or_congr_right <| forall_congr' fun t => not_congr
      ⟨fun g => g.trans (hs.add_right _),fun g => g.trans (hs.symm.add_right _)⟩
  rw [sites,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by positivity)),h₁,
      show res n i = 8*n+1-8*i^4 by unfold res;omega,← Nat.modEq_iff_dvd' (by omega)]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

def present (c n i : ℕ) := if safe c n i then sigma c (res n i) else 0
def uniqueAt (n H r : ℕ) := ∀ i<H, i≠r → ∀ c, c=1 ∨ c=2 → present c n i=0

structure Data (n H T : ℕ) : Prop where
  pos : 0<T
  upper : 8*n+1≤T^2
  lower : 3*T^2+32*H^4 ≤ 4*(8*n+1)
  size : H^4≤n

theorem Data.lt (g : Data n H T) (hi : i<H) : i^4<n :=
  (Nat.pow_lt_pow_left hi (by decide : 4≠0)).trans_le g.size

theorem one (hf : ¬GoalAt n) (g : Data n H T) (hp : 0<H) :
    ∃ r<H, uniqueAt n H r := by
  have he (i) (hi : i<H) (h : ¬∃ y, OMA.S_oeis_a262954.P n i y)
      (c) (hc : c=1 ∨ c=2) : present c n i=0 := by
    unfold present
    split
    · rename_i hh
      rcases hc with rfl|rfl
      · have h₀ (t : ℕ) : n-i^4 ≠ 8*t^2 := by
          intro ht
          have hx := g.lt hi
          exact (hh.resolve_left (by decide)) t (by rw [show i^4+8*t^2=n by omega])
        exact by_contra fun ht => h (second_present hf (g.lt hi) h₀ ht).1
      · exact by_contra fun ht => h (of_sigma (g.lt hi) ht)
    · rfl
  by_cases hh : ∃ i<H, ∃ y, OMA.S_oeis_a262954.P n i y
  · obtain ⟨r,hr,y,hy⟩ := hh
    refine ⟨r,hr,fun i hi hne => he i hi ?_⟩
    rintro ⟨z,hz⟩
    exact hf (ofTwo hy hz (.inl hne.symm))
  exact ⟨0,hp,fun i hi _ => he i hi fun h => hh ⟨i,hi,h⟩⟩

def tone (F : ℕ → Finset ℕ) (c n d i : ℕ) :=
  ((chi c d:ℂ)/(56*d:ℕ)) * ∑ a ∈ sites c n d,
    ∑ h ∈ F (56*d), e (((i:ℝ)-a)*(h/(↑(56*d:ℕ):ℝ)))
def mean (c n d : ℕ) := (chi c d:ℂ)/(56*d:ℕ) * (sites c n d).card

theorem tone_eq (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    tone nonzero c n d i + mean c n d =
      (if safe c n i ∧ d ∣ res n i then (chi c d:ℂ) else 0) := by
  let D := 56*d
  have hv (a : ℕ) (ha : a ∈ sites c n d) :
      (1/(D:ℂ)) * ∑ h ∈ nonzero D, e (((i:ℝ)-a)*(h/(D:ℝ))) =
        (if i%D=a then (1:ℂ) else 0) - 1/(D:ℂ) := by
    rw [← indicator (show 0<D by unfold D;positivity)]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (show a<D from mem_range.mp (mem_filter.mp ha).1)]
  have hl : (∑ a ∈ sites c n d, if i%D=a then (1:ℂ) else 0) =
      if i%D ∈ sites c n d then 1 else 0 := by simp
  simp only [← occurs hd hi]
  rw [tone,mean,show (chi c d:ℂ)/(56*d:ℕ) = (chi c d:ℂ)*(1/D) by unfold D;ring,
    mul_assoc,mul_sum (sites c n d) _ (1/(D:ℂ)),sum_congr rfl hv,sum_sub_distrib,hl,
    sum_const,nsmul_eq_mul]
  unfold D
  split <;> ring

def slope (T d H : ℕ) := (8:ℝ)*((H:ℝ))^4/(4*d*T)
def chart (n H T d i : ℕ) := pos T (8*n+1) d + (-slope T d H)*(coord 1 H i)^4
def panel (n H T m d i : ℕ) :=
  if 2*d<T then (2:ℝ) else if d≤2*T then vote m (chart n H T d i) else 0

theorem chart_eq (e : Data n H T) (hi : i<H) (hd : 0<d) :
    chart n H T d i = pos T (res n i) d := by
  have hh : 0<H := by omega
  have ht := e.pos
  have ha := (e.lt hi).le
  simp only [chart,pos,coord,slope,res,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_sub ha,Nat.cast_pow,show point 1 i=2*i by simp [point,phase]]
  field_simp
  ring

theorem panel_eq (e : Data n H T) (hi : i<H) (hd : 0<d) :
    panel n H T m d i = Majority.weight T m (res n i) d := by
  simp only [Majority.weight,panel,chart_eq e hi hd]

theorem poly_chart (e : Data n H T) (hd : T≤2*d) (hd' : d≤2*T) :
    Poly 1 H 4 2 (chart n H T d) ∧ Poly 1 H 4 2 (fun i => 1-chart n H T d i) := by
  have ht := e.pos
  have hp : 0<d := by omega
  have hb : ((8*n+1:ℕ):ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show 8*n+1 ≤ 2*T*d by nlinarith [e.upper])
  have hc : |((↑(8*n+1:ℕ):ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast hd',
      show (0:ℝ) ≤ (↑(8*n+1:ℕ):ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  have h₁ : |pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have h₂ : |1-pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hs : |slope T d H| ≤ 1 := by
    unfold slope
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact_mod_cast (show 8*H^4 ≤ 4*d*T by nlinarith [e.upper,e.size])
  constructor
  · exact ((Majority.Poly.const (j:=4) h₁).add (Majority.Poly.single 4 (-slope T d H))).up le_rfl
      (by rw [abs_neg];linarith only [hs])
  · have he (i) : 1-chart n H T d i =
        (1-pos T (8*n+1) d)+slope T d H*(coord 1 H i)^4 := by unfold chart;ring
    simp_rw [he]
    exact ((Majority.Poly.const (j:=4) h₂).add (Majority.Poly.single 4 (slope T d H))).up le_rfl
      (by linarith only [hs])

theorem poly_panel (e : Data n H T) (d m : ℕ) :
    Poly 1 H (4*N m) (price m) (panel n H T m d) := by
  have he : 2 ≤ price m := by
    unfold price
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold panel
  by_cases hd : 2*d<T
  · simp only [if_pos hd]
    exact Majority.Poly.const (by rw [abs_of_pos (by norm_num)]; exact he)
  simp only [if_neg hd]
  by_cases h : d≤2*T
  · simp only [if_pos h]
    exact poly_vote (poly_chart e (by omega) h).1 (poly_chart e (by omega) h).2 m
  simp only [if_neg h]
  exact Majority.Poly.const (by rw [abs_zero];linarith)

def chan (F : ℕ → Finset ℕ) (c n H T m d i : ℕ) :=
  (panel n H T m d i:ℂ)*tone F c n d i

def layer (F : ℕ → Finset ℕ) (c n H T m i : ℕ) :=
  ∑ d ∈ roughSet 2 (2*T),chan F c n H T m d i


variable {P : ℕ → ℝ}

theorem damped_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W) (hd : 0<r)
    (hh : h ∈ highBand W r) (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (a : ℕ) :
    ‖smear W A q (fun i => (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(r:ℝ)))) 0‖ ≤
      A*(u*price m)*(3/4:ℝ)^q := by
  have ht : 2*r ≤ W*((h:ℤ).bmod r).natAbs :=
    le_of_not_gt (fun he => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩))
  have he (i : ℕ) : (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(r:ℝ))) =
      e (-(a:ℝ)*(h/(r:ℝ)))*wave (fun i => P i*panel n H T m d i) (h/(r:ℝ)) i := by
    rw [wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]
  simp_rw [he]
  rw [smear_mul,_root_.norm_mul,e_norm,one_mul]
  exact Majority.shrink hw (LowFreq.high_le hw hd ht) hW ha (hP.mul (poly_panel g d m))

theorem channel_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W) (hd : 0<d)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (chan (highBand W) c n H T m d)) 0‖ ≤
      (sites c n d).card*(A*(u*price m)*(3/4:ℝ)^q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (highBand W (56*d)).card ≤ 56*d :=
    (card_le_card (show highBand W (56*d) ⊆ range (56*d) from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  let f (a h i : ℕ) := (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(↑(56*d:ℕ):ℝ)))
  have he : mask P (chan (highBand W) c n H T m d) = fun i =>
      ((chi c d:ℂ)/(56*d:ℕ))*∑ a ∈ sites c n d,∑ h ∈ highBand W (56*d),f a h i := by
    funext i
    rw [mask,chan,tone,← mul_assoc,mul_left_comm]
    simp only [mul_sum,f,Complex.ofReal_mul]
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [he,smear_mul,smear_sum,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  have hh := sum_le_sum (s:=highBand W (56*d)) fun h hh =>
    damped_mul (d:=d) g hP hw (by positivity : 0<56*d) hh hW ha a
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem discard_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (layer (highBand W) c n H T m)) 0‖ ≤ u*(56*A*toll T m q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (roughSet 2 (2*T)).card ≤ 2*T := by
    have hh : roughSet 2 (2*T) ⊆ Icc 1 (2*T) := filter_subset ..
    simpa using card_le_card hh
  rw [show mask P (layer (highBand W) c n H T m) = (fun i => ∑ d ∈ roughSet 2 (2*T),
      mask P (chan (highBand W) c n H T m d) i) by funext i; simp only [mask,layer,mul_sum]]
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d ∈ roughSet 2 (2*T), 56*(2*(T:ℝ))*(A*(u*price m)*(3/4:ℝ)^q))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hl,_⟩ := mem_rough.mp hd
    have hh : (sites c n d).card ≤ 56*(2*T) := (card_filter_le ..).trans ((card_range _).le.trans (Nat.mul_le_mul_left _ hl))
    exact (channel_mul g hP hw hd hW ha c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))
  rw [sum_const,nsmul_eq_mul,toll]
  exact (mul_le_mul_of_nonneg_right (show ((roughSet 2 (2*T)).card:ℝ) ≤ 2*T by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}

def signal (c n T m i : ℕ) : ℂ :=
  if safe c n i then (↑(Majority.row c T m (res n i)):ℂ) else 0

def avg (c n H T m i : ℕ) := ∑ d ∈ roughSet 2 (2*T),
    (panel n H T m d i:ℂ)*mean c n d

def kept (c n H T m W i : ℕ) :=
  layer (fun d => band d W) c n H T m i + avg c n H T m i

theorem signal_eq (g : Data n H T) (hi : i<H) (c m : ℕ) :
    signal c n T m i = layer nonzero c n H T m i + avg c n H T m i := by
  have hx := g.lt hi
  rw [signal,weight_filter (by unfold res;omega),Complex.ofReal_sum,layer,avg,← sum_add_distrib]
  have he (d) (hd : d ∈ roughSet 2 (2*T)) :
      chan nonzero c n H T m d i + (panel n H T m d i:ℂ)*mean c n d =
      (Majority.weight T m (res n i) d:ℂ)*(if safe c n i ∧ d ∣ res n i then (chi c d:ℂ) else 0) := by
    have hp := (mem_rough.mp hd).1
    rw [chan,← mul_add,tone_eq hp hx,panel_eq g hi hp]
  rw [sum_congr rfl he]
  by_cases h : safe c n i
  · simp only [h,if_true,true_and,Complex.ofReal_mul]
    exact sum_congr rfl fun d _ => by split <;> simp
  · simp [h]

theorem ribbon (g : Data n H T) (hi : i<H) (c m W : ℕ) :
    signal c n T m i = kept c n H T m W i + layer (highBand W) c n H T m i := by
  rw [signal_eq g hi,kept,add_right_comm]
  congr 1
  rw [layer,layer,layer,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [chan,chan,chan,← mul_add,tone,tone,tone,← mul_add,← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun a _ => by
    rw [add_comm,highBand,sum_sdiff (show band (56*d) W ⊆ nonzero (56*d) from filter_subset ..)]

theorem mask_small (g : Data n H T) (hr : uniqueAt n H r) (hf : P r=0)
    (hP : Poly 1 H j u P) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask P (signal c n T m) i‖ ≤ u*tax (8*n+1) m := by
  have hu := hP.nn
  have hp : 0≤u*tax (8*n+1) m := by unfold tax;positivity
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    exact hp
  rw [mask,signal]
  split
  · rename_i hh
    have hc' := hr i hi he c hc
    rw [present,if_pos hh] at hc'
    have hl : 3*T^2≤4*res n i := by
      have := Nat.pow_le_pow_left hi.le 4
      have := g.lower
      unfold res
      omega
    have hM : res n i ≤ 8*n+1 := by unfold res;omega
    have hv := row_abs g.pos hl (hM.trans g.upper) (by unfold res;omega) hM c m
    rw [hc',Int.cast_zero,sub_zero] at hv
    rw [_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hP.le hi) hv (abs_nonneg _) hu
  · rwa [mul_zero,norm_zero]
theorem masked_le (g : Data n H T) (hr : uniqueAt n H r) (hf : P r=0)
    (hP : Poly 1 H j u P) (hc : c=1 ∨ c=2) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) :
    ‖smear W A q (mask P (kept c n H T m W)) 0‖ ≤
      u*(A*tax (8*n+1) m+56*A*toll T m q) := by
  have hh := smear_norm (fun i hi => mask_small g hr hf hP hc hi m) hw
    (by omega : 0+A+q*W≤H)
  have he (i) (hi : i<H) : mask P (signal c n T m) i =
      mask P (kept c n H T m W) i + mask P (layer (highBand W) c n H T m) i := by
    rw [mask,mask,mask,ribbon g hi c m W,mul_add]
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add] at hh
  have ht := (norm_sub_le ..).trans (add_le_add hh (discard_mul g hP hw hW ha c))
  rw [add_sub_cancel_right] at ht
  exact ht.trans_eq (by ring)

def height (n : ℕ) := 2*(n.sqrt.sqrt/3)

theorem upper4 (n : ℕ) : 81*(height n)^4 ≤ 16*n := by
  have ht : (3*(n.sqrt.sqrt/3))^4 ≤ n := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.le_sqrt',← Nat.le_sqrt',mul_comm]
    exact Nat.div_mul_le_self _ _
  unfold height
  rw [mul_pow] at ht ⊢
  omega

theorem height_pos (hn : 40000000<n) : 52≤height n := by
  have h : 26 ≤ n.sqrt.sqrt/3 := by
    rw [Nat.le_div_iff_mul_le (by decide),Nat.le_sqrt',Nat.le_sqrt']
    omega
  unfold height
  omega

theorem setup (hn : 40000000<n) : Data n (height n) (spanT n) := by
  have h₁ := Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)
  have h₂ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  have h₃ : 1000 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  have h₄ := upper4 n
  refine ⟨Nat.succ_pos _,h₁.le,?_,by omega⟩
  unfold spanT
  nlinarith only [h₂,h₃,h₄]

variable {B : ℕ}
theorem wide_bound (h : 8 ≤ B) (hm : M≤2^B) (ha : A≤2^B) (ht : T≤2^B) :
    2*(M:ℝ)*(56*A*toll T (12*B) (512*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(56*A*((2*(T:ℝ))^2*price (12*B))) ≤ 2^(60*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    have h₃ : (T:ℝ) ≤ 2^B := by exact_mod_cast ht
    have h₄ : 56*(A:ℝ) ≤ 2^(6+B) := by
      rw [pow_add]; exact mul_le_mul (by norm_num) h₂ (by positivity) (by positivity)
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)*2^B*(2^(6+B)*((2*2^B)^2*(2*2^(2*N (12*B)))) ))
    · gcongr
    rw [← pow_succ' (2:ℝ) B,← pow_mul,← pow_succ',← pow_add,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    omega
  have hp : (3/4:ℝ)^(512*B) ≤ 1/2^(60*B) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
      (show 3*(60*B)≤512*B by omega)).trans (decay (60*B))
  have hh := mul_le_mul hv hp (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [toll]
  exact le_trans (le_of_eq (by ring)) hh


theorem accurate (hn : 40000000<n) (ha : A ≤ height n) :
    A*tax (8*n+1) (12*bits n)+56*A*toll (spanT n) (12*bits n) (512*bits n)
      ≤ 1/(↑(8*n+1:ℕ):ℝ) := by
  have h : 8≤bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^7 ≤ 8*n+1))
  have hm : A ≤ 2^bits n := by
    have := (setup hn).size
    have := Nat.le_self_pow (by decide : 4≠0) (height n)
    exact le_trans (by omega) (precision n)
  have h₁ := mass_bound (by omega : 2≤bits n) (precision n) hm
  have h₂ := wide_bound h (precision n) hm ((span_upper hn).trans (precision n))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}
def grid (n : ℕ) := max 1 (height n/(1024*bits n))
def order (n : ℕ) := if grid n=1 then 0 else 512*bits n
def length (n : ℕ) := height n - order n*grid n
def sample (n c : ℕ) (P : ℕ → ℝ) :=
  smear (grid n) (length n) (order n)
    (mask P (kept c n (height n) (spanT n) (12*bits n) (grid n))) 0

theorem grid_pos (n : ℕ) : 1 ≤ grid n := le_max_left 1 _

theorem grid_large (n : ℕ) : n < (3072*bits n*grid n)^4 := by
  have hp := grid_pos n
  have hb : 0<bits n := Nat.succ_pos _
  have h₁ := Nat.lt_mul_div_succ (height n) (by positivity : 0<1024*bits n)
  have h₂ : height n/(1024*bits n) ≤ grid n := le_max_right _ _
  have h₃ : height n+1 ≤ 1024*bits n*(2*grid n) :=
    Nat.le_trans (show height n+1 ≤ _ from h₁) (Nat.mul_le_mul_left _ (by omega))
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.sqrt_lt',← Nat.sqrt_lt']
  rw [show 1024*bits n*(2*grid n) = 2*(1024*bits n*grid n) by ring] at h₃
  rw [show 3072*bits n*grid n = 3*(1024*bits n*grid n) by ring]
  unfold height at h₃
  omega

theorem grid_bound (hg : grid n ≠ 1) : 1024*bits n*grid n ≤ height n := by
  have hv : 1≤height n/(1024*bits n) := le_of_not_gt fun h => hg (max_eq_left h.le)
  rw [grid,max_eq_right hv,mul_comm]
  exact Nat.div_mul_le_self ..

theorem length_large (n : ℕ) : height n ≤ 2*length n := by
  unfold length order
  split
  · omega
  · rename_i h
    have hh := grid_bound h
    rw [mul_assoc] at hh
    rw [mul_assoc]
    omega

theorem total (n : ℕ) : length n + order n*grid n = height n := by
  apply Nat.sub_add_cancel
  unfold order
  split
  · simp
  · rename_i h
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 512≤1024)))
      (grid_bound h)

theorem tiny (hn : 40000000<n) (hr : uniqueAt n (height n) r)
    (hc : c=1 ∨ c=2) (hP : Poly 1 (height n) j u P) (hj : j ≤ bits n) (hf : P r = 0) :
    ‖sample n c P‖ ≤ u/(↑(8*n+1:ℕ):ℝ) := by
  have hb := mul_le_mul_of_nonneg_left (accurate hn
    (show length n ≤ height n by unfold length;omega)) hP.nn
  rw [mul_one_div] at hb
  apply le_trans _ hb
  by_cases h : grid n = 1
  · have hh (i) (hi : i<height n) :
        ‖mask P (kept c n (height n) (spanT n) (12*bits n) 1) i‖ ≤
        u*tax (8*n+1) (12*bits n) := by
      have ho := mask_small (setup hn) hr hf hP hc hi (12*bits n)
      have h₁ := ribbon (setup hn) hi c (12*bits n) 1
      rw [show layer (highBand 1) c n (height n) (spanT n) (12*bits n) i = 0 by
        simp [layer,chan,tone,narrow],add_zero] at h₁
      rw [mask,h₁] at ho
      exact ho
    have ho : order n=0 := if_pos h
    have hl := total n
    rw [sample,h,ho]
    apply (smear_norm hh (by decide : 0<1) (by omega : 0+length n+0*1≤height n)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hP.nn
    apply le_add_of_nonneg_right
    unfold toll price
    positivity
  have h₁ : 8*(j+4*N (12*bits n))*grid n ≤ height n := by
    have hp : 1≤bits n := Nat.succ_pos _
    exact le_trans (Nat.mul_le_mul_right _ (by unfold N;omega)) (grid_bound h)
  have ha := (total n).le
  unfold sample
  rw [order,if_neg h]
  rw [order,if_neg h] at ha
  exact masked_le (setup hn) hr hf hP hc (grid_pos n) h₁ ha

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}
def trial (n r j i : ℕ) :=
  (coord 1 (height n) i - coord 1 (height n) r)*(coord 1 (height n) i)^j

def moment (n c j : ℕ) := sample n c (fun i => (coord 1 (height n) i)^j)

theorem trial_poly (hr : r < height n) (j : ℕ) :
    Poly 1 (height n) (j+1) 2 (trial n r j) := by
  have h₁ : |-coord 1 (height n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord 1 (height n)).add (Majority.Poly.const h₁)).mul
    ((single_coord 1 (height n)).pow j)
  rw [one_mul,add_comm 1 j,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num] at h₂
  unfold trial
  simpa only [sub_eq_add_neg] using h₂

theorem trial_eq (n c r j : ℕ) :
    sample n c (trial n r j) =
      moment n c (j+1) - (coord 1 (height n) r:ℂ) * moment n c j := by
  let H := height n
  let V := kept c n H (spanT n) (12*bits n) (grid n)
  have he : mask (trial n r j) V = fun i =>
      mask (fun l => coord 1 H l^(j+1)) V i +
        (-(coord 1 H r:ℂ))*mask (fun l => coord 1 H l^j) V i := by
    funext i
    simp only [mask,trial,H,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,pow_succ]
    ring
  unfold moment sample
  rw [he,Spectrum.smear_add,smear_mul,neg_mul,sub_eq_add_neg]


theorem location (n r : ℕ) : coord 1 (height n) r = r/(height n:ℝ) := by
  unfold coord
  rw [show point 1 r=2*r by simp [point,phase],Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)

def locked (n r : ℕ) := ∀ c : ℕ, c=1 ∨ c=2 → ∀ j<bits n,
  ‖moment n c (j+1) - (↑(r/(height n:ℝ)):ℂ)*moment n c j‖ ≤ 2/(↑(8*n+1:ℕ):ℝ)

theorem recurrence (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n) :
    locked n r := by
  intro c hc j hj
  rw [← location,← trial_eq]
  exact tiny hn hr hc (trial_poly ht j) hj (by simp [trial])

theorem aligned (hn : 40000000<n) (hf : ¬GoalAt n) :
    ∃ r<height n, locked n r := by
  obtain ⟨r,hr,h⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr⟩

def Z (n j : ℕ) := moment n 1 j + moment n 2 j
def defect (n : ℕ) := Z n 0 * Z n 2 - Z n 1 ^ 2

theorem rank (hn : 40000000<n) (hf : ¬GoalAt n) :
    ‖defect n‖ ≤ (‖Z n 0‖ + ‖Z n 1‖)*(4/(↑(8*n+1:ℕ):ℝ)) := by
  obtain ⟨r,hr,h⟩ := aligned hn hf
  let z : ℂ := ↑(r/(height n:ℝ))
  have hh (j) (hj : j<bits n) :
      ‖Z n (j+1) - z * Z n j‖ ≤ 4/(↑(8*n+1:ℕ):ℝ) := by
    rw [Z,Z,mul_add,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add (h 1 (.inl rfl) j hj) (h 2 (.inr rfl) j hj)).trans_eq
      (by ring))
  have hb : 1 < bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))
  rw [show defect n = Z n 0*(Z n 2-z*Z n 1)-Z n 1*(Z n 1-z*Z n 0) by unfold defect; ring,add_mul]
  apply (norm_sub_le ..).trans
  rw [_root_.norm_mul,_root_.norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hh 1 hb) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hh 0 (by omega)) (norm_nonneg _))

def singular (n : ℕ) := ‖defect n‖ ≤ (‖Z n 0‖ + ‖Z n 1‖)*(4/(↑(8*n+1:ℕ):ℝ))

theorem sufficient (hs : ∀ n : ℕ, 40000000<n → Remaining.admissible n →
    singular n → (∃ r<height n, locked n r) → Majority.suspect n →
    2 ≤ OMA.S_oeis_a262954.a n) :
    ∀ n : ℕ, 3000<n → GoalAt n := by
  apply Twist.equivalent.mpr
  intro n hn ha hf
  have hh := (Twist.failure_iff (by omega)).mpr hf
  have h := hs n hn ha (rank hn hh) (aligned hn hh) (Majority.forced hn hh)
  rw [← Twist.lone_iff,← Twist.none_iff] at hf
  omega

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def square (n r i : ℕ) :=
  (coord 1 (height n) i - coord 1 (height n) r)^2

theorem square_poly (hr : r < height n) : Poly 1 (height n) 2 4 (square n r) := by
  have h₁ : |-coord 1 (height n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord 1 (height n)).add (Majority.Poly.const h₁)).pow 2
  unfold square
  simpa only [sub_eq_add_neg,one_mul,show ((1:ℝ)+1)^2=4 by norm_num] using h₂

theorem small_square (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hc : c=1 ∨ c=2) :
    ‖sample n c (square n r)‖ ≤ 4/(↑(8*n+1:ℕ):ℝ) := by
  exact tiny hn hr hc (square_poly ht) (Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))) (by simp [square])

theorem square_nn (n r i : ℕ) : 0 ≤ square n r i := sq_nonneg _

theorem pair_lower (h : 0<H) (ha : H ≤ 2*A) (hb : 3≤A) (i r : ℕ) :
    (1:ℝ)/72 ≤ ((i:ℝ)/H-r/(H:ℝ))^2+((↑(i+A/2:ℕ):ℝ)/H-r/(H:ℝ))^2 := by
  let x := (i:ℝ)/H-r/(H:ℝ)
  let y := (↑(i+A/2:ℕ):ℝ)/H-r/(H:ℝ)
  have hv : 1/6 ≤ y-x := by
    unfold x y
    rw [sub_sub_sub_cancel_right,← sub_div,Nat.cast_add,add_sub_cancel_left,
      div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
    exact_mod_cast (show H ≤ A/2*6 by omega)
  change 1/72 ≤ x^2+y^2
  nlinarith only [sq_nonneg (x+y),sq_nonneg (y-x-1/6),hv]

theorem spread (hn : 40000000<n) (b r : ℕ) :
    (length n:ℝ)/216 ≤ ∑ i ∈ range (length n),square n r (b+i) := by
  let A := length n
  have ha := length_large n
  have hp := height_pos hn
  have hb : 3≤A := by unfold A;omega
  have he (i) (_ : i ∈ range (A/2)) :
      (1:ℝ)/72 ≤ square n r (b+i)+square n r (b+(A/2+i)) := by
    simp only [square,location,show b+(A/2+i) = b+i+length n/2 by unfold A;omega]
    exact pair_lower (by omega) ha hb _ _
  have hh := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at hh
  have hu := sum_range_add (fun i => square n r (b+i)) (A/2) (A/2)
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun i => square n r (b+i))
    (range_mono (by omega : A/2+A/2≤A)) (fun i _ _ => square_nn ..)
  rw [hu] at hl
  apply le_trans _ (hh.trans hl)
  have hv : (length n:ℝ) ≤ 3*↑(A/2:ℕ) := by
    exact_mod_cast (show A ≤ 3*(A/2) by omega)
  linarith

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def model (n i : ℕ) :=
  avg 1 n (height n) (spanT n) (12*bits n) i +
  avg 2 n (height n) (spanT n) (12*bits n) i

def oscillatory (n i : ℕ) :=
  layer (fun d => band d (grid n)) 1 n (height n) (spanT n) (12*bits n) i +
  layer (fun d => band d (grid n)) 2 n (height n) (spanT n) (12*bits n) i

def measure (n r : ℕ) (f : ℕ → ℂ) :=
  (smear (grid n) (length n) (order n) (mask (square n r) f) 0).re

theorem smear_lower {F : ℕ → ℂ} (hw : 0<W) (hh : b+A+q*W ≤ H)
    (hf : ∀ j, j+A ≤ H → u ≤ ∑ i ∈ range A, (F (j+i)).re) :
    u ≤ (smear W A q F b).re := by
  induction q generalizing b with
  | zero =>
    rw [smear,Complex.re_sum]
    exact hf b (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hh
    have hh' : W*u ≤ (∑ i ∈ range W, (smear W A q F (b+i)).re) := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range W) (fun i hi => ih (b:=b+i) (by have := mem_range.mp hi;omega)))
    rw [smear,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,
      le_div_iff₀ (by positivity),mul_comm]
    exact hh'

theorem lower (hn : 40000000<n) (hu : 0≤u)
    (hm : ∀ i<height n, u ≤ (model n i).re) (r : ℕ) :
    length n*u/216 ≤ measure n r (model n) := by
  unfold measure
  apply smear_lower (grid_pos n) (by rw [zero_add,total])
  intro b hb
  rw [mul_comm, mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (spread hn b r) hu).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mask,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (hm _ (by have := mem_range.mp hi;omega)) (square_nn ..)

theorem separate (n r : ℕ) :
    measure n r (oscillatory n) + measure n r (model n) =
      (sample n 1 (square n r)).re + (sample n 2 (square n r)).re := by
  unfold measure sample
  rw [← Complex.add_re,← Complex.add_re,← Spectrum.smear_add,← Spectrum.smear_add]
  congr 2
  funext i
  simp only [oscillatory,model,mask,kept,mul_add]
  ring

theorem bias (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n) :
    measure n r (oscillatory n) + measure n r (model n) ≤ 8/(↑(8*n+1:ℕ):ℝ) := by
  rw [separate]
  have hh (c) (hc : c=1 ∨ c=2) := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (small_square hn hr ht hc))
  exact (add_le_add (hh 1 (.inl rfl)) (hh 2 (.inr rfl))).trans_eq (by ring)

theorem defeat (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (hm : ∀ i<height n, u ≤ (model n i).re) :
    ∃ r<height n, locked n r ∧
      measure n r (oscillatory n) ≤ 8/(↑(8*n+1:ℕ):ℝ)-length n*u/216 := by
  obtain ⟨r,hr,h⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr,by linarith only [bias hn h hr,lower hn hu hm r]⟩

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem vote_nn (hu : 0 ≤ u) (hh : u≤1) (m : ℕ) : 0 ≤ vote m u := by
  have : 0≤1-u := by linarith
  unfold vote Majority.term
  positivity

theorem vote_le (hu : 0≤u) (hh : u≤1) (m : ℕ) : vote m u ≤ 2 := by
  linarith only [complementary m u,vote_nn (by linarith : 0≤1-u) (by linarith) m]

theorem vote_half (hu : 0≤u) (hv : u≤v) (hh : v≤1)
    (h : u*(1-u) ≤ v*(1-v)) (m : ℕ) : vote m u ≤ vote m v := by
  unfold vote
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j hj
  split
  · rename_i h₁
    have he (x : ℝ) : Majority.term m j x =
        (x*(1-x))^(N m-j) * x^(j-(N m-j)) * (N m).choose j := by
      have hl : N m-j ≤ j := by unfold N;omega
      rw [Majority.term,mul_pow,mul_right_comm (x^(N m-j)) ((1-x)^_) (x^(j-(N m-j))),← pow_add,Nat.add_sub_of_le hl]
    rw [he,he]
    have : 0 ≤ u*(1-u) := mul_nonneg hu (by linarith)
    have : 0 ≤ v*(1-v) := this.trans h
    gcongr
  · exact le_rfl

theorem vote_mono (hu : 0≤u) (hv : u≤v) (hh : v≤1) (m : ℕ) :
    vote m u ≤ vote m v := by
  rcases le_total (u*(1-u)) (v*(1-v)) with h|h
  · exact vote_half hu hv hh h m
  have ha := vote_half (by linarith : 0≤1-v) (by linarith : 1-v≤1-u)
    (by linarith) (by linarith only [h]) m
  linarith only [ha,complementary m u,complementary m v]

theorem pos_in (ht : 0<T) (hr : R≤T^2) (h₁ : T≤2*d) (h₂ : d≤2*T) :
    0 ≤ Majority.pos T R d ∧ Majority.pos T R d ≤ 1 := by
  have hp : 0<d := by omega
  have hb : (R:ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show R ≤ 2*T*d by nlinarith)
  have hc : |((R:ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast h₂,
      show (0:ℝ) ≤ (R:ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  unfold Majority.pos
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem weight_in (ht : 0<T) (hr : R≤T^2) (hd : d≤2*T) (m : ℕ) :
    0 ≤ Majority.weight T m R d ∧ Majority.weight T m R d ≤ 2 := by
  unfold Majority.weight
  rw [if_pos hd]
  split
  · norm_num
  have hv := pos_in ht hr (by omega) hd
  exact ⟨vote_nn hv.1 hv.2 _,vote_le hv.1 hv.2 _⟩

theorem decrease (ht : 0<T) (hr : R≤T^2) (hd : d<2*T) (m : ℕ) :
    Majority.weight T m R (d+1) ≤ Majority.weight T m R d := by
  by_cases h : 2*d<T
  · rw [show Majority.weight T m R d=2 by rw [Majority.weight,if_pos h]]
    exact (weight_in ht hr hd _).2
  have hv := pos_in ht hr (d:=d+1) (by omega) hd
  have ha := pos_in ht hr (d:=d) (by omega) hd.le
  rw [Majority.weight,Majority.weight,if_neg (by omega : ¬2*(d+1)<T),if_neg h,
    if_pos (by omega : d+1≤2*T),if_pos hd.le]
  apply vote_mono hv.1 _ ha.2
  have hp : 0<d := by omega
  unfold Majority.pos
  gcongr <;> omega

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open BoxSum (block block_step)

theorem lower_abel {f g : ℕ → ℝ} (hx : 1≤X)
    (ha : ∀ d, 1≤d → d<X → g (d+1) ≤ g d)
    (hn : 0 ≤ g X) (hb : ∀ d, 1≤d → d≤X → -u ≤ block f 0 d) :
    -(g 1*u) ≤ block (fun d => g d*f d) 0 X := by
  have he (i : ℕ) (hi : 1≤ i) (hh : i≤X) : g i * block f 0 i - (g 1-g i)*u ≤
      block (fun d => g d*f d) 0 i := by
    induction i,hi using Nat.le_induction with
    | base => simp [BoxSum.block,show Ioc (0:ℕ) 1 = {1} by decide]
    | succ j hj ih =>
      specialize ih (by omega)
      have ht := mul_le_mul_of_nonneg_left (hb j hj (by omega))
        (sub_nonneg.mpr (ha j hj hh))
      rw [block_step _ (Nat.zero_le j),block_step _ (Nat.zero_le j)]
      linarith only [ih,ht]
  linarith only [he X hx le_rfl,mul_le_mul_of_nonneg_left (hb X hx le_rfl) hn]

def rowTerm (n d i : ℕ) : ℝ :=
  if Rough 2 d then
    (tone (fun k => band k (grid n)) 1 n d i +
      tone (fun k => band k (grid n)) 2 n d i).re else 0

def front (n i X : ℕ) := block (fun d => rowTerm n d i) 0 X

theorem vanish (h : 112*d ≤ grid n) (i : ℕ) : rowTerm n d i=0 := by
  have hv := band_empty (show 2*(56*d)≤grid n by omega)
  simp [rowTerm,tone,hv]

theorem front_eq (n i X : ℕ) :
    front n i X = ∑ d ∈ Ioc (grid n/112) X,rowTerm n d i := by
  symm
  apply sum_subset (Ioc_subset_Ioc_left (Nat.zero_le _))
  intro d hd hh
  have ht := (mem_Ioc.mp hd).2
  rw [mem_Ioc] at hh
  exact vanish (by omega) i

theorem osc_eq (hn : 40000000<n) (hi : i<height n) :
    (oscillatory n i).re = block (fun d =>
      Majority.weight (spanT n) (12*bits n) (res n i) d * rowTerm n d i) 0 (2*spanT n) := by
  unfold BoxSum.block rowTerm
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,
    show Ioc 0 (2*spanT n) = Icc 1 (2*spanT n) by ext; simp;omega]
  rw [oscillatory,layer,layer,← sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro d hd
  rw [chan,chan,← mul_add,panel_eq (setup hn) hi (mem_rough.mp hd).1,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem osc_lower (hn : 40000000<n) (hi : i<height n) (hu : 0≤u)
    (hb : ∀ X, 1≤X → X≤2*spanT n → -u/4 ≤ front n i X) :
    -u/2 ≤ (oscillatory n i).re := by
  have ht := (setup hn).pos
  have hr : res n i ≤ (spanT n)^2 :=
    le_trans (by unfold res;omega) (setup hn).upper
  rw [osc_eq hn hi]
  have he := lower_abel (g:=Majority.weight (spanT n) (12*bits n) (res n i))
    (f:=fun d => rowTerm n d i) (u:=u/4) (by omega : 1≤2*spanT n)
    (fun d _ h => decrease ht hr h _) (weight_in ht hr le_rfl _).1
    (fun d ha hh => by rw [← neg_div]; exact hb d ha hh)
  apply le_trans _ he
  linarith only [mul_le_mul_of_nonneg_right
    (weight_in ht hr (by omega : 1≤2*spanT n) (12*bits n)).2 hu]

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem basic (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hu : 0≤u) (hm : ∀ i<height n, u ≤ (model n i).re)
    (hb : ∀ i<height n, ∀ X, 1≤X → X≤2*spanT n → -u/4 ≤ front n i X) :
    (↑(8*n+1:ℕ):ℝ)*length n*u ≤ 3456 := by
  have he : length n*(u/2)/216 ≤ measure n r (oscillatory n)+measure n r (model n) := by
    unfold measure
    rw [← Complex.add_re,← Spectrum.smear_add]
    apply smear_lower (grid_pos n) (by rw [zero_add,total])
    intro b hh
    rw [mul_comm, mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (spread hn b r) (show 0≤u/2 by positivity)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have ho : b+i<height n := by have := mem_range.mp hi;omega
    rw [mask,mask,← mul_add,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (square_nn ..)
    linarith only [hm _ ho,osc_lower hn ho hu (hb _ ho)]
  have h := he.trans (bias hn hr ht)
  rw [le_div_iff₀ (by positivity)] at h
  linarith only [h]

def negativeSum (n : ℕ) (u : ℝ) := ∃ i<height n, ∃ X, grid n < 112*X ∧ X ≤ 2*spanT n ∧
  front n i X < -u/4

theorem alternative (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (h : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u) :
    (∃ i<height n, (model n i).re < u) ∨ negativeSum n u := by
  obtain ⟨r,hr,hh⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  by_cases hm : ∃ i<height n, (model n i).re < u
  · exact .inl hm
  push Not at hm
  have hb := mt (basic hn hh hr hu hm) h.not_ge
  push Not at hb
  obtain ⟨i,hi,X,hx,ht,he⟩ := hb
  refine Or.inr ⟨i,hi,X,?_,ht,he⟩
  by_contra! hd
  rw [front_eq,Ioc_eq_empty_of_le (by omega : X≤grid n/112),sum_empty] at he
  linarith

def critical (n : ℕ) :=
  Majority.suspect n ∧ singular n ∧ (∃ r<height n, locked n r) ∧
  ((∃ i<height n, (model n i).re < 1/(height n:ℝ)) ∨ negativeSum n (1/(height n:ℝ)))

theorem critical_of (hn : 40000000<n) (hf : ¬GoalAt n) : critical n := by
  have hh := height_pos hn
  have hp : (0:ℝ)<height n := by exact_mod_cast (show 0<height n by omega)
  refine ⟨Majority.forced hn hf,rank hn hf,aligned hn hf,alternative hn hf (by positivity) ?_⟩
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast length_large n
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ hp]
  have hl : 6912 < (↑(8*n+1:ℕ):ℝ) := by exact_mod_cast (show 6912<8*n+1 by omega)
  nlinarith only [h,mul_lt_mul_of_pos_right hl (show (0:ℝ)<length n by linarith)]

theorem reduced :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 40000000<n → Remaining.admissible n →
      critical n → ¬(Twist.emptyCase n ∨ Twist.loneCase n) := by
  rw [Twist.equivalent]
  refine ⟨fun h n hn ha _ => h n hn ha,fun h n hn ha hf => ?_⟩
  exact h n hn ha (critical_of hn ((Twist.failure_iff (by omega)).mpr hf)) hf

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def permitted (c n : ℕ) := {i ∈ range 56 | safe c n i}

theorem seven_safe (hd : 7 ∣ d) (hi : 8*i^4 ≡ 8*n+1 [MOD d]) (c : ℕ) :
    safe c n i := by
  right
  intro t h
  have he := (hi.of_dvd hd).trans (((h.of_dvd (by decide : 7∣56)).mul_left 8).add_right 1)
  rw [show 8*(i^4+8*t^2)+1 = 8*i^4 + (64*t^2+1) by ring] at he
  have hv : 0 ≡ 64*t^2+1 [MOD 7] :=
    by simpa using he
  have ha : ∀ k : Fin 7, ¬0 ≡ 64*k.val^2+1 [MOD 7] := by decide
  have hb : t ≡ t%7 [MOD 7] := (show t%7 ≡ t [MOD 7] from Nat.mod_mod _ _).symm
  exact ha ⟨t%7,by omega⟩ (hv.trans (((hb.pow 2).mul_left 64).add_right 1))

theorem unrestricted (h : c=2 ∨ 7∣d) (n : ℕ) :
    (sites c n d).card = 56*(blocked n d).card := by
  let P (i : ℕ) := 8*i^4 ≡ 8*n+1 [MOD d]
  have he : sites c n d = (range (56*d)).filter P := by
    ext i
    rw [sites,mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨And.right,fun hi =>
      ⟨h.elim (fun hh => Or.inl hh) (fun hd => seven_safe hd hi _),hi⟩⟩
  have hl (k : ℕ) : #{i ∈ range (k*d) | P i} = k * (blocked n d).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht (i : ℕ) : P (k*d+i) ↔ P i := by
        have hm : k*d+i ≡ i [MOD d] := by rw [add_comm]; exact Nat.add_mul_mod_self_right ..
        have hv := (hm.pow 4).mul_left 8
        exact ⟨hv.symm.trans,hv.trans⟩
      rw [Nat.succ_mul k d,Finset.card_filter,sum_range_add]
      simp only [ht]
      rw [← Finset.card_filter,← Finset.card_filter,ih,Nat.succ_mul k (blocked n d).card]
      rfl
  rw [he,hl]

set_option maxRecDepth 8000 in
theorem projected (hd : 0<d) (hc : Nat.Coprime 56 d) (c n : ℕ) :
    (sites c n d).card = (permitted c n).card*(blocked n d).card := by
  let f (i : ℕ) := (i%56,i%d)
  have hi : Set.InjOn f (range (56*d)) := by
    intro i hi j hj h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a:=i) (b:=j) hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hm : Set.MapsTo f (range (56*d)) (↑(range 56 ×ˢ range d) : Set (ℕ × ℕ)) := by
    intro i _
    change (i%56,i%d) ∈ range 56 ×ˢ range d
    rw [mem_product,mem_range,mem_range]
    exact ⟨Nat.mod_lt i (by decide),Nat.mod_lt i hd⟩
  have hs := surjOn_of_injOn_of_card_le _ hm hi (by simp)
  have he (i) (h : i ∈ range (56*d)) :
      f i ∈ permitted c n ×ˢ blocked n d ↔ i ∈ sites c n d := by
    have h₁ := (show i%56 ≡ i [MOD 56] from Nat.mod_mod _ _).pow 4
    have h₂ := ((show i%d ≡ i [MOD d] from Nat.mod_mod _ _).pow 4).mul_left 8
    have hh : safe c n (i%56) ↔ safe c n i := by
      unfold safe
      exact or_congr_right <| forall_congr' fun t => not_congr
        ⟨fun g => g.trans (h₁.add_right _),fun g => g.trans (h₁.symm.add_right _)⟩
    unfold f
    rw [mem_product,permitted,blocked,sites,mem_filter,mem_filter,mem_filter,
      and_iff_right h,and_iff_right (mem_range.mpr (by omega : i%56<56)),
      and_iff_right (mem_range.mpr (Nat.mod_lt i hd)),hh]
    exact and_congr_right fun _ => ⟨h₂.symm.trans,h₂.trans⟩
  rw [← card_product]
  apply card_bij (fun i _ => f i)
  · exact fun i h => (he i (mem_filter.mp h).1).mpr h
  · exact fun i h j h' => @hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have ht : p ∈ range 56 ×ˢ range d := by
      rw [mem_product]
      exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩
    obtain ⟨i,hi,hfi⟩ := @hs p (Finset.mem_coe.mpr ht)
    subst p
    exact ⟨i,(he i hi).mp hp,rfl⟩

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem safe_phase (n c i : ℕ) : safe c n (phase n+2*i) := by
  right
  intro t h
  have hv := h.of_dvd (by decide : 8 ∣ 56)
  rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hv
  have hh := fourth_mod_eight i
  unfold phase at hv
  split at hv
  · omega
  · rw [zero_add] at hv;omega

theorem perm_bounds (c n : ℕ) : 28 ≤ (permitted c n).card ∧ (permitted c n).card ≤ 56 := by
  have hi : (range 28).image (fun i => phase n+2*i) ⊆ permitted c n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi;unfold phase;split <;> omega),
      safe_phase n c i⟩
  have hh := card_le_card hi
  rw [card_image_of_injective _ (by intro i j h;dsimp at h;omega),card_range] at hh
  exact ⟨hh,(card_filter_le ..).trans (card_range _).le⟩

def share (c n d : ℕ) : ℝ :=
  if c=2 ∨ 7∣d then 1 else (permitted c n).card/56

theorem share_bounds (c n d : ℕ) : 1/2 ≤ share c n d ∧ share c n d ≤ 1 := by
  have hl : (28:ℝ) ≤ (permitted c n).card := by exact_mod_cast (perm_bounds c n).1
  have hu : ((permitted c n).card:ℝ) ≤ 56 := by exact_mod_cast (perm_bounds c n).2
  unfold share
  split <;> constructor <;> linarith

theorem site_eq (hd : d%2=1) (c n : ℕ) :
    (mean c n d).re = share c n d * ((chi c d:ℝ)*(blocked n d).card/d) := by
  have hp : 0<d := by omega
  unfold share mean
  split
  · rename_i h
    rw [unrestricted h]
    push_cast
    simp only [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    ring
  · rename_i h
    have h₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣d by omega)
    have h₇ := (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
      (show ¬7∣d from fun hh => h (Or.inr hh))
    rw [projected hp (show Nat.Coprime 56 d from (h₂.pow_left 3).mul_left h₇)]
    push_cast
    simp only [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re]
    ring

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem alt (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f (i+1) ≤ f i) :
    0 ≤ ∑ i ∈ range k, (-1:ℝ)^i*f i ∧ (∑ i ∈ range k, (-1:ℝ)^i*f i) ≤ f 0 := by
  induction k generalizing f with
  | zero => simp [hf]
  | succ k ih =>
    have hh := ih (fun i => f (i+1)) (fun i => hf _) (fun i => ha _)
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    constructor <;> linarith only [hh,ha 0]

def seven (n c d k : ℕ) (w : ℕ → ℝ) :=
  share c n d*w 0 - ∑ i ∈ range k, (-1:ℝ)^i*(w (i+1)*(Local.ratio n 7 (i+1):ℝ))

theorem seven_bounds (n c d k : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0≤w i)
    (ha : ∀ i, w (i+1)≤w i) :
    3/14*w 0 ≤ seven n c d k w ∧ seven n c d k w ≤ w 0 := by
  have hp (i) : 0 ≤ (Local.ratio n 7 i:ℝ) := by unfold Local.ratio; positivity
  have hl (i) : (Local.ratio n 7 (i+1):ℝ) ≤ Local.ratio n 7 i := by
    exact_mod_cast Local.ratio_anti (by decide : Nat.Prime 7) n i
  have hh := alt k (fun i => w (i+1)*(Local.ratio n 7 (i+1):ℝ))
    (fun i => mul_nonneg (hw _) (hp _))
    (fun i => mul_le_mul (ha _) (hl _) (hp _) (hw _))
  have hr : (Local.ratio n 7 1:ℝ) ≤ 2/7 := by
    unfold Local.ratio
    push_cast
    rw [pow_one]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast SplitSieve.bad_roots (by decide : Nat.Prime 7) (by decide) n) (by norm_num)
  have hu := mul_le_mul (ha 0) hr (hp _) (hw _)
  have h₁ := mul_le_mul_of_nonneg_right (share_bounds c n d).1 (hw 0)
  have h₂ := mul_le_mul_of_nonneg_right (share_bounds c n d).2 (hw 0)
  unfold seven
  constructor <;> linarith only [hh,hu,h₁,h₂]

end
end A262954.Wide
