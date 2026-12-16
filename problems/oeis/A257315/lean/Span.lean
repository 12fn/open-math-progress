import ClearBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def LowBand (m X V : ℕ) : Prop :=
  ∀ i ≥ 2, X < joint i → joint i ≤ V → a (i+1)^m ≤ joint i^(2*m+1)

def CleanArc (e m d X U p r : ℕ) : Prop :=
  p.Prime ∧ r.Prime ∧ p ≠ r ∧ X < p ∧ p ≤ U ∧ U^d ≤ r^(d+2) ∧
    (p*r-32).Prime ∧ (dirty e p (p*r)).card = 0 ∧ r^m ≤ p^(m+1)

lemma end_large (hl : 2 ≤ l) (hd : 8*l ≤ d) (hr : r.Prime)
    (hu : (X^l)^2 ≤ U) (h : U^d ≤ r^(d+2)) : X^l < r := by
  by_contra! hh
  have hb := (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh 2 |>.trans hu) d).trans h
  rw [← pow_mul] at hb
  exact (Nat.pow_lt_pow_right hr.one_lt (by omega : d+2 < 2*d)).not_ge hb

lemma arc_of_levels (hr : Regime l B) (hd : 8*l ≤ d) (hm : d ≤ m)
    (hx : B ≤ X) (hu : (X^l)^2 ≤ U) (hv : U ≤ V)
    (hc : ClearBand e X V) (hb : LowBand m X V)
    (hi : 2 ≤ i) (h1 : joint i ≤ U) (h2 : U^d ≤ joint (i+1)^(d+2))
    (hne : joint i ≠ joint (i+1)) : CleanArc e m d X U (joint i) (joint (i+1)) := by
  have hl := hr.1
  have hs := joint_spec hi
  have ht := joint_spec (by omega : 2 ≤ i+1)
  have hgt := end_large hl hd ht.2.1 hu h2
  have hg := (a_odd_and_ge_35 ht.1).2
  have hle := Nat.le_of_dvd (by omega : 0 < a (i+1)) ht.2.2.1
  have hbig : X < joint i := by
    by_contra! h
    exact hgt.not_ge (hle.trans ((hr.2.2.1 X hx).2 _ hi _ hs.2.1 hs.2.2.1 h))
  obtain ⟨t,he⟩ := ((Nat.coprime_primes hs.2.1 ht.2.1).mpr hne).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 ht.2.2.1
  rw [mul_assoc] at he
  have hy := hb _ hi hbig (h1.trans hv)
  have hpow := run_cofactor hs.2.1 he hy
  have hpow' := high_transfer (by omega : 2 ≤ d) hm hs.2.1 (hy.trans
    (Nat.pow_le_pow_right hs.2.1.pos (by omega)))
  rw [he] at hpow'
  have hh := (stripped_power hs.2.1.pos hpow').trans (Nat.pow_le_pow_left h1 _)
  have htl := close_extra hl hd ht.2.1.one_lt h2 hh
  have hdt : t ∣ a (i+1) := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hg' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
  have ht1 := no_extra hr.2.2.1 ht.1 ((Nat.pow_le_pow_left hx l).trans_lt hgt)
    (Nat.le_of_dvd (by omega) ht.2.2.2) hdt htl
  rw [ht1,mul_one] at he hpow
  refine ⟨hs.2.1,ht.2.1,hne,hbig,h1,h2,?_,?_,hpow⟩
  · rw [← he]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  rw [← he]; exact hc _ hi hbig (h1.trans hv)


lemma loop_erase {G : ℕ → ℕ} {R : ℕ → ℕ → Prop} (hij : i ≤ j)
    (hs : ∀ t, i ≤ t → t < j → G t ≠ G (t+1) → R (G t) (G (t+1))) :
    ∃ n : ℕ, ∃ f : ℕ → ℕ, f 0 = G i ∧ f n = G j ∧ Set.InjOn f (Set.Iic n) ∧
      (∀ k < n, R (f k) (f (k+1))) ∧ ∀ k ≤ n, ∃ u, i ≤ u ∧ u ≤ j ∧ f k = G u := by
  suffices hh : ∀ L a, i ≤ a → a ≤ j → j-a ≤ L →
      ∃ n : ℕ, ∃ f : ℕ → ℕ, f 0 = G a ∧ f n = G j ∧ Set.InjOn f (Set.Iic n) ∧
        (∀ k < n, R (f k) (f (k+1))) ∧ ∀ k ≤ n, ∃ u, a ≤ u ∧ u ≤ j ∧ f k = G u from
    hh (j-i) i le_rfl hij le_rfl
  intro L
  induction L with
  | zero =>
    intro a ha haj hh
    have he : a = j := by omega
    refine ⟨0,fun _ => G a,rfl,congrArg G he,?_,fun k hk => by omega,?_⟩
    · intro x hx y hy _
      change x ≤ 0 at hx
      change y ≤ 0 at hy
      omega
    exact fun k hk => ⟨a,le_rfl,haj,rfl⟩
  | succ L ih =>
    intro a ha haj hh
    by_cases he : G a = G j
    · refine ⟨0,fun _ => G a,rfl,he,?_,fun k hk => by omega,?_⟩
      · intro x hx y hy _
        change x ≤ 0 at hx
        change y ≤ 0 at hy
        omega
      exact fun k _ => ⟨a,le_rfl,haj,rfl⟩
    have haj' := lt_of_le_of_ne haj (fun hh => he (congrArg G hh))
    obtain ⟨t,hat,htj,hgt,hlast⟩ :=
      final_before (P := fun t => G t = G a) (i := a) rfl haj'
    have hne (u : ℕ) (htu : t < u) (huj : u ≤ j) : G u ≠ G a := by
      rcases huj.eq_or_lt with rfl|hlt
      · exact Ne.symm he
      exact hlast u htu hlt
    have hstep := hs t (ha.trans hat) htj (by rw [hgt]; exact (hne _ (by omega) htj).symm)
    obtain ⟨n,f,hf,hfn,hinj,hpath,hvals⟩ := ih (t+1) (by omega) htj (by omega)
    let F : ℕ → ℕ := fun k => Nat.casesOn k (G a) f
    have hdiff (k : ℕ) (hk : k ≤ n) : f k ≠ G a := by
      obtain ⟨u,hu,huj,hfu⟩ := hvals _ hk
      rw [hfu]; exact hne u hu huj
    refine ⟨n+1,F,rfl,hfn,?_,?_,?_⟩
    · intro x hx y hy heq
      change x ≤ n+1 at hx
      change y ≤ n+1 at hy
      cases x <;> cases y
      · rfl
      · exact ((hdiff _ (by omega)) heq.symm).elim
      · exact ((hdiff _ (by omega)) heq).elim
      exact congrArg Nat.succ (hinj (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) heq)
    · rintro (_|k) hk
      · change R (G a) (f 0)
        rwa [hgt,← hf] at hstep
      exact hpath k (by omega)
    rintro (_|k) hk
    · exact ⟨a,le_rfl,haj,rfl⟩
    obtain ⟨u,hu,huj,hfu⟩ := hvals k (by omega)
    exact ⟨u,by omega,huj,hfu⟩


def PrimeBridge (e m d X U : ℕ) : Prop :=
  ∃ n : ℕ, ∃ f : ℕ → ℕ, (f 0)^(d+2) < U^d ∧ U < f n ∧ Set.InjOn f (Set.Iic n) ∧
    (∀ k < n, CleanArc e m d X U (f k) (f (k+1))) ∧
    Real.log ((d:ℝ)+2) - Real.log d < n * logStep m

lemma arc_weight (hm : 1 ≤ m) (h : CleanArc e m d X U p r) :
    height r - height p ≤ logStep m := by
  obtain ⟨hp,hr,_,_,_,_,_,_,hpow⟩ := h
  have hh := height_mono (one_lt_pow₀ hr.one_lt (by omega : m ≠ 0)) hpow
  rw [height_power hr.one_lt hm,height_power hp.one_lt (by omega),
    Nat.cast_add,Nat.cast_one] at hh
  unfold logStep
  linarith

lemma bridge_weight {f : ℕ → ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h0 : (f 0)^(d+2) < U^d) (hn : U < f n)
    (hp : 1 < f 0)
    (h : ∀ k < n, CleanArc e m d X U (f k) (f (k+1))) :
    Real.log ((d:ℝ)+2) - Real.log d < n * logStep m := by
  have hg := height_strict (one_lt_pow₀ hp (by omega : d+2 ≠ 0))
    (h0.trans_le (Nat.pow_le_pow_left hn.le d))
  have hgt : 1 < f n := by
    by_contra! hh
    have he := (Nat.pow_le_pow_left hh d).trans_eq (one_pow _)
    exact (one_lt_pow₀ hp (by omega : d+2 ≠ 0)).not_ge
      ((h0.trans_le (Nat.pow_le_pow_left hn.le d)).le.trans he)
  rw [height_power hp (by omega),height_power hgt hd,Nat.cast_add,Nat.cast_ofNat] at hg
  have hh : height (f n) - height (f 0) ≤ n * logStep m := by
    rw [← Finset.sum_range_sub (fun i => height (f i)) n]
    have hsum := Finset.sum_le_sum (s := Finset.range n)
      (fun i hi => arc_weight hm (h i (Finset.mem_range.mp hi)))
    simpa using hsum
  linarith


lemma span_bridge (hn : ¬Perm) (hr : Regime l B) (hd : 8*l ≤ d) (hm : d ≤ m)
    (hx : B ≤ X) (h2 : joint 2 ≤ X) (hu : (X^l)^2 ≤ U) (hv : U ≤ V)
    (hc : ClearBand e X V) (hb : LowBand m X V) : PrimeBridge e m d X U := by
  classical
  have hl := hr.1
  have hinit : joint 2^(d+2) < U^d := by
    by_contra! h
    have ht := end_large hl hd (joint_spec le_rfl).2.1 hu h
    exact ht.not_ge (h2.trans (hr.2.2.1 _ hx).1)
  have hxu := ((hr.2.2.1 _ hx).1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hu
  obtain ⟨N,hN,ht⟩ := tail_joint hn U
  have hex : ∃ j ≥ 2, U < joint j := ⟨N,by omega,ht _ le_rfl⟩
  let j := Nat.find hex
  have hj : 2 ≤ j ∧ U < joint j := Nat.find_spec hex
  have hlt : 2 < j := lt_of_le_of_ne hj.1 (fun he =>
    hj.2.not_ge (by rw [← he]; exact h2.trans hxu))
  obtain ⟨i,hi,hij,h0,hafter⟩ :=
    final_before (P := fun i => joint i^(d+2) < U^d) hinit hlt
  have hs (t : ℕ) (hit : i ≤ t) (htj : t < j) (hne : joint t ≠ joint (t+1)) :
      CleanArc e m d X U (joint t) (joint (t+1)) := by
    have ht2 := hi.trans hit
    have htu : joint t ≤ U := le_of_not_gt (fun h => Nat.find_min hex htj ⟨ht2,h⟩)
    apply arc_of_levels hr hd hm hx hu hv hc hb ht2 htu _ hne
    rcases (show t+1 ≤ j from htj).eq_or_lt with he|hle
    · rw [he]
      exact (Nat.pow_le_pow_left hj.2.le _).trans (Nat.pow_le_pow_right
        (joint_spec hj.1).2.1.pos (by omega))
    exact le_of_not_gt (hafter (t+1) (by omega) hle)
  obtain ⟨n,f,hf,hfn,hinj,hpath,_⟩ := loop_erase hij.le hs
  have h0' : (f 0)^(d+2) < U^d := by rwa [hf]
  have hn' : U < f n := by rw [hfn]; exact hj.2
  have hp : 1 < f 0 := by rw [hf]; exact (joint_spec hi).2.1.one_lt
  exact ⟨n,f,h0',hn',hinj,hpath,bridge_weight (by omega) (by omega) h0' hn' hp hpath⟩

#print axioms span_bridge

