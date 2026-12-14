import Tenth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Cover
open Products Frequencies Averages Variance Residues Periods Blocks Spread Major
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma phase_sub (k l : ZMod N) (j : ℕ) :
    phase (k-l) j = phase k j * conj (phase l j) := by
  simp [phase,mul_add,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

lemma mean_geom (hd : q ∣ N) (k : ZMod N) :
    ∑ a : ZMod q, wave (range q) id (k-centre N a) = q := by
  simp only [wave,id_eq,phase_sub,centre_phase hd]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos q))]
  · simp [phase, AddChar.map_zero_eq_one,ZMod.card]
  intro i hi hne
  have he := ortho (NeZero.pos q) (mem_range.mp hi)
  simp only [phase,Nat.cast_zero,zero_mul,AddChar.map_zero_eq_one,one_mul,
    if_neg (Ne.symm hne)] at he
  rw [← mul_sum]
  change phase k i * (∑ a : ZMod q, conj (phase a i)) = 0
  rw [show (∑ a : ZMod q, conj (phase a i)) = 0 from he,mul_zero]

lemma approx (hd : q ∣ N) (k : ZMod N) :
    ∃ a : ZMod q, ‖phase (k-centre N a) 1-1‖ ≤ ‖phase k q-1‖ := by
  have hex : ∃ a : ZMod q, 1 ≤ ‖wave (range q) id (k-centre N a)‖ := by
    by_contra! hh
    have he := (norm_sum_le univ (fun a : ZMod q => wave (range q) id (k-centre N a))
      )
    have h' := he.trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hh a))
    rw [mean_geom hd k,Complex.norm_natCast,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
      mul_one] at h'
    exact lt_irrefl _ h'
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,(le_mul_of_one_le_left (norm_nonneg _) ha).trans ?_⟩
  rw [← norm_mul,wave]
  have he (i : ℕ) : phase (k-centre N a) (id i) = phase (k-centre N a) 1 ^ i :=
    by rw [← phase_mul,one_mul];rfl
  simp_rw [he]
  rw [geom_sum_mul,← phase_mul,one_mul,phase_sub,centre_phase hd]
  simp [show phase a q = 1 by simp [phase,AddChar.map_zero_eq_one]]


omit [NeZero N] in
lemma reduce_centre (hd : q ∣ N) (a : ZMod q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ u : ZMod r, IsUnit u ∧ centre N u = centre N a := by
  let d := Nat.gcd a.val q
  let r := q/d
  have hdq : d ∣ q := Nat.gcd_dvd_right ..
  have hd' : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hal : a.val/d < r := Nat.div_lt_div_of_lt_of_dvd hdq a.val_lt
  have hr : 0 < r := Nat.zero_lt_of_lt hal
  have hrq : r ∣ q := Nat.div_dvd_of_dvd hdq
  have hr' : r*d = q := Nat.div_mul_cancel hdq
  have hrN : r ∣ N := hrq.trans hd
  refine ⟨r,hr,Nat.div_le_self ..,↑(a.val/d),
    (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_div_gcd_div_gcd hd'),?_⟩
  have he : N/r = d*(N/q) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [Nat.mul_div_cancel' hrN,← mul_assoc,hr',Nat.mul_div_cancel' hd]
  rw [centre,centre,ZMod.val_natCast,Nat.mod_eq_of_lt hal,he,← mul_assoc,
    Nat.div_mul_cancel (show d ∣ a.val from Nat.gcd_dvd_left ..)]

noncomputable def offsets (N t R : ℕ) [NeZero N] :=
  univ.filter fun b : ZMod N => (t:ℝ)^4*‖phase b 1-1‖ ≤ (R:ℝ)

noncomputable def piece (N t R q : ℕ) [NeZero N] : Finset (ZMod N) :=
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1

lemma piece_eq (t R : ℕ) : piece N t R q =
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1 := by
  rw [piece,dif_neg (NeZero.ne q)]

lemma cover {t H : ℕ} (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    arcs N t H ⊆ (Icc 1 (24*H^7)).biUnion (fun d => piece N t (216*H^15) d) := by
  classical
  intro k hk
  obtain ⟨q,hq,h⟩ := (mem_filter.mp hk).2
  have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  obtain ⟨a,ha⟩ := approx (hd q hq) k
  obtain ⟨r,hr,hr',u,hu,he⟩ := reduce_centre (hd q hq) a
  have : NeZero r := ⟨hr.ne'⟩
  refine mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'.trans (mem_Icc.mp hq).2⟩,?_⟩
  rw [piece_eq]
  refine mem_image.mpr ⟨(k-centre N a,u),mem_product.mpr ⟨?_,units_mem.mpr hu⟩,?_⟩
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    push_cast
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans h
  · simp [he]


lemma offset_large {t R D : ℕ} (ht : 0 < t) (hD : 2*R*D ≤ t^4)
    (b : ZMod N) (hb : b ∈ offsets N t R) :
    (D:ℝ) ≤ 2*‖wave (range D) id b‖ := by
  have he := (mem_filter.mp hb).2
  have hh (j : ℕ) (hj : j ∈ range D) : ‖phase b j - 1‖ ≤ 1/2 := by
    have hs := telescoping (phase_norm b 1) j
    rw [← phase_mul,one_mul] at hs
    apply hs.trans
    have h : 2*(R:ℝ)*j ≤ (t:ℝ)^4 := by
      exact_mod_cast (Nat.mul_le_mul_left (2*R) (mem_range.mp hj).le).trans hD
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^4 by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have h₁ : ‖wave (range D) id b - (D:ℂ)‖ ≤ D*(1/2:ℝ) := by
    rw [wave,show (D:ℂ) = ∑ _ ∈ range D, (1:ℂ) by simp,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum hh
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (D:ℂ) (wave (range D) id b) 0
  rw [sub_zero,sub_zero,norm_sub_rev,Complex.norm_natCast] at h₂
  linarith

lemma offset_count {t R : ℕ} (hN : 18*t^4 < N) (hr : 0 < R) (ht : 2*R ≤ t^4) :
    (#(offsets N t R):ℝ)*(t:ℝ)^4 ≤ 16*N*R := by
  let D := t^4/(2*R)
  have hd : 2*R*D ≤ t^4 := Nat.mul_div_le ..
  have hd' : t^4 ≤ 2*(2*R)*D := twice_floor (by omega) ht
  have hD : 0 < D := (Nat.le_div_iff_mul_le (by omega : 0 < 2*R)).mpr (by simpa)
  have ht' : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at ht;omega
  have h' : D < N := (Nat.div_le_self ..).trans_lt (by omega)
  have h₁ : (#(offsets N t R):ℝ)*D^2 ≤ 4*(N*D:ℝ) := by
    calc
      _ = ∑ _ ∈ offsets N t R, (D:ℝ)^2 := by simp
      _ ≤ ∑ b ∈ offsets N t R, 4*‖wave (range D) id b‖^2 := by
        refine sum_le_sum fun b hb => ?_
        have h := pow_le_pow_left₀ (by positivity) (offset_large ht' hd b hb) 2
        rwa [mul_pow,show (2:ℝ)^2=4 by norm_num] at h
      _ ≤ ∑ b : ZMod N, 4*‖wave (range D) id b‖^2 :=
        sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = _ := by
        rw [← mul_sum,target_energy (S := range D) (fun i hi => (mem_range.mp hi).trans h'),card_range]
  have h₂ : (#(offsets N t R):ℝ)*D ≤ 4*N := by
    apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ) by positivity)
    rw [mul_assoc,mul_assoc,← sq]
    exact h₁
  have h₃ : (t:ℝ)^4 ≤ 2*(2*(R:ℝ))*D := by exact_mod_cast hd'
  apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (#(offsets N t R):ℝ))).trans
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg R : (0:ℝ) ≤ R)]



lemma sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (U : α → Finset β) (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg h (fun b _ _ => hf b)).trans
  clear h
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h₁ : (∑ b ∈ U i ∪ I.biUnion U, f b) + (∑ b ∈ U i ∩ I.biUnion U, f b) =
        (∑ b ∈ U i, f b) + (∑ b ∈ I.biUnion U, f b) := sum_union_inter
    have h₂ := sum_nonneg (s := U i ∩ I.biUnion U) fun b _ => hf b
    linarith

lemma sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  simpa only [sum_singleton] using sum_cover s (fun a => {g a})
    (s := s.image g) (by intro b hb; obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
                         exact mem_biUnion.mpr ⟨a,ha,mem_singleton_self _⟩) hf

lemma cost {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
    ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
     2*(∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) +
     2*#(offsets N t R)*q*(600*q*R*(t:ℝ)^4*L)^2 := by
  rw [piece_eq]
  apply (sum_over_image _ _ (fun _ => sq_nonneg _)).trans
  let E := 600*q*R*(t:ℝ)^4*L
  calc
    _ ≤ ∑ x ∈ offsets N t R ×ˢ units q, (2*‖model t w L x.2 x.1‖^2 + 2*E^2) := by
      apply sum_le_sum
      rintro ⟨b,a⟩ hab
      have hb := (mem_filter.mp (mem_product.mp hab).1).2
      have he := model_error w L hd a b hqt (show 1 ≤ (R:ℝ) by exact_mod_cast hr) hb
      have hh : ‖coeff t w L (centre N a+b)‖ ≤ ‖model t w L a b‖+E := by
        have h := norm_sub_le_norm_sub_add_norm_sub (coeff t w L (centre N a+b)) (model t w L a b) 0
        rw [sub_zero,sub_zero] at h
        exact h.trans (by rw [add_comm];exact add_le_add le_rfl he)
      apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      change _ ≤ 2*‖model t w L a b‖^2 + 2*E^2
      nlinarith only [sq_nonneg (‖model t w L a b‖-E)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_product,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      have hc : #(units q) ≤ q := (card_le_univ _).trans_eq (ZMod.card q)
      calc
        _ = 2*#(offsets N t R)*#(units q)*E^2 := by ring
        _ ≤ _ := by unfold E;gcongr


noncomputable def remainder (Q R t : ℕ) : ℝ :=
  11520000*(Q:ℝ)^3*(R:ℝ)^3*(Real.log t)^2/(t:ℝ)^2

lemma piece_bound {t w L R Q : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hw : L*w < t^4)
    (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2*R ≤ t^4)
    {η : ℝ} (hη : 0 ≤ η) (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(η/den q)+remainder Q R t) := by
  apply (mul_le_mul_of_nonneg_left (cost hd (hqQ.trans hQt) hr) (sq_nonneg _)).trans
  rw [mul_add,mul_add (baseMass ..)]
  apply add_le_add
  · convert! mul_le_mul_of_nonneg_left (model_total hN ht hw hd (hqQ.trans hQt) hη h)
      (show (0:ℝ) ≤ 2 by norm_num) using 1 <;>ring
  unfold remainder baseMass
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh := mul_le_mul (offset_count hN hr hr') (pow_le_pow_left₀
    (Nat.cast_nonneg q : (0:ℝ) ≤ q) (Nat.cast_le.mpr hqQ) 3) (by positivity) (by positivity)
  convert! mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 720000*(R:ℝ)^2*(t:ℝ)^6*(L:ℝ)^2*(Real.log t)^2 by positivity) using 1 <;> ring


noncomputable def eta (K q : ℕ) : ℝ := if q ≤ K then 1/(K:ℝ) else 1

lemma eta_nn (K q : ℕ) : 0 ≤ eta K q := by unfold eta;split <;> positivity

theorem major_sum_bound {t w L H K : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hQt : 24*H^7 ≤ t) (hH : 0 < H)
    (hr : 2*(216*H^15) ≤ t^4) (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    (Real.log t)^2 * ∑ k ∈ arcs N t H, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(∑ q ∈ Icc 1 (24*H^7), eta K q/den q)+
        ↑(24*H^7:ℕ)*remainder (24*H^7) (216*H^15) t) := by
  let Q := 24*H^7
  let R := 216*H^15
  have he (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q ∣ w ∧ (L:ℝ)*w ≤ eta K q*t^4) ∨ 1 ≤ eta K q := by
    rw [eta]
    split
    · rename_i h
      left
      refine ⟨hwK q (mem_Icc.mp hq).1 h,?_⟩
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      exact_mod_cast hL
    · exact Or.inr le_rfl
  have hc := sum_cover _ _ (cover (H := H) (t := t) hd)
    (f := fun k => ‖coeff t w L k‖^2) (fun _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, baseMass N t L*(1387200*C*(eta K q/den q)+remainder Q R t) := by
      apply sum_le_sum
      intro q hq
      have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      exact piece_bound hN ht hw (hd q hq) (mem_Icc.mp hq).2 hQt
        (by positivity) hr (eta_nn ..) (he q hq)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]

#print axioms major_sum_bound
