import Twelfth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Bilinear
open Products Frequencies Averages Variance Residues Periods Blocks
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

noncomputable def bil (A B : Finset ℕ) (k : ZMod m) :=
  ∑ u ∈ A, ∑ v ∈ B, phase k (u*v)
noncomputable def geom (D : ℕ) (k : ZMod m) := wave (range D) id k

lemma phase_sym (k : ZMod m) (u v : ℕ) :
    phase k (u*v) = phase (u:ZMod m) ((v:ZMod m)*k).val := by
  simp [phase]
  ring

lemma small_inj {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x+S)
    (he : (x:ZMod m)*k = y*k) : y ≤ x := by
  by_contra! hn
  have h : phase k 1 ≠ 1 := by
    rw [phase,Nat.cast_one,one_mul,← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=m))]
    exact mt ZMod.injective_stdAddChar.eq_iff.mp hk
  have hd : 0 < y-x := by omega
  have hh : ((y-x:ℕ):ℝ)*‖phase k 1-1‖ ≤ 1 := by
    apply le_trans _ hs
    gcongr;omega
  have h' := phase_separation (phase_norm ..) hh
  have hh' : phase k (y-x) = 1 := by
    rw [phase,Nat.cast_sub hx,sub_mul,he,sub_self,AddChar.map_zero_eq_one]
  rw [← phase_mul,one_mul,hh',sub_self,norm_zero,mul_zero] at h'
  exact (not_lt_of_ge h') (mul_pos (Nat.cast_pos.mpr hd) (norm_pos_iff.mpr (sub_ne_zero.mpr h)))

lemma bil_sq {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) :
    ‖bil A B k‖^2 ≤ (#A:ℝ)*m*#B := by
  let f (v : ℕ) := ((v:ZMod m)*k).val
  have hi : Set.InjOn f B := by
    intro x hx y hy he
    have h : (x:ZMod m)*k = y*k := ZMod.val_injective m he
    rcases le_total x y with h'|h'
    · exact le_antisymm h' (small_inj hk hs h' (hb x hx y hy) h)
    · exact le_antisymm (small_inj hk hs h' (hb y hy x hx) h.symm) h'
  have he : bil A B k = ∑ u ∈ A, wave (B.image f) id (u:ZMod m) := by
    apply sum_congr rfl
    intro u _
    rw [wave,sum_image hi]
    exact sum_congr rfl fun v _ => phase_sym k u v
  have h' : Set.InjOn (Nat.cast : ℕ → ZMod m) A := by
    intro x hx y hy h
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
      (mem_range.mp (ha hx)) (mem_range.mp (ha hy))
  rw [he,← sum_image h']
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℝ) (A.image (Nat.cast : ℕ → ZMod m)) 1
    (fun u => ‖wave (B.image f) id u‖)
  simp only [Pi.one_apply,one_mul,one_pow,sum_const,nsmul_eq_mul,card_image_of_injOn h',mul_one] at hc
  apply hc.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
  have hf : ∀ j ∈ B.image f, j < m := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact ZMod.val_lt _
  rw [target_energy hf,card_image_of_injOn hi]


lemma geom_large {S : ℕ} {k : ZMod m} (hs : 1 < (S:ℝ)*‖phase k 1-1‖) (D : ℕ) :
    ‖geom D k‖ ≤ 2*S := by
  have he : geom D k * (phase k 1-1) = phase k D - 1 := by
    rw [geom,wave]
    have h (i : ℕ) : phase k (id i) = phase k 1 ^ i := by rw [← phase_mul,one_mul];rfl
    simp_rw [h]
    rw [geom_sum_mul,← phase_mul,one_mul]
  have ht : ‖geom D k‖*‖phase k 1-1‖ ≤ 2 := by
    rw [← norm_mul,he]
    exact (norm_sub_le ..).trans (by simp [phase_norm];norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hs.le (norm_nonneg (geom D k)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg S : (0:ℝ) ≤ S)]

lemma point_bound {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3)
    {k : ZMod m} (hk : k ≠ 0) :
    4*(m:ℝ)*‖bil A B k‖*‖geom D k‖^2 ≤ (#A:ℝ)*#B*D^3 := by
  by_cases h : S*‖phase k 1-1‖ ≤ 1
  · have hh : 4*(m:ℝ)*‖bil A B k‖ ≤ (#A:ℝ)*#B*D := by
      have ht : 16*(m:ℝ)^3 ≤ (#A:ℝ)*#B*D^2 := by exact_mod_cast h₁
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (bil_sq ha hb hk h)
        (show 0 ≤ 16*(m:ℝ)^2 by positivity),mul_le_mul_of_nonneg_right ht
          (show 0 ≤ (#A:ℝ)*#B by positivity)]
    have hg : ‖geom D k‖ ≤ D := by simpa only [geom,card_range] using wave_norm (range D) id k
    convert! mul_le_mul hh (pow_le_pow_left₀ (by positivity) hg 2)
      (by positivity) (by positivity) using 1
    ring
  have hf : ‖bil A B k‖ ≤ (#A:ℝ)*#B := by
    apply (norm_sum_le _ _).trans
    simpa [wave] using sum_le_sum (s := A) (fun u _ => wave_norm B (fun v => u*v) k)
  have ht : 16*(S:ℝ)^2*m ≤ (D:ℝ)^3 := by exact_mod_cast h₂
  calc
    _ ≤ 4*(m:ℝ)*((#A:ℝ)*#B)*(2*S:ℝ)^2 := by
      gcongr
      exact geom_large (not_le.mp h) D
    _ ≤ _ := by
      convert! mul_le_mul_of_nonneg_left ht (show 0 ≤ (#A:ℝ)*#B by positivity) using 1;ring


abbrev Six := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ
def allSix (A B : Finset ℕ) (D : ℕ) := (A ×ˢ B) ×ˢ (range D ×ˢ range D ×ˢ range D) ×ˢ range D
def total (c : ℕ) (u : Six) :=
  c+u.1.1*u.1.2+u.2.1.1+u.2.1.2.1+u.2.1.2.2+u.2.2
def hits (A B : Finset ℕ) (D m n c : ℕ) :=
  (allSix A B D).filter fun u => total c u ≡ n [MOD m]
noncomputable def component (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :=
  phase k c * bil A B k * geom D k ^ 4 * conj (phase k n)

lemma expansion (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
    component A B D n c k =
      ∑ u ∈ allSix A B D, phase k (total c u)*conj (phase k n) := by
  rw [component,show geom D k^4 = geom D k*geom D k*geom D k*geom D k by ring]
  simp only [allSix,sum_product,total,phase_add,geom,wave,id_eq,bil,← mul_sum,← sum_mul]
  ring

lemma ortho_total (A B : Finset ℕ) (D n c : ℕ) :
    ∑ k : ZMod m, component A B D n c k = (m:ℂ)*#(hits A B D m n c) := by
  simp_rw [expansion]
  rw [sum_comm,hits,← sum_boole,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [ortho_mod]
  split <;> simp

lemma count_hits {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D^4 ≤ 2*m*#(hits A B D m n c) := by
  classical
  let U := (univ : Finset (ZMod m)).erase 0
  let f := component A B D n c (m := m)
  have he : 4*(m:ℝ)*‖∑ k ∈ U, f k‖ ≤ (#A:ℝ)*#B*D^3*(m*D) := by
    calc
      _ ≤ 4*(m:ℝ)*∑ k ∈ U, ‖f k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ k ∈ U, (#A:ℝ)*#B*D^3*‖geom D k‖^2 := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        simp only [f,component,norm_mul,phase_norm,Complex.norm_conj,one_mul,mul_one,norm_pow]
        convert! mul_le_mul_of_nonneg_right (point_bound ha hb h₁ h₂ (mem_erase.mp hk).1)
          (sq_nonneg ‖geom D k‖) using 1
        ring
      _ ≤ ∑ k : ZMod m, (#A:ℝ)*#B*D^3*‖geom D k‖^2 :=
        sum_le_univ_sum_of_nonneg (by intro; positivity)
      _ = _ := by
        rw [← mul_sum]
        simp only [geom]
        rw [target_energy (S := range D) (fun _ h => (mem_range.mp h).trans_le hd),card_range]
  have h0 : f 0 = (↑(#A):ℂ)*#B*D^4 := by
    simp [f,component,phase,bil,geom,wave,AddChar.map_zero_eq_one]
  have hs : f 0 + ∑ k ∈ U, f k = (m:ℂ)*#(hits A B D m n c) := by
    unfold U
    rw [add_sum_erase _ _ (mem_univ _)]
    exact ortho_total A B D n c
  rw [h0] at hs
  have hh := Complex.abs_re_le_norm (∑ k ∈ U, f k)
  have hr := congrArg Complex.re hs
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,
    zero_mul,mul_zero,sub_zero,add_zero,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im] at hr
  have hm := NeZero.pos m
  have he' : 4*‖∑ k ∈ U, f k‖ ≤ (#A:ℝ)*#B*D^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    nlinarith only [he]
  suffices (#A:ℝ)*#B*D^4 ≤ 2*(m:ℝ)*#(hits A B D m n c) by exact_mod_cast this
  linarith [neg_le_abs (∑ k ∈ U, f k).re,norm_nonneg (∑ k ∈ U, f k)]


def found (A B : Finset ℕ) (D m n c : ℕ) :=
  (hits A B D m n c).image Prod.fst

omit [NeZero m] in
lemma hit_cost {D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
    #(hits A B D m n c) ≤ #(found A B D m n c)*D^3 := by
  let S := found A B D m n c ×ˢ (range D ×ˢ range D ×ˢ range D)
  have he : #S = #(found A B D m n c)*D^3 := by simp only [S,card_product,card_range]; ring
  rw [← he]
  refine card_le_card_of_injOn (fun u : Six => (u.1,u.2.1)) ?_ ?_
  · intro u hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,
      (mem_product.mp (mem_product.mp (mem_filter.mp hu).1).2).1⟩
  · rintro ⟨p,t,i⟩ hi ⟨q,r,j⟩ hj he
    change (p,t) = (q,r) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    simp only [mem_coe,hits,allSix,mem_filter,mem_product,mem_range] at hi hj
    have h := Nat.ModEq.add_left_cancel' (c+p.1*p.2+t.1+t.2.1+t.2.2) (a := i) (b := j) he
    rw [h.eq_of_lt_of_lt (hi.1.2.2.trans_le hd) (hj.1.2.2.trans_le hd)]

theorem many_pairs {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m) (hp : 0 < D)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D ≤ 2*m*#(found A B D m n c) := by
  have h := (count_hits ha hb hd h₁ h₂ n c).trans (Nat.mul_le_mul_left _ (hit_cost hd ..))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D^3)
  convert! h using 1 <;> ring

omit [NeZero m] in
lemma found_mem {A B : Finset ℕ} {u v D n c : ℕ} (h : (u,v) ∈ found A B D m n c) :
    u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4*D, c+u*v+r ≡ n [MOD m] := by
  obtain ⟨⟨⟨u',v'⟩,⟨i,j,k⟩,l⟩,hh,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u',v') = (u,v) from he)
  replace hh := mem_filter.mp hh
  simp only [allSix,mem_product,mem_range,total] at hh
  exact ⟨hh.1.1.1,hh.1.1.2,i+j+k+l,by omega,by simpa only [add_assoc] using hh.2⟩

#print axioms many_pairs
