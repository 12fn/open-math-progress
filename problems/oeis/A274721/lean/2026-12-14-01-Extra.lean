import SmallPolyB

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def order : Col K → ℕ := Sum.elim Fin.val Fin.val
def side : Col K → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem pair_inj {i j : Col K} (h : side i = side j) (ho : order i = order j) : i = j := by
  cases i <;> cases j <;> simp_all [order,side,Fin.ext_iff]

theorem order_lt (j : Col K) : order j < K := by cases j <;> exact Fin.isLt _

theorem few_high (p : ℕ) (s : Finset (Col K)) (σ : Equiv.Perm (Col K)) :
    (s.filter fun i => ¬ order (σ i) < p).card ≤ 2*(K-p) := by
  let t := (Finset.univ : Finset Bool) ×ˢ Finset.range (K-p)
  have h : (s.filter fun i => ¬ order (σ i) < p).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun i => (side (σ i), order (σ i) - p))
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      have := order_lt (σ i)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by dsimp;omega)⟩
    · intro i hi j hj eq
      have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp hj).2
      apply σ.injective
      apply pair_inj (congrArg Prod.fst eq)
      have e : order (σ i) - p = order (σ j) - p := congrArg Prod.snd eq
      omega
  simpa [t] using h

theorem residual_factor {M : Matrix (Col K) (Col K) GaussianInt} (p : ℕ)
    (s : Finset (Col K)) (h : ∀ i ∈ s, ∀ j, order j < p → (p:GaussianInt) ∣ M i j) :
    (p:GaussianInt)^(s.card-2*(K-p)) ∣ M.det := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let u := s.filter fun i => order (σ i) < p
  have hc : s.card-2*(K-p) ≤ u.card := by
    have := few_high p s σ
    have ha := Finset.card_filter_add_card_filter_not (s:=s) (fun i => order (σ i) < p)
    unfold u
    omega
  apply (pow_dvd_pow (p:GaussianInt) hc).trans
  rw [← Finset.prod_const]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset u Finset.univ _ (Finset.subset_univ _))
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact h i (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hi).2

def half (K e : ℕ) (b : Bool) (j : Col K) : GaussianInt :=
  if side j = b then (e.choose (order j) : GaussianInt) else 0

theorem half_sub (hp : p.Prime) (e : ℕ) (b : Bool) (j : Col K) (hj : order j < p) :
    (p:GaussianInt) ∣ half K e b j - half K (e%p) b j := by
  obtain ⟨U,h⟩ := residue_binomial hp e
  unfold half
  split
  · rw [h _ hj,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · simp

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem split_rows (M : Matrix (Col K) (Col K) GaussianInt)
    (u : Col K → Bool → Col K → GaussianInt)
    (z : Col K → Bool → GaussianInt)
    (he : ∀ i, M i = ∑ b, z i b • u i b) :
    M.det = ∑ s : Col K → Bool, (∏ i, z i (s i)) *
      (Matrix.of fun i => u i (s i)).det := by
  let F : (Col K → GaussianInt) [⋀^Col K]→ₗ[GaussianInt] GaussianInt := Matrix.detRowAlternating
  have e : M.det = F.toMultilinearMap (fun i => ∑ b, z i b • u i b) := by
    rw [show (fun i => ∑ b, z i b • u i b) = M from funext (fun i => (he i).symm)]
    rfl
  rw [e,MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change F (fun i => z i (s i) • u i (s i)) = _
  rw [F.map_smul_univ,smul_eq_mul]
  rfl

def block (e : Col K → ℕ) (b : Col K → Bool) : Matrix (Col K) (Col K) GaussianInt :=
  Matrix.of fun i => half K (e i) (b i)

def gain (p : ℕ) (e : Col K → ℕ) (s : Finset (Col K)) :=
  s.card - (s.image fun i => e i % p).card * 2 - 2*(K-p)

theorem block_factor (hp : p.Prime) (e : Col K → ℕ) (b : Col K → Bool)
    (s : Finset (Col K)) :
    (p:GaussianInt)^gain p e s ∣ (block e b).det := by
  let u (i : Col K) (t : Bool) := if t then half K (e i % p) (b i)
    else half K (e i) (b i) - half K (e i % p) (b i)
  rw [split_rows _ u (fun _ _ => 1) (by
    intro i
    rw [Fintype.sum_bool,one_smul,one_smul]
    simp [block,u]
    rfl)]
  apply Finset.dvd_sum
  intro t _
  apply dvd_mul_of_dvd_right
  let M := Matrix.of (fun i => u i (t i))
  by_cases hm : M.det = 0
  · rw [show (Matrix.of fun i => u i (t i)).det = 0 from hm]; exact dvd_zero _
  have hc := term_bound s (fun i => e i % p) (fun i => if t i then some (b i) else none)
    Matrix.detRowAlternating (fun i => u i (t i)) hm (half K) (by
      intro i a h
      cases ht : t i <;> simp [ht] at h
      simp [u,h])
  simp only [Fintype.card_bool,ite_eq_right_iff,reduceCtorEq,imp_false] at hc
  refine dvd_trans (pow_dvd_pow (p:GaussianInt) (Nat.sub_le_sub_right hc (2*(K-p)))) ?_
  apply residual_factor
  intro i hi j hj
  have h := (Finset.mem_filter.mp hi).2
  simp only [Matrix.of_apply,u,if_neg h,Pi.sub_apply]
  exact half_sub hp _ _ _ hj

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def scale (c : GaussianInt) (r : Rows Q) (v : Bool) : GaussianInt :=
  if v then numerator c r else 1

theorem split_integral (c : GaussianInt) (f : Col K ↪ Rows Q) :
    ((integral Q K c).submatrix f id).det =
      ∑ b : Col K → Bool, (∏ i, scale c (f i) (b i)) * (block (E ∘ f) b).det := by
  apply split_rows _ (fun i => half K (E (f i))) (fun i => scale c (f i))
  intro i
  rw [Fintype.sum_bool]
  funext j
  cases j <;> simp [integral,half,side,order,scale]

theorem scalar_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (b : Col K → Bool)
    (hne : (block (E ∘ f) b).det ≠ 0) :
    common Q K c ∣ ∏ i, scale c (f i) (b i) := by
  rw [Matrix.det_apply'] at hne
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr (i : Fin K) : b (σ (Sum.inr i)) = true := by
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 (Sum.inr i) (Finset.mem_univ _)
    cases e : b (σ (Sum.inr i))
    · simp [block,half,side,e] at h
    · rfl
  rw [← Equiv.prod_comp σ (fun i => scale c (f i) (b i)),Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  simp only [scale,hr,if_true]
  exact numerator_prod hq hk c g

theorem joint_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (t : Finset ℕ) (w : ℕ → ℕ)
    (ht : ∀ p ∈ t, p.Prime)
    (hs : ∀ p ∈ t, ∃ s, w p ≤ gain p (E ∘ f) s) :
    common Q K c * (↑(∏ p ∈ t, p^(w p)) : GaussianInt) ∣
      ((integral Q K c).submatrix f id).det := by
  rw [split_integral]
  apply Finset.dvd_sum
  intro b _
  by_cases e : (block (E ∘ f) b).det = 0
  · rw [e,mul_zero]; exact dvd_zero _
  apply mul_dvd_mul (scalar_factor hq hk c f b e)
  simp only [Nat.cast_prod,Nat.cast_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq' h
    exact (cop (ht p hp) (ht q hq') h).pow
  · intro p hp
    obtain ⟨s,h⟩ := hs p hp
    exact (pow_dvd_pow _ h).trans (block_factor (ht p hp) _ _ _)

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def live (i : ℕ) : Bool := decide (i ≤ 3 ∨ (88 ≤ i ∧ i < 92) ∨
  (7 ≤ i ∧ i ≤ 84 ∧ (i%8 ≤ 4 ∨ i%8 = 7)) ∨ (38 ≤ i ∧ i ≤ 53))

set_option maxHeartbeats 4000000 in
theorem table_live : ∀ i : Fin 92, live i.val → ∃ u : Cell, index u = i.val := by
  decide +kernel

theorem obtain_cell {i : ℕ} (h : live i) : ∃ u : Cell, index u = i := by
  have hi : i < 92 := by simp only [live,decide_eq_true_eq] at h; omega
  exact table_live ⟨i,hi⟩ h

def three (a u w b : ℕ) := live b && live (b+a+u) && live (b+2*a+w)
def count (a u w : ℕ) := Bands.sumN (fun b => if three a u w b then 1 else 0) 30

set_option maxHeartbeats 3000000 in
theorem table_count : ∀ i : Fin 11, ∀ j : Fin 2, ∀ k : Fin 3,
    j.val ≤ k.val → k.val ≤ j.val+1 → (i.val = 10 → k.val ≤ 1) →
    4 ≤ count (i.val+31) j.val k.val ∧
    76 ≤ count (i.val+31) j.val k.val + 2*(i.val+31) + k.val := by
  decide +kernel

theorem min_count {a u w : ℕ} (ha : 31 ≤ a) (ha' : a ≤ 41)
    (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u+1) (he : a = 41 → w ≤ 1) :
    4 ≤ count a u w ∧ 76 ≤ count a u w + 2*a + w := by
  have h := table_count ⟨a-31,by omega⟩ ⟨u,by omega⟩ ⟨w,by omega⟩
  dsimp at h
  rw [Nat.sub_add_cancel ha] at h
  exact h hw hw' (by intro e;apply he;omega)

def bases (a u w : ℕ) : Finset ℕ := (Finset.range 30).filter fun b => three a u w b

theorem bases_card (a u w : ℕ) : (bases a u w).card = count a u w := by
  rw [bases,Finset.card_filter,count,← Bands.sumN_sum,Fin.sum_univ_eq_sum_range (fun b => if three a u w b then 1 else 0)]

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem sum_div (hq : 0 < Q) (m : ℕ) :
    ∑ v ∈ Finset.range Q, (m+v)/Q = m := by
  induction m with
  | zero =>
    exact Finset.sum_eq_zero fun v hv => by
      rw [zero_add,Nat.div_eq_of_lt (Finset.mem_range.mp hv)]
  | succ m ih =>
    have h := Finset.sum_range_succ' (fun v => (m+v)/Q) Q
    rw [Finset.sum_range_succ,ih,Nat.add_div_right _ hq] at h
    rw [add_zero] at h
    refine Eq.trans (b:=∑ v ∈ Finset.range Q, (m+(v+1))/Q) ?_ (by omega)
    exact Finset.sum_congr rfl fun v _ => by rw [show m+1+v = m+(v+1) by omega]

def choices (Q p v : ℕ) := bases (p/Q) ((p+v)/Q-p/Q) ((2*p+v)/Q-2*(p/Q))

theorem choice_eq {v b : ℕ} (_hv : v < Q) : b ∈ choices Q p v ↔ b < 30 ∧
    live b ∧ live (b+(p+v)/Q) ∧ live (b+(2*p+v)/Q) := by
  have hu : p/Q ≤ (p+v)/Q := Nat.div_le_div_right (by omega)
  have hw : 2*(p/Q) ≤ (2*p+v)/Q :=
    (show 2*(p/Q) ≤ (p+p)/Q by rw [two_mul];exact Nat.div_add_div_le_add_div).trans
      (Nat.div_le_div_right (by omega))
  simp only [choices,bases,Finset.mem_filter,Finset.mem_range,three,Bool.and_eq_true,
    and_assoc,add_assoc b,Nat.add_sub_of_le hu,Nat.add_sub_of_le hw]

theorem count_choices (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    {v : ℕ} (hv : v < Q) :
    4 ≤ (choices Q p v).card ∧ 76 ≤ (choices Q p v).card + (2*p+v)/Q := by
  have ha : 31 ≤ p/Q := (Nat.le_div_iff_mul_le hq).mpr hp
  have ha' : p/Q < 42 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have he : (2*p+v)/Q < 84 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have h0 := Nat.add_div (a:=p) (b:=v) hq
  rw [Nat.div_eq_of_lt hv] at h0
  have h1 := Nat.add_div (a:=p) (b:=p+v) hq
  rw [show p+(p+v)=2*p+v by omega] at h1
  rw [choices,bases_card]
  split at h0 <;> split at h1 <;>
    have := min_count (u:=(p+v)/Q-p/Q) (w:=(2*p+v)/Q-2*(p/Q)) ha (by omega)
      (by omega) (by omega) (by omega) (by omega) <;> omega

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def firsts (Q p : ℕ) : Finset ℕ :=
  ((Finset.range Q).sigma (choices Q p)).image fun vb => vb.1 + Q*vb.2

theorem firsts_card (Q p : ℕ) : (firsts Q p).card =
    ∑ v ∈ Finset.range Q, (choices Q p v).card := by
  rw [firsts,Finset.card_image_of_injOn,Finset.card_sigma]
  rintro ⟨v,b⟩ hv ⟨x,y⟩ hx e
  have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hv).1
  have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  change v + Q*b = x + Q*y at e
  have eq := congrArg (fun i => i%Q) e
  change (v+Q*b)%Q = (x+Q*y)%Q at eq
  change v < Q at h1
  change x < Q at h2
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at eq
  subst x
  have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_left_cancel e)
  subst y
  rfl

theorem firsts_many (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q) :
    4*Q + 2*(36*Q-p) ≤ (firsts Q p).card := by
  rw [firsts_card]
  have h1 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 4)
    (g:=fun v => (choices Q p v).card) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).1
  have h2 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 76)
    (g:=fun v => (choices Q p v).card + (2*p+v)/Q) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).2
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h1 h2
  rw [Finset.sum_add_distrib,sum_div hq] at h2
  omega

theorem cell_in (hq : 0 < Q) (b v : ℕ) (h : live (b+v/Q)) :
    ∃ r : Rows Q, E r = v + Q*b := by
  obtain ⟨u,hu⟩ := obtain_cell h
  refine ⟨(u,⟨v%Q,Nat.mod_lt _ hq⟩),?_⟩
  change index u * Q + v%Q = _
  rw [hu,Nat.add_mul,Nat.mul_comm b,Nat.mul_comm (v/Q)]
  have := Nat.mod_add_div v Q
  omega

theorem firsts_mem (hq : 0 < Q) (hp : 31*Q ≤ p) {x : ℕ} (hx : x ∈ firsts Q p) :
    x < p ∧ (∃ r : Rows Q, E r = x) ∧ (∃ r : Rows Q, E r = x+p) ∧
      (∃ r : Rows Q, E r = x+2*p) := by
  obtain ⟨⟨v,b⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hb⟩ := Finset.mem_sigma.mp h
  have hv' := Finset.mem_range.mp hv
  obtain ⟨hl,h₀,h₁,h₂⟩ := (choice_eq hv').mp hb
  change b < 30 at hl
  change v < Q at hv'
  dsimp
  refine ⟨?_,cell_in hq b v (by rwa [Nat.div_eq_of_lt hv',add_zero]),?_,?_⟩
  · have := Nat.mul_le_mul_left Q (show b ≤ 29 by omega)
    omega
  · rw [show v+Q*b+p = (p+v)+Q*b by omega]
    exact cell_in hq b _ h₁
  · rw [show v+Q*b+2*p = (2*p+v)+Q*b by omega]
    exact cell_in hq b _ h₂

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}


def active (Q p : ℕ) := (Finset.univ : Finset (Rows Q)).filter
  fun r => E r % p ∈ firsts Q p

theorem mem_active {r : Rows Q} : r ∈ active Q p ↔ E r % p ∈ firsts Q p := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem many_active (hq : 0 < Q) (hp : 31*Q ≤ p) :
    (firsts Q p).card * 3 ≤ (active Q p).card := by
  let t := firsts Q p ×ˢ Finset.range 3
  let add (y : ℕ × ℕ) := y.1+p*y.2
  have hcard : (t.image add).card = (firsts Q p).card * 3 := by
    rw [Finset.card_image_of_injOn]
    · simp [t]
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
    have hx' : x < p := (firsts_mem hq hp (Finset.mem_product.mp hx).1).1
    have hy' : y < p := (firsts_mem hq hp (Finset.mem_product.mp hy).1).1
    change x+p*i = y+p*j at h
    have e : (x+p*i)%p = (y+p*j)%p := congrArg (fun z => z%p) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx',
      Nat.mod_eq_of_lt hy'] at e
    subst y
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel h)
    exact Prod.ext rfl this
  rw [← hcard]
  apply Finset.card_le_card_of_surjOn E
  intro x hx
  obtain ⟨⟨y,j⟩,h,rfl⟩ := Finset.mem_image.mp hx
  have hy : y ∈ firsts Q p := (Finset.mem_product.mp h).1
  have hj : j < 3 := Finset.mem_range.mp (Finset.mem_product.mp h).2
  obtain ⟨hlt,h₀,h₁,h₂⟩ := firsts_mem hq hp hy
  have hr : ∃ r : Rows Q, E r = y+p*j := by
    interval_cases j
    · simpa using h₀
    · simpa using h₁
    · simpa [Nat.mul_comm p 2] using h₂
  obtain ⟨r,he⟩ := hr
  refine ⟨r,(mem_active (r:=r) (p:=p)).mpr ?_,he⟩
  rwa [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem band_gain (hq : 0 < Q) (hk : K+72=36*Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    (f : Col K ↪ Rows Q) : ∃ s, 4*Q-144 ≤ gain p (E ∘ f) s := by
  let s := (Finset.univ : Finset (Col K)).filter fun i => f i ∈ active Q p
  refine ⟨s,?_⟩
  have hi : (s.image fun i => (E ∘ f) i % p).card ≤ (firsts Q p).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
    have h0 : f i ∈ active Q p := (Finset.mem_filter.mp h).2
    exact (mem_active (r:=f i) (p:=p)).mp h0
  have hc : (Finset.univ.filter fun i => f i ∉ active Q p).card ≤
      (Finset.univ.filter fun r => r ∉ active Q p).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq] at hi ⊢
      exact hi
    · exact f.injective.injOn
  have h1 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => f i ∈ active Q p)
  have h2 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun r => r ∈ active Q p)
  rw [Finset.card_univ,card_col] at h1
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,rows_card] at h2
  have h3 := many_active hq hp
  have h4 := firsts_many hq hp hp'
  unfold gain
  change s.card + _ = _ at h1
  omega

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def L (n : ℕ) := log (n.factorial : ℝ)
def T (n : ℕ) := L n + L (n/30) - L (n/2) - L (n/3) - L (n/5)

theorem log_fact (hm : m ≤ n) :
    L m = ∑ i ∈ Finset.Ioc 0 n, (↑(m/i) : ℝ) * Λ i := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    have e : (Finset.Ioc 0 n).filter (fun i => i ∣ m+1) = (m+1).divisors := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_divisors]
      constructor
      · intro h;exact ⟨h.2,by omega⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
          (Nat.le_of_dvd (by omega) h).trans hm⟩,h⟩
    have h : L (m+1) = L m + log (↑(m+1) : ℝ) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
        (by positivity),add_comm]
    rw [h,ih (by omega),← ArithmeticFunction.vonMangoldt_sum,← e,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.succ_div]
    split <;> simp [add_mul]

def step (x : ℕ) : ℝ :=
  x + (↑(x/30):ℝ) - ↑(x/2) - ↑(x/3) - ↑(x/5)

theorem flip_div (n i d : ℕ) : n/d/i = n/i/d := by
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d]

theorem sum_T (n : ℕ) : T n =
    ∑ i ∈ Finset.Ioc 0 n, step (n/i) * Λ i := by
  unfold T
  rw [log_fact (le_refl n),log_fact (Nat.div_le_self n 30),log_fact (Nat.div_le_self n 2),
    log_fact (Nat.div_le_self n 3),log_fact (Nat.div_le_self n 5),← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [step,flip_div n i 30,flip_div n i 2,flip_div n i 3,flip_div n i 5]
  ring

theorem step_bound (x : ℕ) : 0 ≤ step x ∧ step x ≤ 1 ∧ (1 ≤ x → x < 6 → step x = 1) := by
  have u : x/2+x/3+x/5 ≤ x+x/30 := by omega
  have v : x+x/30 ≤ x/2+x/3+x/5+1 := by omega
  have u' : (↑(x/2):ℝ)+↑(x/3)+↑(x/5) ≤ x+↑(x/30) := by exact_mod_cast u
  have v' : (x:ℝ)+↑(x/30) ≤ ↑(x/2)+↑(x/3)+↑(x/5)+1 := by exact_mod_cast v
  refine ⟨by unfold step;linarith,by unfold step;linarith,?_⟩
  intro h1 h2
  interval_cases x <;> norm_num [step]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem psi_step (n : ℕ) : T n ≤ ψ n ∧ ψ n ≤ T n + ψ (↑(n/6) : ℝ) := by
  rw [sum_T,Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left
      ArithmeticFunction.vonMangoldt_nonneg (step_bound _).2.1
  · have e : Finset.Ioc 0 (n/6) = (Finset.Ioc 0 n).filter (fun i => i ≤ n/6) := by
      ext i
      simp only [Finset.mem_Ioc,Finset.mem_filter];omega
    rw [e,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
    split
    · exact le_add_of_nonneg_left (mul_nonneg (step_bound _).1
        ArithmeticFunction.vonMangoldt_nonneg)
    next h =>
      have hx : 1 ≤ n/i := (Nat.le_div_iff_mul_le h1).mpr (by omega)
      have hy : n/i < 6 := (Nat.div_lt_iff_lt_mul h1).mpr (by omega)
      rw [(step_bound _).2.2 hx hy,one_mul,add_zero]

def primitive (x : ℝ) := x*log x-x

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    primitive y - primitive x ≤ (y-x)*log y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  unfold primitive
  linarith

theorem L_bound {m : ℕ} (h : 1 ≤ m) :
    primitive m ≤ L m ∧ L m ≤ primitive ((m:ℝ)+1)+1 := by
  induction m, h using Nat.le_induction with
  | base =>
    norm_num [primitive,L]
    linarith [Real.log_two_gt_d9]
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := by positivity
    have e : L (m+1) = L m + log ((m:ℝ)+1) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
        Nat.cast_add,Nat.cast_one,add_comm]
    rw [e,Nat.cast_add,Nat.cast_one]
    have h₁ := tangent hp (show 0 < (m:ℝ)+1 by positivity)
    have h₂ := tangent (show 0 < (m:ℝ)+1+1 by positivity) (by positivity : 0 < (m:ℝ)+1)
    constructor <;> linarith

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem L_approx {d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    |L (n/d) - primitive ((n:ℝ)/d)| ≤ log ((n:ℝ)+1)+1 := by
  let m := n/d
  let x := (n:ℝ)/d
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have hmx : (m:ℝ) ≤ x := Nat.cast_div_le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ x := hm'.trans hmx
  have hxy : x ≤ (m:ℝ)+1 := by
    have h : n < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
    exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast h.le)
  have hmy : (m:ℝ)+1 ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n d) 1
  obtain ⟨l,u⟩ := L_bound hm
  have h₁ := (tangent (show 0 < (m:ℝ) by positivity) (show 0 < x by linarith)).trans
    (mul_le_mul (show x-m ≤ 1 by linarith) (log_le_log (by linarith) (hxy.trans hmy))
      (log_nonneg hx) (by norm_num))
  have h₂ := (tangent (show 0 < x by linarith) (show 0 < (m:ℝ)+1 by positivity)).trans
    (mul_le_mul (show (m:ℝ)+1-x ≤ 1 by linarith) (log_le_log (by positivity) hmy)
      (log_nonneg (by linarith)) (by norm_num))
  change |L m - primitive x| ≤ _
  rw [abs_le]
  constructor <;> linarith

def constant := (14*log 2 + 9*log 3 + 5*log 5)/30

theorem rate : 921/1000 ≤ constant ∧ constant ≤ 922/1000 := by
  have l : (2:ℝ)^1156 ≤ (2^14 * 3^9 * 5^5)^29 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^1156 ≤ (2^14 * 3^9 * 5^5)^29)
  have u : (2^14 * 3^9 * 5^5:ℝ)^29 ≤ 2^1157 := by
    exact_mod_cast (by decide +kernel : (2^14 * 3^9 * 5^5:ℕ)^29 ≤ 2^1157)
  have a := log_le_log (by positivity) l
  have b := log_le_log (by positivity) u
  rw [log_pow,log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at a b
  push_cast at a b
  unfold constant
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem log_linear {x : ℝ} (h : 0 < x) : log x ≤ x / 10000 + 10 := by
  have hb := log_le_log (by norm_num) (by norm_num : (10000:ℝ) ≤ 2^14)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 10000 by positivity)
  rw [log_div h.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem main_term {x : ℝ} (hx : 0 < x) :
    primitive x + primitive (x/30) - primitive (x/2) - primitive (x/3) -
      primitive (x/5) = x*constant := by
  unfold primitive constant
  rw [log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  ring

theorem T_bound (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ T n ∧ T n ≤ 923/1000*n + 500 := by
  have h (d : ℕ) (hd : 0 < d) (hd' : d ≤ 30) := abs_le.mp
    (L_approx hd (hd'.trans hn))
  have a := h 1 (by decide) (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one] at a
  have b := h 30 (by decide) (by decide)
  have c := h 2 (by decide) (by decide)
  have d := h 3 (by decide) (by decide)
  have e := h 5 (by decide) (by decide)
  push_cast at b c d e
  have hn' : (0:ℝ) < n := by positivity
  have ma := main_term hn'
  have u := log_linear (show 0 < (n:ℝ)+1 by positivity)
  have l := mul_le_mul_of_nonneg_left rate.1 hn'.le
  have r := mul_le_mul_of_nonneg_left rate.2 hn'.le
  unfold T
  constructor <;> linarith

theorem psi_lower (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ ψ n := (T_bound hn).1.trans (psi_step n).1

theorem psi_upper (n : ℕ) : ψ n ≤ 111/100*n + 1000*log ((n:ℝ)+1) + 1000 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 30 ≤ n
    · have hu := ih (n/6) (by omega)
      have hd : (↑(n/6):ℝ) ≤ n/6 := by simpa using (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=6))
      have : (0:ℝ) ≤ n := by positivity
      have ht : (2:ℝ)*(↑(n/6)+1) ≤ n+1 := by
        have h' : (30:ℝ) ≤ n := by exact_mod_cast h
        linarith
      have he := log_le_log (by positivity) ht
      rw [log_mul (by positivity) (by positivity)] at he
      linarith [(T_bound h).2,(psi_step n).2,Real.log_two_gt_d9]
    · have hn : (n:ℝ) < 30 := by exact_mod_cast Nat.lt_of_not_ge h
      have hl : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      have hu := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
      have hlog := log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (by positivity))
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem big_log {x : ℝ} (hx : 32000000 ≤ x) : 2 * √x * log x ≤ x/100 := by
  have hp : 0 < x := by linarith
  have hl : 5000 ≤ √x := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hg : log x ≤ 2*(√x / 10000 + 10) := by
    have h := log_linear (show 0 < √x by positivity)
    rw [Real.log_sqrt hp.le] at h
    linarith
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*√x by positivity)).trans
  nlinarith [Real.sq_sqrt hp.le]

theorem theta_lower (h : 32000000 ≤ n) :
    91/100*n-500 ≤ θ n := by
  have h' : (32000000:ℝ) ≤ n := by exact_mod_cast h
  linarith [psi_lower (show 30 ≤ n by omega),
    Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ n),big_log h']

theorem log_million {x : ℝ} (hx : 0 < x) : log x ≤ x / 1000000 + 14 := by
  have hb := log_le_log (by norm_num) (by norm_num : (1000000:ℝ) ≤ 2^20)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 1000000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

theorem theta_upper (n : ℕ) : θ n ≤ 1111/1000*n + 15001 := by
  have hu := theta_le_psi (n:ℝ)
  linarith [psi_upper n,log_million (show 0 < (n:ℝ)+1 by positivity)]

theorem theta_gap (hq : 800000 ≤ Q) :
    3*(Q:ℝ) ≤ θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  have hb := theta_lower (n:=41*Q+Q/2) (by omega)
  have ha := theta_upper (31*Q)
  have h : (800000:ℝ) ≤ Q := by exact_mod_cast hq
  have hf : (Q:ℝ) ≤ 2 * ↑(Q/2)+1 := by exact_mod_cast (show Q ≤ 2*(Q/2)+1 by omega)
  push_cast at ha hb ⊢
  linarith


end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def band (Q : ℕ) := (Finset.Ioc (31*Q) (41*Q+Q/2)).filter Nat.Prime
def extra (Q : ℕ) : ℕ := ∏ p ∈ band Q, p^(4*Q-144)

theorem beam (p : ℕ) (hp : p ∈ band Q) :
    p.Prime ∧ 31*Q ≤ p ∧ 2*p ≤ 83*Q := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
  have := Finset.mem_Ioc.mp h
  exact ⟨hp,by omega,by omega⟩

theorem extra_pos (Q : ℕ) : 0 < extra Q :=
  Finset.prod_pos fun p hp => pow_pos (beam p hp).1.pos _

theorem band_log (Q : ℕ) :
    ∑ p ∈ band Q, log (p:ℝ) = θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  rw [eq_sub_iff_add_eq,add_comm,band,theta,theta,Nat.floor_natCast,Nat.floor_natCast,
    Finset.sum_filter,Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (by omega) (by omega)

theorem extra_bound (hq : 800000 ≤ Q) : (2:ℝ)^(17*(Q*Q)) ≤ (extra Q : ℝ) := by
  have e := extra_pos Q
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,extra,Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,log_pow,← Finset.mul_sum,band_log]
    have h := mul_le_mul_of_nonneg_left (theta_gap hq) (Nat.cast_nonneg (α:=ℝ) (4*Q-144))
    refine le_trans ?_ h
    rw [Nat.cast_sub (by omega : 144 ≤ 4*Q)]
    push_cast
    have h' : (800000:ℝ) ≤ Q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg (Q:ℝ))]
  · intro p hp
    have := (beam p hp).1.pos
    positivity

end
end OMA.A274721.Gap.Primes
