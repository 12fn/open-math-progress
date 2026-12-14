import LocalProof
open OMA.S_oeis_a262982 Finset
namespace Sun262982
namespace Frequencies
open Products
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {α β : Type}

noncomputable def phase (k : ZMod N) (x : ℕ) := ZMod.stdAddChar ((x : ZMod N)*k)
noncomputable def wave (A : Finset α) (f : α → ℕ) (k : ZMod N) := ∑ a ∈ A, phase k (f a)

lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0 := by
  simp only [phase, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg,← sub_mul]
  by_cases h : x = y
  · subst y
    simp [AddChar.map_zero_eq_one,ZMod.card]
  · rw [if_neg h]
    have hn : (x:ZMod N) - y ≠ 0 := sub_ne_zero.mpr (fun he =>
      h (((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt hx hy))
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hn)

lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2} := by
  have he (k : ZMod N) : wave A f k * conj (wave B g k) =
      ∑ p ∈ A ×ˢ B, phase k (f p.1) * conj (phase k (g p.2)) := by
    rw [wave,wave,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm,← sum_boole, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [ortho (hf p.1 (mem_product.mp hp).1) (hg p.2 (mem_product.mp hp).2)]
  split <;> simp

lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2} := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  exact wave_inner _ _ _ _ hf hf

noncomputable def quartic (t : ℕ) (k : ZMod N) := wave (xs t) (· ^ 4) k
noncomputable def binary (t : ℕ) (k : ZMod N) := wave (P (t^2)) Q k
noncomputable def term (t : ℕ) (S : Finset ℕ) (k : ZMod N) :=
  quartic t k * binary t k * conj (wave S id k)

lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k := by
  rw [quartic,binary,wave,wave,wave,sum_product,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [phase,value,Q,weight,Nat.cast_add,add_mul, AddChar.map_add_eq_mul]
  ring

lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t := by
  rintro ⟨x,y,z⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h' := pair_mem.mp hy
  exact box_mem.mpr ⟨mem_Ico.mp hx,⟨h'.1.2.pos,h'.1.1⟩,h'.2⟩

lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S := by
  simp_rw [term,full_wave]
  rw [wave_inner _ _ _ id (fun u hu => (box_value (prime_box hu)).2.trans_lt hN) hs]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im, zero_mul,sub_zero]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  · have hm {u : Triple} (hu : u ∈ xs t ×ˢ P (t^2)) : u ∈ reps (value u) := by
      obtain ⟨x,y,z⟩ := u
      obtain ⟨_,hy,hz⟩ := box_mem.mp (prime_box hu)
      exact ⟨hy.1,hz.1,rfl⟩
    rintro ⟨u,i⟩ h ⟨v,j⟩ h' he
    change i = j at he
    subst j
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h'
    obtain ⟨hu,hi⟩ := mem_product.mp h₁
    obtain ⟨hv,_⟩ := mem_product.mp h₃
    change value u = i at h₂
    change value v = i at h₄
    suffices u = v by rw [this]
    by_contra hne
    exact (not_lt.mpr (hbad i hi)) ((Set.one_lt_ncard (reps_finite i)).mpr
      ⟨u,h₂ ▸ hm hu,v,h₄ ▸ hm hv,hne⟩)


lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2)) := by
  refine wave_energy _ _ ?_
  rintro ⟨y,z⟩ h
  obtain ⟨⟨hy,_⟩,hz,hz'⟩ := pair_mem.mp h
  have h1 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hy 2)
  have h2 : tri z ≤ z^2 := by nlinarith [tri_twice z]
  change (y^2).totient+tri z < N
  nlinarith [Nat.pow_le_pow_left hz' 2]

lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S := by
  rw [wave_energy S id hs]
  have h : {p ∈ S ×ˢ S | id p.1 = id p.2} = S.image fun i => (i,i) := by
    ext ⟨i,j⟩
    simp [and_assoc]
    grind
  rw [h,card_image_of_injective _ (fun i j e => congrArg Prod.fst e)]

lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S) := by
  have hh : ‖∑ k ∈ K, term t S k‖ ≤ δ * ∑ k : ZMod N, ‖binary t k‖ * ‖wave S id k‖ := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := K) (by intro; positivity))
    apply sum_le_sum
    intro k h
    rw [term,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk k h) (by positivity)
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow,mul_assoc,← binary_energy hN,← target_energy hs]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2)) := by
  have h1 := upper_full hN hs hbad
  rw [← sum_add_sum_compl J, Complex.add_re] at h1
  have h2 := Complex.abs_re_le_norm (∑ k ∈ Jᶜ, term t S k)
  have h3 : (N:ℝ)*#S*H ≤ ‖∑ k ∈ Jᶜ, term t S k‖ := by
    linarith [neg_le_abs (∑ k ∈ Jᶜ, term t S k).re]
  have h4 := (pow_le_pow_left₀ (by positivity) h3 2).trans (minor_estimate hN hs Jᶜ hd hsmall)
  rcases eq_empty_or_nonempty S with rfl | hn
  · simp; positivity
  · have := NeZero.pos N
    have := card_pos.mpr hn
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2*#S)
    nlinarith only [h4]




lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v := by
  induction v with
  | zero => simp [phase,AddChar.map_zero_eq_one]
  | succ v ih => rw [mul_add,mul_one,phase_add,ih,pow_succ]

lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1 :=
  Circle.norm_coe _

lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hw]

lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖ := by
  have h₁ (i : ℕ) : 2*‖(∑ j ∈ range i, w^j) - (i:ℂ)‖ ≤ i*(i:ℝ)*‖w-1‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, Nat.cast_succ, Nat.cast_succ,
        show (∑ j ∈ range i, w^j) + w^i - (↑i+1) =
          ((∑ j ∈ range i, w^j) - (i:ℂ)) + (w^i-1) by ring]
      nlinarith only [ih, norm_add_le ((∑ j ∈ range i,w^j)-(i:ℂ)) (w^i-1),
        telescoping hw i, norm_nonneg (w-1)]
  have h₂ := norm_sub_norm_le (n:ℂ) (∑ j ∈ range n, w^j)
  rw [Complex.norm_natCast,norm_sub_rev] at h₂
  have h₃ : (n:ℝ) ≤ 2*‖∑ j ∈ range n, w^j‖ := by
    nlinarith only [h₁ n, h₂, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [← geom_sum_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε := by
  calc
    _ = ‖phase k b * (phase k c - 1)‖ := by rw [norm_mul,phase_norm,one_mul]
    _ = ‖(phase k a-1)-(phase k b-1)‖ := by rw [he,phase_add]; ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v := by
  by_contra! h
  have hcard : #(range H ×ˢ A) ≤ #(range (2*t)) := by
    refine card_le_card_of_injOn (fun p => p.2 + p.1*v) ?_ ?_
    · rintro ⟨i,a⟩ hi
      obtain ⟨hi',ha⟩ := mem_product.mp hi
      exact mem_range.mpr (show a + i*v < 2*t by
        have := mem_range.mp (hA ha)
        have : i*v ≤ H*v := Nat.mul_le_mul_right v (mem_range.mp hi').le
        omega)
    · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
      obtain ⟨hi',ha⟩ := mem_product.mp hi
      obtain ⟨hj',hb⟩ := mem_product.mp hj
      rw [mem_range] at hi' hj'
      dsimp only at hi' hj' ha hb he
      rcases lt_trichotomy i j with hlt|rfl|hgt
      · have := Nat.mul_le_mul_right v hlt.le
        exact False.elim (h a ha b hb (j-i) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (by rw [Nat.sub_mul];omega))
      · exact Prod.ext rfl (Nat.add_right_cancel he)
      · have := Nat.mul_le_mul_right v hgt.le
        exact False.elim (h b hb a ha (i-j) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (by rw [Nat.sub_mul];omega))
  rw [card_product,card_range,card_range] at hcard
  omega


lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε := by
  obtain ⟨a,ha,b,hb,q,hq,he⟩ := shifts_intersect hA hsize (show H*1 ≤ t by simpa)
  rw [mul_one] at he
  have hr := close_sub k a b q (hclose a ha) (hclose b hb) he
  refine ⟨q,hq,?_⟩
  let r := ‖phase k q-1‖
  rcases (norm_nonneg (phase k q-1)).eq_or_lt with h|h
  · rw [← h, mul_zero]; positivity
  change 0 < r at h
  change r ≤ _ at hr
  change (t:ℝ)*r ≤ _
  obtain ⟨j,hj,hj'⟩ : ∃ j : ℕ, 4*ε < j*r ∧ j*r ≤ 6*ε := by
    have hex : ∃ i : ℕ, 4*ε < i*r := by
      obtain ⟨i,hi⟩ := exists_nat_gt (4*ε/r)
      exact ⟨i,(div_lt_iff₀ h).mp hi⟩
    refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
    have hpos : 0 < Nat.find hex := by
      have h1 := Nat.find_spec hex
      by_contra! h2
      rw [show Nat.find hex = 0 by omega,Nat.cast_zero,zero_mul] at h1
      linarith
    have h3 := Nat.find_min hex (show Nat.find hex-1 < Nat.find hex by omega)
    rw [Nat.cast_sub hpos,Nat.cast_one] at h3
    linarith
  have hbig : t < H*(q*j) := by
    by_contra! hsmall
    obtain ⟨u,hu,v,hv,l,hl,hv'⟩ := shifts_intersect hA hsize hsmall
    have hc := close_sub k u v _ (hclose u hu) (hclose v hv) hv'
    rw [show l*(q*j) = q*(l*j) by ring,phase_mul] at hc
    have hl₁ : (1:ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp hl).1
    have hl₂ : (l:ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hl).2
    have h₁ : ((↑(l*j : ℕ)):ℝ)*r ≤ 1 := by
      rw [Nat.cast_mul,mul_assoc]
      nlinarith only [hs,mul_le_mul hl₂ hj' (by positivity) (by positivity),
        show 0 ≤ (H:ℝ)*ε by positivity]
    have hlow := phase_separation (phase_norm k q) h₁
    rw [Nat.cast_mul,mul_assoc] at hlow
    change (l:ℝ)*(j*r) ≤ _ at hlow
    nlinarith only [hlow,hc,hj,le_mul_of_one_le_left (by positivity : 0 ≤ (j:ℝ)*r) hl₁]
  have hq' : q ≤ H := (mem_Icc.mp hq).2
  have hbound : (t:ℝ) ≤ H*(H*(j:ℝ)) := by
    exact_mod_cast hbig.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq'))
  nlinarith only [mul_le_mul_of_nonneg_right hbound h.le,
    mul_le_mul_of_nonneg_left hj' (sq_nonneg (H:ℝ))]


noncomputable def mass (k : ZMod N) (t : ℕ) (ε : ℝ) (c : ℕ) : ℕ → ℕ
  | 0 => if ‖phase k c-1‖ ≤ ε then 1 else 0
  | r+1 => ∑ a ∈ range t, mass k t ε (c*a) r

lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a) := by
  unfold phase
  rw [Nat.cast_mul]; congr 1; ring

lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r := by
  induction r generalizing c with
  | zero =>
    let A := (range t).filter fun a => ‖phase k (c*a)-1‖ ≤ ε
    have hA : A ⊆ range t := filter_subset _ _
    have hcard : mass k t ε c 1 = #A := by simp only [mass,A,card_filter]
    rw [hcard, pow_one]
    by_cases h : H*#A ≤ 2*t
    · omega
    obtain ⟨q,hq,hq'⟩ := inverse ((c : ZMod N)*k) hHt hε hs hA
      (fun a ha => by rw [phase_scale]; exact (mem_filter.mp ha).2) (lt_of_not_ge h)
    rw [phase_scale,mul_comm] at hq'
    have hq'' := (le_div_iff₀ (by positivity : (0:ℝ) < t)).mpr hq'
    have hone : 1 ≤ ∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) 0 := by
      apply le_trans _ (single_le_sum (f := fun q => mass k t (6*H^2*ε/t) (c*q) 0)
        (fun _ _ => Nat.zero_le _) hq)
      rw [mass,if_pos hq'']
    have hh : #A ≤ t := (card_le_card hA).trans_eq (card_range _)
    exact le_trans (Nat.mul_le_mul_left _ hh)
      (le_trans (Nat.le_mul_of_pos_right _ hone) (Nat.le_add_left _ _))
  | succ r ih =>
    rw [mass,mul_sum]
    apply le_trans (sum_le_sum fun a (_ : a ∈ range t) => ih (c*a))
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,sum_comm]
    rw [show t*(2*t^(r+1)) = 2*t^(r+1+1) by ring]
    apply le_of_eq
    congr 2
    apply sum_congr rfl
    intro q _
    rw [mass]
    exact sum_congr rfl fun a _ => by rw [show c*a*q = c*q*a by ring]

lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r := by
  let f := fun q => mass k t (6*H^2*ε/t) (c*q) r
  have h := hbig.trans_le (mass_step k c ht hHt hε hs r)
  by_contra! hh
  have hle : H^2 * (∑ q ∈ Icc 1 H, f q) ≤ H*(2*r*t^r) := by
    rw [mul_sum]
    apply le_trans (sum_le_sum hh)
    simp
  have hp : 0 < H := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (by omega) hbig)
  have h' : H*(∑ q ∈ Icc 1 H, f q) ≤ 2*r*t^r := by
    rw [sq, mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_left hle hp
  change 2*(r+1)*t^(r+1) < 2*t^(r+1)+H*t*(∑ q ∈ Icc 1 H, f q) at h
  rw [pow_succ] at h
  nlinarith only [h,Nat.mul_le_mul_left t h']


def Near (k : ZMod N) (t H : ℕ) : Prop :=
  ∃ q ∈ Icc 1 (24*H^7), (t:ℝ)^4*‖phase k q - 1‖ ≤ 216*(H:ℝ)^15

lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3 := by
  have hH2 : H ≤ H^2 := Nat.le_self_pow (by decide) H
  have hH4 : H^2 ≤ H^4 := Nat.pow_le_pow_right hH (by decide)
  have ht' : 0 < t := by omega
  have h0 : 0 < (t:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h4 : 64*(H:ℝ)^4 ≤ t := by exact_mod_cast ht
  have hs1 : 12*(H:ℝ)*(H/t) ≤ 1 := by
    field_simp
    nlinarith [show (H:ℝ)^2 ≤ (H:ℝ)^4 by exact_mod_cast hH4]
  let ε := (H:ℝ)/t
  let η := 6*(H:ℝ)^2*ε/t
  let θ := 6*(↑(H^2:ℕ):ℝ)^2*η/t
  have hs2 : 12*(↑(H^2:ℕ):ℝ)*η ≤ 1 := by
    unfold η ε
    push_cast
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) h4 2,
      pow_le_pow_right₀ h1 (by decide : 5 ≤ 8),show 0 ≤ (H:ℝ)^5 by positivity]
  have hs3 : 12*(↑(H^4:ℕ):ℝ)*θ ≤ 1 := by
    unfold θ η ε
    push_cast
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) h4 3,
      pow_le_pow_right₀ h1 (by decide : 11 ≤ 12),show 0 ≤ (H:ℝ)^11 by positivity]
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := many_step k (r := 2) (c := 24) ht' (by omega : H ≤ t)
    (by positivity) hs1 hn
  obtain ⟨u,hu,hu'⟩ := many_step k (r := 1) (c := 24*q) ht' (by omega : H^2 ≤ t)
    (by unfold η ε; positivity) hs2 hq'
  rw [← pow_mul, show 2*2 = 4 by decide] at hu'
  obtain ⟨v,hv,hv'⟩ := many_step k (r := 0) (c := 24*q*u) ht' (by omega : H^4 ≤ t)
    (by unfold θ η ε; positivity) hs3 hu'
  rw [mass] at hv'
  split at hv'
  next hvv =>
    apply h
    refine ⟨24*q*u*v,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · have := (mem_Icc.mp hq).1
      have := (mem_Icc.mp hu).1
      have := (mem_Icc.mp hv).1
      change 0 < 24*q*u*v
      positivity
    · calc
        _ ≤ 24*H*H^2*H^4 := Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (mem_Icc.mp hq).2) (mem_Icc.mp hu).2) (mem_Icc.mp hv).2
        _ = _ := by ring
    · unfold θ η ε at hvv
      push_cast at hvv
      field_simp at hvv
      linarith only [hvv]
  next => simp at hv'



noncomputable def diff (f : ℕ → ℂ) (h x : ℕ) := f (x+h) * conj (f x)
noncomputable def upper (f : ℕ → ℂ) (m : ℕ) :=
  ∑ h ∈ range m, ∑ x ∈ range (m-h), diff f h x
noncomputable def size (f : ℕ → ℂ) (m : ℕ) := ‖∑ x ∈ range m, f x‖

lemma upper_succ (f : ℕ → ℂ) (m : ℕ) :
    upper f (m+1) = upper f m + f m * conj (∑ x ∈ range (m+1), f x) := by
  have he : ∀ h ∈ range (m+1),
      ∑ x ∈ range (m+1-h), diff f h x =
      (∑ x ∈ range (m-h), diff f h x) + f m * conj (f (m-h)) := by
    intro h hh
    have hl : h ≤ m := Nat.le_of_lt_succ (mem_range.mp hh)
    rw [show m+1-h=m-h+1 by omega,sum_range_succ,diff,Nat.sub_add_cancel hl]
  unfold upper
  rw [sum_congr rfl he, sum_add_distrib,sum_range_succ (fun h => ∑ x ∈ range (m-h), diff f h x),
    Nat.sub_self,range_zero,sum_empty,add_zero,← mul_sum,← map_sum]
  rw [show (∑ h ∈ range (m+1), f (m-h)) = ∑ h ∈ range (m+1), f h from
    (by simpa using sum_range_reflect f (m+1))]

lemma upper_bound (f : ℕ → ℂ) (m : ℕ) : (size f m)^2 ≤ 2*(upper f m).re := by
  unfold size
  rw [Complex.sq_norm]
  induction m with
  | zero => simp [upper]
  | succ m ih =>
    rw [upper_succ,sum_range_succ,add_comm _ (f m),Complex.normSq_add,
      Complex.add_re,map_add,mul_add (f m),Complex.mul_conj,Complex.add_re,Complex.ofReal_re]
    linarith [Complex.normSq_nonneg (f m)]

lemma differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
    (size f m)^2 ≤ 2 * ∑ a ∈ range t, size (diff f a) (m-a) := by
  apply (upper_bound f m).trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold upper
  rw [Complex.re_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => norm_nonneg _))
  exact sum_le_sum fun _ _ => Complex.re_le_norm _

lemma cauchy_range (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range t, f i)^2 ≤ t*∑ i ∈ range t, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range t) (fun _ => 1) f

lemma diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
    (size f m)^4 ≤ 8*t*∑ a ∈ range t, ∑ b ∈ range t,
       size (diff (diff f a) b) (m-a-b) := by
  let g (a : ℕ) := size (diff f a) (m-a)
  let B (a : ℕ) := ∑ b ∈ range t, size (diff (diff f a) b) (m-a-b)
  calc
    _ = (size f m ^ 2)^2 := by ring
    _ ≤ (2 * ∑ a ∈ range t,g a)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (differencing f h) 2
    _ ≤ 4 * (t*∑ a ∈ range t, g a^2) := by nlinarith only [cauchy_range t g]
    _ ≤ 4 * (t*∑ a ∈ range t, 2*B a) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        differencing (diff f a) (show m-a ≤ t by omega)) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_sum]; unfold B;ring

lemma diff8 (f : ℕ → ℂ) (t : ℕ) :
    (size f t)^8 ≤ 128*(t:ℝ)^4*∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c) := by
  let g (a : ℕ) := size (diff f a) (t-a)
  let B (a : ℕ) := ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c)
  have h : size f t ^ 4 ≤ 4*t*(∑ a ∈ range t, g a ^ 2) := by
    have hh : size f t ^ 2 ≤ 2*∑ a ∈ range t, g a := differencing f le_rfl
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,cauchy_range t g]
  calc
    _ = (size f t ^ 4)^2 := by ring
    _ ≤ (4*t*∑ a ∈ range t, g a ^ 2)^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ ≤ (4*t)^2*(t*∑ a ∈ range t,g a ^ 4) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (cauchy_range t (fun a => g a ^ 2)).trans
      apply le_of_eq
      congr 1
      apply sum_congr rfl; intro i _; ring
    _ ≤ (4*t)^2*(t*∑ a ∈ range t, 8*t*B a) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        diff4 (diff f a) (show t-a ≤ t by omega)) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_sum]; unfold B; ring


noncomputable def monomial (k : ZMod N) (t i : ℕ) := phase k ((t+i)^4)
noncomputable def third (k : ZMod N) (t a b c : ℕ) :=
  diff (diff (diff (monomial k t) a) b) c

lemma quartic_size (k : ZMod N) (t : ℕ) :
    ‖quartic t k‖ = size (monomial k t) t := by
  rw [quartic,wave,xs,sum_Ico_eq_sum_range,show 2*t-t=t by omega]
  rfl

set_option maxHeartbeats 1000000 in
lemma third_formula (k : ZMod N) (t a b c x : ℕ) :
    third k t a b c x = third k t a b c 0 * phase k (24*a*b*c)^x := by
  rw [← phase_mul]
  simp only [third,diff,monomial,phase,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

lemma third_norm (k : ZMod N) (t a b c x : ℕ) :
    ‖third k t a b c x‖ = 1 := by
  simp only [third,diff,monomial,norm_mul,Complex.norm_conj,phase_norm,mul_one]

lemma linear_sum (k : ZMod N) (t a b c m : ℕ) :
    size (third k t a b c) m * ‖phase k (24*a*b*c)-1‖ ≤ 2 := by
  unfold size
  rw [sum_congr rfl (fun x _ => third_formula k t a b c x)]
  rw [← mul_sum,norm_mul,third_norm,one_mul,← norm_mul,geom_sum_mul]
  simpa [norm_pow,phase_norm,one_add_one_eq_two] using norm_sub_le (phase k (24*a*b*c)^m) 1


lemma linear_pointwise (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
    H * size (third k t a b c) (t-a-b-c) ≤
      2*t+(H:ℝ)*t*mass k t (H/t) (24*a*b*c) 0 := by
  rw [mass]
  split
  next =>
    have he : size (third k t a b c) (t-a-b-c) ≤ t := by
      apply (norm_sum_le _ _).trans
      simp only [third_norm, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (show t-a-b-c ≤ t by omega)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H : (0:ℝ) ≤ H),
        (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  next h =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < t)).mp (lt_of_not_ge h)
    have hs : 0 ≤ size (third k t a b c) (t-a-b-c) := norm_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right h'.le hs,
      mul_le_mul_of_nonneg_right (linear_sum k t a b c (t-a-b-c))
        (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma linear_total (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    H * (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (third k t a b c) (t-a-b-c)) ≤ 8*(t:ℝ)^4 := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  simp_rw [mul_sum]
  apply le_trans (sum_le_sum fun a (_ : a ∈ range t) => sum_le_sum fun b (_ : b ∈ range t) =>
    sum_le_sum fun c (_ : c ∈ range t) => linear_pointwise k ht' a b c H)
  have hc : (H:ℝ)*↑(mass k t (H/t) 24 3) ≤ 6*(t:ℝ)^3 := by
    exact_mod_cast inverse_three k hH ht hn
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [show (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
      (mass k t (H/t) (24*a*b*c) 0:ℝ)) = ↑(mass k t (H/t) 24 3) by
    rw [mass]; simp only [mass,Nat.cast_sum]]
  nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

theorem weyl_bound (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    (H:ℝ)*‖quartic t k‖^8 ≤ 1024*(t:ℝ)^8 := by
  rw [quartic_size]
  have h := mul_le_mul_of_nonneg_left (diff8 (monomial k t) t)
    (Nat.cast_nonneg H : (0:ℝ) ≤ H)
  have h' := mul_le_mul_of_nonneg_left (linear_total k hH ht hn)
    (by positivity : (0:ℝ) ≤ 128*(t:ℝ)^4)
  unfold third at h'
  nlinarith only [h,h']



noncomputable def arcs (N t H : ℕ) [NeZero N] : Finset (ZMod N) := by
  classical
  exact univ.filter (fun k => Near k t H)

lemma arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t) (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
      ∀ k ∈ (arcs N t H)ᶜ, ‖quartic t k‖ ≤ δ := by
  classical
  rcases eq_empty_or_nonempty (arcs N t H)ᶜ with he|he
  · refine ⟨0, le_rfl, ?_,?_⟩
    · simp
    · simp [he]
  obtain ⟨k,hk,hmax⟩ := exists_max_image _ (fun k => ‖quartic t k‖) he
  have h : ¬Near k t H := by simpa [arcs] using hk
  exact ⟨_,norm_nonneg _,weyl_bound k hH ht h,hmax⟩

noncomputable def major (N : ℕ) [NeZero N] (t H n : ℕ) : ℝ :=
  (∑ k ∈ arcs N t H, quartic t k * binary t k * conj (phase k n)).re

lemma major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
    ∑ n ∈ S, major N t H n = (∑ k ∈ arcs N t H, term t S k).re := by
  simp only [major,term,wave,map_sum,mul_sum,Complex.re_sum,id_eq]
  exact sum_comm

lemma energy_log (t : ℕ) :
    (#(E (t^2)):ℝ) ≤ (t:ℝ)^4 * (17+16*Real.log (2*t^2)) := by
  have h := all_card (2*t^2)
  have h' := harmonic_le_one_add_log (2*t^2)
  have h'' := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hn := Nat.cast_le (α := ℝ) |>.mpr (collision_card (t^2))
  push_cast at hn h''
  linarith only [hn,h'']

theorem arc_bound {t H : ℕ} (hN : 18*t^4 < N) (hH : 0 < H) (ht : 64*H^4 ≤ t)
    {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hmain : ∀ n ∈ S, (N:ℝ)*(1+B) ≤ major N t H n) :
    H*((#S:ℝ)*B^2)^4 ≤ 1024*(t:ℝ)^24*(17+16*Real.log (2*t^2))^4 := by
  obtain ⟨δ,hd,hd',hsmall⟩ := arcs_max hH ht N
  have htot : (N:ℝ)*#S*(1+B) ≤ (∑ k ∈ arcs N t H, term t S k).re := by
    rw [← major_sum]
    have h := sum_le_sum hmain
    rw [sum_const,nsmul_eq_mul] at h
    convert! h using 1
    ring
  have he := few_exceptions hN hs hbad (arcs N t H) hd hB hsmall htot
  calc
    _ ≤ (H:ℝ)*(δ^2 * #(E (t^2)))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (by positivity)
    _ = ((H:ℝ)*δ^8)*(#(E (t^2)):ℝ)^4 := by ring
    _ ≤ (1024*(t:ℝ)^8)*((t:ℝ)^4 * (17+16*Real.log (2*t^2)))^4 :=
      mul_le_mul hd' (pow_le_pow_left₀ (by positivity) (energy_log t) 4)
        (by positivity) (by positivity)
    _ = _ := by ring


end Frequencies
