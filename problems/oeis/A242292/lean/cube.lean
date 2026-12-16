import rational
namespace PrimeCollision.RationalGrid
open Finset Plane Real RealGrid PairGrid
noncomputable section
variable {p q d e v N L K S T D M Z : ℕ}
def cubePoints (v N K : ℕ) := (univ : Finset (Cube K)).image
  (point (first v N) (z v))

def diff (K v N : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-K)*v+(u.2.1-K:ℚ)*N, ((u.2.2:ℚ)-K)*v+(u.2.1-K:ℚ))

theorem cube_few :
    ((cubePoints v N K).offDiag.image delta).card ≤ 8*(K*(K*K)) := by
  let F := range (2*K) ×ˢ range (2*K) ×ˢ range (2*K)
  have hs : ((cubePoints v N K).offDiag.image delta) ⊆ F.image (diff K v N) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+K-i.1.val,j.2.1.val+K-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,z,
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+K),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+K),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)


theorem cube_card (h : K ≤ v) : (cubePoints v N K).card = K*(K*K) := by
  have hi : Function.Injective (point (first v N) (z v) (U := Cube K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : z v i = z v j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hv := i.2.1.isLt.trans_le h
    have hv' := j.2.1.isLt.trans_le h
    have h3 := congrArg (· % v) h2
    simp [z,Nat.add_mod,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hv'] at h3
    unfold first at h1
    unfold z at h2
    rw [h3] at h1 h2
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h1)))
      (Prod.ext (Fin.ext h3) (Fin.ext
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h2))))
  simp [cubePoints,card_image_of_injective _ hi,Cube,Box]

theorem cube_bounds (h : Near p d e v N L) (hs : S ≤ K) (a : Cube K) {j : ℕ} (hj : j ≤ S) :
    first v N a ≤ 2*K*L*v ∧ z v a + j*v ≤ 4*K*v := by
  have hv := h.pos.1
  have hl := h.lo
  constructor
  · apply (xcap (M := K*v+K*N) le_rfl a).trans
    nlinarith only [Nat.mul_le_mul_left K h.coeff,
      Nat.mul_le_mul_right (K*v) (by omega : 1 ≤ L)]
  unfold z
  have h1 := Nat.mul_le_mul_right v a.2.2.isLt.le
  have h2 := Nat.mul_le_mul_right v (hj.trans hs)
  have h3 := a.2.1.isLt.le.trans (Nat.le_mul_of_pos_right K hv)
  nlinarith only [h1,h2,h3,show 0 ≤ K*v by positivity]

theorem height_limits (h : Near p d e v N L)
    (hh : 2*S*(K*L*v+M+L*Z) ≤ v*D) (s : Fin S) :
    exp (s.val*(off K e+off K e)) ≤ (2:ℝ)^D ∧
    exp (s.val*slope v 2*M) ≤ (2:ℝ)^D ∧
    exp (s.val*mu v d e*Z) ≤ (2:ℝ)^D ∧
    ∀ x z : ℕ, x ≤ M → z ≤ Z →
      exp (s.val*(height v d e K x z+height v d e K x z)) ≤ (2:ℝ)^D := by
  have hm := height_limit h.epos h.ord h.pos.1 h.cap
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.isLt.le)).trans hh)
  have hh' : exp ((s.val:ℝ)*(height v d e K M Z+height v d e K M Z)) ≤ (2:ℝ)^D := by
    rw [← two_mul,← mul_assoc,mul_comm (s.val:ℝ)]
    push_cast at hm
    exact hm
  have h1 := off_pos (K := K) h.epos
  have h2 := mul_nonneg (slope_pos (v := v) (by decide : 0 < 2)) (Nat.cast_nonneg M)
  have h3 := mul_nonneg (mu_pos (v := v) h.epos h.ord) (Nat.cast_nonneg Z)
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ hh'
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  intro x z hx hz
  apply le_trans _ hh'
  have hu := height_mono (v := v) (K := K) h.epos h.ord hx hz
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity))

theorem cube_contra (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬q ∣ 2)
    (hs : S ≤ side L) (hJ : 2*side L*S ≤ v)
    (hsz : Sizes S T (prec L) (2*side L*L*v) (4*side L*v))
    (hh : 2*S*(side L*L*v+2*side L*L*v+L*(4*side L*v)) ≤ v*prec L)
    (hbig : 128*(4*(S*T))^2 ≤ side L*(side L*side L)) : False := by
  have hc := cube_card (N := N) (show side L ≤ v by have := h.lower.1; omega)
  have hu (s : Fin S) := height_limits h hh s
  have hx (i : Cube (side L)) := (cube_bounds h hs i (Nat.zero_le _)).1
  have hz (i : Cube (side L)) : z v i ≤ 4*side L*v := by
    simpa using (cube_bounds h hs i (Nat.zero_le _)).2
  have hp := h.pos.2.1
  have hd := h.pos.2.2
  have he := h.epos
  refine offset_contra (U := Cube (side L)) hsz (first v N) (z v) (y p d e)
    (fun i => i.val*v) (fun i => mult d e (side L) i.val) (slope v 2) (mu v d e)
    (off (side L) e) (off_pos he) (slope_pos (by decide)) (mu_pos he h.ord) hx hz
    (fun i j => (cube_bounds h hs i j.isLt.le).2) (y_injective h hq hqp hq2)
    (by intro i; unfold y ordinate mult; positivity) (fun i => mult_pos hd he _ _) ?_
    (fun s => (hu s).1) (fun s => (hu s).2.1) (fun s => (hu s).2.2.1)
    (fun i s => (hu s).2.2.2 _ _ (hx i) (hz i))
    (good_pair h hJ) (good_shift h hJ hs) ?_ (hbig.trans_eq hc.symm)
  · intro i j h'
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · exact ((mult_strict he h.ord hh (j.isLt.le.trans hs)).ne h').elim
    · exact hh
    exact ((mult_strict he h.ord hh (i.isLt.le.trans hs)).ne h'.symm).elim
  exact cube_few.trans_eq (congrArg (8*·) hc.symm)

theorem rational_impossible (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p)
    (hq2 : ¬q ∣ 2) : False := by
  let S := 2^20*L^2
  let K := side L
  let T := 16*K*S
  have hl := h.lo
  have hv := h.pos.1
  have hK : 0 < K := by unfold K side; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hsk : S ≤ K := Nat.mul_le_mul (by decide : 2^20 ≤ 2^128)
    (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 12))
  have hJ : 2*K*S ≤ v := by
    apply le_trans _ h.vbig
    unfold K side S
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 14 ≤ 18),
      show 0 ≤ L^18 by positivity]
  have hd : prec L = 8*L*T := by unfold prec T K side S; ring
  have hsd : S ≤ prec L := by
    rw [hd]
    exact (Nat.le_mul_of_pos_left S (show 0 < 16*K by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hk := h.nbig.trans h.ncap
  have hM : 2*(2*K*L*v) ≤ 2^(8*L) := by
    have hu := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.lt_two_pow_self.le : L ≤ 2^L)) h.vcap
    rw [← pow_add,← pow_add] at hu
    exact le_trans (show 2*(2*K*L*v) ≤ 2^(2+(L+L+L)) by
      rw [pow_add 2 2]
      change K*L*v ≤ _ at hu
      nlinarith only [hu]) (Nat.pow_le_pow_right (by decide) (by omega))
  have hZ : 2*(4*K*v) ≤ 2^(8*L) := by
    apply le_trans _ hM
    nlinarith only [Nat.mul_le_mul_right (K*v) hl]
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd hsd
    (by positivity) (by positivity) hM hZ
  apply cube_contra h hq hqp hq2 hsk hJ hsize
  · rw [hd]
    unfold T K
    nlinarith only [show 0 ≤ S*side L*L*v by positivity]
  · unfold T K S side
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 32 ≤ 36),
      show 0 ≤ L^36 by positivity]

#print axioms rational_impossible
end
end PrimeCollision.RationalGrid
