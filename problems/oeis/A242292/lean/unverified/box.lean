import realPair
namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w N D S T M Z b I J K O : ℕ}

abbrev Box (I J K : ℕ) := Fin I × Fin J × Fin K

def first (v N : ℕ) (i : Box I J K) := i.1.val*v+i.2.1.val*N
def second (v w O : ℕ) (i : Box I J K) := (O+i.2.2.val)*v-i.2.1.val*w
def yCoord (p q O : ℕ) (i : Box I J K) := val p q i.1.val i.2.1.val (O+i.2.2.val)

theorem y_inj (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  intro i j he
  obtain ⟨h1,h2,h3⟩ := val_inj hp hq hp2 hq2 hpq he
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem zpos (ho : J*w ≤ O*v) (i : Box I J K) : i.2.1.val*w ≤ (O+i.2.2.val)*v :=
  (Nat.mul_le_mul_right _ i.2.1.isLt.le).trans (ho.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

def points (v N w O I J K : ℕ) := (univ : Finset (Box I J K)).image
  (point (first v N) (second v w O))

def diff (I J K v N w : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-I)*v+(u.2.1-J:ℚ)*N, ((u.2.2:ℚ)-K)*v-(u.2.1-J:ℚ)*w)

theorem few (ho : J*w ≤ O*v) :
    ((points v N w O I J K).offDiag.image delta).card ≤ 8*(I*(J*K)) := by
  let F := range (2*I) ×ˢ range (2*J) ×ˢ range (2*K)
  have hs : ((points v N w O I J K).offDiag.image delta) ⊆ F.image (diff I J K v N w) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+I-i.1.val,j.2.1.val+J-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,second,Nat.cast_sub (zpos ho i),Nat.cast_sub (zpos ho j),
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+I),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+J),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)

theorem sum_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i j : Box I J K) (s : Fin S) :
    Good D (yCoord p q O i*yCoord p q O j) s.val
      (s.val*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
        rate (slope v 2) (slope v q) (first v N) (second v w O) j)) := by
  have h1 := zpos ho i
  have h2 := zpos ho j
  have hj := (Nat.mul_le_mul (show i.2.1.val+j.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : (i.2.1.val+j.2.1.val)*w ≤ (O+i.2.2.val+(O+j.2.2.val))*v := by
    rw [add_mul,add_mul]; exact Nat.add_le_add h1 h2
  unfold yCoord
  rw [val_mul]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg (i.1.val+j.1.val))
  congr 1
  unfold rate first second
  rw [Nat.cast_sub hk,Nat.cast_sub h1,Nat.cast_sub h2]
  push_cast; ring

theorem shift_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : Box I J K) (j s : Fin S) :
    Good D (q^j.val*yCoord p q O i) s.val
      (s.val*slope v 2*first v N i + s.val*slope v q*↑(second v w O i+j.val*v)) := by
  have hj := (Nat.mul_le_mul (show i.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : i.2.1.val*w ≤ (O+i.2.2.val+j.val)*v :=
    (zpos ho i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have he : q^j.val*yCoord p q O i =
      val p q i.1.val i.2.1.val (O+i.2.2.val+j.val) := by
    unfold yCoord val
    rw [pow_add]; ring
  rw [he]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg i.1.val)
  congr 1
  unfold first second
  rw [Nat.cast_sub hk,Nat.cast_add _ (j.val*v),Nat.cast_sub (zpos ho i)]
  push_cast; ring

theorem xcap (hm : I*v+J*N ≤ M) (i : Box I J K) : first v N i ≤ M :=
  (Nat.add_le_add (Nat.mul_le_mul_right _ i.1.isLt.le)
    (Nat.mul_le_mul_right _ i.2.1.isLt.le)).trans hm

theorem zcap (hz : (O+K+S)*v ≤ Z) (i : Box I J K) {j : ℕ} (hj : j ≤ S) :
    second v w O i + j*v ≤ Z := by
  apply (Nat.add_le_add_right (Nat.sub_le _ _) _).trans
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ (by omega)).trans hz

theorem height_two (hv : 0 < v) (hq : 0 < q) (hb : q ≤ 2^b)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z)
    (hd : 2*S*(M+b*Z) ≤ v*D) (i : Box I J K) {s : ℕ} (hs : s ≤ S) :
    exp ((s:ℝ)*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
      rate (slope v 2) (slope v q) (first v N) (second v w O) i)) ≤ (2:ℝ)^D := by
  rw [← two_mul,← mul_assoc, mul_comm (s:ℝ),show 2*(s:ℝ) = ↑(2*s) by push_cast; rfl]
  have h := zcap (w := w) hz i (Nat.zero_le _)
  rw [zero_mul,add_zero] at h
  exact height_bound hv hq hb ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs)
    (Nat.add_le_add (xcap hm i) (Nat.mul_le_mul_left b h))).trans hd)

theorem box_card (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos hq.pos hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv hq.pos hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos hq.pos) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_contra (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_card hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := hq.pos
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq.one_lt).injective h)) ?_ ?_
    (fun i s => height_two hv hq' hb hm hz hd i s.isLt.le)
    (sum_good hp' hq' hv ho hJ hg) (shift_good hp' hq' hv ho hJ hg) ?_ ?_
  · intro i
    simpa using zcap (w := w) hz i (Nat.zero_le _)
  · intro s
    have he : s.val*M ≤ v*D := (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (Nat.le_add_right M (b*Z))).trans hd
    simpa [slope,scale] using exp_bound hv he
  · intro s
    have he : s.val*(0+b*Z) ≤ v*D :=
      (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (by omega : 0+b*Z ≤ M+b*Z)).trans hd
    simpa [mul_assoc] using height_bound hv hq' hb he
  · change ((points v N w O I J K).offDiag.image delta).card ≤ 8*(points v N w O I J K).card
    rw [hc]; exact few ho
  · exact hbig.trans_eq hc.symm

#print axioms box_contra
end
end PrimeCollision.PairGrid
