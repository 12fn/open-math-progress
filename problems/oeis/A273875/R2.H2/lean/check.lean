import Mathlib

namespace OMA.R_oeis_a273875_R2
def H2 : Prop := ∀ m : ℕ, 2 ∣ m → ¬8 ∣ m → ∃ w x y z : ℤ, ∃ c : ℕ,
  0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3

end OMA.R_oeis_a273875_R2

namespace TwiceCube

def Rep (s : ℤ) (n : ℕ) : Prop :=
  ∃ w x y z : ℤ, ∃ c : ℕ, 0 ≤ w ∧ 0 < x ∧
    w^2+x^2+y^2+z^2 = (n:ℤ) ∧ x*y+2*y*z+4*z*x = s*(c:ℤ)^3

lemma zero_sq_mod_three (a : ℤ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg a (by decide : (3:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 3)
  interval_cases a % 3 <;> decide

lemma three_sq {a : ℤ} (h : 3 ∣ a^2) : 3 ∣ a :=
  (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow h

lemma root_unit {w x y z s : ℤ} {m c : ℕ}
    (hm : 3 ∣ m) (h9 : ¬9 ∣ m) (hn : w^2+x^2+y^2+z^2 = (m:ℤ))
    (hc : x*y+2*y*z+4*z*x = s*(c:ℤ)^3) : ¬3 ∣ c := by
  rintro ⟨t,rfl⟩
  push_cast at hc
  have hid : (m:ℤ) + s*(3*(t:ℤ))^3 =
      w^2+(x-y-z)^2+3*(x*(y+2*z)) := by linear_combination -hn - hc
  have hmod : 3 ∣ w^2+(x-y-z)^2 := by
    rw [show w^2+(x-y-z)^2 = (m:ℤ)+3*(9*s*(t:ℤ)^3-x*(y+2*z)) by
      linear_combination -hid]
    omega
  have h1 := zero_sq_mod_three w
  have h2 := zero_sq_mod_three (x-y-z)
  obtain ⟨a,ha⟩ := three_sq (a := w) (by omega)
  obtain ⟨b,hb⟩ := three_sq (a := x-y-z) (by omega)
  have he : x = y + z + 3*b := by omega
  obtain ⟨d,hd⟩ := three_sq (a := y-z) (by
    use 9*s*(t:ℤ)^3 - (b*y+4*b*z+3*y*z+z^2)
    rw [he] at hc
    linear_combination hc)
  have h9' : (9:ℤ) ∣ m := by
    use a^2+b^2+x*(d+z)-3*s*(t:ℤ)^3
    rw [ha,hb] at hid
    linear_combination hid + 3*x*hd
  exact h9 (by exact_mod_cast h9')

lemma sq_parity (v : ℤ) : v^2 % 4 = v % 2 := by
  rcases Int.even_or_odd v with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;> ring_nf <;> omega

lemma halve_iff (n : ℕ) : Rep 2 (4*n) ↔ Rep 4 n := by
  constructor
  · rintro ⟨w,x,y,z,c,hw,hx,hn,hc⟩
    push_cast at hn
    have hxy : 2 ∣ x*y := by
      use (c:ℤ)^3 - y*z - 2*z*x
      linear_combination hc
    have hpar : 2 ∣ x ∨ 2 ∣ y := (show Prime (2:ℤ) by norm_num).dvd_or_dvd hxy
    have hall : 2 ∣ w ∧ 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
      have := sq_parity w
      have := sq_parity x
      have := sq_parity y
      have := sq_parity z
      omega
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨d,rfl⟩,⟨e,rfl⟩⟩ := hall
    have hc2 : 2 ∣ c := by
      apply Nat.prime_two.dvd_of_dvd_pow (n := 3)
      have hc3 : (2:ℤ) ∣ (c:ℤ)^3 := by
        use b*d+2*d*e+4*e*b
        linarith only [hc]
      exact_mod_cast hc3
    obtain ⟨f,rfl⟩ := hc2
    push_cast at hc
    exact ⟨a,b,d,e,f,by omega,by omega,by linarith only [hn],by linarith only [hc]⟩
  · rintro ⟨w,x,y,z,c,hw,hx,hn,hc⟩
    refine ⟨2*w,2*x,2*y,2*z,2*c,by omega,by omega,?_,?_⟩
    · push_cast
      linear_combination 4*hn
    · push_cast
      linear_combination 4*hc

lemma split_iff : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ n : ℕ, Odd n → Rep 2 (2*n) ∧ Rep 4 n := by
  constructor
  · intro h n ho
    obtain ⟨k,rfl⟩ := ho
    exact ⟨h _ (by omega) (by omega), (halve_iff _).mp (h _ (by omega) (by omega))⟩
  · intro h m h2 h8
    change Rep 2 m
    by_cases h4 : 4 ∣ m
    · obtain ⟨n,rfl⟩ := h4
      exact (halve_iff n).mpr (h n (by rw [Nat.odd_iff]; omega)).2
    · obtain ⟨n,rfl⟩ := h2
      exact (h n (by rw [Nat.odd_iff]; omega)).1

lemma small_lattice_vector {n : ℕ} (hn : 0 < n) {D : ℤ} (hd : 0 < D)
    (hr : IsSquare (-(D : ZMod n))) {k l : ℕ} (hk : n < (k+1)*(l+1)) :
    ∃ a b : ℤ, 0 < a^2+D*b^2 ∧ (n:ℤ) ∣ a^2+D*b^2 ∧
      a^2+D*b^2 ≤ (k:ℤ)^2+D*(l:ℤ)^2 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (k+1) × Fin (l+1) → ZMod n :=
    fun p => (p.1.val : ZMod n) + r * p.2.val
  obtain ⟨⟨a,b⟩,⟨u,v⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using hk)
  let x := (a.val:ℤ) - u.val
  let y := (b.val:ℤ) - v.val
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hne
    dsimp [x,y] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  refine ⟨x,y,?_,?_,?_⟩
  · rcases hxy with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (mul_pos hd (sq_pos_of_ne_zero h))
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h : (x : ZMod n) = -r * (y : ZMod n) := by
      dsimp [f] at he
      dsimp [x,y]
      push_cast
      linear_combination he
    push_cast
    rw [h]
    linear_combination -(y:ZMod n)^2 * hr
  · have hx : x^2 ≤ (k:ℤ)^2 := by
      apply sq_le_sq' <;> dsimp [x] <;> omega
    have hy : y^2 ≤ (l:ℤ)^2 := by
      apply sq_le_sq' <;> dsimp [y] <;> omega
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy hd.le)

lemma norm_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-2 : ZMod n)) :
    ∃ a b : ℤ, a^2+2*b^2 = (n:ℤ) := by
  obtain ⟨a,b,hpos,⟨t,ht⟩,hle⟩ := small_lattice_vector hn (D := 2) (by decide)
    (by simpa using hr) (Nat.lt_succ_sqrt n)
  have hs : (n.sqrt:ℤ)^2 ≤ (n:ℤ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have ht1 : 0 < t := pos_of_mul_pos_right (ht ▸ hpos : 0 < (n:ℤ)*t) hn'.le
  have ht3 : t ≤ 3 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith
  interval_cases t
  · exact ⟨a,b,by simpa using ht⟩
  · have := sq_parity a
    obtain ⟨j,hj⟩ : 2 ∣ a := by omega
    rw [hj] at ht
    exact ⟨b,j,by linarith only [ht]⟩
  · exact ⟨n.sqrt,0,by linarith only [ht,hle,hs]⟩

lemma of_signed {s w x y z : ℤ} {n c : ℕ} (hx : x ≠ 0)
    (hn : w^2+x^2+y^2+z^2 = (n:ℤ))
    (hc : x*y+2*y*z+4*z*x = s*(c:ℤ)^3) : Rep s n := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨|w|,-x,-y,-z,c,abs_nonneg _,neg_pos.mpr h,by simpa using hn,by simpa using hc⟩
  · exact ⟨|w|,x,y,z,c,abs_nonneg _,h,by simpa using hn,hc⟩

lemma of_pair {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (he : a^2+b^2 = (n:ℤ)) : Rep s n := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by
      rintro rfl
      simp at he
      omega
    exact of_signed (w:=0) (y:=0) (z:=0) (c:=0) ha (by simpa using he) (by simp)
  · exact of_signed (w:=a) (y:=0) (z:=0) (c:=0) hb (by simpa using he) (by simp)

lemma of_norm_two {s : ℤ} {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 1) {a b : ℤ}
    (he : a^2+2*b^2 = (n:ℤ)) : Rep s n := by
  have := zero_sq_mod_three a
  have := zero_sq_mod_three b
  obtain ⟨j,rfl⟩ := three_sq (a:=b) (by omega)
  by_cases hj : j = 0
  · subst j
    exact of_pair (a:=a) (b:=0) hn (by simpa using he)
  · exact of_signed (w:=a) (y:= -4*j) (z:= -j) (c:=0) hj
      (by linear_combination he) (by push_cast; ring)

lemma of_neg_two_square {s : ℤ} {n : ℕ} (h3 : n % 3 = 1)
    (hr : IsSquare (-2 : ZMod n)) : Rep s n := by
  obtain ⟨a,b,h⟩ := norm_two (by omega) hr
  exact of_norm_two (by omega) h3 h

def Aniso (p : ℕ) : Prop :=
  ∀ a b : ZMod p, a^2+22*b^2 = 0 → a = 0 ∧ b = 0

lemma aniso_dvd {p : ℕ} (hp : Aniso p) {a b : ℤ} (h : (p:ℤ) ∣ a^2+22*b^2) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hp _ _ h).1,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hp _ _ h).2⟩

lemma aniso_absent {p n : ℕ} (hp : Aniso p) (h1 : 1 < p)
    (hr : IsSquare (-22 : ZMod n)) : ¬ p ∣ n := by
  intro h
  have : Nontrivial (ZMod p) := by
    have : Fact (1 < p) := ⟨h1⟩
    infer_instance
  have hh : IsSquare (-22 : ZMod p) := by simpa only [map_neg, map_ofNat] using hr.map (ZMod.castHom h (ZMod p))
  obtain ⟨r,hr'⟩ := hh
  exact one_ne_zero (hp r 1 (by rw [sq,←hr']; ring)).2

lemma aniso_sq_dvd {p : ℕ} (hp : Aniso p) {t a b : ℤ}
    (he : a^2+22*b^2 = t) (h : (p:ℤ) ∣ t) : (p:ℤ)^2 ∣ t := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := aniso_dvd hp (a:=a) (b:=b) (he.symm ▸ h)
  use r^2+22*s^2
  rw [←he,hr,hs]
  ring

lemma rect_bound (n : ℕ) : n < ((4*n).sqrt+1)*((n/4).sqrt+1) := by
  have ha := Nat.lt_succ_sqrt' (4*n)
  have hb := Nat.lt_succ_sqrt' (n/4)
  simp only [Nat.succ_eq_add_one] at ha hb
  have h : n < 4*((n/4).sqrt+1)^2 := by omega
  apply Nat.mul_self_lt_mul_self_iff.mp
  nlinarith only [Nat.mul_lt_mul_of_lt_of_lt ha h]

lemma norm_twenty_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-22 : ZMod n)) :
    ∃ a b : ℤ, a^2+22*b^2 = (n:ℤ) ∨ a^2+22*b^2 = 2*(n:ℤ) := by
  obtain ⟨a,b,hpos,⟨t,ht⟩,hle⟩ := small_lattice_vector hn (D := 22) (by decide)
    (by simpa using hr) (rect_bound n)
  have hs : ((4*n).sqrt:ℤ)^2 ≤ 4*(n:ℤ) := by exact_mod_cast Nat.sqrt_le' (4*n)
  have hl : ((n/4).sqrt:ℤ)^2 ≤ ((n/4:ℕ):ℤ) := by exact_mod_cast Nat.sqrt_le' (n/4)
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have ht1 : 0 < t := pos_of_mul_pos_right (ht ▸ hpos : 0 < (n:ℤ)*t) hn'.le
  have ht10 : t < 10 := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    linarith [show 4*((n/4:ℕ):ℤ) ≤ (n:ℤ) by omega]
  have h3 : Aniso 3 := by unfold Aniso; decide
  have h5 : Aniso 5 := by unfold Aniso; decide
  have h7 : Aniso 7 := by unfold Aniso; decide
  have hn3 := aniso_absent h3 (by decide) hr
  have hn5 := aniso_absent h5 (by decide) hr
  have hn7 := aniso_absent h7 (by decide) hr
  have h3' := aniso_sq_dvd h3 ht
  have h5' := aniso_sq_dvd h5 ht
  have h7' := aniso_sq_dvd h7 ht
  norm_num at h3' h5' h7'
  have h4 (h : 4 ∣ (n:ℤ)*t) : 2 ∣ a ∧ 2 ∣ b := by
    have := sq_parity a
    have := sq_parity b
    omega
  have ht' : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 9 := by
    interval_cases t <;> omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a,b,Or.inl (by simpa using ht)⟩
  · exact ⟨a,b,Or.inr (by linarith only [ht])⟩
  · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h4 (by omega)
    exact ⟨u,v,Or.inl (by linarith only [ht])⟩
  · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h4 (by omega)
    exact ⟨u,v,Or.inr (by linarith only [ht])⟩
  · obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := aniso_dvd h3 (a:=a) (b:=b) (by rw [ht]; norm_num; omega)
    norm_num at ht
    exact ⟨u,v,Or.inl (by linarith only [ht])⟩

lemma sq_sixteen (a : ℤ) :
    a^2%16 = 0 ∨ a^2%16 = 1 ∨ a^2%16 = 4 ∨ a^2%16 = 9 := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg a (by decide : (16:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 16)
  interval_cases a % 16 <;> decide

lemma of_norm_twenty_two {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (he : a^2+22*b^2 = (n:ℤ)) : Rep s n := by
  by_cases hb : b = 0
  · subst b
    exact of_pair (a:=a) (b:=0) hn (by simpa using he)
  · exact of_signed (w:=a) (x:=2*b) (y:= -3*b) (z:=3*b) (c:=0)
      (by omega) (by linear_combination he) (by push_cast; ring)

lemma of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n%8 = 1 ∨ n%8 = 7)
    (hr : IsSquare (-22 : ZMod n)) : Rep s n := by
  obtain ⟨a,b,h⟩ := norm_twenty_two (by omega) hr
  exact of_norm_twenty_two (a:=a) (b:=b) (by omega)
    (h.resolve_right (by have := sq_sixteen a; have := sq_sixteen b; omega))

lemma twice_of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n%8 = 3 ∨ n%8 = 5)
    (hr : IsSquare (-22 : ZMod n)) : Rep s (2*n) := by
  obtain ⟨a,b,h⟩ := norm_twenty_two (by omega) hr
  apply of_norm_twenty_two (a:=a) (b:=b) (by omega)
  push_cast
  exact h.resolve_left (by have := sq_sixteen a; have := sq_sixteen b; omega)

lemma twice_prime {p : ℕ} (hp : Nat.Prime p) (h : p%4 = 1 ∨ p%24 = 11) :
    Rep 2 (2*p) := by
  have : Fact p.Prime := ⟨hp⟩
  have := hp.pos
  rcases h with h|h
  · obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    have he' : (a:ℤ)^2+(b:ℤ)^2 = p := by exact_mod_cast he
    apply of_pair (a:=(a:ℤ)+b) (b:=(a:ℤ)-b) (by omega)
    push_cast
    linear_combination 2*he'
  · obtain ⟨a,b,he⟩ := norm_two hp.pos ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega))
    apply of_norm_two (a:=2*b) (b:=a) (by omega) (by omega)
    push_cast
    linear_combination 2*he

lemma four_prime {p : ℕ} (hp : Nat.Prime p) (h : p%4 = 1 ∨ p%24 = 19) :
    Rep 2 (4*p) := by
  apply (halve_iff p).mpr
  have : Fact p.Prime := ⟨hp⟩
  rcases h with h|h
  · obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    exact of_pair (a:=a) (b:=b) hp.pos (by exact_mod_cast he)
  · exact of_neg_two_square (by omega) ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega))

end TwiceCube

namespace TwiceCube

lemma lift_odd_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a N : ℤ} (ha : (a : ZMod p) ≠ 0) (h : (p:ℤ) ∣ N-a^2)
    (j : ℕ) : ∃ w : ℤ, (p:ℤ)^j ∣ N-w^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2:ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := by
      rw [Nat.dvd_prime Nat.prime_two]
      have := hp.two_le
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  suffices ∀ i : ℕ, ∃ w : ℤ, (w:ZMod p) ≠ 0 ∧ (p:ℤ)^(i+1) ∣ N-w^2 by
    obtain ⟨w,_,hw⟩ := this j
    exact ⟨w, dvd_trans (pow_dvd_pow _ (by omega : j ≤ j+1)) hw⟩
  intro i
  induction i with
  | zero => exact ⟨a,ha,by simpa using h⟩
  | succ i ih =>
    obtain ⟨w,hw,t,ht⟩ := ih
    let u : ℤ := ((t:ZMod p) / (2 * w)).val
    have hu : (p:ℤ) ∣ t-2*w*u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp [u]
      push_cast
      rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ (mul_ne_zero htwo hw), sub_self]
    obtain ⟨v,hv⟩ := hu
    refine ⟨w+(p:ℤ)^(i+1)*u,?_,v-(p:ℤ)^i*u^2,?_⟩
    · push_cast
      simpa [ZMod.natCast_self] using hw
    · simp only [pow_succ] at ht ⊢
      linear_combination ht + (p:ℤ)^i*p*hv

lemma lift_two_sq {N : ℤ} (h : N % 8 = 1)
    (j : ℕ) : ∃ w : ℤ, (2:ℤ)^j ∣ N-w^2 := by
  suffices ∀ i : ℕ, ∃ w : ℤ, w%2 = 1 ∧ (2:ℤ)^(i+3) ∣ N-w^2 by
    obtain ⟨w,_,hw⟩ := this j
    exact ⟨w,dvd_trans (pow_dvd_pow _ (by omega : j ≤ j+3)) hw⟩
  intro i
  induction i with
  | zero => exact ⟨1,by decide,by norm_num; omega⟩
  | succ i ih =>
    obtain ⟨w,hw,t,ht⟩ := ih
    obtain ⟨v,hv⟩ : 2 ∣ 1-w := by omega
    refine ⟨w+2^(i+2)*t,?_,v*t-2^i*t^2,?_⟩
    · rw [pow_succ, mul_assoc, mul_left_comm]
      omega
    · simp only [pow_succ] at ht ⊢
      linear_combination ht + 8*2^i*t*hv

lemma field_norm {p : ℕ} [Fact p.Prime] (d b N : ZMod p)
    (hd : d ≠ 0) (hb : b ≠ 0) :
    ∃ w r v : ZMod p, w ≠ 0 ∧ w^2+(d*r)^2+(b*r^2*v^3)^2 = N := by
  by_cases h : N = 0
  · subst N
    obtain ⟨A,B,hAB⟩ := ZMod.sq_add_sq p (-1)
    by_cases hA : A = 0
    · subst A
      have hB : B ≠ 0 := by
        rintro rfl
        simp at hAB
      refine ⟨d*B,1,0,mul_ne_zero hd hB,?_⟩
      linear_combination d^2*hAB
    by_cases hB : B = 0
    · subst B
      refine ⟨d*A,1,0,mul_ne_zero hd hA,?_⟩
      linear_combination d^2*hAB
    let r := d*B/b
    have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hd hB) hb
    have he : b*r^2 = d*r*B := by
      rw [sq, ← mul_assoc, show b*r = d*B by exact mul_div_cancel₀ _ hb]
      ring
    refine ⟨d*r*A,r,1,mul_ne_zero (mul_ne_zero hd hr) hA,?_⟩
    rw [he]
    linear_combination d^2*r^2*hAB
  · obtain ⟨A,B,hAB⟩ := ZMod.sq_add_sq p N
    by_cases hA : A = 0
    · subst A
      refine ⟨B,0,0,?_,by simpa using hAB⟩
      rintro rfl
      exact h (by simpa using hAB.symm)
    · refine ⟨A,B/d,0,hA,?_⟩
      rw [mul_div_cancel₀ _ hd]
      simpa using hAB

def form (d b e : ℤ) (r v k : ℕ) : ℤ :=
  ((r:ℤ)*(d-2*k))^2 + ((r:ℤ)*(b*r*(v:ℤ)^3+e*(k:ℤ)^2-4*k))^2 + ((r:ℤ)*k)^2

def SolMod (d b e N : ℤ) (q : ℕ) : Prop :=
  ∃ w r v k : ℕ, (w:ℤ)^2 + form d b e r v k ≡ N [ZMOD (q:ℤ)]

lemma odd_prime_sol {d b e N : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : (d : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) (j : ℕ) :
    SolMod d b e N (p^j) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,r,v,ha,he⟩ := field_norm (p:=p) d b N hd hb
  have ht : ((a.val:ℤ) : ZMod p) ≠ 0 := by simpa using ha
  have h : (p:ℤ) ∣ N-form d b e r.val v.val 0 - (a.val:ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination -he
  obtain ⟨w,hw⟩ := lift_odd_sq hp hp2 ht h j
  refine ⟨w.natAbs,r.val,v.val,0,?_⟩
  rw [Int.modEq_iff_dvd,Int.natAbs_sq,Nat.cast_pow,sub_add_eq_sub_sub,sub_right_comm]
  exact hw

lemma two_prime_sol {d b e N : ℤ} {r v k : ℕ}
    (h : (N-form d b e r v k) % 8 = 1) (j : ℕ) :
    SolMod d b e N (2^j) := by
  obtain ⟨w,hw⟩ := lift_two_sq h j
  refine ⟨w.natAbs,r,v,k,?_⟩
  rw [Int.modEq_iff_dvd,Int.natAbs_sq,Nat.cast_pow,Nat.cast_ofNat,
    sub_add_eq_sub_sub,sub_right_comm]
  exact hw

lemma form_congr {d b e : ℤ} {q w r v k W R V K : ℕ}
    (hw : w ≡ W [MOD q]) (hr : r ≡ R [MOD q])
    (hv : v ≡ V [MOD q]) (hk : k ≡ K [MOD q]) :
    (w:ℤ)^2 + form d b e r v k ≡ (W:ℤ)^2 + form d b e R V K [ZMOD (q:ℤ)] := by
  have hw' := Int.natCast_modEq_iff.mpr hw
  have hr' := Int.natCast_modEq_iff.mpr hr
  have hv' := Int.natCast_modEq_iff.mpr hv
  have hk' := Int.natCast_modEq_iff.mpr hk
  exact (hw'.pow 2).add
    ((((hr'.mul ((Int.ModEq.refl d).sub (hk'.mul_left 2))).pow 2).add
      ((hr'.mul ((((hr'.mul_left b).mul (hv'.pow 3)).add
        ((hk'.pow 2).mul_left e)).sub (hk'.mul_left 4))).pow 2)).add ((hr'.mul hk').pow 2))

lemma sol_mul {d b e N : ℤ} {p q : ℕ} (h : p.Coprime q)
    (hp : SolMod d b e N p) (hq : SolMod d b e N q) : SolMod d b e N (p*q) := by
  obtain ⟨w,r,v,k,ha⟩ := hp
  obtain ⟨W,R,V,K,hb⟩ := hq
  obtain ⟨w',hw,hW⟩ := Nat.chineseRemainder h w W
  obtain ⟨r',hr,hR⟩ := Nat.chineseRemainder h r R
  obtain ⟨v',hv,hV⟩ := Nat.chineseRemainder h v V
  obtain ⟨k',hk,hK⟩ := Nat.chineseRemainder h k K
  refine ⟨w',r',v',k',?_⟩
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul (by simpa using h :
    (p:ℤ).natAbs.Coprime (q:ℤ).natAbs)]
  exact ⟨(form_congr hw hr hv hk).trans ha,(form_congr hW hR hV hK).trans hb⟩

lemma sol_all {d b e N : ℤ} (hdb : d*b = 2 ∨ d*b = 4) {r v k : ℕ}
    (h : (N-form d b e r v k) % 8 = 1) (q : ℕ) (hq : 0 < q) : SolMod d b e N q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp =>
    by_cases hp2 : p = 2
    · subst p
      exact two_prime_sol h j
    have : Fact p.Prime := ⟨hp⟩
    have htwo : (2:ZMod p) ≠ 0 := by
      have hn : ¬p ∣ 2 := by
        rw [Nat.dvd_prime Nat.prime_two]
        have := hp.two_le
        omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    have hne : (d:ZMod p) * b ≠ 0 := by
      rw [← Int.cast_mul]
      rcases hdb with hdb|hdb
      · simpa [hdb] using htwo
      · rw [hdb,show (4:ℤ) = 2*2 by decide]
        push_cast
        simpa only [show (2:ZMod p)*2 = 4 by ring] using mul_ne_zero htwo htwo
    exact odd_prime_sol hp hp2 (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) j
  | coprime p q hp hq' hc ih ih' => exact sol_mul hc (ih (by omega)) (ih' (by omega))

def LocalRep (s : ℤ) (n q : ℕ) : Prop :=
  ∃ w x y z : ℤ, ∃ c : ℕ, 0 ≤ w ∧ 0 < x ∧ 0 < c ∧
    w^2+x^2+y^2+z^2 ≡ (n:ℤ) [ZMOD (q:ℤ)] ∧ x*y+2*y*z+4*z*x = s*(c:ℤ)^3

lemma make_local {d b e s : ℤ} {n q : ℕ}
    (hsol : SolMod d b e n q) (hq : 0 < q) (hdb : d*b = s)
    (hde : d*e = 8) (hd : d ≤ 4) : LocalRep s n q := by
  obtain ⟨w,r,v,k,he⟩ := hsol
  let R := r+q
  let V := v+q
  let K := k+4*q
  have hr : R ≡ r [MOD q] := by simp [Nat.ModEq,R]
  have hv : V ≡ v [MOD q] := by simp [Nat.ModEq,V]
  have hk : K ≡ k [MOD q] := by simp [Nat.ModEq,K]
  have h := (form_congr (Nat.ModEq.refl w) hr hv hk).trans he
  let x : ℤ := (R:ℤ)*(d-2*K)
  let y : ℤ := (R:ℤ)*(b*R*(V:ℤ)^3+e*(K:ℤ)^2-4*K)
  let z : ℤ := (R:ℤ)*K
  have hneg : x < 0 := mul_neg_of_pos_of_neg (by dsimp [R]; positivity) (by dsimp [K]; omega)
  refine ⟨w,-x,-y,-z,R*V,by positivity,by omega,by dsimp [R,V]; positivity,?_,?_⟩
  · simp only [neg_sq, add_assoc]
    simpa only [form,add_assoc] using h
  · dsimp [x,y,z]
    linear_combination (R:ℤ)^3*(V:ℤ)^3*hdb + (R:ℤ)^2*(K:ℤ)^2*hde

lemma local_twice {n q : ℕ} (hn : n%4 = 2) (hq : 0 < q) : LocalRep 2 n q := by
  apply make_local (d:=1) (b:=2) (e:=8) _ hq (by decide) (by decide) (by decide)
  rcases (show n%8 = 2 ∨ n%8 = 6 by omega) with h|h
  · exact sol_all (r:=1) (v:=0) (k:=0) (by decide) (by norm_num [form]; omega) q hq
  · exact sol_all (r:=1) (v:=1) (k:=0) (by decide) (by norm_num [form]; omega) q hq

lemma local_four {n q : ℕ} (hn : n%2 = 1) (hq : 0 < q) : LocalRep 4 n q := by
  rcases (show n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 by omega) with h|h|h|h
  · apply make_local (d:=1) (b:=4) (e:=8) _ hq (by decide) (by decide) (by decide)
    exact sol_all (r:=4) (v:=0) (k:=0) (by decide) (by norm_num [form]; omega) q hq
  · apply make_local (d:=1) (b:=4) (e:=8) _ hq (by decide) (by decide) (by decide)
    exact sol_all (r:=1) (v:=0) (k:=1) (by decide) (by norm_num [form]; omega) q hq
  · apply make_local (d:=1) (b:=4) (e:=8) _ hq (by decide) (by decide) (by decide)
    exact sol_all (r:=2) (v:=0) (k:=0) (by decide) (by norm_num [form]; omega) q hq
  · apply make_local (d:=4) (b:=1) (e:=2) _ hq (by decide) (by decide) (by decide)
    exact sol_all (r:=1) (v:=1) (k:=1) (by decide) (by norm_num [form]; omega) q hq

theorem local_solubility (m : ℕ) (hm : 2 ∣ m) (h8 : ¬8 ∣ m) (q : ℕ) (hq : 0 < q) :
    LocalRep 2 m q := by
  by_cases h4 : 4 ∣ m
  · obtain ⟨n,rfl⟩ := h4
    obtain ⟨w,x,y,z,c,hw,hx,hc,he,hf⟩ := local_four (n:=n) (by omega) hq
    refine ⟨2*w,2*x,2*y,2*z,2*c,by omega,by omega,by omega,?_,?_⟩
    · push_cast
      convert he.mul_left 4 using 1
      ring
    · push_cast
      linear_combination 4*hf
  · exact local_twice (by omega) hq

end TwiceCube
namespace TwiceCube
def mask : ℕ → ℕ
  | 0 => 84
  | j+1 => let a := mask j; a ||| (a <<< (8 * 2^j))

lemma mask_hit {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (j : ℕ) (hn : n < 8*2^j) :
    (mask j).testBit n = true := by
  induction j generalizing n with
  | zero =>
    norm_num at hn
    rcases (show n = 2 ∨ n = 4 ∨ n = 6 by omega) with rfl | rfl | rfl <;> decide
  | succ j ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : n < 8 * 2^j
    · exact Or.inl (ih he h8 h)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      rw [pow_succ] at hn
      exact ⟨by omega,ih (by omega) (by omega) (by omega)⟩

def squares : ℕ → ℕ
  | 0 => 0
  | i+1 => (2^(i^2)) ||| squares i

lemma square_hit {n i : ℕ} (h : (squares i).testBit n = true) : ∃ w : ℕ, n=w^2 := by
  induction i with
  | zero => simp [squares] at h
  | succ i ih =>
    rw [squares,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun he => ⟨i,he.symm⟩) ih

def X (a : ℕ) : ℤ := (a % 1024 : ℕ)
def Y (a : ℕ) : ℤ := ((a / 1024 % 2048 : ℕ) : ℤ)-1024
def Z (a : ℕ) : ℤ := ((a / 2097152 % 2048 : ℕ) : ℤ)-1024
def C (a : ℕ) : ℕ := a / 4294967296
def size3 (a : ℕ) : ℤ := X a ^ 2 + Y a ^ 2 + Z a ^ 2

def block (sqrs a : ℕ) : ℕ :=
  if 0 < X a ∧ X a*Y a+2*Y a*Z a+4*Z a*X a = 2*(C a : ℤ)^3
  then sqrs <<< (size3 a).toNat else 0

def cover (sqrs : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => block sqrs a ||| cover sqrs as

lemma cover_hit {i n : ℕ} {L : List ℕ}
    (h : (cover (squares i) L).testBit n = true) : Rep 2 n := by
  induction L with
  | nil => simp [cover] at h
  | cons a as ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · unfold block at h
      split at h
      next he =>
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨w,hw⟩ := square_hit h.2
        refine ⟨w,X a,Y a,Z a,C a,by positivity,he.1,?_,he.2⟩
        have hs : 0 ≤ size3 a := by unfold size3; positivity
        have hsum : w^2 + (size3 a).toNat = n := by omega
        have hsum' : (w:ℤ)^2 + ((size3 a).toNat:ℤ) = n := by exact_mod_cast hsum
        rw [Int.toNat_of_nonneg hs] at hsum'
        simpa only [size3,add_assoc] using hsum'
      next => simp at h
    · exact ih h

lemma certify {i j : ℕ} {L : List ℕ}
    (h : cover (squares i) L &&& mask j = mask j)
    {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (hn : n < 8*2^j) : Rep 2 n := by
  have hb := mask_hit he h8 j hn
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at hb
  exact cover_hit hb.1

def tickets : List ℕ := [
  10744757250,15039727619,10740568065,40809569304,10746855425,2148532229,19324248073,
  53757383686,75257350197,2148532225,49401575509,10748950530,15041819654,75391592457,
  45108696142,15039731713,2148532231,62305342558,36562788367,10727973890,66650655776,
  53623051270,27905630215,6430911490,49462339639,105322192980,2146441222,79512462460,
  10736379910,15039722504,6518936626,6435128458,2154819587,62116540423,101186594835,
  36481083526,10744754181,19343079430,10753142787,15046010887,75230190606,53709206540,
  19160546336,23717652565,15046011910,2135941123,58150823985,36518809607,88339378207,
  6441411588,23633859592,15259871263,75380979807,23644342277,62150078473,2154815500,
  79546035260,27941410822,15069030535,19330511878,2142228483,2148532237,10736375822,
  62013697068,15033443334,126849447030,27937214473,10860011591,10732165122,19334690830,
  122571235435,10748944392,15020836867,92720277561,27905782940,10740566018,2154817542,
  101222163514,148383015051,2146447363,15134020670,10740561930,6441408519,2146440202,
  2148532241,36789161044,19340992513,114109092994,27949795334,27943501833,105315923020,
  10736381957,40878737417,27962310812,126971058247,32232187915,10761532418,122552321182,
  88045973593,23235351572,113998087236,100964325525,148401966162,10736386052,101226342467,
  96656756929,92387122204,23623419909,10727964676,27937228802,49831364675,23646435335,
  23644350465,62097611804,15008454689,10751041543,15052299272,2179979270,27861602329,
  10744750096,92091017249,36065712154,15024968710,31802144817,19330502671,19343073292,
  27832165418,62219217928,2305716299,75336942700,62703743011,49401735175,157038055499,
  2148532226,10742661122,10742659076,2152722436,109210077205,10738475010,2148532234,
  23629671432,15052298249,15039719439,40994063372,19340986372,2144329730,19332608004,
  2148532238,6474949636,23600285697,122451771592,2161108996,19332603910,10755233800,
  19361955842,27941416963,2161106950,2144350220,27951888392,62357828612,23256315927,
  19332597772,19366146052,105366111388,83348076565,2152720396,27930925068,27937204242,
  36537647112,10725869572,23633852431,10734256130,2148532246,79495922700,19334706178,
  27930935302,19334688787,19282251780,15022708745,19340976142,10709096452,19290644482,
  27918360594,113954076746,118565618742,165636230334,10734286860,27956084742,27968661512,
  19324223512,19397538886,53681879242,40788775960,27947689996,10704889864,152598375594,
  10721673221,36529250322,2161098776,19324235788,45131784206,27941400589,27958189058,
  19307411460,2148532258,28006347836,10709188702,109617275944,2144348180,45148559368,
  105391277188,79533376712,2144362502,27867979782,10805561352,27897419884,84111525907,
  135676446727,19374530566,36554391576,36529278980,2211426316,66415601699,10696622321,
  27937219590,105445881904,113914208381,74984474677,15014541317,10759421966,62368155822,
  157174358053,36537628692,19324231694,36554387484,75305617425,118370575456,113458880544,
  2135924742,45110943745,62531736646,23360968787,36491624480,36554422276,19324225556,
  45135964180,10784587786,27867973640,36512481320,96772022362,53700845582,27823761454,
  2286797980,61759983653,70628682820,2186262540,6435137557,36596355076,36529240092,
  27968643094,53751083020,1959742484,28062941260,71243362335,2049773615,10727976961,
  36537622554,53738502160,10654562312,28182544402,105361944704,148353614023,2632931350,
  2135678987,27930912796,2148532270,36629767340,36512501780,36386578451,79587893365,
  92424812559,23644329999,10751033370,10734305286,19324219436,79462217860,14599242788,
  28257909868,19361925152,19366117408,62512865350,36778693702,53725925396,40740206615,
  27763045412,2418932822,144090037464,45041737960,53788803090,105290719370,10709311527,
  127033800883,10740562950,53725900836,62345207834,53709148196,40929073155,105366333452,
  161341443140,53784621068,10709182580,114071423058,75473384450,148617928741,2186256402,
  19340967976,53952307250,15002056837,23602445482,27956066324,27985414168,53782548481,
  66606615626,87674492948,92879747075,182983917700,87806464055,53562032185,45119193118,
  105462681632,96799225986,32666160202,19282226188,2081292320,62307420300,105013682182,
  92401780757,96732223570,27836384294,79453845644,53360918552,40387983367,19303448608,
  135835740187,126751074413,45165289506,10843267111,45150567574,113561665542,36550148320,
  36535547914,62313816080,2362337348,54025719847,58031286453,36642357384,27989541038,
  27874483282,79048811582,6462362632,19424849932,27918344246,79596398612,152650758293,
  131270099114,182726038780,36478857220,45014278150,49233729553,44898930703,10784541796,
  118268003362,114056669332,113885012030,122852151384,49495824529,36461944858,53706996934,
  53709086966,23688281320,204328842440,36504109104,1984927756,113889153104,62456205435,
  36770267240,101459200007,37120622601,27962380291,27997981732,27888828434,88152684684,
  27867844636,79797682194,105316024352,44716435492,100928689418,23581389834,27930903620,
  62305330302,139820412987,88039604400,28408912988,10730100768,53679898660,139675662556,
  178454232212,27956068370,2161096740,53704949806,49514732614,36491657244,53945994306,
  139956650040,19290447898,11145191495,54111629396,100943341819,118269851885,53952159945,
  105359891546,105280231586,131337345076,131362553882,157027549274,75133889618,62378729506,
  79512561700,27981182036,36512591876,105483673618,96369172522,10352410695,195805910212,
  139138490387,79766028460,88240774216,10708961300,36487456804,36579483794,131347846186,
  97078198306,152726117576,182933628030,88018722966,36711488726,19326325770,32286669852,
  2148532282,19198236716,144108950690,27582619714,19274159188,10721632266,62345175090,
  36562758700,53564297243,36833204302,1833805884,75135837372,157115408582,23715507478,
  36537610284,27981201454,27974907958,23625464916,23677830230,36479017042,11011006517,
  88408571936,105567430732,10692444366,2093766692,53652586736,45098246194,14932727825,
  58081601629,36461910044,92812567594,2469239910,131500843078,104908752944,84272859235,
  62313809938,45087765602,2425176196,165686501584,27836527622,36512505874,36533422120,
  53709127736,19290552340,62531813396,53679796360,75223948292,23218600968,104940281876,
  178550560935,79747197060,143964412087,62172938286,2169479198,27939289124,10755219506,
  70930952236,62378776584,2056189976,70918307992,83434027037,96642087156,165563048039,
  208755876014,187010586857,45119207444,2148532286,2186240045,66625464395,53788737611,
  53675630682,83765565577,40784566303,27886654486,157010804818,157218333754,23665306630,
  36462084104,79596435460,79470649415,53801275532,53593565222,36212383812,49395538952,
  27847284892,143928820934,108929100828,28054475011,19349364745,32257345543,53801386000,
  70922567728,19450011662,10918750252,105253017768,11061280862,131228452876,113343594518,
  191362105590,24304866344,27985403938,36447363092,2305767454,36661272644,62231781381,
  92122522636,70880784412,75036948511,23426044990,156989687996,66446997545,53989982312,
  45131741240,71039944748,105410211911,62066208779,53872627760,28115370050,40476064774,
  105674489864,57748038714,54090694716,45337116802,83819960569,10247618610,11044436132,
  23822388448,71008546831,27897462826,27798656042,10566369326,36311013420,114014773375,
  88131928074,62244263944,70450466889,131029137678,23591888901,45110808616,62418539570,
  2148532322,27821768734,36479004772,79246008344,88387581996,96723980307,36931844124,
  75284493510,88027033820,143935110332,53912320222,6462363655,36535535634,27962331193,
  2129722410,88236666900,27937181813,105378709630,27528216598,131144542268,36650733720,
  156929013898,152671827024,156889204892,27847254205,27910035472,10633529372,49586058278,
  10692474996,105622036504,165630050422,45246958746,10780340452,87435464712,105619742876,
  45150634004,23631750178,45119171644,36516741124,36562739282,10824372295,109726193711,
  23507916835,23600434212,83748837505,113882853467,79250161700,70838788246,36608815264,
  27800674358,79218662452,10709366820,105609287812,23638022451,19357758468,2177867797,
  62483595278,19307530276,88194768906,27897247756,2343472190,45161048188,101247293517,
  88058417367,36071989280,28396455952,45622493186,113410672668,139854058506,53834780876,
  105280507931,53727970370,79564959765,27899513946,113977122890,53671460942,88068987980,
  53734219961,53541118006,100901567664,165596637252,62923939874,70981116190,23631755283,
  27893129222,2106540047,2274312222,40777972742,62040993823,105454184552,88379238420,
  96663179332,49663555693,105485562023,101343697005,58115078359,191563432058,2727299096,
  53625495686,105207046291,53809750046,79569132574,27878397970,114065244182,27993737360,
  45060614236,2406356050,71039852678,157107176540,27905962000,165781045310,174383528032,
  62575698053,78912553007,165944554560,44787576916,6359600134,10784563237,79596363815,
  10717560886,27974903870,49577733122,53524510732,88226156579,62452108322,2127652900,
  88110907432,88058466429,62609391642,2504943676,157031743576,45318257782,104887861272,
  131438018590,2134081552,144287345684,122743054480,62324152588,130588386334,96784482562,
  217368907951,66625496108,45089861716,27972796510,45064527882,122558693464,41082119192,
  161358157915,36650729633,174431742046,139969063076,191450167484,156874469591,113901858844,
  208669905109,54224851040,10730119182,27989590058,62361926720,36688623620,62370310208,
  62297032738,75190351915,58043874412,88068962396,6141458455,105286624328,36189405224,
  10688268472,105267870770,182757547190,153049130048,27880273948,144417092764,41438565436,
  23633849364,53700771880,10771980342,62418616324,62147995652,49384863797,36688584730,
  53604157456,10558021667,2148532355,2125598753,40822088848,88391843848,53801263275,
  79034220574,61808166968,139931304124,11132522636,118096065806,153162307673,32154552327,
  88152776754,2312030260,79495708798,53417580550,79269085202,10765684881,75530004481,
  105383108614,131362508848,62273919164,10859968660,79445555284,165567144090,92695046249,
  79256402992,45060194326,131052163336,10503330896,200199514236,62651170958,135619516645,
  2211344684,121966970932,23631762442,40828400674,2286921740,49401576530,62194092040,
  2093899802,10721728616,40811623538,88089903184,114008549454,88081465500,62210785299,
  10696331292,62250987603,152841567306,100922459320,97006760068,105240600661,113884789016,
  105221581058,92544009434,2379016372,27469348942,157358850080,113799027930,118762818566,
  35858096154,15387629729,11124114592,96482285612,2148532273,10801342492,19246534681,
  2198798432,79558565990,88244969542,114014830674,88171724808,105454313496,62512883768,
  36466475114,2240692378,148477435968,114224472143,28308289604,152575313092,79558500598,
  45295132897,217222165730,45119186980,45129703432,23615014941,10801348630,36462066700,
  2010095627,45045699594,53776173116,92493849658,28100747288,62080903172,2148532334,
  105322172515,114021060735,71199309864,40903791754,62326255813,36084588569,122774532215,
  54061310030,139944168460,165516828862,165894208592,53058936856,153088906338,53578776631,
  2098167820,2127519754,32127292424,2119114766,62399702044,70897436724,27889074254,
  92431054875,10717640732,27893320744,131150729327,105546571792,71052460130,96759398546,
  19252715560,71069204608,131102460100,45341315196,113620332552,96987914352,27914152172,
  27855618214,131521839158,131546968136,130544394258,27849395338,114014675197,19579846840,
  10709073930,62355657774,27930904636,49422523454,62340972606,19315851328,10836975656,
  27930900588,75341182016,114065190960,105315952700,2263774298,79495839774,62596843528,
  92130907148,70974882946,122596343944,19282098204,105294868672,70918293712,71325163542,
  105626126420,113863876835,1865223238,169897810037,114065014974,88435708017,127033793722,
  53751078926,36504117285,62315852844,10767792172,58004146205,27836476438,36587905079,
  19324297222,45106596968,36491591720,40784483372,2211364984,79759904804,53675728934,
  66656851094,83991888994,10792911022,122665496719,100704016405,23849712750,139906416662,
  49856594972,105063946252,131060573396,140061435980,88121223398,165739135034,91852019735,
  70912004347,148643131408,182977718356,139167846416,70813671646,62468730066,62609219743,
  200151330931,70822015252,2790191140,62651148452,139646288190,182952678436,27888951299,
  27912075298,2257544216,45035208718,10792935485,105336873032,27903692917,53709099140,
  126950148141,28031473772,75167325242,131257696307,45337180228,139746951307,53486657584,
  23518331950,66564708541,131421173828,40786503893,113868060904,157220438070,27863957702,
  49422490878,62470840502,105600884882,2085894252,53612347432,79797485730,5837350945,
  204532234361,80135335939,174513649684,2085279788,36510715905,19290639364,36596359170,
  53748994057,53725929490,62357755948,40797004840,70993888264,2236555306,23556185110,
  88171626552,79495753800,27939277916,62212968449,53713403912,45018421268,96700817485,
  23872900112,105311731790,88085667970,53688164496,53855813716,19164643384,53738406092,
  36560621769,105341214730,36554336484,91990308923,113574156320,161641153618,88320319678,
  156943499564,148240466206,122927562888,208709861504,79462481950,6443500546,27962382338,
  53767813156,2136006677,36462075914,15052280892,49290363912,88194699308,2177849428,
  79644565552,70926845960,14989276184,96818253840,2119279676,36483186780,62556962844,
  113914249310,113935150208,62263484528,96742647940,49460205705,45062668420,19005356068,
  53707198465,114203572264,113872367720,28014688412,36558526672,113872420942,53675600092,
  23600351457,92831429680,1791842372,105764618267,96222396466,92424567047,14894725189,
  191697624160,139897725160,84356769871,217287129300,71467657300,191764648064,126694464718,
  2177885188,2173681676,19332620289,40828443654,40757057539,36573256730,62324254748,
  49510610957,62324213820,28012652586,53688189000,10759405650,27805006876,6653175829,
  6323870752,105441644620,105483636772,88068923522,105315840148,79489413277,2221840510,
  15069029524,10432219164,2286821486,28081784940,88050149466,139918817396,157006524548,
  62080761906,118559419400,66296035385,92345161811,88093999336,113572102164,113847261292,
  174161303716,10692585540,109562828863,105316101132,131463020666,87624073272,62219569328,
  105290944540,182801629310,182860372052,10916526306,196021827755,28601942050,15027169295,
  19303202824,53728014359,40859842587,2119129100,27962346526,27968633888,36520912900,
  53776195622,19290587152,62330495040,53725962246,23749131310,53482594307,10721587212,
  62106044428,88089862264,79747334174,122634190900,88071073871,70939254934,88194597000,
  105487724648,62282448922,148431262822,114121878534,53654695072,113859752084,105622061068,
  27888777236,88050159701,49816766483,75557169205,2444086366,114165710966,148643020870,
  174308063336,48881412119,157182744612,2074873901,97130557511,45085353988,44533997600,
  44485808140,208726491340,75626272887,57920379127,87993001988,79399416100,23631759373,
  32221713422,27867987971,36573290500,19328434180,2148532261,45177899020,40809563164,
  53782520846,27897315334,19353538600,53704947760,45110853646,27905685508,53700747330,
  75230100542,53547601921,62307450950,27838580756,27779871764,62471010320,10616756252,
  10539208717,88245021732,27905859605,88247170058,88194637914,105454288932,10725752842,
  53901983792,105504565304,61980246022,19449931868,131161233500,131209467970,75490093093,
  144041925782,144039828632,114216175644,2362302566,148324341916,62584127582,165604825260,
  131161095380,88031221968,19730923597,70303820818,139692636236,217379313884,105190293680,
  10767818757,2123350022,36550221832,27895240706,36457906180,49422567443,2066729990,
  36604731402,45186269206,27863767052,10675507216,36512524300,36504107060,62399692834,
  53549686790,19324217428,88110833749,45186222148,88127666212,62307549198,19164733474,
  45085753378,131203123300,27654006820,53650514082]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem exact_small {m : ℕ} (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) (hm : m < 131072) : Rep 2 m := by
  exact certify (i:=363) (j:=14) (L:=tickets) (by decide +kernel) h2 h8 hm

end TwiceCube
namespace TwiceCube
def poly (a b c d e f j t : ℕ) : ℕ :=
  a*j^3+b*j^2+c*j+d*t^2+e*t+f

lemma last_le {P : ℕ → ℕ} {R : ℕ} (h0 : P 0 ≤ R) (h : R < P (R+1)) :
    ∃ k, P k ≤ R ∧ R < P (k+1) := by
  let k := Nat.findGreatest (fun k => P k ≤ R) (R+1)
  have hk : P k ≤ R := Nat.findGreatest_spec (P:=fun k => P k ≤ R) (Nat.zero_le (R+1)) h0
  have hle : k ≤ R+1 := Nat.findGreatest_le _
  have hne : k ≠ R+1 := by intro he; rw [he] at hk; omega
  exact ⟨k,hk,lt_of_not_ge (Nat.findGreatest_is_greatest
    (P:=fun k => P k ≤ R) (Nat.lt_succ_self k) (by omega : k+1 ≤ R+1))⟩

lemma greedy_poly {a b c d e f T R : ℕ} (hT : 0 < T) (hr : R ≤ T^3)
    (ha : 1 ≤ a) (ha' : a ≤ 1024) (hb : b ≤ 1536) (hc : c ≤ 768)
    (hd : 64 ≤ d) (hd' : d ≤ 1024) (he : e ≤ 256) (hf : f ≤ R) :
    ∃ j t, poly a b c d e f j t ≤ R ∧
      R ≤ poly a b c d e f j t + 30000*T ∧ t ≤ 14*T := by
  have low (i : ℕ) : i^3 ≤ poly a b c d e f i 0 := by
    unfold poly
    have := Nat.mul_le_mul_right (i^3) ha
    omega
  obtain ⟨j,hj,hj'⟩ := last_le (P:=fun i => poly a b c d e f i 0) (R:=R)
    (by simpa [poly] using hf) (by
      apply lt_of_lt_of_le _ (low _)
      exact lt_of_lt_of_le (Nat.lt_succ_self R) (Nat.le_self_pow (by decide) _))
  have hjT : j ≤ T := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((low j).trans (hj.trans hr))
  obtain ⟨t,ht,ht'⟩ := last_le (P:=fun i => poly a b c d e f j i) (R:=R) hj (by
    unfold poly
    have := Nat.mul_le_mul_right ((R+1)^2) hd
    have : R+1 ≤ (R+1)^2 := Nat.le_self_pow (by decide) _
    omega)
  have hjdiff : R ≤ poly a b c d e f j 0 + 12544*T^2 := by
    have H : T ≤ T^2 := Nat.le_self_pow (by decide) _
    have Hj := Nat.pow_le_pow_left hjT 2
    dsimp [poly] at hj' ⊢
    linarith only [hj',H,Hj,hjT,hT,hc,
      Nat.mul_le_mul_right (3*j^2+3*j+1) ha',Nat.mul_le_mul_right (2*j+1) hb]
  have htT : t ≤ 14*T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    dsimp [poly] at ht hjdiff
    linarith only [ht,hjdiff,Nat.mul_le_mul_right (t^2) hd,Nat.zero_le (e*t)]
  refine ⟨j,t,ht,?_,htT⟩
  dsimp [poly] at ht' ⊢
  linarith only [ht',he,htT,hT,Nat.mul_le_mul_right (2*t+1) hd']

lemma fill_square {T L a : ℕ} (hT : 0 < T) (h : L ≤ 120003*T^4)
    (ha : a = 1 ∨ a = 2) :
    ∃ i : ℕ, L < (4*i+a)^2 ∧ (4*i+a)^2 ≤ L + 5000*T^2 := by
  have hs := Nat.sqrt_le' L
  have hl : L.sqrt ≤ 400*T^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hs,h,Nat.zero_le (T^4)]
  refine ⟨L.sqrt/4+1,?_,?_⟩
  · apply lt_of_lt_of_le (Nat.lt_succ_sqrt' L)
    exact Nat.pow_le_pow_left (by omega) _
  · apply le_trans (Nat.pow_le_pow_left (show 4*(L.sqrt/4+1)+a ≤ L.sqrt+6 by omega) 2)
    linarith only [hs,hl,show 0 < T^2 by positivity]

lemma near_norm {T m x y z u : ℕ} (hT : 0 < T) (hm : m ≤ T^6)
    (hlo : x+y+z+2 ≤ m.sqrt) (hhi : m.sqrt ≤ x+y+z+2+30000*T)
    (hxz : x+z+2 ≤ 2000*T) (hu : u = 1 ∨ u = 2) :
    ∃ i : ℕ, m < (4*i+u)^2+x^2+y^2+z^2 ∧
      (4*i+u)^2+x^2+y^2+z^2 ≤ m + 5000*T^2 := by
  have hsum : x^2+y^2+z^2 ≤ m := by
    have h := (Nat.pow_le_pow_left hlo 2).trans (Nat.sqrt_le' m)
    linarith [Nat.zero_le (x*y),Nat.zero_le (y*z),Nat.zero_le (x*z)]
  have hr : m.sqrt ≤ T^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.sqrt_le' m).trans hm
  have hl : m-(x^2+y^2+z^2) ≤ 120003*T^4 := by
    have h1 : m.sqrt+1-y ≤ 40001*T := by omega
    have h2 : m.sqrt+1+y ≤ 3*T^3 := by
      have : 0 < T^3 := by positivity
      omega
    have hd := Nat.mul_le_mul h1 h2
    have hmul : m.sqrt.succ^2 = (m.sqrt+1-y)*(m.sqrt+1+y)+y^2 := by
      have hyy : y ≤ m.sqrt+1 := by omega
      rw [Nat.succ_eq_add_one]
      zify [hyy]
      ring
    have h3 := Nat.lt_succ_sqrt' m
    rw [hmul] at h3
    have : m ≤ 120003*T^4 + y^2 := by linarith only [h3,hd]
    omega
  obtain ⟨i,h1,h2⟩ := fill_square hT hl hu
  exact ⟨i,by omega,by omega⟩

def Above (m T : ℕ) : Prop :=
  ∃ n : ℕ, m < n ∧ n ≤ m + 5000*T^2 ∧ n%8 = m%8 ∧
    ∃ w x y z : ℤ, ∃ c : ℕ, 0 ≤ w ∧ 0 < x ∧ 0 < c ∧
    w^2+x^2+y^2+z^2 = (n:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3

lemma above_poly {T m : ℕ} (hT : 0 < T) (hm : m ≤ T^6) (hm0 : 131072 ≤ m)
    (a b c d e f g h l s u p q : ℕ)
    (hcoef : 1 ≤ a ∧ a ≤ 1024 ∧ b ≤ 1536 ∧ c ≤ 768 ∧ 64 ≤ d ∧ d ≤ 1024 ∧
      e+g+l ≤ 256 ∧ f+h+s+2 ≤ 200 ∧ g+l ≤ 96 ∧ 0 < h ∧ 0 < q ∧ (u=1 ∨ u=2))
    (hres : ∀ i j t : ℕ,
      ((4*i+u)^2+(g*t+h)^2+(poly a b c d e f j t)^2+(l*t+s)^2)%8 = m%8)
    (hcube : ∀ j t : ℕ,
      let x := ((g*t+h:ℕ):ℤ)
      let y := (poly a b c d e f j t : ℤ)
      let z := -((l*t+s:ℕ):ℤ)
      x*y+2*y*z+4*z*x=2*((p*j+q:ℕ):ℤ)^3) :
    Above m T := by
  obtain ⟨ha,ha',hb,hc,hd,hd',he,hf,hg,hh,hq,hu⟩ := hcoef
  have hr : m.sqrt ≤ T^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.sqrt_le' m).trans hm
  have hf' : f+h+s+2 ≤ m.sqrt := hf.trans (by rw [← Nat.not_lt, Nat.sqrt_lt]; omega)
  obtain ⟨j,t,h1,h2,h3⟩ := greedy_poly hT hr ha ha' hb hc hd hd' he hf'
  let x := g*t+h
  let y := poly a b c d e f j t
  let z := l*t+s
  have hid : poly a b c d (e+g+l) (f+h+s+2) j t = x+y+z+2 := by
    dsimp [x,y,z,poly]
    ring
  rw [hid] at h1 h2
  have hxz : x+z+2 ≤ 2000*T := by
    dsimp [x,z]
    linarith only [Nat.mul_le_mul_right t hg,h3,hT,hf,Nat.zero_le f]
  obtain ⟨i,hi,hi'⟩ := near_norm hT hm h1 h2 hxz hu
  refine ⟨_,hi,hi',hres i j t,4*i+u,x,y,-(z:ℤ),p*j+q,by positivity,
    by dsimp [x]; positivity, by positivity,?_,hcube j t⟩
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem approximate {T m : ℕ} (hT : 0 < T) (hm : m ≤ T^6) (hm0 : 131072 ≤ m)
    (h2 : 2 ∣ m) (h8 : ¬ 8 ∣ m) : Above m T := by
  rcases (show m%8 = 2 ∨ m%8 = 6 ∨ m%32 = 4 ∨ m%32 = 12 ∨ m%32 = 20 ∨ m%32 = 28
    by omega) with h|h|h|h|h|h
  · apply above_poly hT hm hm0 16 48 48 128 16 16 8 1 4 0 1 2 2 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring
  · apply above_poly hT hm hm0 16 24 12 128 16 2 8 1 4 0 1 2 1 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring
  · apply above_poly hT hm hm0 1024 1536 768 1024 128 128 64 8 32 0 2 16 8 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring
  · apply above_poly hT hm hm0 64 96 48 256 160 32 16 6 8 2 2 4 2 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring
  · apply above_poly hT hm hm0 256 384 192 512 64 32 32 4 16 0 2 8 4 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring
  · apply above_poly hT hm hm0 16 24 12 64 64 14 16 12 8 2 2 4 2 (by decide)
    · intro i j t
      unfold poly
      ring_nf
      omega
    · intro j t
      dsimp [poly]
      ring

end TwiceCube
namespace TwiceCube
lemma gcd_split {x y : ℤ} (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ g a b : ℤ, 0 < g ∧ x = g*a ∧ y = g*b ∧ IsCoprime a b := by
  let g : ℤ := Int.gcd x y
  have hg : 0 < g := by
    have : Int.gcd x y ≠ 0 := by rw [Ne, Int.gcd_eq_zero_iff]; tauto
    dsimp [g]
    omega
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  refine ⟨g,a,b,hg,ha,hb,Int.gcdA x y,Int.gcdB x y,?_⟩
  apply mul_left_cancel₀ hg.ne'
  change x = g*a at ha
  change y = g*b at hb
  have h : g = x*Int.gcdA x y + y*Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  linear_combination -h - (Int.gcdA x y)*ha - (Int.gcdB x y)*hb

lemma root_matrix {a g h B : ℤ} (ha : 0 < a) (hh : IsCoprime h B)
    (hd : a ∣ g*h^3+B^2) :
    ∃ k t j : ℤ, 0 ≤ k ∧ k < a ∧ B = k*h+a*t ∧ a*j = g*h+k^2 := by
  have hcop : IsCoprime (g*h^3+B^2) h := by
    rw [show g*h^3+B^2 = B^2+h*(g*h^2) by ring]
    exact (hh.symm.pow_left (m:=2)).add_mul_left_left _
  have hac : IsCoprime a h := by
    obtain ⟨d,he⟩ := hd
    rw [he] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨u,v,hv⟩ := hac
  let k := (v*B)%a
  obtain ⟨t,ht⟩ : a ∣ B-k*h := by
    use u*B + (v*B/a)*h
    have he : k + a*(v*B/a) = v*B := Int.emod_add_mul_ediv _ _
    linear_combination -B*hv - h*he
  have he : B = k*h + a*t := by omega
  have hdiv : a ∣ g*h+k^2 := by
    apply (IsCoprime.pow_right (n:=2) (show IsCoprime a h from ⟨u,v,hv⟩)).dvd_of_dvd_mul_left
    obtain ⟨d,hd⟩ := hd
    use d - t*(B+k*h)
    linear_combination hd - (B+k*h)*he
  obtain ⟨j,hj⟩ := hdiv
  exact ⟨k,t,j,Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha,he,hj.symm⟩

def MatrixData (u v z c : ℤ) : Prop :=
  ∃ g h L M a k t j : ℤ,
    0 < g ∧ 0 ≤ h ∧ 0 < L ∧ 0 < M ∧ 0 < a ∧ 0 ≤ k ∧ k < a ∧
    L*M = 2*g^2 ∧ a*j = g*h+k^2 ∧ c=g*h ∧
    2*z=g*(k*h+a*t) ∧ u=L*a ∧ v=M*(j*h^2+2*k*h*t+a*t^2)

lemma determinant_descent {u v z c : ℤ} (hu : 0 < u) (hc : 0 ≤ c)
    (he : u*v = 2*(c^3+(2*z)^2)) : MatrixData u v z c := by
  by_cases hzero : c=0 ∧ 2*z=0
  · obtain ⟨rfl,hz⟩ := hzero
    have hv : v = 0 := by
      apply mul_left_cancel₀ hu.ne'
      rw [he,hz]
      ring
    exact ⟨u,0,u,2*u,1,0,0,0,hu,le_rfl,hu,by omega,by decide,le_rfl,by decide,
      by ring,by ring,by ring,by simpa using hz,by ring,by simpa using hv⟩
  obtain ⟨g,h,B,hg,hc',hz,hcop⟩ := gcd_split (x:=c) (y:=2*z) (by tauto)
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_right (hc' ▸ hc : 0 ≤ g*h) hg
  obtain ⟨L,a,M,hL,hu',hM',haM⟩ := gcd_split (x:=u) (y:=2*g^2) (Or.inl hu.ne')
  have hM : 0 < M := pos_of_mul_pos_right (by rw [←hM']; positivity : 0 < L*M) hL.le
  have ha : 0 < a := pos_of_mul_pos_right (by rwa [←hu'] : 0 < L*a) hL.le
  have hprod : a*v = M*(g*h^3+B^2) := by
    apply mul_left_cancel₀ hL.ne'
    rw [← mul_assoc,←hu',←mul_assoc,←hM',he,hc',hz]
    ring
  have hd : a ∣ g*h^3+B^2 := haM.dvd_of_dvd_mul_left ⟨v,hprod.symm⟩
  obtain ⟨k,t,j,hk,hka,hB,hj⟩ := root_matrix ha hcop hd
  refine ⟨g,h,L,M,a,k,t,j,hg,hh,hL,hM,ha,hk,hka,hM'.symm,hj,hc',by rwa [←hB],hu',?_⟩
  apply mul_left_cancel₀ ha.ne'
  rw [hprod,hB]
  linear_combination -M*h^2*hj

lemma determinant_ascent {u v z c : ℤ} (h : MatrixData u v z c) :
    u*v = 2*(c^3+(2*z)^2) := by
  obtain ⟨g,h,L,M,a,k,t,j,_,_,_,_,_,_,_,hLM,hj,rfl,hz,rfl,rfl⟩ := h
  rw [hz]
  linear_combination a*(j*h^2+2*k*h*t+a*t^2)*hLM + 2*g^2*h^2*hj

lemma cubic_bound {m : ℕ} {w x y z c : ℤ} (hx : x ≠ 0)
    (hn : w^2+x^2+y^2+z^2 = (m:ℤ)) (hc : x*y+2*y*z+4*z*x = 2*c^3) :
    4*c^3 < 5*(m:ℤ) := by
  have h : 0 < 6*(5*x-y-4*z)^2+(12*y-7*z)^2+5*z^2 := by
    by_cases hz : z = 0
    · subst z
      by_cases hy : y = 0
      · subst y
        simp
        positivity
      · have : 0 < (12*y-7*0)^2 := sq_pos_of_ne_zero (by omega)
        linarith [sq_nonneg (5*x-y-4*0)]
    · positivity
  linarith only [h,hn,hc,sq_nonneg w]

def Search (m : ℕ) : Prop :=
  ∃ u v z c : ℤ, 0 < u ∧ 0 ≤ v ∧ 0 ≤ c ∧ u ≠ 2*z ∧
    u^2 ≤ 5*(m:ℤ) ∧ v^2 ≤ 17*(m:ℤ) ∧ 4*c^3 < 5*(m:ℤ) ∧
    MatrixData u v z c ∧ IsSquare ((m:ℤ)-(u-2*z)^2-(v-4*z)^2-z^2)

lemma search_of_rep {m : ℕ} (h : Rep 2 m) : Search m := by
  obtain ⟨w,x,y,z,c,_,hx,hn,hc⟩ := h
  have helper {X Y Z : ℤ} (hx : X ≠ 0) (hu : 0 < X+2*Z)
      (hN : w^2+X^2+Y^2+Z^2 = (m:ℤ))
      (hC : X*Y+2*Y*Z+4*Z*X=2*(c:ℤ)^3) : Search m := by
    have he : (X+2*Z)*(Y+4*Z) = 2*((c:ℤ)^3+(2*Z)^2) := by linear_combination hC
    have hv : 0 ≤ Y+4*Z := nonneg_of_mul_nonneg_right (by rw [he]; positivity) hu
    refine ⟨X+2*Z,Y+4*Z,Z,c,hu,hv,by positivity,by omega,?_,?_,cubic_bound hx hN hC,
      determinant_descent hu (by positivity) he,w,?_⟩
    · linarith only [hN,sq_nonneg (2*X-Z),sq_nonneg w,sq_nonneg Y]
    · linarith only [hN,sq_nonneg (4*Y-Z),sq_nonneg w,sq_nonneg X]
    · linear_combination -hN
  rcases lt_trichotomy 0 (x+2*z) with hu|hu|hu
  · exact helper hx.ne' hu hn hc
  · have he : 2*((c:ℤ)^3+(2*z)^2) = 0 := by
      rw [show 2*((c:ℤ)^3+(2*z)^2) = (x+2*z)*(y+4*z) by linear_combination -hc,←hu]
      ring
    have hne : 2*z ≠ 0 := by omega
    exact False.elim ((show 0 < 2*((c:ℤ)^3+(2*z)^2) by positivity).ne he.symm)
  · exact helper (X:= -x) (Y:= -y) (Z:= -z) (by omega) (by omega)
      (by simpa using hn) (by simpa using hc)

lemma search_iff {m : ℕ} : Rep 2 m ↔ Search m := by
  refine ⟨search_of_rep,?_⟩
  rintro ⟨u,v,z,c,_,_,hc,hx,_,_,_,h,w,hw⟩
  apply of_signed (w:=w) (x:=u-2*z) (y:=v-4*z) (z:=z) (c:=c.toNat) (by omega)
  · linear_combination -hw
  · rw [Int.toNat_of_nonneg hc]
    linear_combination determinant_ascent h

end TwiceCube

namespace TwiceCube

lemma sixth_multiple {m r : ℕ} (hr : 0 < r) (h : Rep 2 m) : Rep 2 (r^6*m) := by
  obtain ⟨w,x,y,z,c,hw,hx,hn,hc⟩ := h
  refine ⟨(r:ℤ)^3*w,(r:ℤ)^3*x,(r:ℤ)^3*y,(r:ℤ)^3*z,r^2*c,
    by positivity,by positivity,?_,?_⟩
  · push_cast
    linear_combination (r:ℤ)^6*hn
  · push_cast
    linear_combination (r:ℤ)^6*hc

lemma shift_sixth {s x y z : ℤ} {c w r m : ℕ} (hx : 0 < x) (hr : 0 < r)
    (hc : x*y+2*y*z+4*z*x=s*(c:ℤ)^3)
    (hn : (m:ℤ)=(w:ℤ)^2+(r:ℤ)^6*(x^2+y^2+z^2)) : Rep s m := by
  refine ⟨w,(r:ℤ)^3*x,(r:ℤ)^3*y,(r:ℤ)^3*z,r^2*c,
    by positivity,by positivity,?_,?_⟩
  · linear_combination -hn
  · push_cast
    linear_combination (r:ℤ)^6*hc

lemma of_square_scaled {n r : ℕ} {D : ℤ} (hr : 0 < r)
    (hs : ∀ s : ℤ, Rep s n) : Rep D (r^2*n) := by
  obtain ⟨w,x,y,z,c,hw,hx,he,hc⟩ := hs 0
  refine ⟨(r:ℤ)*w,(r:ℤ)*x,(r:ℤ)*y,(r:ℤ)*z,0,by positivity,by positivity,?_,?_⟩
  · push_cast
    linear_combination (r:ℤ)^2*he
  · push_cast
    linear_combination (r:ℤ)^2*hc

def Binary (m : ℕ) : Prop :=
  ∃ r n : ℕ, 0 < r ∧ m=r^2*n ∧
    ((∃ a b : ℕ, n=a^2+b^2) ∨
    (n%3=1 ∧ IsSquare (-2 : ZMod n)) ∨
    ((n%8=1 ∨ n%8=7) ∧ IsSquare (-22 : ZMod n)) ∨
    (∃ k : ℕ, n=2*k ∧ (k%8=3 ∨ k%8=5) ∧ IsSquare (-22 : ZMod k)))

lemma binary_rep {m : ℕ} (hm : 0 < m) (h : Binary m) : Rep 2 m := by
  obtain ⟨r,n,hr,rfl,h⟩ := h
  have hn : 0 < n := Nat.pos_of_mul_pos_left hm
  apply of_square_scaled hr
  intro s
  rcases h with ⟨a,b,he⟩|⟨h3,hs⟩|⟨h8,hs⟩|⟨k,rfl,h8,hs⟩
  · exact of_pair (a:=a) (b:=b) hn (by exact_mod_cast he.symm)
  · exact of_neg_two_square h3 hs
  · exact of_neg_twenty_two_square h8 hs
  · exact twice_of_neg_twenty_two_square h8 hs

def Residual (m : ℕ) : Prop :=
  2 ∣ m ∧ ¬8 ∣ m ∧ 131072 ≤ m ∧ ¬ Binary m ∧
    ∀ r : ℕ, 1 < r → ¬ r^6 ∣ m

theorem reduction : OMA.R_oeis_a273875_R2.H2 ↔ ∀ m : ℕ, Residual m → Search m := by
  constructor
  · intro h m hm
    exact search_of_rep (h m hm.1 hm.2.1)
  intro h m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h2 h8
    change Rep 2 m
    by_cases hsmall : m < 131072
    · exact exact_small h2 h8 hsmall
    by_cases hb : Binary m
    · exact binary_rep (by omega) hb
    by_cases hf : ∀ r : ℕ, 1 < r → ¬ r^6 ∣ m
    · exact search_iff.mpr (h m ⟨h2,h8,by omega,hb,hf⟩)
    push Not at hf
    obtain ⟨r,hr,n,he⟩ := hf
    subst m
    have hn8 : ¬8 ∣ n := fun hd => h8 (dvd_mul_of_dvd_right hd _)
    have hn2 : 2 ∣ n := by
      rcases Nat.prime_two.dvd_mul.mp h2 with hd | hd
      · obtain ⟨k,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hd
        exfalso
        apply h8
        exact ⟨8*k^6*n,by ring⟩
      · exact hd
    have hlt : n < r^6*n := by
      have : 1 < r^6 := one_lt_pow₀ hr (by decide)
      simpa using Nat.mul_lt_mul_of_pos_right this (by omega : 0 < n)
    exact sixth_multiple (by omega) (ih n hlt hn2 hn8)

end TwiceCube

namespace TwiceCube

def Cone (m : ℕ) : Prop :=
  ∃ r s d w : ℤ, 0 < r ∧ 0 < d ∧ IsCoprime r s ∧ r ≠ s ∧
    2 ∣ d*r*(r-s) ∧ 4 ∣ d*r*s ∧
    16*(m:ℤ) = 16*w^2 + d^2*((4*r^2+16*s^2)*(r-s)^2+r^2*s^2)

lemma cone_of_zero {m : ℕ} {u v z : ℤ} (hu : 0 < u) (hne : u ≠ 2*z)
    (he : u*v = 2*((0:ℤ)^3+(2*z)^2))
    (hs : IsSquare ((m:ℤ)-(u-2*z)^2-(v-4*z)^2-z^2)) : Cone m := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨g,r,s,hg,hu',hz,hrs⟩ := gcd_split (x:=u) (y:=2*z) (Or.inl hu.ne')
  have hr : 0 < r := pos_of_mul_pos_right (by rwa [←hu'] : 0 < g*r) hg.le
  have hv : r*v=2*g*s^2 := by
    apply mul_left_cancel₀ hg.ne'
    rw [← mul_assoc,←hu',he,hz]
    ring
  obtain ⟨d,hd⟩ : r ∣ 2*g := (hrs.pow_right (n:=2)).dvd_of_dvd_mul_right ⟨v,hv.symm⟩
  have hd' : 0 < d := pos_of_mul_pos_right (by rw [←hd]; positivity : 0 < r*d) hr.le
  have hvs : v=d*s^2 := by
    apply mul_left_cancel₀ hr.ne'
    rw [hv,hd]
    ring
  have hzs : 4*z=d*r*s := by linear_combination 2*hz + s*hd
  have hus : 2*u=d*r^2 := by linear_combination 2*hu' + r*hd
  refine ⟨r,s,d,w,hr,hd',hrs,?_,⟨u-2*z,?_⟩,⟨z,hzs.symm⟩,?_⟩
  · rintro rfl
    omega
  · linear_combination hzs - hus
  · rw [hvs] at hw
    have hx : 2*(u-2*z)=d*r*(r-s) := by linear_combination hus - hzs
    have hy : d*s^2-4*z=d*s*(s-r) := by linear_combination -hzs
    linear_combination 16*hw + 4*(2*(u-2*z)+d*r*(r-s))*hx +
      16*(d*s^2-4*z+d*s*(s-r))*hy + (4*z+d*r*s)*hzs

lemma cone_rep {m : ℕ} (h : Cone m) (b : ℤ) : Rep b m := by
  obtain ⟨r,s,d,w,hr,hd,_,hrs,⟨x,hx⟩,⟨z,hz⟩,hm⟩ := h
  have hne : x ≠ 0 := by
    intro h
    have : d*r*(r-s) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr hrs)
    exact this (by omega)
  apply of_signed (y:=d*s*(s-r)) (w:=w) (z:=z) (c:=0) hne
  · apply mul_left_cancel₀ (by decide : (16:ℤ) ≠ 0)
    linear_combination -hm - 4*(d*r*(r-s)+2*x)*hx - (d*r*s+4*z)*hz
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    push_cast
    linear_combination -(2*d*s*(s-r)+8*z)*hx - (2*d*s*(s-r)+2*d*r*(r-s))*hz

end TwiceCube

namespace TwiceCube

def PositiveSearch (m : ℕ) : Prop :=
  ∃ u v z c : ℤ, 0 < u ∧ 0 < v ∧ 0 < c ∧ u ≠ 2*z ∧
    u^2 ≤ 5*(m:ℤ) ∧ v^2 ≤ 17*(m:ℤ) ∧ 4*c^3 < 5*(m:ℤ) ∧
    (3 ∣ m → ¬9 ∣ m → ¬3 ∣ c) ∧
    MatrixData u v z c ∧ IsSquare ((m:ℤ)-(u-2*z)^2-(v-4*z)^2-z^2)

lemma positive_iff {m : ℕ} (hz : ¬Cone m) : Search m ↔ PositiveSearch m := by
  constructor
  · rintro ⟨u,v,z,c,hu,_,hc,hne,h1,h2,h3,hM,hs⟩
    have he := determinant_ascent hM
    have hc' : 0 < c := by
      rcases hc.eq_or_lt with h|h
      · subst c
        exact (hz (cone_of_zero hu hne he hs)).elim
      · exact h
    have hv : 0 < v := pos_of_mul_pos_right (by rw [he]; positivity : 0 < u*v) hu.le
    refine ⟨u,v,z,c,hu,hv,hc',hne,h1,h2,h3,?_,hM,hs⟩
    intro hm h9 hdiv
    obtain ⟨w,hw⟩ := hs
    apply root_unit (s:=2) (w:=w) (x:=u-2*z) (y:=v-4*z) (z:=z) (c:=c.toNat) hm h9
    · linear_combination -hw
    · rw [Int.toNat_of_nonneg hc]
      linear_combination he
    · omega
  · rintro ⟨u,v,z,c,hu,hv,hc,hne,h1,h2,h3,_,hM,hs⟩
    exact ⟨u,v,z,c,hu,hv.le,hc.le,hne,h1,h2,h3,hM,hs⟩

theorem remaining_iff : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ m : ℕ, Residual m → ¬ Cone m → PositiveSearch m := by
  rw [reduction]
  constructor
  · exact fun h m hm hz => (positive_iff hz).mp (h m hm)
  · intro h m hm
    by_cases hz : Cone m
    · exact search_of_rep (cone_rep hz 2)
    · exact (positive_iff hz).mpr (h m hm hz)

end TwiceCube

namespace TwiceCube

def SimplePair (d b u v l : ℤ) (c : ℕ) : Prop :=
  ∃ g h t L M : ℤ, (c:ℤ) = g*h ∧ l=g*t ∧ L*M=d*g^2 ∧
    ((u=L ∧ v=M*(b*g*h^3+t^2)) ∨ (v=L ∧ u=M*(b*g*h^3+t^2)))

lemma simple_product {d b u v l : ℤ} {c : ℕ} (h : SimplePair d b u v l c) :
    u*v = d*(b*(c:ℤ)^3+l^2) := by
  obtain ⟨g,j,t,L,M,hc,rfl,hM,hor⟩ := h
  rw [hc]
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    linear_combination (b*g*j^3+t^2)*hM

def Simple (m : ℕ) : Prop :=
  ∃ w x y z : ℤ, ∃ c : ℕ, x ≠ 0 ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧
    (SimplePair 2 1 (x+2*z) (y+4*z) (2*z) c ∨
     SimplePair 2 1 (x+2*z) (y+2*x) x c ∨
     SimplePair 1 4 (y+4*z) (y+2*x) y c)

lemma simple_rep {m : ℕ} (h : Simple m) : Rep 2 m := by
  obtain ⟨w,x,y,z,c,hx,hn,hor⟩ := h
  apply of_signed (c:=c) hx hn
  rcases hor with h|h|h
  · linear_combination simple_product h
  · linear_combination simple_product h
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination simple_product h

theorem final_reduction : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ m : ℕ, Residual m → ¬ Cone m → ¬ Simple m → PositiveSearch m := by
  rw [remaining_iff]
  constructor
  · exact fun h m hm hz _ => h m hm hz
  · intro h m hm hz
    by_cases hp : Simple m
    · exact (positive_iff hz).mp (search_of_rep (simple_rep hp))
    · exact h m hm hz hp

end TwiceCube

namespace TwiceCube

def sporadic : List ℕ := [5372,10604,13660,14124,18492,20028,28076,29020,31916,39068,42348,93468,99404,141468,150092,174252,182028,243228,256908,285068,336332,346668,349116,367692,400188,401916,463692,505788,541308,616908,646796,698172,699852,740348,760476,762108,786828,841452,928380,986540,1023692,1037532]

set_option maxHeartbeats 1500000 in
lemma sporadic_rep {m : ℕ} (hm : m ∈ sporadic) : Rep 2 m := by
  simp only [sporadic,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨42,52,(30),(-2),8,by decide⟩
  · exact ⟨90,22,(-16),(42),10,by decide⟩
  · exact ⟨30,36,(-58),(90),6,by decide⟩
  · exact ⟨54,58,(88),(-10),8,by decide⟩
  · exact ⟨122,52,(30),(-2),8,by decide⟩
  · exact ⟨6,28,(-98),(-98),14,by decide⟩
  · exact ⟨74,90,(80),(90),30,by decide⟩
  · exact ⟨66,92,(126),(-18),6,by decide⟩
  · exact ⟨94,138,(56),(30),24,by decide⟩
  · exact ⟨54,20,(174),(74),26,by decide⟩
  · exact ⟨6,38,(-88),(-182),8,by decide⟩
  · exact ⟨242,124,(138),(-22),4,by decide⟩
  · exact ⟨246,190,(-48),(22),14,by decide⟩
  · exact ⟨66,116,(350),(-34),8,by decide⟩
  · exact ⟨266,62,(-144),(-234),6,by decide⟩
  · exact ⟨54,374,(-88),(154),44,by decide⟩
  · exact ⟨426,14,(-16),(10),2,by decide⟩
  · exact ⟨114,308,(-322),(178),14,by decide⟩
  · exact ⟨138,190,(-80),(442),50,by decide⟩
  · exact ⟨370,126,(-144),(334),30,by decide⟩
  · exact ⟨266,106,(504),(-18),24,by decide⟩
  · exact ⟨222,110,(-520),(-122),20,by decide⟩
  · exact ⟨46,572,(-130),(54),26,by decide⟩
  · exact ⟨402,70,(448),(-22),14,by decide⟩
  · exact ⟨166,140,(14),(594),56,by decide⟩
  · exact ⟨22,76,(-266),(-570),38,by decide⟩
  · exact ⟨302,170,(-448),(-378),14,by decide⟩
  · exact ⟨702,100,(50),(22),20,by decide⟩
  · exact ⟨374,76,(-266),(-570),38,by decide⟩
  · exact ⟨662,150,(392),(50),40,by decide⟩
  · exact ⟨74,198,(-504),(-590),24,by decide⟩
  · exact ⟨90,148,(782),(238),68,by decide⟩
  · exact ⟨674,126,(-440),(-190),20,by decide⟩
  · exact ⟨14,108,(838),(162),60,by decide⟩
  · exact ⟨434,92,(750),(-34),14,by decide⟩
  · exact ⟨158,140,(-762),(-370),50,by decide⟩
  · exact ⟨18,850,(248),(-50),20,by decide⟩
  · exact ⟨6,154,(-896),(-122),14,by decide⟩
  · exact ⟨102,100,(-950),(-74),20,by decide⟩
  · exact ⟨550,182,(504),(630),84,by decide⟩
  · exact ⟨382,842,(-360),(198),48,by decide⟩
  · exact ⟨158,988,(190),(-18),38,by decide⟩

end TwiceCube
#print axioms TwiceCube.sporadic_rep
