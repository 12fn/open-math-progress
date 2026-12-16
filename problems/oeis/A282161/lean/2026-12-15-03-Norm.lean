import Rest

namespace A282161
open OMA.S_oeis_a282161

def Binary (a b c x y : ℤ) : ℤ := a*x^2+2*b*x*y+c*y^2

lemma binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a*c-b^2=5)
    (hb : a ≤ m) :
    ∃ r s : ℤ, r^2+5*s^2=Binary a b c x y ∨ r^2+5*s^2=2*Binary a b c x y := by
  induction m generalizing a b c x y with
  | zero => omega
  | succ m ih =>
    let j := -((2*b+a)/(2*a))
    let d := b+a*j
    let f := c+2*b*j+a*j^2
    have hd : -a ≤ 2*d ∧ 2*d ≤ a := by
      have h1 := Int.emod_add_mul_ediv (2*b+a) (2*a)
      have h2 := Int.emod_nonneg (2*b+a) (by omega : 2*a ≠ 0)
      have h3 := Int.emod_lt_of_pos (2*b+a) (by omega : 0 < 2*a)
      unfold d j
      constructor <;> linarith
    have he' : a*f-d^2=5 := by unfold d f; linear_combination he
    have heq : Binary a b c x y = Binary f d a y (x-j*y) := by
      unfold Binary d f
      ring
    by_cases h : f < a
    · have hf : 0 < f := by nlinarith [sq_nonneg d]
      rw [heq]
      exact ih f d a y (x-j*y) hf (by linarith) (by omega)
    have hsmall : a = 1 ∨ a = 2 := by
      have h₀ : 4*d^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ a+2*d by omega)]
      by_contra! hh
      have hh' : 3 ≤ a := by omega
      nlinarith
    have norm : (a*x+b*y)^2+5*y^2=a*Binary a b c x y := by
      unfold Binary
      linear_combination -y^2*he
    refine ⟨a*x+b*y,y,?_⟩
    rcases hsmall with h|h
    · left; rw [norm,h,one_mul]
    · right; rw [norm,h]

lemma residue5 (x : ℤ) : x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4 := by
  rw [pow_two,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (5:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 5)
  interval_cases x % 5 <;> decide

def Root (k : ℕ) : Prop :=
  ∃ b : ℤ, (k:ℤ) ∣ b^2+5

lemma root_norm {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : Root k) :
    ∃ r s : ℕ, r^2+5*s^2=k := by
  obtain ⟨b,c,hc⟩ := h
  obtain ⟨x,y,he⟩ := binary_reduce k k b c 1 0 (by omega) (by linarith) le_rfl
  simp only [Binary, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at he
  have hx := residue5 x
  have eq : x^2+5*y^2=(k:ℤ) := he.resolve_right (by omega)
  exact ⟨x.natAbs,y.natAbs,by apply Int.natCast_inj.mp; push_cast [sq_abs]; exact eq⟩

def RootUpToSquare (k : ℕ) : Prop :=
  ∃ g q : ℕ, k = q*g^2 ∧ Root q

lemma norm_of_root {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : RootUpToSquare k) :
    ∃ r s : ℕ, r^2+5*s^2=k := by
  obtain ⟨g,q,rfl,b,c,hc⟩ := h
  have hq : 0 < q := by by_contra! h0; simp [show q=0 by omega] at h5
  obtain ⟨x,y,he⟩ := binary_reduce q q b c g 0 (by omega) (by linarith) le_rfl
  simp only [Binary, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
  have h5' : ((q:ℤ)*g^2)%5=1 ∨ ((q:ℤ)*g^2)%5=4 := by exact_mod_cast h5
  have hx := residue5 x
  have eq : x^2+5*y^2=(q:ℤ)*g^2 := he.resolve_right (by omega)
  exact ⟨x.natAbs,y.natAbs,by apply Int.natCast_inj.mp; push_cast [sq_abs]; exact eq⟩

lemma two_norms {k D : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (hb : 3*D^2 ≤ k) (h : ∃ r s : ℕ, r^2+5*s^2=k) :
    ∃ u w v z : ℕ, u^2+5*w^2=9*k ∧ v^2+5*z^2=9*k ∧
    0<w ∧ 0<z ∧ 2*D≤u ∧ 2*D≤v ∧ u≠v := by
  obtain ⟨r,s,rfl⟩ := h
  have hr : 0 < r := by by_contra! e; simp [show r=0 by omega] at h5
  have hs : 0 < s := by
    by_contra! e
    have := square8 r
    simp only [show s=0 by omega, zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h8
    omega
  have hne : r ≠ 5*s := by
    rintro rfl
    rw [show (5*s)^2+5*s^2=30*s^2 by ring] at h5
    omega
  have hdiff : 0 < ((r:ℤ)-2*s).natAbs := by
    by_contra! h0
    have e : r = 2*s := by omega
    have := square8 (3*s)
    rw [e,show (2*s)^2+5*s^2=(3*s)^2 by ring] at h8
    omega
  have hu : (2*r+5*s)^2+5*((r:ℤ)-2*s).natAbs^2=9*(r^2+5*s^2) := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  have hu' : 2*D ≤ 2*r+5*s := by nlinarith
  refine ⟨2*r+5*s,((r:ℤ)-2*s).natAbs,?_⟩
  by_cases h3 : 2*D ≤ 3*r
  · exact ⟨3*r,3*s,hu,by ring,hdiff,by omega,hu',h3,by omega⟩
  · have h4 : 2*D ≤ (2*(r:ℤ)-5*s).natAbs := by
      by_contra! h4
      have h5s : 3*s < 2*D := by omega
      nlinarith [Nat.pow_le_pow_left (le_of_not_ge h3) 2,
        Nat.pow_le_pow_left h5s.le 2]
    refine ⟨(2*(r:ℤ)-5*s).natAbs,r+2*s,hu,?_,hdiff,by omega,hu',h4,by omega⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring

lemma choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : Pair t D) (hw : 0 < w)
    (hb : 2*D ≤ u) (he : 5*t^4+D^2+(u^2+5*w^2)=5*n) :
    ∃ d : ℤ, Good n t d u w := by
  have h5 : (5:ℤ) ∣ ((u:ℤ)-2*D)*((u:ℤ)+2*D) := by
    have e : 5*(t:ℤ)^4+D^2+(u^2+5*(w:ℤ)^2)=5*n := by exact_mod_cast he
    refine ⟨(n:ℤ)-t^4-w^2-D^2, ?_⟩
    linarith
  have hp5 : Prime (5:ℤ) := by norm_num
  rcases hp5.dvd_or_dvd h5 with h | h
  · exact ⟨D,ht,hp,hw,by omega,by omega,by omega,by simpa [shift] using he⟩
  · have hp' : Pair t (-(D:ℤ)) := by
      obtain ⟨a,b,ha,hb',hprod,hsub⟩ := hp
      exact ⟨b,a,hb',ha,by rw [mul_comm,hprod],by omega⟩
    exact ⟨-(D:ℤ),ht,hp',hw,by omega,by omega,by omega,by simpa [shift] using he⟩

lemma two_of_norm {n t D k : ℕ} (hn : Hard n) (ht : 0 < t) (hp : Pair t D)
    (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (h : ∃ r s : ℕ, r^2+5*s^2=k) : 1 < a n := by
  obtain ⟨u,w,v,z,hu,hv,hw,hz,hbu,hbv,hne⟩ := two_norms h5 h8 hb h
  obtain ⟨d,hd⟩ := choose_sign ht hp hw hbu (by rw [hu,he])
  obtain ⟨d',hd'⟩ := choose_sign ht hp hz hbv (by rw [hv,he])
  rw [count_codes hn]
  apply (Set.one_lt_ncard (finite_codes hn)).mpr
  exact ⟨(t,d,u,w),hd,(t,d',v,z),hd',fun e => hne (congrArg (fun c : Code => c.2.2.1) e)⟩

lemma odd_pow {t : ℕ} (ht : Odd t) : t^2%8=1 ∧ t^4%8=1 := by
  rw [Nat.odd_iff] at ht
  rw [Nat.pow_mod, Nat.pow_mod t 4]
  have h := Nat.mod_lt t (by decide : 0 < 8)
  interval_cases he : t % 8 <;> first | decide | omega

theorem sufficient {n t D k : ℕ} (hn : Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D)
    (hp : Pair t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h : RootUpToSquare k) : 1 < a n := by
  have h5 : k%5=1 ∨ k%5=4 := by
    have hd' : D^2%5 ≠ 0 := fun e => h5d ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      (Nat.dvd_of_mod_eq_zero e))
    have hs : D^2%5=0 ∨ D^2%5=1 ∨ D^2%5=4 := by exact_mod_cast residue5 D
    omega
  have h8 : k%8=5 ∨ k%8=6 := by
    have ht' := (odd_pow ht).2
    have hd' := (odd_pow hd).1
    unfold Hard at hn
    omega
  exact two_of_norm hn (by rw [Nat.odd_iff] at ht; omega) hp he hb h5 h8 (norm_of_root h5 h)
end A282161
