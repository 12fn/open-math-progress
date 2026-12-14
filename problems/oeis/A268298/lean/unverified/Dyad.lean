import Mathlib
namespace A268298

lemma binom_step_lo {n k x y : ℕ} (hk : k ≤ n) (h : (n+1-k)*x ≤ (n+1)*y) :
    x*n.choose k ≤ y*(n+1).choose k := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < n+1-k)).mp
  calc
    _ = n.choose k * ((n+1-k)*x) := by ac_rfl
    _ ≤ n.choose k * ((n+1)*y) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← mul_assoc, Nat.choose_mul_succ_eq]; ac_rfl

lemma binom_step_hi {n k x y : ℕ} (hk : k ≤ n) (h : (n+1)*x ≤ (n+1-k)*y) :
    x*(n+1).choose k ≤ y*n.choose k := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < n+1-k)).mp
  calc
    _ = (n+1).choose k * (n+1-k)*x := by ac_rfl
    _ = n.choose k * ((n+1)*x) := by rw [← Nat.choose_mul_succ_eq,mul_assoc]
    _ ≤ n.choose k * ((n+1-k)*y) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

lemma binom_iter_lo {n k x y : ℕ} (hk : k ≤ n) (m : ℕ)
    (h : ∀ i, i < m → (n+i+1-k)*x ≤ (n+i+1)*y) :
    x^m*n.choose k ≤ y^m*(n+m).choose k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hj := binom_step_lo (by omega : k ≤ n+m) (h m (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    calc
      _ = x*(x^m*n.choose k) := by ac_rfl
      _ ≤ x*(y^m*(n+m).choose k) := Nat.mul_le_mul_left _ hi
      _ = y^m*(x*(n+m).choose k) := by ac_rfl
      _ ≤ y^m*(y*(n+m+1).choose k) := Nat.mul_le_mul_left _ hj
      _ = _ := by ac_rfl

lemma binom_iter_hi {n k x y : ℕ} (hk : k ≤ n) (m : ℕ)
    (h : ∀ i, i < m → (n+i+1)*x ≤ (n+i+1-k)*y) :
    x^m*(n+m).choose k ≤ y^m*n.choose k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hj := binom_step_hi (by omega : k ≤ n+m) (h m (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    calc
      _ = x^m*(x*(n+m+1).choose k) := by ac_rfl
      _ ≤ x^m*(y*(n+m).choose k) := Nat.mul_le_mul_left _ hj
      _ = y*(x^m*(n+m).choose k) := by ac_rfl
      _ ≤ y*(y^m*n.choose k) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl

def H (a b : ℕ) := (4*b).choose (a-1)

lemma slope_one {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    26*(4*a-b+1)*(4*b-a+5)^4 ≤ 25*b*(4*b+4)^4 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hab
  rw [← Nat.cast_le (α := ℤ),← sub_nonneg]
  push_cast [Nat.cast_sub (by omega : b ≤ 4*a), Nat.cast_sub (by omega : a ≤ 4*b)]
  rw [hv,hu]
  push_cast
  ring_nf
  positivity

lemma H_step {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    26 * H (b+1) a * H a b ≤ 25 * H b a * H a (b+1) := by
  have h := binom_iter_lo (n := 4*b) (k := a-1) (x := 4*b+4) (y := 4*b-a+5)
    (by omega) 4 (by
      intro i hi
      rw [show 4*b+i+1-(a-1)=4*b-a+5-(3-i) by omega]
      have he : 4*b-a+5-(3-i)+(3-i)=4*b-a+5 := by omega
      nlinarith [Nat.mul_le_mul_left (3-i) (by omega : 4*b-a+5 ≤ 4*b+4),
        congrArg (fun z => z*(4*b+4)) he,
        congrArg (fun z => z*(4*b-a+5)) (show 4*b+i+1+(3-i)=4*b+4 by omega)])
  have he : H (b+1) a * b = H b a * (4*a-b+1) := by
    have h' := Nat.choose_succ_right_eq (4*a) (b-1)
    rwa [show 4*a-(b-1) = 4*a-b+1 by omega, show b-1+1=b by omega] at h'
  have hf : (4*b+4)^4 * H a b ≤ (4*b-a+5)^4 * H a (b+1) := by
    unfold H
    rw [mul_add 4 b 1,mul_one]
    exact h
  have h0 : 0 < b := by omega
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < b*(4*b+4)^4)).mp
  calc
    _ = 26 * (H (b+1) a * b) * ((4*b+4)^4 * H a b) := by ac_rfl
    _ ≤ 26 * (H b a * (4*a-b+1)) * ((4*b-a+5)^4 * H a (b+1)) := by
      rw [he]
      exact Nat.mul_le_mul_left _ hf
    _ = H b a * H a (b+1) * (26*(4*a-b+1)*(4*b-a+5)^4) := by ac_rfl
    _ ≤ H b a * H a (b+1) * (25*b*(4*b+4)^4) := Nat.mul_le_mul_left _ (slope_one ha hab hb)
    _ = _ := by ac_rfl

lemma ratio_iter {x y r l : ℕ} {f g : ℕ → ℕ} (hr : l ≤ r)
    (hp : ∀ i, l ≤ i → i < r → 0 < g i)
    (h : ∀ i, l ≤ i → i < r → x * f (i+1) * g i ≤ y * f i * g (i+1)) :
    x^(r-l)*f r*g l ≤ y^(r-l)*f l*g r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hi' := ih (fun j hj hj' => hp j hj (by omega)) (fun j hj hj' => h j hj (by omega))
    have hs := h i hi (by omega)
    apply (Nat.mul_le_mul_right_iff (hp i hi (by omega))).mp
    rw [show i+1-l=i-l+1 by omega,pow_succ,pow_succ]
    calc
      _ = (x^(i-l)*g l)*(x*f (i+1)*g i) := by ac_rfl
      _ ≤ (x^(i-l)*g l)*(y*f i*g (i+1)) := Nat.mul_le_mul_left _ hs
      _ = (x^(i-l)*f i*g l)*(y*g (i+1)) := by ac_rfl
      _ ≤ (y^(i-l)*f l*g i)*(y*g (i+1)) := Nat.mul_le_mul_right _ hi'
      _ = _ := by ac_rfl

lemma H_first {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    26^(b-a)*H b a ≤ 25^(b-a)*H a b := by
  have hh := ratio_iter (f := fun i => H i a) (g := H a) (x := 26) (y := 25)
    hab (fun i hi _ => Nat.choose_pos (by omega))
    (fun i hi hi' => H_step ha hi (by omega))
  rw [mul_right_comm (25^_)] at hh
  exact (Nat.mul_le_mul_right_iff (show 0 < H a a from Nat.choose_pos (by omega))).mp hh

lemma H_second_step_aux {a c u v x y : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a)
    (hv' : 0 < v) (hv : u*a ≤ (u-v)*(8*c)) (huv : v < u)
    (hw : x*c*u^8 ≤ y*(8*a-c+1)*v^8) :
    x*H a (2*(c+1))*H c (2*a) ≤ y*H a (2*c)*H (c+1) (2*a) := by
  have h := binom_iter_hi (n := 8*c) (k := a-1) (x := v) (y := u) (by omega) 8 (by
    intro i hi
    have h1 := Nat.mul_le_mul_left u (show a-1 ≤ a by omega)
    have h2 := Nat.mul_le_mul_right (8*c) (Nat.sub_add_cancel huv.le).le
    have h3 := Nat.mul_le_mul_right (i+1) huv.le
    have h4 := congrArg (fun z => z*u) (show 8*c+i+1-(a-1)+(a-1)=8*c+i+1 by omega)
    nlinarith)
  have he : H (c+1) (2*a)*c = H c (2*a)*(8*a-c+1) := by
    have h' := Nat.choose_succ_right_eq (8*a) (c-1)
    rw [show 8*a-(c-1) = 8*a-c+1 by omega, show c-1+1=c by omega] at h'
    unfold H
    rw [show 4*(2*a)=8*a by ring, Nat.add_sub_cancel]
    exact h'
  have hf : v^8 * H a (2*(c+1)) ≤ u^8 * H a (2*c) := by
    unfold H
    rw [show 4*(2*(c+1))=8*c+8 by ring, show 4*(2*c)=8*c by ring]
    exact h
  have hc0 : 0 < c := by omega
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < c*v^8)).mp
  calc
    _ = (x*c*H c (2*a))*(v^8 * H a (2*(c+1))) := by ac_rfl
    _ ≤ (x*c*H c (2*a))*(u^8 * H a (2*c)) := Nat.mul_le_mul_left _ hf
    _ = H a (2*c)*H c (2*a)*(x*c*u^8) := by ac_rfl
    _ ≤ H a (2*c)*H c (2*a)*(y*(8*a-c+1)*v^8) := Nat.mul_le_mul_left _ hw
    _ = y*H a (2*c)*(H c (2*a)*(8*a-c+1))*v^8 := by ac_rfl
    _ = _ := by rw [← he]; ac_rfl

lemma H_second_step {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    7*H a (2*(c+1))*H c (2*a) ≤ 6*H a (2*c)*H (c+1) (2*a) := by
  by_cases h : 8*c ≤ 5*a
  · apply H_second_step_aux (u := 4) (v := 3) ha hc hc' (by decide) (by omega) (by decide)
    norm_num
    omega
  · apply H_second_step_aux (u := 5) (v := 4) ha hc hc' (by decide) (by omega) (by decide)
    norm_num
    omega

lemma H_second {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    7^(a-c)*H c (2*a) ≤ 6^(a-c)*H a (2*c) := by
  have hh := ratio_iter (f := fun i => H a (2*i)) (g := fun i => H i (2*a))
    (x := 7) (y := 6) hc'.le (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => H_second_step ha (by omega) hi')
  rw [mul_right_comm (7^_)] at hh
  exact (Nat.mul_le_mul_right_iff (show 0 < H a (2*a) from Nat.choose_pos (by omega))).mp hh

lemma H_last {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    21*H c (2*a) ≤ 10*H a (2*c) := by
  have h := H_second_step_aux (u := 31) (v := 27) (c := a-1) (x := 21) (y := 10)
    ha (by omega) (by omega) (by decide) (by omega) (by decide) (by norm_num;omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a), mul_right_comm 21] at h
  have hj := (Nat.mul_le_mul_right_iff (show 0 < H a (2*a) from Nat.choose_pos (by omega))).mp h
  have hh := ratio_iter (f := fun i => H a (2*i)) (g := fun i => H i (2*a))
    (x := 1) (y := 1) (show c ≤ a-1 by omega) (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => by
      have hs := H_second_step (c := i) ha (by omega) (by omega)
      simp only [one_mul]
      simp only [mul_assoc] at hs
      omega)
  simp only [one_pow,one_mul] at hh
  apply (Nat.mul_le_mul_right_iff (show 0 < H (a-1) (2*a) from Nat.choose_pos (by omega))).mp
  calc
    _ = (21*H (a-1) (2*a))*H c (2*a) := by ac_rfl
    _ ≤ (10*H a (2*(a-1)))*H c (2*a) := Nat.mul_le_mul_right _ hj
    _ ≤ _ := by rw [mul_assoc,mul_assoc];exact Nat.mul_le_mul_left _ hh

lemma ratio_bound {x y r m u v A B : ℕ} (hx : 0 < x) (hy : y ≤ x)
    (hm : m ≤ r) (hu : u*y^m ≤ v*x^m) (h : x^r*A ≤ y^r*B) :
    u*A ≤ v*B := by
  have he : u*y^r ≤ v*x^r := by
    rw [← Nat.add_sub_of_le hm,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hu (Nat.pow_le_pow_left hy _)
  apply (Nat.mul_le_mul_right_iff (pow_pos hx r)).mp
  calc
    _ = u*(x^r*A) := by ac_rfl
    _ ≤ u*(y^r*B) := Nat.mul_le_mul_left _ h
    _ = u*y^r*B := by rw [mul_assoc]
    _ ≤ v*x^r*B := Nat.mul_le_mul_right _ he
    _ = _ := by ac_rfl

lemma H_both {a c : ℕ} (ha : 256 ≤ a) (hc : a < 2*c) (hc' : c < a) :
    100*(H (2*c) a + 2*H c (2*a)) < 99*H a (2*c) := by
  have hf := H_first ha hc.le (by omega)
  have hg : 0 < H a (2*c) := Nat.choose_pos (by omega)
  by_cases h : 8*c ≤ 7*a
  · have h₁ := ratio_bound (m := 1) (u := 26) (v := 25) (by decide) (by decide) (by omega)
      (by decide) hf
    have h₂ := ratio_bound (m := 32) (u := 100) (v := 1) (by decide) (by decide) (by omega)
      (by decide) (H_second ha hc.le hc')
    omega
  · have h₁ := ratio_bound (m := 192) (u := 100) (v := 1) (by decide) (by decide) (by omega)
      (by decide) hf
    have h₂ := H_last ha hc.le hc'
    omega

lemma grow_step {n j : ℕ} (hj : 8*j ≤ n) :
    2*(2*n).choose (j+1)*n.choose j ≤ 5*(2*n).choose j*n.choose (j+1) := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
  calc
    _ = 2*((2*n).choose (j+1)*(j+1))*n.choose j := by ac_rfl
    _ = (2*n).choose j*n.choose j*(2*(2*n-j)) := by rw [Nat.choose_succ_right_eq];ac_rfl
    _ ≤ (2*n).choose j*n.choose j*(5*(n-j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc (5*_ ) _ (j+1), Nat.choose_succ_right_eq]; ac_rfl

lemma grow_lower {n j m : ℕ} (h : 4*(j+m) ≤ n) :
    3^m * n.choose j ≤ n.choose (j+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : 3*n.choose (j+m) ≤ n.choose (j+m+1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+m+1)).mp
      rw [Nat.choose_succ_right_eq,mul_right_comm]
      exact (by rw [mul_comm _ (n.choose _)]; exact Nat.mul_le_mul_left _ (by omega))
    rw [pow_succ',mul_assoc,← add_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans hs

lemma grow {l h u : ℕ} (hh : 1 ≤ h) (hl : 8*h ≤ l)
    (hu : u*5^(h-1) ≤ 3*6^(h-1)) :
    u*(2*l).choose (h-1) ≤ l.choose (2*h-1) := by
  have hj := ratio_iter (f := (2*l).choose) (g := l.choose) (x := 2) (y := 5)
    (show 0 ≤ h-1 by omega) (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => grow_step (by omega))
  simp at hj
  have hk := grow_lower (j := h-1) (m := h) (n := l) (by omega)
  rw [show h-1+h=2*h-1 by omega] at hk
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(h-1))).mp
  calc
    _ = u*(2^(h-1)*(2*l).choose (h-1)) := by ac_rfl
    _ ≤ u*(5^(h-1)*l.choose (h-1)) := Nat.mul_le_mul_left _ hj
    _ ≤ (3*6^(h-1))*l.choose (h-1) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hu
    _ = 2^(h-1)*(3^h*l.choose (h-1)) := by
      rw [show (6:ℕ)=2*3 by decide,mul_pow,show (3:ℕ)^h=3^(h-1)*3 by
        rw [← pow_succ,Nat.sub_add_cancel hh]]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hk

lemma grow_two {l h : ℕ} (hh : 1 ≤ h) (hl : 8*h ≤ l) :
    2*(2*l).choose (h-1) ≤ l.choose (2*h-1) :=
  grow hh hl (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))

lemma grow_big {l h : ℕ} (hh : 32 ≤ h) (hl : 8*h ≤ l) :
    200*(2*l).choose (h-1) ≤ l.choose (2*h-1) := by
  apply grow (by omega) hl
  rw [← Nat.add_sub_of_le (show 31 ≤ h-1 by omega),pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

open Finset

def mag (P s : ℕ) := (P/s).choose (s-1)
def subtotal (P v r : ℕ) := ∑ i ∈ range (r+1), mag P (v*2^i)

lemma mag_prod {P s l : ℕ} (hs : 0 < s) (he : P = s*l) :
    mag P s = l.choose (s-1) := by
  rw [mag,he,Nat.mul_div_cancel_left _ hs]

lemma mag_zero {P s : ℕ} (hs : P < s*(s-1)) : mag P s = 0 := by
  apply Nat.choose_eq_zero_of_lt
  rw [Nat.div_lt_iff_lt_mul (by nlinarith : 0 < s),mul_comm]
  exact hs

lemma mag_grow {P s : ℕ} (hs : 0 < s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    2*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod hs (show P = s*(2*l) by rw [he];ring)]
  apply grow_two hs
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
  rw [← he]
  convert hl using 1
  ring

lemma mag_grow_big {P s : ℕ} (hs : 32 ≤ s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    200*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod (by omega : 0 < s)
    (show P = s*(2*l) by rw [he];ring)]
  apply grow_big hs
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
  rw [← he]
  convert hl using 1
  ring

lemma subtotal_le {P v r : ℕ} (hv : 0 < v) (hd : v*2^r ∣ P) (hl : 4*(v*2^r)^2 ≤ P) :
    subtotal P v r ≤ 2*mag P (v*2^r) := by
  induction r with
  | zero => simp [subtotal]; omega
  | succ r ih =>
    rw [show v*2^(r+1)=2*(v*2^r) by ring] at hd hl ⊢
    have h := mag_grow (by positivity) hd hl
    have hh := ih (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
    rw [subtotal,sum_range_succ, show v*2^(r+1)=2*(v*2^r) by ring]
    unfold subtotal at hh
    omega

lemma subtotal_ge {P v r i : ℕ} (hi : i ≤ r) :
    mag P (v*2^i) ≤ subtotal P v r :=
  single_le_sum (f := fun j => mag P (v*2^j)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

lemma subtotal_cut {P v r i : ℕ} (hi : i ≤ r)
    (hl : P < (2*(v*2^i))*(2*(v*2^i)-1)) :
    subtotal P v r = subtotal P v i := by
  induction r,hi using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have h : 2*(v*2^i) ≤ v*2^(r+1) := by
      rw [show 2*(v*2^i) = v*2^(i+1) by ring]
      gcongr;norm_num
    have hh := mag_zero (hl.trans_le (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)))
    rw [subtotal,sum_range_succ,hh,add_zero]
    exact ih

lemma subtotal_base {P v r : ℕ} : mag P v ≤ subtotal P v r := by
  simpa using subtotal_ge (P := P) (v := v) (Nat.zero_le r)

lemma subtotal_tail {P v r : ℕ} :
    subtotal P v (r+1) = mag P v + subtotal P (2*v) r := by
  rw [subtotal,sum_range_succ',subtotal,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show v*2^(i+1)=2*v*2^i by ring]

lemma mag_base_le {P v r : ℕ} (hv : 0 < v) (hd : v*2^r ∣ P) (hl : 4*(v*2^r)^2 ≤ P) :
    mag P v ≤ mag P (v*2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show v*2^(r+1)=2*(v*2^r) by ring] at hd hl ⊢
    have h := mag_grow (by positivity) hd hl
    have hh := ih (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
    omega

lemma opposite {P v a c i r : ℕ} (hv : 0 < v) (hi : i ≤ r) (he : v*2^i = 2*c)
    (ha : 256 ≤ a) (hc : a < 2*c) (hc' : c < a) (hP : P = 4*a*(2*c)) :
    100*subtotal P v r < 99*mag P a := by
  have hh := H_both ha hc hc'
  have hg : mag P a = H a (2*c) := mag_prod (by omega) (by rw [hP];ring)
  rw [hg]
  apply lt_of_le_of_lt _ hh
  apply Nat.mul_le_mul_left
  have h0 : 0 < c := by omega
  have hx : P < (2*(v*2^i))*(2*(v*2^i)-1) := by
    rw [he,hP,show 2*(2*c)=4*c by ring]
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 2*a < 4*c-1 by omega) (by omega : 0 < 4*c)]
  have h2 : mag P (2*c) = H (2*c) a := mag_prod (by omega) (by rw [hP];ring)
  rw [subtotal_cut hi hx]
  cases i with
  | zero =>
    simp only [pow_zero,mul_one] at he
    simp [subtotal,he,h2]
  | succ i =>
    have h1 : v*2^i = c := by rw [pow_succ,← mul_assoc] at he;omega
    have hd : v*2^i ∣ P := ⟨8*a,by rw [h1,hP];ring⟩
    have hl : 4*(v*2^i)^2 ≤ P := by rw [h1,hP];nlinarith
    have h3 := subtotal_le hv hd hl
    rw [h1,mag_prod h0 (show P = c*(4*(2*a)) by rw [hP];ring)] at h3
    rw [subtotal,sum_range_succ,he,h2,add_comm]
    exact Nat.add_le_add_left h3 _

lemma main_term {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^(i+1) = a) (ha : 256 ≤ a) (hab : a < b) (hP : P = 4*a*b) :
    mag P a ≤ subtotal P v r ∧ 200*mag P v ≤ mag P a := by
  refine ⟨he ▸ subtotal_ge (P := P) (v := v) hi,?_⟩
  rw [show v*2^(i+1)=2*(v*2^i) by ring] at he
  have hd : 2*(v*2^i) ∣ P := ⟨4*b, by rw [he,hP];ring⟩
  have hl : 4*(2*(v*2^i))^2 ≤ P := by rw [he,hP];nlinarith
  have h1 := mag_grow_big (by omega) hd hl
  have h2 := mag_base_le hv (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
  rw [he] at h1
  omega

lemma dyad_split {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) :
    ∃ i ≤ s, t*2^i < 2*2^(s-i) ∧ 2^(s-i) < 2*(t*2^i) ∧ t*2^i ≠ 2^(s-i) ∨
      (i = 0 ∧ 2*2^s ≤ t) := by
  have ex : ∃ i, 2^(s-i) < 2*(t*2^i) :=
    ⟨s, by rw [Nat.sub_self,pow_zero];nlinarith [show 0 < 2^s by positivity]⟩
  let i := Nat.find ex
  have hi : i ≤ s := Nat.find_min' ex (by rw [Nat.sub_self,pow_zero];nlinarith [show 0 < 2^s by positivity])
  have hs : 2^(s-i) < 2*(t*2^i) := Nat.find_spec ex
  refine ⟨i,hi,?_⟩
  by_cases hz : i = 0 ∧ 2*2^s ≤ t
  · exact Or.inr hz
  have hn : ∀ n : ℕ, ¬3 ∣ 2^n := fun n h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hd : 3 ∣ t*2^i := dvd_mul_of_dvd_left h3 _
  refine Or.inl ⟨?_,hs, fun he => hn _ (he ▸ hd)⟩
  by_cases h0 : i = 0
  · simp [h0] at hz ⊢;omega
  have hh : ¬2^(s-(i-1)) < 2*(t*2^(i-1)) := Nat.find_min ex (show i-1 < i by omega)
  rw [show s-(i-1)=s-i+1 by omega,pow_succ',show 2*(t*2^(i-1))=t*2^i by
    rw [← mul_assoc,mul_comm 2 t,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i)]] at hh
  exact lt_of_le_of_ne (le_of_not_gt hh) (fun he => hn (s-i+1) (by rw [pow_succ',← he];exact hd))

lemma dyad_large {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) (hts : t < 2^s)
    (hl : 524288 ≤ t*2^(s+3)) :
    subtotal (t*2^(s+3)) t (s+3) ≠ subtotal (t*2^(s+3)) 2 (s+2) + 2*mag (t*2^(s+3)) t := by
  obtain ⟨i,hi,h⟩ := dyad_split (s := s) ht h3
  rcases h with ⟨hu,hv,hn⟩ | ⟨_,h⟩
  · let x := t*2^i
    let y := 2^(s-i)
    let P := t*2^(s+3)
    have he : P = 4*x*(2*y) := by
      dsimp [P,x,y]
      rw [pow_add,← Nat.add_sub_of_le hi] -- replace s by i+(s-i)
      rw [Nat.add_sub_cancel_left,pow_add]
      ring
    change 524288 ≤ P at hl
    change x < 2*y at hu
    change y < 2*x at hv
    change x ≠ y at hn
    have ht0 : 0 < t := by omega
    change subtotal P t (s+3) ≠ subtotal P 2 (s+2) + 2*mag P t
    rcases lt_or_gt_of_ne hn.symm with hlt | hgt
    · have hx : 256 ≤ x := by nlinarith [Nat.mul_le_mul_left x hlt.le]
      have hi0 : 0 < i := by
        by_contra! hn
        have hz : i = 0 := by omega
        simp [x,y,hz] at hlt hv
        omega
      have h1 := opposite (by decide : 0 < 2) (by omega : s-i ≤ s+2) (rfl : 2*2^(s-i)=2*y)
        hx hu (by omega) he
      have h2 := main_term ht0 (by omega : i-1+1 ≤ s+3)
        (show t*2^(i-1+1)=x by rw [Nat.sub_add_cancel hi0]) hx hu he
      omega
    · have he' : P = 4*y*(2*x) := by rw [he];ring
      have hy : 256 ≤ y := by nlinarith [Nat.mul_le_mul_left y hgt.le]
      have hi' : 1 ≤ s-i := by
        by_contra! hn
        have hz : s-i=0 := by omega
        simp [y,hz] at hy
      have h1 := opposite ht0 (by omega : i+1 ≤ s+3)
        (show t*2^(i+1)=2*x by dsimp [x];ring) hy hv (by omega) he'
      have h2 := subtotal_ge (P := P) (v := 2) (by omega : s-i-1 ≤ s+2)
      rw [show 2*2^(s-i-1)=y by rw [← pow_succ',Nat.sub_add_cancel hi']] at h2
      omega
  · omega
