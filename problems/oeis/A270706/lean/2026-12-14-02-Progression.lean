import Local
import Gap
namespace A270706
open OMA.S_oeis_a270706

def G (x : ℕ) := 4*x^3*(x+1)
def Q (s : ℕ) := 1+2*s^2
def V (s a b x : ℕ) := (Q s)^2*(a^2+2*b^2)+G x

lemma gap_G {s x : ℕ} (hs : 0 < s) :
    G (x+s) ≤ G x + 28*s*(x+s)^3 := by
  unfold G
  have h1 : s^3 ≤ s^4 := by exact Nat.pow_le_pow_right hs (by decide)
  have h2 : x*s^2 ≤ x*s^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide))
  have h3 : x^2*s ≤ x^2*s^2 := Nat.mul_le_mul_left _ (by nlinarith)
  linarith [Nat.zero_le (x^3*s),Nat.zero_le (x^2*s^2),Nat.zero_le (x*s^3),Nat.zero_le (s^4)]

lemma G_mono {x y : ℕ} (h : x ≤ y) : G x ≤ G y := by unfold G; gcongr

lemma Q_upper {s : ℕ} (hs : 0 < s) : Q s ≤ 3*s^2 := by
  unfold Q; nlinarith

lemma base_V {s a b x : ℕ} (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) (hx : x ≤ s) :
    V s a b x ≤ 35*s^6 := by
  calc
    _ ≤ (3*s^2)^2*(s^2+2*s^2)+4*s^3*(2*s) := by
      have hx1 : x+1 ≤ 2*s := by omega
      have hq := Q_upper hs
      unfold V G
      gcongr
    _ = 27*s^6+8*s^4 := by ring
    _ ≤ _ := by linarith [Nat.pow_le_pow_right hs (show 4 ≤ 6 by decide)]

lemma max_step (f : ℕ → ℕ) (D y s : ℕ) (hs : 0 < s) (h0 : f y ≤ D)
    (hf : ∀ j, j ≤ f j) :
    ∃ a : ℕ, y ≤ a ∧ a ≡ y [MOD s] ∧ f a ≤ D ∧ D < f (a+s) := by
  obtain ⟨k,hk,hk'⟩ := pick_level (fun k => f (s*k+y)) D (by simpa using h0)
    ⟨D+1,by exact lt_of_lt_of_le (by nlinarith) (hf (s*(D+1)+y))⟩
  exact ⟨s*k+y,by omega,Nat.ModEq.modulus_mul_add,hk,by
    rw [show s*k+y+s = s*(k+1)+y by ring]
    exact hk'⟩


lemma V_bounds (s a b x : ℕ) :
    (a^2 ≤ V s a b x) ∧ (b^2 ≤ V s a b x) ∧ x^4 ≤ V s a b x := by
  have hg : x^4 ≤ G x := by unfold G; nlinarith [Nat.zero_le (x^3),Nat.zero_le (x^4)]
  have hq : 1 ≤ Q s := by unfold Q; omega
  have h := le_mul_of_one_le_left (Nat.zero_le (a^2+2*b^2)) (one_le_pow₀ hq (n := 2))
  unfold V
  omega

lemma b_bound {s a b b₀ x t : ℕ} (hs : 0 < s) (ht : 0 < t) (hb : b₀ ≤ s)
    (hv : V s a b x < V s (a+s) b₀ x) (ha : a ≤ t^8) : b ≤ 2*s*t^4 := by
  unfold V at hv
  have hi := lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hv) (Nat.zero_le _)
  have h1 : s^2 ≤ s^2*t^8 := le_mul_of_one_le_right (by omega) (one_le_pow₀ ht)
  have h2 : a*s ≤ s^2*t^8 := by
    rw [mul_comm (s^2)]
    exact Nat.mul_le_mul ha (by nlinarith)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by omega)
  nlinarith [Nat.pow_le_pow_left hb 2]

lemma x_bound {s a b x x₀ t : ℕ} (hs : 0 < s) (ht : 0 < t) (hx : x₀ ≤ s)
    (hv : V s a b x < V s a (b+s) x₀) (hb : b ≤ 2*s*t^4) : x ≤ 4*s^2*t := by
  have hxg : x^4 ≤ G x := by unfold G; nlinarith [Nat.zero_le (x^3),Nat.zero_le (x^4)]
  have hsg : G x₀ ≤ 8*s^4 := by
    apply (G_mono hx).trans
    unfold G
    nlinarith [Nat.pow_le_pow_right hs (show 3 ≤ 4 by decide)]
  have hp : s^2 ≤ s^2*t^4 := le_mul_of_one_le_right (by omega) (one_le_pow₀ ht)
  have hp' : 4*s*b+2*s^2 ≤ 10*s^2*t^4 := by nlinarith [Nat.mul_le_mul_left s hb]
  have h : Q s ^ 2 * (4*s*b+2*s^2) ≤ (3*s^2)^2*(10*s^2*t^4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Q_upper hs) 2) hp'
  have h4 : s^4 ≤ s^8*t^4 := le_trans (Nat.pow_le_pow_right hs (by decide : 4 ≤ 8))
    (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ ht))
  have h6 := Nat.mul_le_mul_right (t^4) (Nat.pow_le_pow_right hs (by decide : 6 ≤ 8))
  unfold V at hv
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by omega)
  linarith [Nat.zero_le (s^8*t^4)]


lemma greedy_V {s a₀ b₀ x₀ t D : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : a₀ ≤ s) (hb : b₀ ≤ s) (hx : x₀ ≤ s)
    (hd : 35*s^6 ≤ D) (hl : D ≤ t^16) :
    ∃ a b x, a₀ ≤ a ∧ b₀ ≤ b ∧ x₀ ≤ x ∧ a ≡ a₀ [MOD s] ∧
      b ≡ b₀ [MOD s] ∧ x ≡ x₀ [MOD s] ∧
      V s a b x ≤ D ∧ D ≤ V s a b x + 3500*s^7*t^3 := by
  obtain ⟨a,ha1,ea,ha2,ha3⟩ := max_step (fun a => V s a b₀ x₀) D a₀ s hs
    ((base_V hs ha hb hx).trans hd) (fun j =>
      (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans (V_bounds ..).1)
  obtain ⟨b,hb1,eb,hb2,hb3⟩ := max_step (fun b => V s a b x₀) D b₀ s hs ha2
    (fun j => (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans (V_bounds ..).2.1)
  obtain ⟨x,hx1,ex,hx2,hx3⟩ := max_step (fun x => V s a b x) D x₀ s hs hb2
    (fun j => (Nat.le_self_pow (by decide : 4 ≠ 0) j).trans (V_bounds ..).2.2)
  have au : a ≤ t^8 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [← pow_mul]
    exact (V_bounds ..).1.trans (ha2.trans hl)
  have bu := b_bound hs ht hb (hb2.trans_lt ha3) au
  have xu := x_bound hs ht hx (hx2.trans_lt hb3) bu
  have hxs : x+s ≤ 5*s^2*t := by
    have hs' : s ≤ s^2*t := (show s ≤ s^2 by nlinarith).trans
      (le_mul_of_one_le_right (Nat.zero_le _) ht)
    linarith
  have hg : 28*s*(x+s)^3 ≤ 3500*s^7*t^3 := by
    exact (Nat.mul_le_mul_left (28*s) (Nat.pow_le_pow_left hxs 3)).trans (by ring_nf; omega)
  refine ⟨a,b,x,ha1,hb1,hx1,ea,eb,ex,hx2,?_⟩
  have hg' := gap_G (x := x) hs
  unfold V at hx3 ⊢
  omega


lemma V_mod {n s a b x a₀ b₀ x₀ : ℕ} (ea : a ≡ a₀ [MOD s])
    (eb : b ≡ b₀ [MOD s]) (ex : x ≡ x₀ [MOD s])
    (he : (a₀:ℤ)^2+2*(b₀:ℤ)^2 ≡ shift n x₀ [ZMOD (s:ℤ)]) :
    V s a b x ≡ 8*n+1 [MOD s] := by
  have eq : Q s ≡ 1 [MOD s] := by
    unfold Q
    rw [add_comm,show 2*s^2=s*(2*s) by ring]
    exact Nat.ModEq.modulus_mul_add
  have h : V s a b x ≡ 1^2*(a₀^2+2*b₀^2)+G x₀ [MOD s] :=
    ((eq.pow 2).mul ((ea.pow 2).add ((eb.pow 2).mul_left 2))).add
      (((ex.pow 3).mul_left 4).mul (ex.add (Nat.ModEq.refl 1)))
  apply h.trans
  rw [Nat.modEq_iff_dvd]
  unfold G
  push_cast
  rw [Int.modEq_iff_dvd] at he
  unfold shift at he
  convert he using 1
  ring

lemma V_rep {a b s x m : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hx : 0 < x) (hdiv : ¬s ∣ b) (ho : a%2 = 1) (he : V s a b x = 8*m+1) :
    DoubleRep m := by
  apply two_at_shift (x := x) (by omega) _ (rotate_twice ha hb hs hdiv ho)
  unfold shift
  unfold V G Q at he
  zify at he
  push_cast
  linear_combination -he


theorem two_near_in_class {n H t : ℕ} (hh : 0 < H) (ht : 0 < t)
    (hd : 35*(8*H)^6 ≤ 8*n+1) (hl : 8*n+1 ≤ t^16) :
    ∃ m, DoubleRep m ∧ m ≤ n ∧ m ≡ n [MOD H] ∧
      8*(n-m) ≤ 3500*(8*H)^7*t^3 := by
  obtain ⟨a₀,b₀,x₀,ha₀,ha,hb₀,hb,hx₀,hx,he⟩ := norm_residue n H hh
  have hs : 0 < 8*H := by omega
  obtain ⟨a,b,x,ha1,hb1,hx1,ea,eb,ex,hv,hg⟩ :=
    greedy_V hs ht ha hb.le hx hd hl
  have hvmod := V_mod ea eb ex he
  have hnd : ¬8*H ∣ b := by
    intro hd'
    have := Nat.le_of_dvd hb₀ ((eb.dvd_iff dvd_rfl).mp hd')
    omega
  have ho : a%2 = 1 := by
    have h := Int.ModEq.of_dvd (show (8:ℤ) ∣ ((8*H:ℕ):ℤ) by simp) he
    unfold Int.ModEq at h
    rw [shift_mod] at h
    have hp := (pair_parity h).1
    have ha' := Nat.ModEq.of_dvd (show 2 ∣ 8*H by omega) ea
    unfold Nat.ModEq at ha'
    omega
  have h8 := Nat.ModEq.of_dvd (show 8 ∣ 8*H by simp) hvmod
  unfold Nat.ModEq at h8
  let m := V (8*H) a b x / 8
  have em : V (8*H) a b x = 8*m+1 := by unfold m; omega
  refine ⟨m, V_rep (by omega : 0 < a) (by omega : 0 < b) hs
    (by omega : 0 < x) hnd ho em, by omega, ?_,by omega⟩
  rw [em,Nat.modEq_iff_dvd] at hvmod
  rw [Nat.modEq_iff_dvd]
  push_cast at hvmod
  apply Int.dvd_of_mul_dvd_mul_left (by decide : (8:ℤ) ≠ 0)
  convert hvmod using 1
  ring

end A270706
