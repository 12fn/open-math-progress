import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace Wave
open Finset Classical
noncomputable section

theorem major_control {N R u H Q L A : ℕ} (n : ℕ)
    (hl : 0 < L) (hh : L^2 ∣ H) (hrl : L^21 ≤ R) (hn : 0 < N) (hn' : H^4 ≤ N)
    (hr : 0 < R) (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u)
    (ha : 2660*170240*A^2 ≤ 32^2*L) :
    (A:ℝ)*(∑ k ∈ major N R, phaseTerm H Q N n u k) ≤ 32*H*Q^6 := by
  have h := major_pointwise (Q := Q) n hl hh hrl hn hn' hr hu hd
  have he : (2660:ℝ)*170240*A^2 ≤ 32^2*L := by exact_mod_cast ha
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (A:ℝ)),
    mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ H^2*Q^12)]

theorem major_subset (N R : ℕ) : major N R ⊆ range N := by
  intro k hk
  obtain ⟨_,_,he⟩ := mem_biUnion.mp hk
  exact (mem_filter.mp he).1

theorem width_mul {Q D R t : ℕ} (hd : 0 < D) (hr : 0 < R) (ht : t ∈ range (width Q D R)) :
    t*D*R^3 ≤ Q^2 := by
  rw [mul_assoc]
  exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.le_of_lt_succ (mem_range.mp ht))


theorem minor_necessary {n H Q N K b j : ℕ} (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2)
    (hh : 8*K^2*(radius b).factorial*(radius b)^3 ≤ H)
    (hj : radius b ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) (hn : n ∈ failures Q K)
    (ha : 2660*170240*(scaleL K j)^2 ≤ 32^2*2^b) (hd : (2^b)^2 ∣ H) :
    ∃ u : ℕ, u*(radius b)^3 ≤ Q^2 ∧ (radius b).factorial ∣ u ∧
      32*(H:ℝ)*Q^6 ≤ scaleL K j * ∑ k ∈ minor N b, phaseTerm H Q N n u k := by
  obtain ⟨t,ht,hw⟩ := large_change (radius_pos b) hk he hN hh hj hl hn
  let u := t*(radius b).factorial
  have hu : u*(radius b)^3 ≤ Q^2 := width_mul (Nat.factorial_pos _) (radius_pos b) ht
  refine ⟨u,hu,dvd_mul_left _ _,?_⟩
  have h₀ : 0 < N := by
    have := mem_range.mp (mem_filter.mp hn).1
    omega
  have h₁ : H^4 ≤ N := by
    rw [hN,he,← pow_mul]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have h₂ : (2^b)^21 ≤ radius b := by rw [← pow_mul,mul_comm]; exact le_rfl
  have h₃ := major_control (Q := Q) n (by positivity) hd h₂ h₀ h₁ (radius_pos b)
    (show u*(radius b)^3 ≤ N by omega) (fun q hq => dvd_mul_of_dvd_right
      (Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) t) ha
  have h₄ : (H:ℝ)*Q^4 + scaleL K j * (W H Q N n:ℝ) ≤
      scaleL K j * (W H Q N (n+u):ℝ) := by exact_mod_cast hw
  have h₅ := phase_sum H Q n u h₀
  rw [← sum_sdiff (major_subset N (radius b))] at h₅
  have h₆ : (N:ℝ) = 64*Q^2 := by exact_mod_cast hN
  rw [h₆] at h₅
  unfold minor
  linarith only [h₃,congrArg (fun z : ℝ => (scaleL K j:ℝ)*z) h₅,
    mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ 64*Q^2)]


theorem shift_scale {j : ℕ} (hj : 20 ≤ j) :
    2660*170240*(scaleL 32 j)^2 ≤ 32^2*2^(600*j) := by
  have h : scaleL 32 j = 2^(56+240*j) := by
    rw [scaleL,pow_add,show 2^16*32^8 = (2:ℕ)^56 by decide]
  rw [h,← pow_mul]
  have hc : 2660*170240 ≤ (2:ℕ)^29 := by decide
  apply le_trans (Nat.mul_le_mul_right _ hc)
  rw [← pow_add]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem in_window {n H : ℕ} (hn : n < H^4) (hl : H^4 ≤ 16*n) (hf : ¬GoalAt (n+1)) :
    n ∈ failures (H^2) 32 := by
  have h := Nat.pow_le_pow_left (Nat.div_mul_le_self (H^2) 32) 2
  rw [mul_pow,← pow_mul] at h
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,hf⟩
  · rwa [← pow_mul]
  · change (H^2/32)^2 * 1024 ≤ H^4 at h
    omega

theorem choose_window {n T D : ℕ} (hd : 0 < D) (hn : ((T+1)*D)^4 ≤ n) :
    ∃ H : ℕ, D ∣ H ∧ T ≤ H ∧ n < H^4 ∧ H^4 ≤ 16*n := by
  have ht (m : ℕ) : m ≤ (m*D)^4 :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨m,hm,h₀,h₁⟩ := greedy_step _ ht hn
  refine ⟨(m+1)*D,dvd_mul_left _ _,(show T ≤ m+1 by omega).trans
    (Nat.le_mul_of_pos_right _ hd),h₁,?_⟩
  have h₂ := Nat.mul_le_mul_right D (show m+1 ≤ 2*m by omega)
  rw [mul_assoc] at h₂
  have h₃ := Nat.pow_le_pow_left h₂ 4
  rw [mul_pow 2] at h₃
  exact h₃.trans (Nat.mul_le_mul_left _ h₀)


theorem large_failure {j : ℕ} (hj : 20 ≤ j) :
    ∃ X : ℕ, ∀ n ≥ X, ¬GoalAt (n+1) →
      ∃ H u : ℕ, n < H^4 ∧ H^4 ≤ 16*n ∧ u*(radius (600*j))^3 ≤ (H^2)^2 ∧
        (radius (600*j)).factorial ∣ u ∧
        32*(H:ℝ)*((H^2:ℕ):ℝ)^6 ≤ scaleL 32 j *
          ∑ k ∈ minor (64*(H^2)^2) (600*j), phaseTerm H (H^2) (64*(H^2)^2) n u k := by
  let b := 600*j
  let T := 8*32^2*(radius b).factorial*(radius b)^3 + scaleL 32 j
  let D := (2^b)^2
  refine ⟨((T+1)*D)^4,?_⟩
  intro n hn hf
  obtain ⟨H,hd,ht,hu,hl⟩ := choose_window (by unfold D; positivity) hn
  obtain ⟨u,h₁,h₂,h₃⟩ := minor_necessary (by decide) rfl rfl
    ((Nat.le_add_right ..).trans ht) (cutoff_fit hj)
    ((Nat.le_add_left ..).trans ht) (in_window hu hl hf) (shift_scale hj) hd
  exact ⟨H,u,hu,hl,h₁,h₂,h₃⟩

end
end Wave


namespace Local
open Finset Wave DivSum
noncomputable section

def psi (d a : ℕ) := e ((a:ℝ)/d)

@[simp] theorem psi_zero (d : ℕ) : psi d 0 = 1 := by simp [psi]

theorem psi_add (d a b : ℕ) : psi d (a+b) = psi d a * psi d b := by
  simp only [psi,Nat.cast_add,add_div,e_add]

theorem psi_eq {d a b : ℕ} (hd : 0 < d) (h : a ≡ b [MOD d]) :
    psi d a = psi d b := by
  have he := (e_mod hd).mpr h
  unfold psi
  rw [← one_mul (e ((b:ℝ)/d)),← he,← e_add,sub_div,sub_add_cancel]

theorem psi_cancel {d k : ℕ} (hk : 0 < k) (a : ℕ) :
    psi (k*d) (k*a) = psi d a := by
  unfold psi
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]

theorem psi_ortho {d : ℕ} (hd : 0 < d) (a : ℕ) :
    ∑ b ∈ range d, psi d (b*a) = if d ∣ a then (d:ℂ) else 0 := by
  simpa only [psi,Nat.cast_mul,mul_div_assoc,Nat.cast_zero,sub_zero,Nat.modEq_zero_iff_dvd]
    using ortho hd a 0

def G (d a : ℕ) := ∑ x ∈ range d, psi d (a*x^2)
def ev {d : ℕ} (t : ZMod d) := psi d t.val

theorem ev_nat (d : ℕ) [NeZero d] (a : ℕ) : ev (a:ZMod d) = psi d a := by
  rw [ev,ZMod.val_natCast]
  exact psi_eq (NeZero.pos d) (Nat.mod_mod _ _)

theorem sum_Z (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    ∑ x, f x = ∑ x ∈ range p, f x := by
  apply sum_bij (fun x _ => x.val)
  · intro x _
    exact mem_range.mpr (ZMod.val_lt x)
  · exact fun x _ y _ he => ZMod.val_injective p he
  · intro i hi
    exact ⟨i,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem sum_ev {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ a : ZMod p, ev (a*t) = if t = 0 then (p:ℂ) else 0 := by
  rw [sum_Z]
  have h (a : ℕ) : ev ((a:ZMod p)*t) = psi p (a*t.val) := by
    rw [← ev_nat,Nat.cast_mul,ZMod.natCast_zmod_val]
  simp_rw [h,psi_ortho (NeZero.pos p),← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]


variable {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) := ZMod p × ZMod p
def form (c : ZMod p) (v : V p) : ZMod p := v.1^2+c*v.2^2
def S (c a : ZMod p) := ∑ v : V p, ev (a*form c v)

theorem S_eq (c a : ℕ) :
    S (c:ZMod p) a = G p a * G p (a*c) := by
  unfold S form G
  rw [Fintype.sum_prod_type,sum_Z,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_Z]
  apply sum_congr rfl
  intro y _
  dsimp
  rw [← psi_add,← ev_nat]
  push_cast
  ring_nf

open Polynomial in
theorem form_surj (h₂ : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) (r : ZMod p) :
    ∃ a b : ZMod p, a^2+c*b^2 = r := by
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C c * (X^2 - C (r/c))
  have hf : f.degree = 2 := degree_X_pow 2
  have hg : g.degree = 2 := by
    unfold g; rw [degree_C_mul hc]
    exact degree_X_pow_sub_C (by decide : 0 < 2) _
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic hf hg (by
    rw [ZMod.card]; exact ((Fact.out : p.Prime).eq_two_or_odd.resolve_left h₂))
  simp [f,g,mul_sub,mul_div_cancel₀ _ hc] at he
  exact ⟨a,b,by linear_combination he⟩

theorem S_same (h₂ : p ≠ 2) {c a : ZMod p} (hc : c ≠ 0) (ha : a ≠ 0) :
    S c a = S c 1 := by
  obtain ⟨u,v,h⟩ := form_surj h₂ hc a
  let F (z : V p) : V p := (u*z.1-c*v*z.2,v*z.1+u*z.2)
  have hi : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    dsimp at e₁ e₂
    apply Prod.ext <;> dsimp <;> apply mul_left_cancel₀ ha <;> rw [← h]
    · linear_combination u*e₁+c*v*e₂
    · linear_combination -v*e₁+u*e₂
  refine Fintype.sum_bijective F ⟨hi,Finite.surjective_of_injective hi⟩ _ _ ?_
  intro z
  simp only [form,F,one_mul,← h]
  ring_nf


theorem row_count {c : ℕ} (hc : c = 1 ∨ c = 2) (h₂ : p ≠ 2) {y : ZMod p} (hy : y ≠ 0) :
    (∑ x : ZMod p, if x^2+c*y^2 = 0 then (p:ℂ) else 0) =
      (1+(chi c p:ℂ))*p := by
  have hp := (Fact.out : p.Prime)
  have h2 := nonzero_two hp h₂
  have hc' : (c:ZMod p) ≠ 0 := by rcases hc with rfl|rfl <;> simp [h2]
  by_cases hv : valid c p
  · have hsq : IsSquare (-(c:ZMod p)) := by
      rcases hc with rfl|rfl
      · simp [valid] at hv
        rw [Nat.cast_one,ZMod.exists_sq_eq_neg_one_iff]
        omega
      · simpa [ZMod.exists_sq_eq_neg_two_iff h₂,valid] using hv
    obtain ⟨r,hr⟩ := hsq
    have hr' : r ≠ 0 := by intro he; rw [he,zero_mul] at hr; exact hc' (neg_eq_zero.mp hr)
    have hn : r*y ≠ -(r*y) := by
      intro h
      exact mul_ne_zero h2 (mul_ne_zero hr' hy) (by linear_combination h)
    have he (x : ZMod p) : (if x^2+c*y^2 = 0 then (p:ℂ) else 0) =
        (if x = r*y then (p:ℂ) else 0) + (if x = -(r*y) then (p:ℂ) else 0) := by
      simp only [show x^2+c*y^2 = 0 ↔ x^2 = (r*y)^2 by
        rw [mul_pow, sq r,← hr,neg_mul,eq_neg_iff_add_eq_zero],sq_eq_sq_iff_eq_or_eq_neg]
      by_cases hx : x = r*y <;> simp [hx,hn]
    simp_rw [he]
    rw [sum_add_distrib]
    simp [chi,hv]
    ring
  · have hn (x : ZMod p) : x^2+c*y^2 ≠ 0 := by
      intro he
      apply inert_sign hc hp h₂ hv
      refine ⟨x/y,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]
      linear_combination -he
    simp [hn,chi,hv]

theorem sum_zero_ex {f : ZMod p → ℂ} {w : ℂ}
    (h : ∀ a : ZMod p, a ≠ 0 → f a = w) :
    ∑ a, f a = f 0 + ((p:ℂ)-1)*w := by
  have he (a : ZMod p) : f a = (if a = 0 then f 0 - w else 0) + w := by
    by_cases ha : a = 0 <;> simp [ha,h]
  conv_lhs => arg 2; ext a; rw [he]
  rw [sum_add_distrib]
  simp [ZMod.card]
  ring


omit [Fact p.Prime] in
theorem G_prime {c a : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime)
    (h₂ : p ≠ 2) (ha : p.Coprime a) :
    G p a * G p (a*c) = (chi c p:ℂ)*p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := nonzero_two hp h₂
  have hc' : (c:ZMod p) ≠ 0 := by rcases hc with rfl|rfl <;> simp [h2]
  have ha' : (a:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (hp.coprime_iff_not_dvd.mp ha)
  have h₁ := sum_zero_ex (f := S (c:ZMod p)) (fun _ h => S_same h₂ hc' h)
  have h₀ : S (c:ZMod p) 0 = (p:ℂ)^2 := by
    simp [S,ev,V,ZMod.card,sq]
  rw [h₀] at h₁
  have h₃ : ∑ b, S (c:ZMod p) b =
      (p:ℂ) + (p-1:ℂ) * ((1+(chi c p:ℂ))*p) := by
    unfold S
    rw [sum_comm,Fintype.sum_prod_type,sum_comm]
    simp_rw [sum_ev]
    simp only [form]
    refine (sum_zero_ex (fun _ hy => row_count hc h₂ hy)).trans ?_
    simp
  have hn : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [← S_eq,S_same h₂ hc' ha']
  apply mul_left_cancel₀ hn
  linear_combination h₃ - h₁


theorem sum_rect {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD r*s] → f i = f j)
    (g : ℕ → ℕ → ℕ)
    (hi : ∀ i < r, ∀ j < s, ∀ k < r, ∀ l < s,
      g i j ≡ g k l [MOD r*s] → i = k ∧ j = l) :
    ∑ t ∈ range (r*s), f t = ∑ i ∈ range r, ∑ j ∈ range s, f (g i j) := by
  let e (v : ℕ × ℕ) := g v.1 v.2 % (r*s)
  let T := range r ×ˢ range s
  have hm : Set.MapsTo e T (↑(range (r*s)) : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hinj : Set.InjOn e T := by
    intro v hv w hw he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    obtain ⟨h₃,h₄⟩ := mem_product.mp hw
    obtain ⟨h,h'⟩ := hi _ (mem_range.mp h₁) _ (mem_range.mp h₂) _ (mem_range.mp h₃)
      _ (mem_range.mp h₄) he
    exact Prod.ext h h'
  have hsur := surjOn_of_injOn_of_card_le e hm hinj (by simp [T])
  rw [← sum_product']
  symm
  apply sum_of_injOn e hinj hm (fun i h he => (he (hsur h)).elim)
  exact fun v _ => hf _ _ (Nat.ModEq.symm (Nat.mod_mod _ _))

theorem G_rect {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (a : ℕ) (g : ℕ → ℕ → ℕ)
    (hi : ∀ i < r, ∀ j < s, ∀ k < r, ∀ l < s,
      g i j ≡ g k l [MOD r*s] → i = k ∧ j = l) :
    G (r*s) a = ∑ i ∈ range r, ∑ j ∈ range s, psi (r*s) (a*(g i j)^2) :=
  sum_rect hr hs _ (fun _ _ h => psi_eq (by positivity) ((h.pow 2).mul_left _)) _ hi

theorem G_mult {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) (a : ℕ) :
    G (r*s) a = G r (a*s) * G s (a*r) := by
  have hi (i : ℕ) (hi : i < r) (j : ℕ) (hj : j < s) (k : ℕ) (hk : k < r)
      (l : ℕ) (hl : l < s) (he : s*i+r*j ≡ s*k+r*l [MOD r*s]) : i=k ∧ j=l := by
    have h₁ := he.of_dvd (dvd_mul_right r s)
    have h₂ := he.of_dvd (dvd_mul_left s r)
    simp only [Nat.ModEq,Nat.add_mul_mod_self_left] at h₁
    rw [add_comm,add_comm (s*k)] at h₂
    simp only [Nat.ModEq,Nat.add_mul_mod_self_left] at h₂
    exact ⟨(Nat.ModEq.cancel_left_of_coprime hc (show s*i ≡ s*k [MOD r] from h₁)).eq_of_lt_of_lt hi hk,
      (Nat.ModEq.cancel_left_of_coprime hc.symm (show r*j ≡ r*l [MOD s] from h₂)).eq_of_lt_of_lt hj hl⟩
  rw [G_rect hr hs a (fun i j => s*i+r*j) hi,G,G,sum_mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  rw [show a*(s*i+r*j)^2 = s*(a*s*i^2)+r*(a*r*j^2)+(r*s)*(2*a*i*j) by ring]
  refine (psi_eq (by positivity) (Nat.add_mul_mod_self_left ..)).trans ?_
  rw [psi_add,psi_cancel hr,mul_comm r s,psi_cancel hs]


theorem G_square {q a l : ℕ} (hq : q.Prime) (h₂ : q ≠ 2) (hl : 0 < l)
    (ha : q.Coprime a) :
    G (q*l*q) a = (q:ℂ)*G l a := by
  let d := q*l
  have hd : 0 < d := Nat.mul_pos hq.pos hl
  have h₀ : q ∣ d := dvd_mul_right ..
  have hi (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < d)
      (t : ℕ) (ht : t < q) (he : i+d*j ≡ k+d*t [MOD d*q]) : i=k ∧ j=t := by
    have h := he.eq_of_lt_of_lt (digit_lt hi hj) (digit_lt hk ht)
    have hik := congrArg (· % d) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at hik
    rw [hik] at h
    exact ⟨hik,Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)⟩
  have he (i j : ℕ) :
      psi (d*q) (a*(i+d*j)^2) = psi (d*q) (a*i^2) * psi q (j*(2*a*i)) := by
    rw [show a*(i+d*j)^2 = a*i^2+d*(j*(2*a*i))+(d*q)*(a*l*j^2) by unfold d; ring]
    refine (psi_eq (by have := hq.pos; positivity) (Nat.add_mul_mod_self_left ..)).trans ?_
    rw [psi_add,psi_cancel hd]
  have hu : q.Coprime (2*a) := ((Nat.coprime_primes hq Nat.prime_two).mpr h₂).mul_right ha
  have ht (i : ℕ) : q ∣ 2*a*i ↔ q ∣ i :=
    ⟨hu.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  rw [G_rect hd hq.pos a (fun i j => i+d*j) hi]
  simp_rw [he,← mul_sum,psi_ortho hq.pos,ht,mul_ite,mul_zero]
  rw [← sum_filter,G,mul_sum]
  symm
  apply sum_bij (fun i _ => q*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hq.pos),
      dvd_mul_right ..⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq.pos e
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    obtain ⟨j,rfl⟩ := hh
    exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hi)),rfl⟩
  · intro i _
    rw [mul_comm (q:ℂ),show d*q = q^2*l by unfold d; ring,
      show a*(q*i)^2 = q^2*(a*i^2) by ring,psi_cancel (pow_pos hq.pos _)]


theorem coprime_c {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) :
    d.Coprime c := by
  rcases hc with rfl|rfl
  · exact Nat.coprime_one_right _
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

theorem G_pair {c d a : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (ha : d.Coprime a) :
    G d a * G d (a*c) = (chi c d:ℂ)*d := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases he : d = 1
    · subst d
      have hg (a : ℕ) : G 1 a = 1 := by simp [G]
      simp [hg,chi,valid]
    obtain ⟨q,hq,m,hm⟩ := Nat.exists_prime_and_dvd he
    subst d
    have hq' := odd_dvd hd (dvd_mul_right q m)
    have hm' := odd_dvd hd (dvd_mul_left m q)
    have h₂ : q ≠ 2 := by omega
    have h₁ : q.Coprime a := ha.of_dvd_left (dvd_mul_right ..)
    have h₂' : m.Coprime a := ha.of_dvd_left (dvd_mul_left ..)
    have hlt : m < q*m := by nlinarith [hq.two_le,show 0 < m by omega]
    by_cases h : q ∣ m
    · obtain ⟨l,rfl⟩ := h
      have hl := odd_dvd hm' (dvd_mul_left l q)
      have h₃ := ih l ((Nat.le_mul_of_pos_left _ hq.pos).trans_lt hlt) hl
        (h₂'.of_dvd_left (dvd_mul_left ..))
      have hχ : (chi c q:ℂ)^2 = 1 := by unfold chi; split <;> norm_num
      rw [chi_mul c hq' hm',chi_mul c hq' hl,mul_comm q (q*l),
        G_square hq h₂ (by omega) h₁,
        G_square hq h₂ (by omega) (h₁.mul_right (coprime_c hc hq'))]
      push_cast
      linear_combination (q:ℂ)^2*h₃ - (chi c l:ℂ)*q^2*l*hχ
    · have hqm := hq.coprime_iff_not_dvd.mpr h
      have h₃ := ih m hlt hm' (h₂'.mul_right hqm.symm)
      have h₄ := G_prime hc hq h₂ (h₁.mul_right hqm)
      rw [G_mult hq.pos (by omega) hqm,G_mult hq.pos (by omega) hqm,
        mul_right_comm a c m,mul_right_comm a c q,mul_mul_mul_comm,
        h₄,h₃,chi_mul c hq' hm']
      push_cast
      ring

end
end Local
end A262954
