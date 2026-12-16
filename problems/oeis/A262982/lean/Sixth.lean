import Fifth
import Brun
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Residues
open Products Frequencies Averages Variance
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

def pairs (q : ℕ) := (range q ×ˢ range q).filter fun u =>
  u.1^2 + u.2 ≡ u.2^2 + u.1 [MOD q]

def grid (d : ℕ × ℕ) := (range (2*d.2) ×ˢ range (3*d.1)).image fun u =>
  (d.1*u.1,d.2*u.2)

lemma grid_bound (q : ℕ) : #(q.divisorsAntidiagonal.biUnion grid) ≤ 6*q*#q.divisors := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisorsAntidiagonal, 6*q := by
      apply sum_le_sum
      rintro ⟨a,b⟩ hd
      have he : a*b = q := (Nat.mem_divisorsAntidiagonal.mp hd).1
      apply card_image_le.trans
      simp only [card_product,card_range]
      rw [← he]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn Prod.fst
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨⟨d.2,(Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩,
          (Nat.mem_divisorsAntidiagonal.mp hd).2⟩
      · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
        change x = u at he
        subst u
        have h₁ : x*y = q := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have h₂ : x*v = q := (Nat.mem_divisorsAntidiagonal.mp hu).1
        have h₃ := (Nat.mem_divisorsAntidiagonal.mp hx).2
        have h₄ : 0 < x := Nat.pos_of_dvd_of_pos ⟨y,h₁.symm⟩ (by omega)
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left h₄ (h₁.trans h₂.symm))

lemma pair_bound (q : ℕ) (hq : 0 < q) : #(pairs q) ≤ 6*q*#q.divisors := by
  refine le_trans ?_ (grid_bound q)
  refine card_le_card_of_injOn (fun w => (w.1+q-w.2,w.1+w.2+q-1)) ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_coe,pairs,mem_filter,mem_product,mem_range] at h
    obtain ⟨⟨hx,hy⟩,he⟩ := h
    have hd : q ∣ (x+q-y)*(x+y+q-1) := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      replace he := (ZMod.natCast_eq_natCast_iff ..).mpr he
      push_cast at he
      rw [Nat.cast_mul,Nat.cast_sub (by omega : y ≤ x+q),
        Nat.cast_sub (by omega : 1 ≤ x+y+q)]
      push_cast
      rw [ZMod.natCast_self]
      linear_combination he
    obtain ⟨a,b,⟨i,hi⟩,⟨j,hj⟩,hab⟩ := Nat.dvd_mul.mp hd
    refine mem_biUnion.mpr ⟨(a,b),Nat.mem_divisorsAntidiagonal.mpr ⟨hab,hq.ne'⟩,
      mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,
        Prod.ext hi.symm hj.symm⟩⟩
    · change i < 2*b
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      nlinarith only [hi,hab,show x+q-y < 2*q by omega]
    · change j < 3*a
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      nlinarith only [hj,hab,show x+y+q-1 < 3*q by omega]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    simp only [mem_coe,pairs,mem_filter,mem_product,mem_range, Prod.mk.injEq] at hx hu he ⊢
    omega

lemma totient_lower (q : ℕ) (hq : 0 < q) : q ≤ #q.divisors*q.totient := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp



def pg (t q a : ℕ) := (t^2).primesLE.filter fun p => p%q = a

lemma pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
    (q:ℝ)*#(pg t q a)*Real.log t ≤ 170*(t:ℝ)^2*#q.divisors := by
  have hlt : q < t^2 := by nlinarith
  have hc : pg t q a ⊆ (range (t^2+1)).filter (fun p => p.Prime ∧ p%q = a%q) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp',by rw [← he,Nat.mod_mod]⟩
  have hp := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hc)).trans
    (HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP _ _ _ hq hlt)
  push_cast at hp
  have hft := Nat.totient_pos.mpr hq
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have hlog := Real.log_pos ht'
  have hr : Real.log t ≤ Real.log ((t:ℝ)^2/q) := by
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity),sq]
    gcongr
  have hp' := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hft) (hlog.trans_le hr))).mp hp
  have hlow : (q:ℝ) ≤ #q.divisors*(q.totient:ℝ) := by exact_mod_cast totient_lower q hq
  calc
    _ ≤ (#q.divisors*(q.totient:ℝ))*#(pg t q a)*Real.log ((t:ℝ)^2/q) := by gcongr
    _ = (#(pg t q a):ℝ)*(q.totient*Real.log ((t:ℝ)^2/q))*#q.divisors := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' (by positivity)

def pcoll (t q : ℕ) := ((t^2).primesLE ×ˢ (t^2).primesLE).filter fun p =>
  (p.1^2).totient ≡ (p.2^2).totient [MOD q]

lemma coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p,r) ∈ pcoll t q) :
    (p%q,r%q) ∈ pairs q := by
  obtain ⟨h,hφ⟩ := mem_filter.mp h
  obtain ⟨hp,hr⟩ := mem_product.mp h
  have he (y : ℕ) (hy : y ∈ (t^2).primesLE) : (y^2).totient + y = y^2 := by
    have hy' := (Nat.mem_primesLE.mp hy).2
    rw [square_weight _ hy'.pos,Nat.totient_prime hy',← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hy'.pos,sq]
  have hh : p^2+r ≡ r^2+p [MOD q] := by
    rw [← he p hp,← he r hr,add_assoc,add_assoc,add_comm r p]
    exact hφ.add_right _
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (Nat.mod_lt _ hq)⟩,?_⟩
  have h1 := Nat.mod_modEq p q
  have h2 := Nat.mod_modEq r q
  exact ((h1.pow 2).add h2).trans (hh.trans ((h2.pow 2).add h1).symm)


lemma pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
    (q:ℝ)*#(pcoll t q)*(Real.log t)^2 ≤ 173400*(t:ℝ)^4*(#q.divisors:ℝ)^3 := by
  have hs : pcoll t q ⊆ (pairs q).biUnion fun u => pg t q u.1 ×ˢ pg t q u.2 := by
    rintro ⟨p,r⟩ h
    obtain ⟨hp,hr⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_biUnion.mpr ⟨_,coll_residue hq h,mem_product.mpr
      ⟨mem_filter.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hr,rfl⟩⟩⟩
  have h := (card_le_card hs).trans card_biUnion_le
  simp only [card_product] at h
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  calc
    _ = (#(pcoll t q):ℝ)*(q*Real.log t)^2 := by ring
    _ ≤ (∑ i ∈ pairs q, (#(pg t q i.1):ℝ)*#(pg t q i.2))*(q*Real.log t)^2 := by gcongr
    _ ≤ ∑ _ ∈ pairs q, (170*(t:ℝ)^2*#q.divisors)^2 := by
      rw [sum_mul]
      refine sum_le_sum fun u _ => ?_
      rw [show (#(pg t q u.1):ℝ)*#(pg t q u.2)*(q*Real.log t)^2 =
         (q*#(pg t q u.1)*Real.log t)*(q*#(pg t q u.2)*Real.log t) by ring,
        sq (170*(t:ℝ)^2*#q.divisors)]
      have := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
      exact mul_le_mul (pg_bound ht hq hqt _) (pg_bound ht hq hqt _) (by positivity) (by positivity)
    _ = (#(pairs q):ℝ)*(170*(t:ℝ)^2*#q.divisors)^2 := by simp
    _ ≤ (6*(q:ℝ)*#q.divisors)*(170*(t:ℝ)^2*#q.divisors)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast pair_bound q hq
    _ = _ := by ring


variable {q : ℕ} [NeZero q]

def centre (N : ℕ) (a : ZMod q) : ZMod N := ↑(a.val*(N/q))

lemma centre_phase (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
    phase (centre N a) j = phase a j := by
  have hn : (q:ℂ)*((N/q:ℕ):ℂ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [phase,centre,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,
    phase,← ZMod.natCast_zmod_val a,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  congr 1
  push_cast
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne N) (by exact_mod_cast NeZero.ne q)]
  simp only [ZMod.natCast_zmod_val]
  linear_combination 2*Real.pi*Complex.I*j*a.val*hn

lemma phase_freq (k l : ZMod N) (j : ℕ) :
    phase (k+l) j = phase k j * phase l j := by
  simp [phase,mul_add,AddChar.map_add_eq_mul]

lemma phase_reduced (k : ZMod N) (x : ℕ) : phase k (x%N) = phase k x := by
  simp only [phase,ZMod.natCast_mod]

lemma ortho_mod (x y : ℕ) :
    ∑ k : ZMod q, phase k x * conj (phase k y) = if x ≡ y [MOD q] then (q:ℂ) else 0 := by
  have h := (ortho
    (Nat.mod_lt x (NeZero.pos q)) (Nat.mod_lt y (NeZero.pos q)))
  simp only [phase_reduced] at h
  rw [h]
  split <;> split <;> first | rfl | contradiction

noncomputable def primeSum (t : ℕ) (k : ZMod N) := wave (t^2).primesLE (fun p => (p^2).totient) k
noncomputable def triSum (t : ℕ) (k : ZMod N) := wave (Icc 1 (t^2)) tri k

lemma binary_split (t : ℕ) (k : ZMod N) : binary t k = primeSum t k * triSum t k := by
  simp only [binary,primeSum,triSum,wave,Products.P,sum_product,sum_mul_sum,Q,phase_add]

lemma prime_pair (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
    ‖∑ a : ZMod q, phase (centre N a + b) x * conj (phase (centre N a + b) y)‖ =
    if x ≡ y [MOD q] then (q:ℝ) else 0 := by
  have hh (a : ZMod q) : phase (centre N a + b) x * conj (phase (centre N a + b) y) =
      phase a x * conj (phase a y) * (phase b x * conj (phase b y)) := by
    simp only [phase_freq,centre_phase hd,map_mul]
    ring
  simp_rw [hh]
  rw [← sum_mul,ortho_mod,norm_mul,norm_mul,Complex.norm_conj,phase_norm,phase_norm]
  split <;> simp


lemma prime_average (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
    ∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2 ≤ (q:ℝ)*#(pcoll t q) := by
  let T := (t^2).primesLE
  have he (k : ZMod N) :
      ((‖primeSum t k‖^2:ℝ):ℂ) =
      ∑ u ∈ T ×ˢ T, phase k (u.1^2).totient * conj (phase k (u.2^2).totient) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',primeSum,wave,map_sum,sum_mul_sum,sum_product]
  have h := (Complex.norm_real (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2))
  rw [Real.norm_of_nonneg (by positivity)] at h
  rw [← h,Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  simp_rw [prime_pair hd]
  rw [pcoll,← sum_boole,mul_sum]
  apply sum_le_sum
  intro u _
  split <;> simp

theorem primes_on_arcs (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2)*(Real.log t)^2 ≤
      173400*(t:ℝ)^4*(#q.divisors:ℝ)^3 :=
  (mul_le_mul_of_nonneg_right (prime_average hd b t) (sq_nonneg _)).trans
    (pcoll_bound ht (NeZero.pos _) hqt)

#print axioms primes_on_arcs
