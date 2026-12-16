import LocalProof
open OMA.S_oeis_a262982 Finset
namespace Sun262982.LocalCounts

variable {p : ℕ} [hp : Fact p.Prime]

def lines (a b : ZMod p) : Finset (ZMod p) :=
  univ.filter fun l => 2+l^2 ≠ 0 ∧ 2*a+b*l ≠ 0

lemma sq_fibre {s : Finset (ZMod p)} (h : ∀ u ∈ s, ∀ v ∈ s, u^2 = v^2) :
    #s ≤ 2 := by
  rcases eq_empty_or_nonempty s with rfl|⟨u,hu⟩
  · simp
  apply le_trans _ (card_le_two (a := u) (b := -u))
  exact card_le_card fun v hv => by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (h v hv u hu)

lemma lines_count {a b : ZMod p} (ha : a ≠ 0) (h2 : (2:ZMod p) ≠ 0) :
    p-3 ≤ #(lines a b) := by
  let S := univ.filter fun l : ZMod p => 2+l^2 = 0
  let T := univ.filter fun l : ZMod p => 2*a+b*l = 0
  have hs : #S ≤ 2 := sq_fibre fun _ h _ h' =>
    add_left_cancel ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have ht : #T ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    have hb : b ≠ 0 := by
      intro hz
      have he := (mem_filter.mp hl).2
      rw [hz,zero_mul,add_zero] at he
      exact mul_ne_zero h2 ha he
    exact mul_left_cancel₀ hb (add_left_cancel
      ((mem_filter.mp hl).2.trans (mem_filter.mp hm).2.symm))
  have he : lines a b = univ \ (S ∪ T) := by ext; simp [lines,S,T]
  have hc := le_card_sdiff (S ∪ T) univ
  rw [card_univ,ZMod.card] at hc
  rw [he]
  have := card_union_le S T
  omega

def conicPts (c : ZMod p) := univ.filter fun w : ZMod p × ZMod p =>
  2*w.1^2+w.2^2 = c

def step (a b l : ZMod p) := -(2*(2*a+b*l))/(2+l^2)

lemma conic_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-3 ≤ #(conicPts c) := by
  obtain ⟨a,b,he,ha,_⟩ := conic h2 h3 c hc
  apply le_trans (lines_count (b := b) ha h2)
  refine card_le_card_of_injOn (fun l => (a+step a b l,b+l*step a b l)) ?_ ?_
  · intro l hl
    obtain ⟨hd,_⟩ := (mem_filter.mp hl).2
    have h : step a b l * (2+l^2) = -(2*(2*a+b*l)) := div_mul_cancel₀ _ hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change 2*(a+step a b l)^2+(b+l*step a b l)^2 = c
    linear_combination he + step a b l * h
  · intro l hl m _ h
    obtain ⟨hd,hn⟩ := (mem_filter.mp hl).2
    have hs : step a b l ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 hn)) hd
    simp only [Prod.mk.injEq,add_right_inj] at h
    apply mul_right_cancel₀ hs
    exact h.2.trans (by rw [h.1])

def goodPts (c : ZMod p) := (conicPts c).filter fun w => w.1 ≠ 0 ∧ w.1 ≠ -1

lemma good_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-7 ≤ #(goodPts c) := by
  let bad := (conicPts c).filter fun w => ¬(w.1 ≠ 0 ∧ w.1 ≠ -1)
  have hu : #bad ≤ 2*#({0,-1} : Finset (ZMod p)) := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    · intro w hw
      have := (mem_filter.mp hw).2; simp; tauto
    intro t _
    let s := univ.filter fun u : ZMod p => 2*t^2+u^2 = c
    apply le_trans _ (sq_fibre (s := s) fun _ h _ h' =>
      add_left_cancel ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_coe,mem_filter,bad,conicPts] at h
      obtain ⟨⟨⟨_,he⟩,_⟩,rfl⟩ := h
      exact mem_filter.mpr ⟨mem_univ _,he⟩
    · exact fun _ h _ h' he => Prod.ext
        ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) he
  have he : #(goodPts c)+#bad = #(conicPts c) := card_filter_add_card_filter_not _
  have := conic_count c hc h2 h3
  have := card_le_two (a := (0:ZMod p)) (b := -1)
  omega


def C (n : ℕ) (x : ZMod p) := 8*((n:ZMod p)-x^4)+3
def goodX (p n : ℕ) [Fact p.Prime] := univ.filter fun x : ZMod p => C n x ≠ 0

lemma goodX_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) : p-4 ≤ #(goodX p n) := by
  let bad := univ.filter fun x : ZMod p => ¬C n x ≠ 0
  have hh : #(bad.image (fun x => x^2)) ≤ 2 := by
    apply sq_fibre
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have he := (not_not.mp (mem_filter.mp hx).2).trans (not_not.mp (mem_filter.mp hy).2).symm
    unfold C at he
    apply mul_left_cancel₀ (pow_ne_zero 3 h2)
    linear_combination -he
  have hu := card_le_mul_card_image (f := fun x => x^2) bad 2 (by
    intro u _
    exact sq_fibre fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have he : #(goodX p n)+#bad = #(univ : Finset (ZMod p)) :=
    card_filter_add_card_filter_not _
  rw [card_univ,ZMod.card] at he
  omega

def OK (n m : ℕ) (u : Triple) : Prop :=
  form u.1 u.2.1 u.2.2 ≡ 2*n [MOD m] ∧ (u.2.1+1).Coprime m ∧ (2*u.2.1+1).Coprime m

instance (n m : ℕ) : DecidablePred (OK n m) := fun u => by unfold OK; infer_instance

def loc (n m : ℕ) := (range m ×ˢ range m ×ˢ range m).filter (OK n m)

lemma loc_mem {n m x b z : ℕ} : (x,b,z) ∈ loc n m ↔
    (x < m ∧ b < m ∧ z < m) ∧ OK n m (x,b,z) := by
  simp [loc]

lemma to_loc {n : ℕ} (x t u : ZMod p) (h : (t,u) ∈ goodPts (C n x))
    (h2 : (2:ZMod p) ≠ 0) :
    (x.val,((t-1)/2).val,((u-1)/2).val) ∈ loc n p := by
  have he := (mem_filter.mp (mem_filter.mp h).1).2
  obtain ⟨ht,ht'⟩ := (mem_filter.mp h).2
  let b := (t-1)/2
  let z := (u-1)/2
  have hb : 2*b+1 = t := by unfold b; field_simp; ring
  have hz : 2*z+1 = u := by unfold z; field_simp; ring
  apply loc_mem.mpr
  refine ⟨⟨x.val_lt,b.val_lt,z.val_lt⟩,?_,?_,?_⟩
  · change form x.val b.val z.val ≡ 2*n [MOD p]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    unfold form
    push_cast
    simp only [ZMod.natCast_zmod_val]
    change 2*t^2+u^2 = 8*((n:ZMod p)-x^4)+3 at he
    rw [← hb, ← hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination he
  · change (b.val+1).Coprime p
    apply (ZMod.isUnit_iff_coprime ..).mp
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
    intro h
    apply ht'
    linear_combination 2*h - hb
  · change (2*b.val+1).Coprime p
    apply (ZMod.isUnit_iff_coprime ..).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val,hb,isUnit_iff_ne_zero] using (show t ≠ 0 from ht)

lemma prime_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    (p-4)*(p-7) ≤ #(loc n p) := by
  let S := (goodX p n).sigma fun x => goodPts (C n x)
  have h : (p-4)*(p-7) ≤ #S := by
    rw [show #S = ∑ x ∈ goodX p n, #(goodPts (C n x)) from card_sigma ..]
    have hsum : ∑ _x ∈ goodX p n, (p-7) ≤ ∑ x ∈ goodX p n, #(goodPts (C n x)) :=
      sum_le_sum fun x hx => good_count _ (mem_filter.mp hx).2 h2 h3
    rw [sum_const,smul_eq_mul] at hsum
    exact (Nat.mul_le_mul_right _ (goodX_count n h2)).trans hsum
  apply h.trans
  refine card_le_card_of_injOn (fun w => (w.1.val,((w.2.1-1)/2).val,((w.2.2-1)/2).val)) ?_ ?_
  · intro w hw
    exact to_loc _ _ _ (mem_sigma.mp hw).2 h2
  · rintro ⟨x,t,u⟩ _ ⟨y,v,w⟩ _ he
    simp only [Prod.mk.injEq, (ZMod.val_injective p).eq_iff, div_left_inj' h2,sub_left_inj] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl


lemma ok_congr {n m x b z x' b' z' : ℕ} (h : OK n m (x,b,z))
    (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) :
    OK n m (x',b',z') :=
  ⟨(form_congr hx hb hz).trans h.1,coprime_congr (hb.add_right 1) h.2.1,
    coprime_congr ((hb.mul_left 2).add_right 1) h.2.2⟩

def red (m : ℕ) (u : Triple) : Triple := (u.1%m,u.2.1%m,u.2.2%m)

lemma red_mem {m n x b z : ℕ} (hm : 0 < m) (h : OK n m (x,b,z)) :
    red m (x,b,z) ∈ loc n m :=
  loc_mem.mpr ⟨⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm,Nat.mod_lt _ hm⟩,
    ok_congr h (Nat.mod_modEq ..) (Nat.mod_modEq ..) (Nat.mod_modEq ..)⟩

lemma count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ #(loc n m) := by
  obtain ⟨x,b,z,h⟩ := local_all n m hm.ne'
  exact card_pos.mpr ⟨_, red_mem (x := x) (b := b) (z := z) hm h⟩

lemma extend {n m p x b z : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : OK n m (x,b,z)) :
    ∃ u v : ℕ, (if p = 2 then u else v) = 0 ∧
      OK n (m*p) (x,b+m*u,z+m*v) := by
  change form x b z ≡ 2*n [MOD m] ∧ (b+1).Coprime m ∧ (2*b+1).Coprime m at h
  obtain ⟨hf,hb,hb'⟩ := h
  have h₁ := hb.of_dvd_right hm
  have h₂ := hb'.of_dvd_right hm
  by_cases hp2 : p = 2
  · subst p
    have hd : (2*z+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    obtain ⟨k,hk⟩ := lift_linear (by decide) hd hf
    refine ⟨0,k,by simp,?_⟩
    rw [mul_zero,add_zero]
    refine ⟨?_,hb.mul_right h₁,hb'.mul_right h₂⟩
    change form x b (z+m*k) ≡ 2*n [MOD m*2]
    rw [show form x b (z+m*k) = form x b z + m*k*(2*z+1) + m^2*k^2 by unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk
  · have hd : (2*(2*b+1)).Coprime p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).mul_left h₂
    obtain ⟨k,hk⟩ := lift_linear hp.ne_zero hd hf
    have hbk : b+m*k ≡ b [MOD m] := by simp [Nat.ModEq]
    have h1 := coprime_congr (hbk.add_right 1) hb
    have h2 := coprime_congr ((hbk.mul_left 2).add_right 1) hb'
    refine ⟨k,0,if_neg hp2,?_⟩
    rw [mul_zero,add_zero]
    refine ⟨?_,h1.mul_right (h1.of_dvd_right hm),h2.mul_right (h2.of_dvd_right hm)⟩
    change form x (b+m*k) z ≡ 2*n [MOD m*p]
    rw [show form x (b+m*k) z = form x b z + m*k*(2*(2*b+1)) + m^2*(2*k^2) by
      unfold form; ring]
    exact (add_vanish _ _ _ _ hm).trans hk

lemma digit {x m p i : ℕ} (hx : x < m) (hi : i < p) :
    (x+m*i)%(m*p)/m = i := by
  have hm : 0 < m := by omega
  have hlt : x+m*i < m*p := by
    have h := Nat.mul_le_mul_left m (show i+1 ≤ p from hi)
    rw [mul_add,mul_one] at h
    omega
  rw [Nat.mod_eq_of_lt hlt,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hx,zero_add]

lemma residue {x m : ℕ} (p i j : ℕ) (hx : x < m) :
    ((x+m*i+m*j)%(m*p))%m = x := by
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  simp [Nat.mod_eq_of_lt hx]

lemma lift_count {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hm' : 0 < m) :
    #(loc n m)*p^2 ≤ #(loc n (m*p)) := by
  rw [show #(loc n m)*p^2 = #(loc n m ×ˢ range p ×ˢ range p) by
    rw [card_product,card_product,card_range,sq]]
  refine card_le_card_of_surjOn (fun u => (red m u, u.1 / m,
    (if p = 2 then u.2.1 else u.2.2) / m)) ?_
  rintro ⟨⟨x,b,z⟩,i,j⟩ h
  simp only [mem_coe,mem_product,mem_range,loc_mem] at h
  obtain ⟨⟨⟨hx,hb,hz⟩,hok⟩,hi,hj⟩ := h
  have hh : OK n m (x+m*i,b+m*j,z+m*j) :=
    ok_congr hok (by simp [Nat.ModEq]) (by simp [Nat.ModEq]) (by simp [Nat.ModEq])
  obtain ⟨u,v,h0,huv⟩ := extend hp hm hh
  refine ⟨_,red_mem (Nat.mul_pos hm' hp.pos) huv,?_⟩
  simp only [red,Prod.mk.injEq, digit hx hi,residue _ _ _ hb,residue _ _ _ hz]
  have hred : (x+m*i)%(m*p)%m = x := by
    simpa using residue p i 0 hx
  rw [hred]
  split <;> rename_i hp2
  · simp only [if_pos hp2] at h0
    simp [h0,digit hb hj]
  · simp only [if_neg hp2] at h0
    simp [h0,digit hz hj]


lemma red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
    ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧
      k%(a*b)%a = x ∧ k%(a*b)%b = y := by
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder h x y
  refine ⟨k,hk,hk',?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact (show k%a = x%a from hk).trans (Nat.mod_eq_of_lt hx)
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    exact (show k%b = y%b from hk').trans (Nat.mod_eq_of_lt hy)

lemma crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    #(loc n a)*#(loc n b) ≤ #(loc n (a*b)) := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun u => (red a u,red b u)) ?_
  rintro ⟨⟨x,y,z⟩,⟨x',y',z'⟩⟩ hm
  simp only [mem_coe,mem_product,loc_mem] at hm
  obtain ⟨⟨⟨hx,hy,hz⟩,hu⟩,⟨hx',hy',hz'⟩,hv⟩ := hm
  obtain ⟨X,h₁,h₁',hx1,hx2⟩ := red_crt h hx hx'
  obtain ⟨Y,h₂,h₂',hy1,hy2⟩ := red_crt h hy hy'
  obtain ⟨Z,h₃,h₃',hz1,hz2⟩ := red_crt h hz hz'
  have A := ok_congr hu h₁ h₂ h₃
  have B := ok_congr hv h₁' h₂' h₃'
  have H : OK n (a*b) (X,Y,Z) :=
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨A.1,B.1⟩,A.2.1.mul_right B.2.1,
      A.2.2.mul_right B.2.2⟩
  exact ⟨_,red_mem (Nat.mul_pos ha hb) H,by simp [red,hx1,hx2,hy1,hy2,hz1,hz2]⟩

lemma power_linear (a r : ℕ) : a^r*(a+(r+1)) ≤ (a+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ a^r * (a+(r+1)) * (a+1) := by
        rw [show a^(r+1)=a^r*a by ring, mul_assoc,mul_assoc]
        apply Nat.mul_le_mul_left
        nlinarith
      _ ≤ _ := by rw [pow_succ (a+1) (r+1)];exact Nat.mul_le_mul_right _ ih

lemma small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) :
    p^2*(p-1)^48 ≤ p^48 := by
  interval_cases p <;> decide

lemma large_power (p : ℕ) (hp : 10 < p) :
    p*(p-1)^24 ≤ (p-7)*p^24 := by
  have h : (p-1)^24*(p+23) ≤ p^24*(p-1) := by
    have h' := Nat.mul_le_mul_right (p-1) (power_linear (p-1) 23)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h'
    rw [show p+23 = p-1+(23+1) by omega]
    convert! h' using 1
    ring
  have h' : p*(p-1) ≤ (p-7)*(p+23) := by
    zify [show 1 ≤ p by omega,show 7 ≤ p by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p+23)
  nlinarith only [Nat.mul_le_mul_left p h, Nat.mul_le_mul_right (p^24) h']

lemma prime_density (p n : ℕ) (hp : p.Prime) :
    p^2*p.totient^48 ≤ #(loc n p)*p^48 := by
  rw [Nat.totient_prime hp]
  by_cases h : p ≤ 10
  · exact (small_power p hp.pos h).trans (Nat.le_mul_of_pos_left _ (count_pos n hp.pos))
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₃ : (3:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  calc
    _ = (p*(p-1)^24)^2 := by ring
    _ ≤ ((p-7)*p^24)^2 := Nat.pow_le_pow_left (large_power p (by omega)) _
    _ = ((p-7)*(p-7))*p^48 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (show p-7 ≤ p-4 by omega)).trans
      (prime_count n h₂ h₃))


lemma prime_power_density (p n j : ℕ) (hp : p.Prime) :
    (p^(j+1))^2*(p^(j+1)).totient^48 ≤ #(loc n (p^(j+1)))*(p^(j+1))^48 := by
  induction j with
  | zero => simpa using prime_density p n hp
  | succ j ih =>
    let m := p^(j+1)
    have hd : p ∣ m := dvd_pow_self p (by omega)
    have hcount := lift_count (n := n) hp hd (pow_pos hp.pos _)
    rw [pow_succ p (j+1)]
    change (m*p)^2*(m*p).totient^48 ≤ #(loc n (m*p))*(m*p)^48
    have hf : (m*p).totient = p*m.totient := by
      rw [mul_comm m p, Nat.totient_mul_of_prime_of_dvd hp hd]
    rw [hf]
    calc
      _ = m^2*m.totient^48*(p^2*p^48) := by ring
      _ ≤ #(loc n m)*m^48*(p^2*p^48) := Nat.mul_le_mul_right _ ih
      _ = #(loc n m)*p^2*(m*p)^48 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcount

theorem uniform_density (m n : ℕ) (hm : 0 < m) :
    m^2*m.totient^48 ≤ #(loc n m)*m^48 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simpa using count_pos n (show 0 < 1 by decide)
  | prime_pow p j hp hj =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact prime_power_density p n i hp
  | coprime a b ha hb hab iha ihb =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [Nat.totient_mul hab]
    calc
      _ = a^2*a.totient^48*(b^2*b.totient^48) := by ring
      _ ≤ #(loc n a)*a^48*(#(loc n b)*b^48) := Nat.mul_le_mul (iha ha') (ihb hb')
      _ = #(loc n a)*#(loc n b)*(a*b)^48 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (crt_count hab ha' hb')

end LocalCounts
