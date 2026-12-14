import Cube
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e d r s t : ℕ}

lemma count_ratio_positions (h : Scale A U V W) :
    ∃ S : Finset ℕ, Nat.card (Returns U V)+1 ≤ S.card ∧ ∀ i ∈ S, AboveRatio U i := by
  classical
  have ex (x : Returns U V) := ratio_before (h.start.trans h.nu) h.uv h.c2
    x.property.1 x.property.2.1
  choose i hi using ex
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  obtain ⟨j,hj,hjm,hafter⟩ := ratio_before (h.start.trans h.nu) h.uv h.c2
    (Nat.le_succ_of_le hm.1) hm.2.2.1
  have hsep (x y : Returns U V) (hlt : x.val < y.val) : i x ≠ i y := by
    intro he
    have hlow := x.property.2.2.2.trans h.uv
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact hh.not_ge hlow
    exact ((hi y).2.2 (x.val+2) (by have := (hi x).2.1; omega) ht).not_ge x.property.2.2.2
  have hne (x : Returns U V) : i x ≠ j := by
    intro he
    have hlt := (hi x).2.1
    have hlow := x.property.2.2.2
    rcases le_or_gt (x.val+2) (m+1) with hx|hx
    · exact (hafter _ (by omega) hx).not_ge hlow
    exact (hl (x.val+2) (by omega)).not_ge (hlow.trans h.uv)
  let J : Option (Returns U V) → ℕ := fun x => x.elim j i
  have hh (x : Option (Returns U V)) : AboveRatio U (J x) := by
    cases x with
    | none => exact hj
    | some x => exact (hi x).1
  have hJ : Function.Injective J := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hne _ hxy.symm).elim
    · exact (hne _ hxy).elim
    rename_i x y
    rcases lt_trichotomy x.val y.val with hlt|he|hlt
    · exact (hsep x y hlt hxy).elim
    · exact congrArg some (Subtype.ext he)
    exact (hsep y x hlt hxy.symm).elim
  let _ := Fintype.ofFinite (Returns U V)
  refine ⟨Finset.univ.image J,?_,?_⟩
  · rw [Finset.card_image_of_injOn hJ.injOn,Finset.card_univ,Fintype.card_option,
      Nat.card_eq_fintype_card]
  intro i hi'
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi'
  exact hh x


def RatioPos (Z l i : ℕ) : Prop :=
  AboveRatio (Z^l) i ∧ Z < (a i).minFac

lemma sample_ratios (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hmin : ∀ X ≥ A, m ≤ retCount l X) (k : ℕ) :
    ∃ S : Finset ℕ, k*(m+1) ≤ S.card ∧
      ∀ i ∈ S, ∃ Z ≥ A^(l^3), Z^l ≤ A^(l^(3+k)) ∧ RatioPos Z l i ∧ ∃ j : ℕ, Z = A^(l^j) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hp⟩ := ih
    let X := A^(l^(3+k))
    have hax : A ≤ X := Nat.le_self_pow (pow_pos hl _).ne' _
    have hw : A^(l^3) ≤ X :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hl (by omega))
    have sc := power_scale (ha.trans hax) (fun n hn => hc n (hax.trans hn))
    obtain ⟨T,ht,hm⟩ := count_ratio_positions sc
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨Z,_,hZ,h,_⟩ := hp i hi
      exact (ratio_gate sc.c1 (hm i hi')).1.not_ge (h.1.2.1.trans hZ)
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul]
      exact Nat.add_le_add hs ((Nat.add_le_add_right (hmin _ hax) 1).trans ht)
    intro i hi
    have he : A^(l^(3+k.succ)) = X^l := by
      rw [show 3+k.succ = 3+k+1 by omega,pow_succ l (3+k),pow_mul A]
    rw [he]
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨Z,hz,hZ,hp'⟩ := hp i hi
      exact ⟨Z,hz,hZ.trans sc.nu,hp'⟩
    exact ⟨X,hw,le_rfl,⟨hm i hi,(ratio_gate sc.c1 (hm i hi)).1⟩,3+k,rfl⟩


lemma ratio_band_unique {Z Z' : ℕ} (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hZ : ∃ j : ℕ, Z = A^(l^j)) (hZ' : ∃ j : ℕ, Z' = A^(l^j))
    (hx : Z < q) (hy : q ≤ Z^l) (hx' : Z' < q) (hy' : q ≤ Z'^l) : Z = Z' := by
  obtain ⟨n,rfl⟩ := hZ
  obtain ⟨m,rfl⟩ := hZ'
  have he (k : ℕ) : (A^(l^k))^l = A^(l^(k+1)) := by rw [pow_succ l k,pow_mul]
  rw [he] at hy hy'
  rcases lt_trichotomy n m with h|h|h
  · exact (hx'.not_ge (hy.trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right hl h)))).elim
  · rw [h]
  exact (hx.not_ge (hy'.trans (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right hl h)))).elim

def TripleAt (q X i : ℕ) : Prop :=
  2 ≤ i ∧ q = (a i).minFac ∧ q*X < a (i+1) ∧
    ∃ r v : ℕ, r.Prime ∧ q < r ∧ r ≤ X ∧ q ≤ v ∧ q*v ≤ X ∧ X < r*v ∧ a i = q*(r*v)

lemma ratio_triple (hi : AboveRatio U i) (hq : q = (a i).minFac)
    (hh : q * U < a i) : TripleAt q U i := by
  have hg := (a_odd_and_ge_35 hi.1).2
  have hp : q.Prime := hq.symm ▸ Nat.minFac_prime (by omega : a i ≠ 1)
  have hd : q ∣ a i := hq.symm ▸ Nat.minFac_dvd _
  refine ⟨hi.1,hq,by rw [hq]; exact hi.2.2.1,?_⟩
  rcases hi.2.2.2 with hle|⟨r,hr,hru,d,hdu,he⟩
  · exact (hh.not_ge (hle.trans (Nat.le_mul_of_pos_left _ hp.pos))).elim
  rw [he] at hh hd
  have hqr : q < r := lt_of_not_ge (fun hle => hh.not_ge (Nat.mul_le_mul hle hdu))
  have hdq := (hp.dvd_mul.mp hd).resolve_left (fun h =>
    hqr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
  obtain ⟨v,rfl⟩ := hdq
  have hv : v ≠ 1 := by
    rintro rfl
    rw [mul_one,mul_comm r q] at hh
    exact hh.not_ge (Nat.mul_le_mul_left _ hru)
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero,mul_zero] at he; omega)
  have hdv : v.minFac ∣ a i := by
    rw [he]
    exact ((Nat.minFac_dvd _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hqv := hq.le.trans ((Nat.minFac_le_of_dvd (Nat.minFac_prime hv).two_le hdv).trans
    (Nat.minFac_le hvp))
  rw [mul_left_comm r] at hh he
  exact ⟨r,v,hr,hqr,hru,hqv,hdu,Nat.lt_of_mul_lt_mul_left hh,he⟩


def TripleGroup (l A q k : ℕ) : Prop :=
  q.Prime ∧ A^(l^3) < q ∧ ∃ X, q^2 ≤ X ∧ q*X < q^l ∧
    ∃ T : Finset ℕ, k ≤ T.card ∧ ∀ i ∈ T, TripleAt q X i ∧ a (i+1) ≤ q^l

lemma triple_fiber (hl : 1 ≤ l) (ha : 35 ≤ A) (hctrl : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hk : 1 ≤ k) (S : Finset ℕ) (hs : k < S.card)
    (hp : ∀ i ∈ S, ∃ Z ≥ A^(l^3), RatioPos Z l i ∧ ∃ n : ℕ, Z = A^(l^n))
    (hq : ∀ i ∈ S, (a i).minFac = q) : TripleGroup l A q k := by
  classical
  let j := S.min' (Finset.card_pos.mp (Nat.zero_lt_of_lt hs))
  have hj : j ∈ S := S.min'_mem _
  obtain ⟨Z,hz,h,hZ⟩ := hp j hj
  have hjq := hq j hj
  have hlow := h.2.trans_eq hjq
  have hhigh := hjq.ge.trans h.1.2.1
  have hw := hz.trans_lt hlow
  have haq := (Nat.le_self_pow (pow_pos hl 3).ne' A).trans_lt hw
  have hc := (hctrl q haq.le).2
  have hge := (a_odd_and_ge_35 h.1.1).2
  have hqp : q.Prime := hjq ▸ Nat.minFac_prime (by omega : a j ≠ 1)
  have hd : q ∣ a j := hjq ▸ Nat.minFac_dvd _
  have hb : q*Z^l < a (j+1) := by rw [← hjq]; exact h.1.2.2.1
  have ht : k ≤ (S.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  have hp' (i : ℕ) (hi : i ∈ S.erase j) : TripleAt q (Z^l) i ∧ a (i+1) ≤ q^l := by
    obtain ⟨hne,him⟩ := Finset.mem_erase.mp hi
    obtain ⟨Z',_,h',hZ'⟩ := hp i him
    have hiq := hq i him
    obtain rfl := ratio_band_unique hl ha hZ hZ' hlow hhigh (h'.2.trans_eq hiq)
      (hiq.ge.trans h'.1.2.1)
    have hji : j < i := lt_of_le_of_ne (S.min'_le _ him) (Ne.symm hne)
    have hdi : q ∣ a i := hiq ▸ Nat.minFac_dvd _
    exact ⟨ratio_triple h'.1 hiq.symm (hb.trans_le (later_ge h.1.1 hji hqp hd hdi)),
      hc i h'.1.1 q hqp hdi le_rfl⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans ht)
  obtain ⟨r,v,_,_,_,hv,hv',_⟩ := (hp' i hi).1.2.2.2
  exact ⟨hqp,hw,Z^l,by rw [pow_two]; exact (Nat.mul_le_mul_left _ hv).trans hv',
    hb.trans_le (hc _ h.1.1 q hqp hd le_rfl),S.erase j,ht,hp'⟩


def SquareRange (l e : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^e ∧ q.Prime ∧ ClearTo A q (q^2)

def TripleCrowds (l : ℕ) : Prop :=
  ∀ D k b : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, TripleGroup l A q k ∧
    (¬ClearTo A q (q^2)) ∧ ClearTo b q (q^3)

lemma triples_of_missing (h : ¬Perm) (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hno : ∀ e > 0, ¬SquareRange l e) : TripleCrowds l := by
  classical
  intro D k b
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let e := l^(3+(k+1))
  have hn := hno e (pow_pos hl _)
  unfold SquareRange at hn
  push Not at hn
  obtain ⟨N,hN⟩ := hn
  let P (m : ℕ) := ∃ X ≥ max 35 (max M (max B (max D N))), retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  obtain ⟨S,hs,hp⟩ := sample_ratios hl sc.start hC hmin (k+1)
  let f (i : ℕ) := (a i).minFac
  have hq (q : ℕ) (hq' : q ∈ S.image f) :
      A^(l^3) < q ∧ q.Prime ∧ ¬ClearTo A q (q^2) ∧ Spoiled (A^l) ((A^l)^l) 2 q := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨Z,hZ,hZ',⟨hr,hmin'⟩,_⟩ := hp i hi
    have hw := hZ.trans_lt hmin'
    have haz := ((sc.nu.trans sc.uv).trans sc.vw).trans hZ
    obtain ⟨_,hle,hpr,hdep⟩ := ratio_gate (hC _ haz).2 hr
    have hnc := hN _ (by omega) sc.start _ hw (hle.trans hZ') hpr
    exact ⟨hw,hpr,hnc,of_not_not (fun hcl => hnc (ratio_clean sc hw hpr hdep hle hcl))⟩
  have hcard := count_sq_spoiled (U := A^l) (V := (A^l)^l) (S.image f)
    (fun q hq' => ⟨(hq q hq').2.1,(hq q hq').2.2.2⟩)
  have hex' : ∃ q ∈ S.image f, k+1 < (S.filter (fun i => f i = q)).card := by
    by_contra! hh
    have hle := (Finset.card_le_mul_card_image (f := f) S (k+1) hh).trans
      (Nat.mul_le_mul_left _ hcard)
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (retCount l A))
      (Nat.succ_pos k)).not_ge (hs.trans hle)
  obtain ⟨q,hq',hbig⟩ := hex'
  let T := S.filter (fun i => f i = q)
  have hgroup := triple_fiber hl sc.start hC (Nat.succ_pos k) T hbig
    (fun i hi => by
      obtain ⟨Z,hZ,_,hz⟩ := hp i (Finset.mem_filter.mp hi).1
      exact ⟨Z,hZ,hz⟩)
    (q := q) (fun i hi => (Finset.mem_filter.mp hi).2)
  refine ⟨A,by omega,sc.start,q,?_,(hq q hq').2.2.1,?_⟩
  · obtain ⟨h1,h2,X,h3,h4,R,h5,h6⟩ := hgroup
    exact ⟨h1,h2,X,h3,h4,R,(Nat.le_succ _).trans h5,h6⟩
  obtain ⟨h1,h2,X,h3,h4,R,h5,h6⟩ := hgroup
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.succ_pos _).trans_le h5)
  obtain ⟨hi2,hqi,hlt,_⟩ := (h6 i hi).1
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt h2
  apply (clear_departure hM hi2 h1 (hqi.symm ▸ Nat.minFac_dvd _) (by omega)).mono
  rw [pow_succ,mul_comm]
  exact (Nat.mul_le_mul_left _ h3).trans hlt.le


theorem repeated_obstructions (h : ¬Perm) :
    ∃ l ≥ 1, (∃ e > 0, SquareRange l e) ∨ (PrimeStars l ∧ TripleCrowds l) := by
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨l,hl,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  push Not at hn
  refine ⟨build_stars hl hB ?_,triples_of_missing h hl hB hn⟩
  intro e he hh
  apply hn e he
  intro D
  obtain ⟨A,ha,hA,q,hq,hq',hp,c,_,_,_,hc⟩ := hh D
  exact ⟨A,ha,hA,q,hq,hq',hp,hc.mono (le_max_right _ _)⟩

#print axioms repeated_obstructions

