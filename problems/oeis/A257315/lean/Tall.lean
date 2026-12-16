import Square
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e : ℕ}

def HighTest (A l q : ℕ) : Prop :=
  q.Prime ∧ ∃ c, A < c ∧ q*c ≤ q^l ∧ (q*c-32).Prime ∧ ClearTo A q (max (q*c) (q^2))

def LowSpike (A l q : ℕ) : Prop :=
  q.Prime ∧ (q-32).Prime ∧
  (∀ i ≥ 2, q ∣ a i → a (i+1) < q^2) ∧
    ∃ i ≥ 2, a i = q ∧ ∃ c, A < c ∧ c < q ∧ a (i+1) = q*c ∧ q < a (i+2) ∧
      (q*c-32).Prime ∧ (∀ d : ℕ, d.Prime → d ∣ q*c → q < d^l) ∧ ClearTo A q (q*c)

lemma clear_unspoiled (sc : Scale A U V W) (hw : W < q)
    (hp : q.Prime) (hcq : Control q (q^l)) (h : ¬Spoiled U V l q)
    (hi : 2 ≤ i) (hd : q ∣ a i) : ClearTo A q (a (i+1)) := by
  intro p hpp hpd hple hps
  obtain ⟨k,hk,hke⟩ := saturated_incl hi hp hd hpp hpd hple
  have hh : W < a k := by
    rw [hke]
    exact hw.trans_le (Nat.le_of_dvd (by omega) hpd)
  obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hps)
  apply h
  exact ⟨j,by rw [hj,hke]; exact hpd,by rw [hj,hke]; exact hple.trans (hcq i hi q hp hd le_rfl)⟩

lemma classify_door (sc : Scale A U V W) (hw : W ≤ X)
    (hd : Door X (X^l) q) (hc : Control X (X^l)) (hcq : Control q (q^l))
    (h : ¬Spoiled U V l q) : HighTest A l q ∨ LowSpike A l q := by
  obtain ⟨i,c,he,hdiv,hxc,hlt,hp',hsm,hpair⟩ := door_witness hd hc
  have hp := hd.2.2.1
  have hlt' := hlt.trans (hcq i he.1 _ hp hdiv le_rfl)
  have haw := sc.nu.trans (sc.uv.trans sc.vw)
  have hac := (haw.trans hw).trans_lt hxc
  have hcl {i : ℕ} := clear_unspoiled (i := i) sc (hw.trans_lt hd.1) hp hcq h
  have hcl' := (hcl he.1 hdiv).mono hlt
  by_cases hhi : HighTest A l q
  · exact Or.inl hhi
  have hsmall (j : ℕ) (hj : 2 ≤ j) (hdj : q ∣ a j) : a (j+1) < q^2 := by
    by_contra! hge
    apply hhi
    refine ⟨hp,c,hac,hlt',hp',?_⟩
    rcases le_total (q*c) (q^2) with hh|hh
    · rw [max_eq_right hh]
      exact (hcl hj hdj).mono hge
    rw [max_eq_left hh]
    exact hcl'
  have hcq' : c < q := Nat.lt_of_mul_lt_mul_left
    ((hlt.trans_lt (hsmall i he.1 hdiv)).trans_eq (pow_two q))
  obtain ⟨hpq,hi,hic⟩ := hpair.resolve_left hcq'.not_ge
  refine Or.inr ⟨hp,hpq,hsmall,i,he.1,hi,c,hac,hcq',hic,hd.2.1.trans_lt he.2.2.2,
    hp',?_,hcl'⟩
  intro d hdp hdd
  have hxd : X < d := lt_of_not_ge (fun hle => hsm ⟨d,hdp,hle,hdd⟩)
  have hl : l ≠ 0 := by
    intro hz
    have := hd.2.1
    rw [hz,pow_zero] at this
    exact hp.one_lt.not_ge this
  exact hd.2.1.trans_lt (Nat.pow_lt_pow_left hxd hl)


def Climbed (l q : ℕ) : Prop :=
  q.Prime ∧ ∃ i c, 2 ≤ i ∧ q ∣ a i ∧ q < c ∧ a (i+1) = q*c ∧ q*c ≤ q^l

lemma climb_in_band (h : ¬Perm) (hx : 35 ≤ X)
    (hc : ∀ n ≥ X, n ≤ n^l ∧ Control n (n^l)) :
    ∃ q, X < q ∧ q ≤ X^l ∧ Climbed l q := by
  obtain ⟨hle,hcx⟩ := hc X le_rfl
  obtain ⟨q,r,i,hp,_,hq,hr,hout,hi,hd,hqr,_⟩ := crossing h
    (Set.finite_Iic (X^l)) (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
  have hxr : X^l < r := lt_of_not_ge hout
  have hg := (a_odd_and_ge_35 (Nat.le_succ_of_le hi)).2
  have hlt : q*X^l < a (i+1) :=
    (Nat.mul_lt_mul_of_pos_left hxr hp.pos).trans_le (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hg) hqr)
  have hxq : X < q := by
    by_contra! hlow
    exact hlt.not_ge ((hcx _ hi _ hp hd hlow).trans (Nat.le_mul_of_pos_left _ hp.pos))
  obtain ⟨c,he⟩ := dvd_of_mul_right_dvd hqr
  rw [he] at hlt
  have hh := (hc q hxq.le).2 i hi q hp hd le_rfl
  exact ⟨q,hxq,hq,hp,i,c,hi,hd,(Set.mem_Iic.mp hq).trans_lt
    (Nat.lt_of_mul_lt_mul_left hlt),he,he ▸ hh⟩


lemma sample_climbs (h : ¬Perm) (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l)) (k : ℕ) :
    ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ q ∈ S, A^(l^3) < q ∧ q ≤ A^(l^(3+k)) ∧ Climbed l q := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hp⟩ := ih
    let X := A^(l^(3+k))
    have hax : A ≤ X := Nat.le_self_pow (pow_pos hl _).ne' _
    obtain ⟨q,hq,hq',hcl⟩ := climb_in_band h (ha.trans hax) (fun n hn => hc n (hax.trans hn))
    have hn : q ∉ S := fun hq'' => hq.not_ge (hp q hq'').2.1
    refine ⟨insert q S,by rw [Finset.card_insert_of_notMem hn]; omega,?_⟩
    intro r hr
    rw [show 3+k.succ = 3+k+1 by omega,pow_succ l (3+k),pow_mul A]
    rcases Finset.mem_insert.mp hr with rfl|hr
    · have hw : A^(l^3) ≤ X :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hl (by omega))
      exact ⟨hw.trans_lt hq,hq',hcl⟩
    obtain ⟨h1,h2,h3⟩ := hp r hr
    exact ⟨h1,h2.trans (hc _ hax).1,h3⟩

def SquareOften (l e : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^e ∧ HighTest A l q

def SpikeCrowd (l e : ℕ) : Prop :=
  ∀ D n, ∃ A ≥ D, 35 ≤ A ∧ ∃ S : Finset ℕ, n ≤ S.card ∧
    ∀ q ∈ S, A^(l^3) < q ∧ q ≤ A^e ∧ LowSpike A l q


lemma power_scale (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l)) :
    Scale A (A^l) ((A^l)^l) (A^(l^3)) := by
  rw [show A^(l^3) = ((A^l)^l)^l by simp [pow_succ l 2,pow_two,pow_mul]]
  obtain ⟨h1,c1⟩ := hc A le_rfl
  obtain ⟨h2,c2⟩ := hc _ h1
  obtain ⟨h3,c3⟩ := hc _ (h1.trans h2)
  exact ⟨ha,h1,h2,h3,c1,c2,c3⟩

lemma few_to_square (h : ¬Perm) (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hk : ∀ D, ∃ X ≥ D, retCount l X < k) :
    SquareOften l (l^(3+l*k)) := by
  classical
  intro D
  obtain ⟨A,ha,hr⟩ := hk (max D (max B 35))
  have hC (n : ℕ) (hn : A ≤ n) := hc n (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  obtain ⟨S,hs,hp⟩ := sample_climbs h hl sc.start hC (l*k)
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) S
    (fun q hq => (hp q hq).2.2.1)
  have hlt := ht.trans_lt ((Nat.mul_lt_mul_of_pos_left hr hl).trans_le hs)
  obtain ⟨q,hq,hno⟩ : ∃ q ∈ S, ¬Spoiled (A^l) ((A^l)^l) l q := by
    by_contra! hall
    rw [Finset.filter_true_of_mem hall] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨hw,hq',hqp,i,c,hi,hd,hqc,he,hb⟩ := hp q hq
  have haq := (sc.nu.trans (sc.uv.trans sc.vw)).trans_lt hw
  refine ⟨A,by omega,sc.start,q,hw,hq',hqp,c,haq.trans hqc,hb,?_,?_⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  have hle : q^2 ≤ q*c := by rw [pow_two]; exact Nat.mul_le_mul_left _ hqc.le
  rw [max_eq_left hle,← he]
  exact clear_unspoiled sc hw hqp (hC q haq.le).2 hno hi hd


lemma many_to_spikes (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hr : ∀ k, ∃ D, ∀ X ≥ D, k ≤ retCount l X)
    (hno : ¬SquareOften l (l^(3+2*(1+l)))) :
    SpikeCrowd l (l^(3+2*(1+l))) := by
  classical
  unfold SquareOften at hno
  push Not at hno
  obtain ⟨M,hM⟩ := hno
  intro D n
  obtain ⟨N,hN⟩ := hr n
  let C := max M (max D (max N (max B 35)))
  let P (m : ℕ) := ∃ X ≥ C, retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  unfold C at ha
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  obtain ⟨S,hs,hq⟩ := sample_doors hl sc.start hC hmin (1+l)
  have hp (q : ℕ) (hq' : q ∈ S) : Nat.Prime q := by
    obtain ⟨_,_,_,hd⟩ := hq q hq'
    exact hd.2.2.1
  let U := A^l
  let V := U^l
  refine ⟨A,by omega,sc.start,S.filter (fun q => ¬Spoiled U V l q),?_,?_⟩
  · have hle := count_spoiled (U := U) (V := V) (e := l) S hp
    have ht := Finset.card_filter_add_card_filter_not (s := S) (Spoiled U V l)
    change (S.filter (Spoiled U V l)).card ≤ l * retCount l A at hle
    rw [add_mul,one_mul,mul_add l,mul_one] at hs
    have := hN A (by omega)
    omega
  intro q hmem
  obtain ⟨hqs,hn⟩ := Finset.mem_filter.mp hmem
  obtain ⟨X,hx,hx',hd⟩ := hq q hqs
  have hax := ((sc.nu.trans sc.uv).trans sc.vw).trans hx
  have h1 := hx.trans_lt hd.1
  have h2 := hd.2.1.trans hx'
  exact ⟨h1,h2,(classify_door sc hx hd (hC _ hax).2 (hC _ (hax.trans hd.1.le)).2 hn).resolve_left
    (hM _ (by omega) sc.start _ h1 h2)⟩

theorem square_or_spikes (h : ¬Perm) :
    ∃ l ≥ 1, ∃ e > 0, SquareOften l e ∨ SpikeCrowd l e := by
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨l,hl,?_⟩
  by_cases hr : ∀ k, ∃ D, ∀ X ≥ D, k ≤ retCount l X
  · refine ⟨l^(3+2*(1+l)),pow_pos hl _,?_⟩
    exact or_iff_not_imp_left.mpr (many_to_spikes hl hB hr)
  push Not at hr
  obtain ⟨k,hk⟩ := hr
  exact ⟨_,pow_pos hl _,Or.inl (few_to_square h hl hB hk)⟩

#print axioms square_or_spikes

