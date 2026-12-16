import Work
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Entry (B X q m : ℕ) : Prop :=
  q ∣ m ∧ (∃ p : ℕ, p.Prime ∧ m = p+32) ∧
    ∃ s : ℕ, s.Prime ∧ s ≠ q ∧ s ≤ X ∧ s ∣ m ∧ ClearTo B s m

def Forced (B X q m : ℕ) : Prop :=
  q ∣ m ∧ (∃ p : ℕ, p.Prime ∧ m = p+32) ∧ m ≤ q*X ∧
    (∃ s : ℕ, s.Prime ∧ s ≠ q ∧ s ∣ m) ∧ ¬Entry B X q m

structure Window (B X q n : ℕ) : Prop where
  prime : q.Prime
  large : 2 ≤ n
  shared : q ∣ a n
  crosses : q ∣ a (n+1)
  big : q*X < a (n+1)
  prior : ∀ i, 2 ≤ i → i ≤ n → ∀ s : ℕ, s.Prime → s ∣ a i → s ≤ X
  late : ∀ i, 1 ≤ i → q ∣ a i → 3 ≤ i ∧
    (∀ s : ℕ, s.Prime → s ∣ a (i-1) → ClearTo B s (a i)) ∧
    (∀ s : ℕ, s.Prime → s ∣ a i → ClearTo B s (a (i+1)))

lemma late_bound (h : ¬Perm) (B : ℕ) :
    ∃ K, ∀ q > K, ∀ i, 1 ≤ i → q ∣ a i → 3 ≤ i ∧
      (∀ s : ℕ, s.Prime → s ∣ a (i-1) → ClearTo B s (a i)) ∧
      (∀ s : ℕ, s.Prime → s ∣ a i → ClearTo B s (a (i+1))) := by
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,hn,ht⟩ := tail h M
  refine ⟨(L N).sum,?_⟩
  intro q hq i hi hd
  have hgt : N+1 < i := by
    by_contra! hle
    obtain ⟨p,_,he⟩ := a_prime_sub_32 hi
    have hsum := List.le_sum_of_mem ((mem_L_iff_exists_a N _).mpr ⟨i,hi,hle,rfl⟩)
    exact hq.not_ge ((Nat.le_of_dvd (by omega) hd).trans hsum)
  refine ⟨by omega,?_,?_⟩
  · intro s hs hsd
    have hg := (ht (i-1) (by omega)).trans_le (Nat.minFac_le_of_dvd hs.two_le hsd)
    simpa only [Nat.sub_add_cancel hi] using
      clear_departure hm (by omega : 2 ≤ i-1) hs hsd hg
  · intro s hs hsd
    exact clear_departure hm (by omega) hs hsd
      ((ht _ (by omega : N ≤ i)).trans_le (Nat.minFac_le_of_dvd hs.two_le hsd))

theorem windows (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
    ∃ Y, ∀ X ≥ Y, ∃ q n : ℕ, D < q ∧ q ≤ X ∧ Odd q ∧
      Window B X q n ∧ Blocked B X q := by
  obtain ⟨K,hK⟩ := late_bound h B
  obtain ⟨M,hM⟩ := small_factor_bound h B
  obtain ⟨Y,hY⟩ := uniform_dirichlet M (max D K)
  refine ⟨max 7 Y,?_⟩
  intro X hX
  obtain ⟨q,r,n,hq,ho,hqX,_,hrX,hn,hd,hqr,hs,hprev⟩ :=
    crossing h (Set.finite_Iic X) (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
  have hrgt : X < r := lt_of_not_ge (fun hle => hrX (Set.mem_Iic.mpr hle))
  have hge := (a_odd_and_ge_35 (by omega : 2 ≤ n+1)).2
  have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrgt hq.pos)
      (Nat.le_of_dvd (by omega) hqr)
  have hg : max D K < q := by
    by_contra! hle
    obtain ⟨p,hp,hg,hdp,h3,hpy⟩ := hY q hle ho
    have hpx : p+32 ≤ q*X :=
      le_trans (by omega : p+32 ≤ X) (Nat.le_mul_of_pos_left X hq.pos)
    obtain ⟨i,hi,_,he⟩ := hs p hp hdp (lt_of_le_of_lt hpx hlt)
    rw [← he] at hg h3
    exact hg.not_ge (hM i hi 3 Nat.prime_three hB h3)
  have hlate := hK q (by omega)
  refine ⟨q,n,by omega,hqX,ho,
    ⟨hq,hn,hd,dvd_of_mul_right_dvd hqr,hlt,hprev,hlate⟩,?_⟩
  intro p hp hdp hle
  exact (hlate n (by omega) hd).2.2 q hq hd p hp hdp (hle.trans hlt.le)

variable {B X q n : ℕ}

lemma start_entry (w : Window B X q n) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hd : q ∣ a i) (hno : ¬ q ∣ a (i-1)) : Entry B X q (a i) := by
  obtain ⟨hi3,hbefore,_⟩ := w.late i hi hd
  obtain ⟨s,_,hs,hdp,hdi⟩ := has_shared (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hdi
  exact ⟨hd,a_prime_sub_32 hi,s,hs,fun he => hno (he ▸ hdp),
      w.prior _ (by omega) (by omega) s hs hdp,hdi,hbefore s hs hdp⟩

lemma forced_end (w : Window B X q n) {m : ℕ} (hf : Forced B X q m) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = m ∧ q ∣ a i ∧ ¬q ∣ a (i+1) := by
  obtain ⟨hd,⟨p,hp,rfl⟩,hle,⟨s,hs,hne,hsd⟩,hno⟩ := hf
  obtain ⟨i,hi,hin,he⟩ := saturated w.large w.prime w.shared hp hd
    (lt_of_le_of_lt hle w.big)
  have hdi : q ∣ a i := he.symm ▸ hd
  refine ⟨i,hi,hin,he,hdi,?_⟩
  intro hnext
  have hprev : q ∣ a (i-1) := by
    by_contra hnot
    exact hno (he ▸ start_entry w hi hin hdi hnot)
  have hqs := ((Nat.coprime_primes w.prime hs).mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hsd
  have hsX := Nat.le_of_mul_le_mul_left
    ((Nat.le_of_dvd (by omega) hqs).trans hle) w.prime.pos
  obtain ⟨hi3,_,hafter⟩ := w.late i hi hdi
  have hlt : a (i+1) < p+32 := by
    by_contra! hh
    refine hno ⟨hd,⟨p,hp,rfl⟩,s,hs,hne,hsX,hsd,?_⟩
    intro t ht hdt ht'
    exact hafter s hs (he.symm ▸ hsd) t ht hdt (ht'.trans hh)
  obtain ⟨t,ht,het⟩ := a_prime_sub_32 (by omega : 1 ≤ i+1)
  rw [het] at hnext hlt
  have hh : t+32 < a (i-1+1) := by rw [Nat.sub_add_cancel hi, he]; exact hlt
  obtain ⟨j,hj,hji,hej⟩ := saturated (by omega : 2 ≤ i-1) w.prime hprev ht hnext hh
  exact a_ne_of_lt hj (by omega : j < i+1) (hej.trans het.symm)

lemma run_head (w : Window B X q n) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hd : q ∣ a i) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ Entry B X q (a j) ∧ ∀ k, j ≤ k → k ≤ i → q ∣ a k := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ j ≤ i ∧ ∀ k, j ≤ k → k ≤ i → q ∣ a k :=
    ⟨i,hi,le_rfl,fun k hk hk' => (hk.antisymm hk') ▸ hd⟩
  let j := Nat.find hex
  obtain ⟨hj,hji,hall⟩ := Nat.find_spec hex
  have hjd := hall j le_rfl hji
  have hj3 : 3 ≤ j := (w.late j hj hjd).1
  have hnq : ¬ q ∣ a (j-1) := by
    intro hd'
    refine Nat.find_min hex (show j-1 < j by omega) ⟨by omega,by omega,?_⟩
    intro k hk hk'
    rcases eq_or_lt_of_le hk with rfl | hl
    · exact hd'
    exact hall k (by omega) hk'
  exact ⟨j,hj,hji,start_entry w hj (hji.trans hin) hjd hnq,hall⟩

def Stop (q n i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ q ∣ a i ∧ (i = n ∨ ¬q ∣ a (i+1))

lemma stop_order {i j k : ℕ} (hi : Stop q n i) (hj : Stop q n j)
    (hki : k ≤ i) (hkj : ∀ l, k ≤ l → l ≤ j → q ∣ a l) : j ≤ i := by
  obtain ⟨_,_,_,he | he⟩ := hi
  · exact he.symm ▸ hj.2.1
  by_contra! hlt
  exact he (hkj (i+1) (by omega) hlt)

lemma entries_of_stops (w : Window B X q n) :
    Nonempty ({i : ℕ // Stop q n i} ↪ {m : ℕ // Entry B X q m}) := by
  have h (i : {i : ℕ // Stop q n i}) :=
    run_head w i.property.1 i.property.2.1 i.property.2.2.1
  choose j hj using h
  refine ⟨⟨fun i => ⟨a (j i),(hj i).2.2.1⟩,?_⟩⟩
  intro u v he
  have hh : j u = j v :=
    a_injOn (hj u).1 (hj v).1 (congrArg Subtype.val he)
  apply Subtype.ext
  exact le_antisymm
    (stop_order v.property u.property (hh.symm ▸ (hj v).2.1) (hj u).2.2.2)
    (stop_order u.property v.property (hh ▸ (hj u).2.1) (hj v).2.2.2)

lemma stops_of_forced (w : Window B X q n) :
    Nonempty (Option {m : ℕ // Forced B X q m} ↪ {i : ℕ // Stop q n i}) := by
  have h (m : {m : ℕ // Forced B X q m}) := forced_end w m.property
  choose i hi using h
  have hn := w.large
  have ne (m : {m : ℕ // Forced B X q m}) : i m ≠ n := by
    intro he
    apply (hi m).2.2.2.2
    rw [he]
    exact w.crosses
  let f : Option {m : ℕ // Forced B X q m} → {i : ℕ // Stop q n i}
    | none => ⟨n,by omega,le_rfl,w.shared,Or.inl rfl⟩
    | some m => ⟨i m,(hi m).1,(hi m).2.1,(hi m).2.2.2.1,Or.inr (hi m).2.2.2.2⟩
  refine ⟨⟨f,?_⟩⟩
  intro u v he
  have hh := congrArg Subtype.val he
  cases u <;> cases v
  · rfl
  · exact (ne _ hh.symm).elim
  · exact (ne _ hh).elim
  · rename_i x y
    have he' : i x = i y := hh
    exact congrArg some (Subtype.ext ((hi x).2.2.1.symm.trans
      ((congrArg a he').trans (hi y).2.2.1)))

theorem matching (w : Window B X q n) :
    Nonempty (Option {m : ℕ // Forced B X q m} ↪ {m : ℕ // Entry B X q m}) := by
  obtain ⟨f⟩ := stops_of_forced w
  obtain ⟨g⟩ := entries_of_stops w
  exact ⟨f.trans g⟩


lemma finite_entry (hB : 3 ≤ B) (X q : ℕ) : {m | Entry B X q m}.Finite := by
  obtain ⟨Y,hY⟩ := uniform_dirichlet 0 X
  apply (Set.finite_Iic Y).subset
  rintro m ⟨_,⟨p,hp,rfl⟩,s,hs,_,hle,hd,hc⟩
  rcases hs.eq_two_or_odd with rfl | ho
  · exact (hc p hp hd le_rfl ⟨2,Nat.prime_two,by omega,hd⟩).elim
  obtain ⟨t,ht,_,hdt,h3,hyt⟩ := hY s hle (Nat.odd_iff.mpr ho)
  have hlt : p+32 < t+32 :=
    lt_of_not_ge (fun hge => hc t ht hdt hge ⟨3,Nat.prime_three,hB,h3⟩)
  exact Set.mem_Iic.mpr (hlt.le.trans hyt)

lemma finite_forced (B X q : ℕ) : {m | Forced B X q m}.Finite :=
  (Set.finite_Iic (q*X)).subset fun _ h => h.2.2.1

def Pass (B X q : ℕ) : Prop :=
  Nat.card {m : ℕ // Forced B X q m} < Nat.card {m : ℕ // Entry B X q m}

lemma pass_of_window (w : Window B X q n) (hB : 3 ≤ B) : Pass B X q := by
  classical
  let _ : Finite {m : ℕ // Forced B X q m} := (finite_forced B X q).to_subtype
  let _ : Finite {m : ℕ // Entry B X q m} := (finite_entry hB X q).to_subtype
  let _ := Fintype.ofFinite {m : ℕ // Forced B X q m}
  let _ := Fintype.ofFinite {m : ℕ // Entry B X q m}
  obtain ⟨f⟩ := matching w
  have hcard := Nat.card_le_card_of_injective f f.injective
  unfold Pass
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hcard ⊢
  omega

theorem perm_of_count {D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ Y : ℕ, ∃ X ≥ Y, ∀ q : ℕ, q.Prime → Odd q → D < q → q ≤ X →
      Blocked B X q → ¬Pass B X q) : Perm := by
  by_contra h
  obtain ⟨Y,hY⟩ := windows h hB D
  obtain ⟨X,hX,ha⟩ := hc Y
  obtain ⟨q,n,hD,hqX,ho,w,hbl⟩ := hY X hX
  exact ha q w.prime ho hD hqX hbl (pass_of_window w hB)
