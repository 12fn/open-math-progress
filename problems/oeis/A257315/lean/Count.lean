import Chain
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Short (q W c : ℕ) : Prop :=
  1 < c ∧ c*W < q ∧ ∃ p : ℕ, p.Prime ∧ q*c = p+32

def Neighbor (B X q W s : ℕ) : Prop :=
  s.Prime ∧ s ≠ q ∧ s ≤ X ∧ q < s*W ∧
    (∃ p : ℕ, p.Prime ∧ q*s = p+32) ∧ ClearTo B s (q*s)

variable {q W c B X n : ℕ}

lemma entry_size (w : Window B X q n) (ht : Test B X W 0) {i s : ℕ}
    (hi : 1 ≤ i) (hd : q ∣ a i) (hs : s.Prime) (hne : s ≠ q)
    (hsX : s ≤ X) (hsd : s ∣ a i) (hc : ClearTo B s (a i)) :
    q*s ∣ a i ∧ a i < s^2*W ∧ q < s*W := by
  have hi3 := (w.late i hi hd).1
  obtain ⟨ho,hg⟩ := a_odd_and_ge_35 (by omega : 2 ≤ i)
  have hd' := ((Nat.coprime_primes w.prime hs).mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hsd
  have hlt : a i < s^2*W :=
    lt_of_not_ge fun hge => ht s hs (ho.of_dvd_nat hsd) (by simpa using hsX) (hc.mono hge)
  refine ⟨hd',hlt,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := s)
  rw [show s*W*s = s^2*W by ring]
  exact (Nat.le_of_dvd (by omega) hd').trans_lt hlt

lemma short_forced (w : Window B X q n) (hqX : q ≤ X)
    (ht : Test B X W 0) (hw : 1 ≤ W) (hc : Short q W c) :
    Forced B X q (q*c) := by
  obtain ⟨hc1,hl,⟨p,hp,he⟩⟩ := hc
  have hcg := (Nat.le_mul_of_pos_right c hw).trans_lt hl
  have hpc := Nat.minFac_prime (by omega : c ≠ 1)
  have hle := Nat.minFac_le (by omega : c > 0)
  have hq : q ∣ q*c := dvd_mul_right _ _
  have hcx := Nat.mul_le_mul_left q (hcg.le.trans hqX)
  refine ⟨hq,⟨p,hp,he⟩,hcx,⟨c.minFac,hpc,by omega,
    dvd_trans (Nat.minFac_dvd _) (dvd_mul_left _ _)⟩,?_⟩
  rintro ⟨_,_,s,hs,hne,hsX,hsd,hclear⟩
  have hsd' := (hs.dvd_mul.mp hsd).resolve_left
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hs w.prime).mp hd))
  have hsc := Nat.le_of_dvd (by omega) hsd'
  have hlt : p+32 < a (n+1) := by rw [← he]; exact hcx.trans_lt w.big
  obtain ⟨i,hi,_,hi'⟩ := saturated w.large w.prime w.shared hp (he ▸ hq) hlt
  have hei := hi'.trans he.symm
  rw [← hei] at hq hsd hclear
  have hg := (entry_size w ht hi hq hs hne hsX hsd hclear).2.2
  exact hl.not_ge (hg.le.trans (Nat.mul_le_mul_right W hsc))

lemma simple_entry (w : Window B X q n) (ht : Test B X W 0) (hw : 1 ≤ W)
    (hx : W^6 ≤ X) (hb : Blocked B X q) (hqX : q ≤ X) {j : ℕ} (hj : 1 ≤ j)
    (he : Entry B X q (a j)) (hnext : q ∣ a (j+1)) :
    ∃ s, Neighbor B X q W s ∧ a j = q*s := by
  obtain ⟨hd,had,s,hs,hne,hsX,hsd,hclear⟩ := he
  obtain ⟨hi3,_,ha⟩ := w.late j hj hd
  have ho := (a_odd_and_ge_35 (by omega : 2 ≤ j)).1
  have hlt : X < q*W := by
    by_contra! hle
    apply ht q w.prime (ho.of_dvd_nat hd) (by simpa using hqX)
    exact ClearTo.mono (show ClearTo B q (q*X) from hb)
      (by rw [pow_two,mul_assoc]; exact Nat.mul_le_mul_left q hle)
  have h5 : W^5 < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := W)
    rw [← pow_succ]
    exact hx.trans_lt hlt
  obtain ⟨⟨t,he⟩,hsize,hqw⟩ := entry_size w ht hj hd hs hne hsX hsd hclear
  have ht2 : t < W^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := s*q)
    calc
      s*q*t = a j := by rw [Nat.mul_comm s q, ← he]
      _ < s^2*W := hsize
      _ = s * (s*W) := by ring
      _ ≤ s * (X*W) := Nat.mul_le_mul_left s (Nat.mul_le_mul_right _ hsX)
      _ ≤ s * (q*W*W) := Nat.mul_le_mul_left s (Nat.mul_le_mul_right _ hlt.le)
      _ = s*q*W^2 := by ring
  have ht1 : t = 1 := by
    by_contra hne1
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have htp : 0 < t := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
    have hdw := (Nat.minFac_le htp).trans ht2.le
    have hdp := Nat.minFac_prime hne1
    have hda : t.minFac ∣ a j := by rw [he]; exact dvd_trans (Nat.minFac_dvd t) (dvd_mul_left _ _)
    have hdX : t.minFac ≤ X := hdw.trans ((Nat.pow_le_pow_right hw (by decide : 2 ≤ 6)).trans hx)
    apply ht _ hdp (ho.of_dvd_nat hda) (by simpa using hdX)
    apply (ha _ hdp hda).mono
    have hge' := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
    calc
      t.minFac^2*W ≤ (W^2)^2*W := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdw _)
      _ = W^5 := by ring
      _ ≤ q := h5.le
      _ ≤ a (j+1) := Nat.le_of_dvd (by omega) hnext
  rw [ht1,mul_one] at he
  exact ⟨s,⟨hs,hne,hsX,hqw,he ▸ had,he ▸ hclear⟩,he⟩

lemma short_injection (w : Window B X q n) (ht : Test B X W 0) (hw : 1 ≤ W)
    (hx : W^6 ≤ X) (hb : Blocked B X q) (hqX : q ≤ X) :
    Nonempty (Option {c // Short q W c} ↪ {s // Neighbor B X q W s}) := by
  let Mark (u : Option {c // Short q W c}) (i : ℕ) : Prop :=
    match u with
    | none => i = n
    | some c => i ≠ n ∧ a i = q*c.val ∧ ¬Entry B X q (a i)
  have hm (u : Option {c // Short q W c}) : ∃ i, Stop q n i ∧ Mark u i := by
    cases u with
    | none => exact ⟨n,⟨le_trans (by decide) w.large,le_rfl,w.shared,Or.inl rfl⟩,rfl⟩
    | some c =>
      have hf := short_forced w hqX ht hw c.property
      obtain ⟨i,hi,hin,he,hd,hno⟩ := forced_end w hf
      have hne : i ≠ n := fun he' => hno (he'.symm ▸ w.crosses)
      exact ⟨i,⟨hi,hin,hd,Or.inr hno⟩,hne,he,he.symm ▸ hf.2.2.2.2⟩
  choose i hi using hm
  have inj : Function.Injective i := by
    intro u v he
    have hu := (hi u).2
    have hv := (hi v).2
    rw [he] at hu
    cases u <;> cases v <;> simp only [Mark] at hu hv
    · rfl
    · exact (hv.1 hu).elim
    · exact (hu.1 hv).elim
    · exact congrArg some (Subtype.ext
        (Nat.eq_of_mul_eq_mul_left w.prime.pos (hu.2.1.symm.trans hv.2.1)))
  have heads (u : Option {c // Short q W c}) :=
    run_head w (hi u).1.1 (hi u).1.2.1 (hi u).1.2.2.1
  choose j hj using heads
  have hmore (u : Option {c // Short q W c}) : q ∣ a (j u+1) := by
    rcases (hj u).2.1.eq_or_lt with he | hl
    · have hu := (hi u).2
      rw [he]
      cases u with
      | none => rw [show i none = n from hu]; exact w.crosses
      | some c =>
        have hn : ¬Entry B X q (a (i (some c))) := hu.2.2
        exact (hn (he ▸ (hj (some c)).2.2.1)).elim
    · exact (hj u).2.2.2 _ (by omega) hl
  have basis (u : Option {c // Short q W c}) :=
    simple_entry w ht hw hx hb hqX (hj u).1 (hj u).2.2.1 (hmore u)
  choose s hs using basis
  refine ⟨⟨fun u => ⟨s u,(hs u).1⟩,?_⟩⟩
  intro u v he
  have hse : s u = s v := congrArg Subtype.val he
  have hh : j u = j v :=
    a_injOn (hj u).1 (hj v).1 (by rw [(hs u).2,(hs v).2,hse])
  exact inj (le_antisymm
    (stop_order (hi v).1 (hi u).1 (hh.symm ▸ (hj v).2.1) (hj u).2.2.2)
    (stop_order (hi u).1 (hi v).1 (hh ▸ (hj u).2.1) (hj v).2.2.2))

def Excess (B X q W : ℕ) : Prop :=
  Nat.card {c // Short q W c} < Nat.card {s // Neighbor B X q W s}

theorem count_obstruction (h : ¬Perm) (hB : 3 ≤ B) (D : ℕ) :
    ∃ Y, ∀ X ≥ Y, ∀ W ≥ 1, W^6 ≤ X → Test B X W 0 →
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ D < q ∧ q ≤ X ∧ X < q*W ∧ Blocked B X q ∧ Excess B X q W := by
  classical
  obtain ⟨Y,hY⟩ := windows h hB D
  refine ⟨Y,?_⟩
  intro X hX W hw hx ht
  obtain ⟨q,n,hq,hqX,ho,w,hb⟩ := hY X hX
  have hlt : X < q*W := by
    by_contra! hle
    apply ht q w.prime ho (by simpa using hqX)
    exact ClearTo.mono (show ClearTo B q (q*X) from hb)
      (by rw [pow_two,mul_assoc]; exact Nat.mul_le_mul_left q hle)
  refine ⟨q,w.prime,ho,hq,hqX,hlt,hb,?_⟩
  obtain ⟨f⟩ := short_injection w ht hw hx hb hqX
  have hf : {s | Neighbor B X q W s}.Finite :=
    (Set.finite_Iic X).subset (fun _ hs => hs.2.2.1)
  have hg : {c | Short q W c}.Finite :=
    (Set.finite_Iic q).subset (fun c hc => (Nat.le_mul_of_pos_right c hw).trans hc.2.1.le)
  let _ : Finite {s // Neighbor B X q W s} := hf.to_subtype
  let _ : Finite {c // Short q W c} := hg.to_subtype
  let _ := Fintype.ofFinite {s // Neighbor B X q W s}
  let _ := Fintype.ofFinite {c // Short q W c}
  have hcard := Nat.card_le_card_of_injective f f.injective
  unfold Excess
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hcard ⊢
  omega

theorem perm_of_counts {D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ C : ℕ, ∃ X ≥ C, ∃ W ≥ 1, W^6 ≤ X ∧ Test B X W 0 ∧
      ∀ q : ℕ, q.Prime → Odd q → D < q → q ≤ X → X < q*W → Blocked B X q →
        ¬Excess B X q W) : Perm := by
  by_contra h
  obtain ⟨C,hC⟩ := count_obstruction h hB D
  obtain ⟨X,hX,W,hw,hx,ht,hh⟩ := hc C
  obtain ⟨q,hp,ho,hq,hqX,hlt,hb,he⟩ := hC X hX W hw hx ht
  exact hh q hp ho hq hqX hlt hb he

