import Base
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Perm : Prop := Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime}

lemma tail (h : ¬Perm) (B : ℕ) :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N, B < (a n).minFac :=
  minFac_eventually_gt_of_no_infinite (fun he => h (bijOn_of_exists_prime_infinite_dvd he)) B

lemma first_exit (h : ¬Perm) {V : Set ℕ} (hV : V.Finite) (h5 : 5 ∈ V) (h7 : 7 ∈ V) :
    ∃ n r : ℕ, 2 ≤ n ∧ r.Prime ∧ r ∣ a (n+1) ∧ r ∉ V ∧
      ∀ i, 2 ≤ i → i ≤ n → ∀ s : ℕ, s.Prime → s ∣ a i → s ∈ V := by
  classical
  obtain ⟨B,hB⟩ := hV.bddAbove
  obtain ⟨N,hN,hN'⟩ := tail h B
  let P (i : ℕ) := 2 ≤ i ∧ ∃ s : ℕ, s.Prime ∧ s ∣ a i ∧ s ∉ V
  have hex : ∃ i, P i := by
    have hge := (a_odd_and_ge_35 hN).2
    exact ⟨N,hN,(a N).minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,
      fun hs => (hN' N le_rfl).not_ge (hB hs)⟩
  obtain ⟨hi,r,hr,hd,hout⟩ := Nat.find_spec hex
  have hne : Nat.find hex ≠ 2 := by
    intro he
    rw [he] at hd
    change r ∣ 5 * 7 at hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact hout (((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp hd).symm ▸ h5)
    · exact hout (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_seven).mp hd).symm ▸ h7)
  refine ⟨Nat.find hex - 1,r,by omega,hr,by simpa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] using hd, hout,?_⟩
  intro i hi2 hin s hs hsd
  by_contra hso
  exact Nat.find_min hex (by omega : i < Nat.find hex) ⟨hi2,s,hs,hsd,hso⟩

lemma saturated {n q p : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hd : q ∣ a n)
    (hp : p.Prime) (hdp : q ∣ p + 32) (hlt : p + 32 < a (n+1)) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = p + 32 := by
  have hg := Nat.dvd_gcd hdp hd
  have hpos : 0 < Nat.gcd (p + 32) (a n) :=
    Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
  have hg' := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hg)
  have hmem : p + 32 ∈ L (n-1) := by
    by_contra hno
    exact hlt.not_ge ((a_step_props hn).2.2 _ ⟨p,hp,rfl⟩ hno hg')
  obtain ⟨i,hi,hle,he⟩ := (mem_L_iff_exists_a _ _).mp hmem
  exact ⟨i,hi,by omega,he⟩

lemma crossing (h : ¬Perm) {V : Set ℕ} (hV : V.Finite) (h5 : 5 ∈ V) (h7 : 7 ∈ V) :
    ∃ q r n : ℕ, q.Prime ∧ Odd q ∧ q ∈ V ∧ r.Prime ∧ r ∉ V ∧ 2 ≤ n ∧
      q ∣ a n ∧ q*r ∣ a (n+1) ∧
      (∀ p : ℕ, p.Prime → q ∣ p + 32 → p + 32 < a (n+1) →
        ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = p + 32) ∧
      ∀ i, 2 ≤ i → i ≤ n → ∀ s : ℕ, s.Prime → s ∣ a i → s ∈ V := by
  obtain ⟨n,r,hn,hr,hdr,hrout,hprev⟩ := first_exit h hV h5 h7
  let g := Nat.gcd (a (n+1)) (a n)
  let q := g.minFac
  have hg : 1 < g := (a_step_props hn).2.1
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ a n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have hd' : q ∣ a (n+1) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  have hqv := hprev n hn le_rfl q hq hd
  have hc := (Nat.coprime_primes hq hr).mpr (fun he => hrout (he ▸ hqv))
  exact ⟨q,r,n,hq,(a_odd_and_ge_35 hn).1.of_dvd_nat hd,hqv,hr,hrout,hn,hd,
    hc.mul_dvd_of_dvd_of_dvd hd' hdr,fun _ => saturated hn hq hd,hprev⟩

lemma small_factor_bound (h : ¬Perm) (B : ℕ) :
    ∃ M, ∀ i ≥ 1, ∀ b : ℕ, b.Prime → b ≤ B → b ∣ a i → a i ≤ M := by
  obtain ⟨N,hN,ht⟩ := tail h B
  refine ⟨(L N).sum,?_⟩
  intro i hi b hb hbB hd
  have hiN : i < N := by
    by_contra! hle
    exact (ht i hle).not_ge ((Nat.minFac_le_of_dvd hb.two_le hd).trans hbB)
  exact List.le_sum_of_mem ((mem_L_iff_exists_a N _).mpr ⟨i,hi,by omega,rfl⟩)

def Small (B m : ℕ) : Prop := ∃ b : ℕ, b.Prime ∧ b ≤ B ∧ b ∣ m

lemma interval_obstruction (h : ¬Perm) (B : ℕ) :
    ∃ M, ∀ X ≥ 7, ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ X ∧
      ∀ p : ℕ, p.Prime → q ∣ p + 32 → p + 32 ≤ q*X → Small B (p+32) → p + 32 ≤ M := by
  obtain ⟨M,hM⟩ := small_factor_bound h B
  refine ⟨M,?_⟩
  intro X hX
  obtain ⟨q,r,n,hq,hodd,hqX,hr,hrX,hn,_,hqr,hs,_⟩ :=
    crossing h (Set.finite_Iic X) (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hX)
  have hrgt : X < r := lt_of_not_ge (fun hle => hrX (Set.mem_Iic.mpr hle))
  have hge := (a_odd_and_ge_35 (by omega : 2 ≤ n+1)).2
  have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrgt hq.pos)
      (Nat.le_of_dvd (by omega) hqr)
  refine ⟨q,hq,hodd,hqX,?_⟩
  rintro p hp hd hle ⟨b,hb,hbB,hbd⟩
  obtain ⟨i,hi,_,he⟩ := hs p hp hd (lt_of_le_of_lt hle hlt)
  rw [← he] at hbd ⊢
  exact hM i hi b hb hbB hbd

lemma uniform_dirichlet (M D : ℕ) :
    ∃ Y, ∀ q ≤ D, Odd q → ∃ p : ℕ, p.Prime ∧ M < p + 32 ∧
      q ∣ p + 32 ∧ 3 ∣ p + 32 ∧ p + 32 ≤ Y := by
  induction D with
  | zero =>
    refine ⟨0,?_⟩
    intro q hq ho
    rw [Nat.odd_iff] at ho
    omega
  | succ D ih =>
    obtain ⟨Y,hY⟩ := ih
    by_cases ho : Odd (D+1)
    · obtain ⟨p,hg,hp,hd⟩ :=
        exists_prime_add_32_dvd_gt (ho.mul (by decide : Odd (3 : ℕ))) M
      refine ⟨max Y (p+32),?_⟩
      intro q hq hoq
      rcases hq.eq_or_lt with he | hl
      · subst q
        exact ⟨p,hp,by omega,dvd_of_mul_right_dvd hd,dvd_of_mul_left_dvd hd,le_max_right _ _⟩
      obtain ⟨p',hp',hg',hd',h3',hle⟩ := hY q (by omega) hoq
      exact ⟨p',hp',hg',hd',h3',by omega⟩
    · refine ⟨Y,?_⟩
      intro q hq hoq
      have hne : q ≠ D+1 := fun he => ho (he ▸ hoq)
      exact hY q (by omega) hoq

def Blocked (B X q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → q ∣ p + 32 → p + 32 ≤ q * X → ¬Small B (p + 32)

theorem eventual_block (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
    ∃ Y, ∀ X ≥ Y, ∃ q : ℕ, q.Prime ∧ Odd q ∧ D < q ∧ q ≤ X ∧ Blocked B X q := by
  obtain ⟨M,hM⟩ := interval_obstruction h B
  obtain ⟨Y,hY⟩ := uniform_dirichlet M (max D M)
  refine ⟨max 7 Y,?_⟩
  intro X hX
  obtain ⟨q,hq,ho,hqX,hlim⟩ := hM X (by omega)
  have hlarge : max D M < q := by
    by_contra! hle
    obtain ⟨p,hp,hg,hd,h3,hpy⟩ := hY q hle ho
    have hpx : p+32 ≤ q*X :=
      le_trans (by omega : p+32 ≤ X) (Nat.le_mul_of_pos_left X hq.pos)
    exact hg.not_ge (hlim p hp hd hpx ⟨3,Nat.prime_three,hB,h3⟩)
  refine ⟨q,hq,ho,by omega,hqX,?_⟩
  intro p hp hd hpx hs
  have hm := hlim p hp hd hpx hs
  have hsmall := Nat.le_of_dvd (by omega) hd
  omega

theorem perm_of_cutoffs {B D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ Y : ℕ, ∃ X ≥ Y, ∀ q : ℕ, q.Prime → Odd q → D < q → q ≤ X →
      ∃ p : ℕ, p.Prime ∧ q ∣ p + 32 ∧ p + 32 ≤ q * X ∧ Small B (p + 32)) :
    Perm := by
  by_contra h
  obtain ⟨Y,hY⟩ := eventual_block h hB D
  obtain ⟨X,hX,hall⟩ := hc Y
  obtain ⟨q,hq,ho,hD,hle,hblock⟩ := hY X hX
  obtain ⟨p,hp,hd,hpx,hs⟩ := hall q hq ho hD hle
  exact hblock p hp hd hpx hs

theorem perm_of_quadratic {D : ℕ}
    (h : ∀ q : ℕ, q.Prime → Odd q → D < q →
      ∃ p : ℕ, p.Prime ∧ (3*q) ∣ p + 32 ∧ p + 32 ≤ q*q) : Perm := by
  apply perm_of_cutoffs (B := 3) (D := D) le_rfl
  intro Y
  refine ⟨Y,le_rfl,?_⟩
  intro q hq ho hg hle
  obtain ⟨p,hp,hd,hpx⟩ := h q hq ho hg
  exact ⟨p,hp,dvd_of_mul_left_dvd hd, hpx.trans (Nat.mul_le_mul_left q hle),
    3,Nat.prime_three,le_rfl,dvd_of_mul_right_dvd hd⟩

def Shared (q i : ℕ) := 2 ≤ i ∧ q.Prime ∧ q ∣ a i ∧ q ∣ a (i+1)

def Final (q i : ℕ) := Shared q i ∧ ∀ j, Shared q j → j ≤ i

lemma has_shared (i : ℕ) (hi : 2 ≤ i) : ∃ q : ℕ, Shared q i := by
  let g := Nat.gcd (a (i+1)) (a i)
  have hg : 1 < g := (a_step_props hi).2.1
  exact ⟨g.minFac,hi,Nat.minFac_prime (by omega),
    dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _),
    dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)⟩

lemma has_final (h : ¬Perm) {q i : ℕ} (hi : Shared q i) : ∃ j ≥ i, Final q j := by
  have hs : Set.Nonempty {j | Shared q j} := ⟨i,hi⟩
  obtain ⟨N,_,hN⟩ := tail h q
  have hb : BddAbove {j | Shared q j} := by
    refine ⟨N,?_⟩
    intro j hj
    by_contra! hgt
    exact (hN j hgt.le).not_ge (Nat.minFac_le_of_dvd hj.2.1.two_le hj.2.2.1)
  exact ⟨sSup {j | Shared q j},le_csSup hb hi,Nat.sSup_mem hs hb,
    fun _ hj => le_csSup hb hj⟩

lemma final_path (h : ¬Perm) :
    ∃ Q T : ℕ → ℕ, StrictMono T ∧ (∀ i, Final (Q i) (T i)) ∧
      ∀ i, Shared (Q (i+1)) (T i+1) := by
  let S := {v : ℕ × ℕ // Final v.1 v.2}
  have next : ∀ v : S, ∃ w : S, v.val.2 < w.val.2 ∧ Shared w.val.1 (v.val.2+1) := by
    intro v
    have hi := v.property.1.1
    obtain ⟨q,hq⟩ := has_shared (v.val.2+1) (by omega)
    obtain ⟨j,hj,hf⟩ := has_final h hq
    exact ⟨⟨(q,j),hf⟩,hj,hq⟩
  choose f hf using next
  obtain ⟨q,hq⟩ := has_shared 2 le_rfl
  obtain ⟨j,_,hj⟩ := has_final h hq
  let w : ℕ → S := Nat.rec (motive := fun _ => S) ⟨(q,j),hj⟩ (fun _ v => f v)
  exact ⟨fun i => (w i).val.1,fun i => (w i).val.2,
    strictMono_nat_of_lt_succ (fun i => (hf (w i)).1),
    fun i => (w i).property,fun i => (hf (w i)).2⟩

def ClearTo (B q y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → q ∣ p + 32 → p + 32 ≤ y → ¬Small B (p + 32)

lemma clear_departure {B M : ℕ}
    (hm : ∀ i ≥ 1, ∀ b : ℕ, b.Prime → b ≤ B → b ∣ a i → a i ≤ M)
    {q n : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hd : q ∣ a n) (hg : M < q) :
    ClearTo B q (a (n+1)) := by
  rintro p hp hdp hle ⟨b,hb,hbB,hbd⟩
  have hex : ∃ i, 1 ≤ i ∧ a i = p + 32 := by
    rcases hle.eq_or_lt with he | hl
    · exact ⟨n+1, by omega, he.symm⟩
    obtain ⟨i,hi,_,he⟩ := saturated hn hq hd hp hdp hl
    exact ⟨i,hi,he⟩
  obtain ⟨i,hi,he⟩ := hex
  rw [← he] at hbd
  have hm' := hm i hi b hb hbB hbd
  have hle' := Nat.le_of_dvd (by omega) hdp
  omega

def Edge (B q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ Odd q ∧ Odd r ∧ q ≠ r ∧
    ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ q*r ∣ p+32 ∧ r ∣ s+32 ∧ ¬ q ∣ s+32 ∧
      ClearTo B q (p+32) ∧ ClearTo B q (s+32) ∧ ClearTo B r (s+32)

lemma edge_of_final {B M : ℕ}
    (hm : ∀ i ≥ 1, ∀ b : ℕ, b.Prime → b ≤ B → b ∣ a i → a i ≤ M)
    {q r n : ℕ} (hf : Final q n) (hs : Shared r (n+1)) (hqM : M < q) (hrM : M < r) :
    Edge B q r := by
  obtain ⟨⟨hn,hq,hd,hd'⟩,hlast⟩ := hf
  obtain ⟨hn',hr,hrd,hrd'⟩ := hs
  have hno : ¬q ∣ a (n+1+1) :=
    fun he => (Nat.lt_succ_self n).not_ge (hlast _ ⟨hn',hq,hd',he⟩)
  have hne : q ≠ r := by rintro rfl; exact hno hrd'
  have hqr := ((Nat.coprime_primes hq hr).mpr hne).mul_dvd_of_dvd_of_dvd hd' hrd
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1)
  obtain ⟨s,hs',he'⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1+1)
  have ho := (a_odd_and_ge_35 hn').1
  refine ⟨hq,hr,ho.of_dvd_nat hd',ho.of_dvd_nat hrd,hne,p,s,hp,hs',?_⟩
  rw [← he, ← he']
  exact ⟨hqr,hrd',hno,clear_departure hm hn hq hd hqM,
    clear_departure hm hn' hq hd' hqM,clear_departure hm hn' hr hrd hrM⟩

theorem escape_path (h : ¬Perm) :
    ∃ Q : ℕ → ℕ, Function.Injective Q ∧
      ∀ B : ℕ, ∃ N, ∀ i ≥ N, B < Q i ∧ Edge B (Q i) (Q (i+1)) := by
  obtain ⟨Q,T,ht,hf,hs⟩ := final_path h
  refine ⟨Q,?_,?_⟩
  · intro i j he
    apply ht.injective
    exact le_antisymm ((hf j).2 _ (he ▸ (hf i).1)) ((hf i).2 _ (he.symm ▸ (hf j).1))
  intro B
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,_,hN⟩ := tail h (max B M)
  have large (i : ℕ) (hi : N ≤ i) : max B M < Q i :=
    (hN _ (hi.trans (ht.id_le i))).trans_le
      (Nat.minFac_le_of_dvd (hf i).1.2.1.two_le (hf i).1.2.2.1)
  refine ⟨N,?_⟩
  intro i hi
  have h1 := large i hi
  have h2 := large (i+1) (by omega)
  exact ⟨by omega,edge_of_final hm (hf i) (hs i) (by omega) (by omega)⟩

lemma edge_bounded {B : ℕ} (hB : 3 ≤ B) (q : ℕ) :
    ∃ C, ∀ r : ℕ, Edge B q r → r ≤ C := by
  by_cases ho : Odd q
  · obtain ⟨p,_,hp,hd⟩ := exists_prime_add_32_dvd_gt (ho.mul (by decide : Odd (3 : ℕ))) 0
    refine ⟨p+32,?_⟩
    rintro r ⟨_,_,_,_,_,t,s,_,_,hdr,_,_,hc,_⟩
    have hlt : t+32 < p+32 :=
      lt_of_not_ge (fun hle => hc _ hp (dvd_of_mul_right_dvd hd) hle
        ⟨3,Nat.prime_three,hB,dvd_of_mul_left_dvd hd⟩)
    exact (Nat.le_of_dvd (by omega) (dvd_of_mul_left_dvd hdr)).trans hlt.le
  exact ⟨0,fun _ he => (ho he.2.2.1).elim⟩

theorem perm_of_no_path {B : ℕ}
    (h : ¬ ∃ Q : ℕ → ℕ, Function.Injective Q ∧ ∀ i, Edge B (Q i) (Q (i+1))) : Perm := by
  by_contra hn
  obtain ⟨Q,hQ,hf⟩ := escape_path hn
  obtain ⟨N,hN⟩ := hf B
  apply h
  exact ⟨fun i => Q (N+i),fun i j he => Nat.add_left_cancel (hQ he),
    fun i => (hN (N+i) (by omega)).2⟩

