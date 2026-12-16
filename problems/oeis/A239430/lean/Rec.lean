import Quant
open OMA.S_oeis_a239430
namespace A239430.Record
open Finset Filter

def fresh (x : ℕ) : Prop := ∀ t < x, intervalCount t < intervalCount x

instance (x : ℕ) : Decidable (fresh x) := by unfold fresh; infer_instance

lemma first_step {x : ℕ} (hx : 1 < x) (hf : fresh x) :
    (2*x-1).Prime ∧ ¬x.Prime := by
  obtain _|x := x
  · omega
  have h1 := step x
  have h2 := hf x (by omega)
  rw [if_neg (by omega : x ≠ 0)] at h1
  rw [show 2*(x+1)-1=2*x+1 by omega]
  unfold inc at h1
  split_ifs at h1 <;> first | omega | exact ⟨by assumption,by assumption⟩

def both (n : ℕ) := (Ico 1 n).filter fun k =>
  (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) ∧ fresh k ∧ fresh (n-k)

def gb (n : ℕ) := (Icc 0 n).filter fun p => p.Prime ∧ (n-p).Prime

lemma both_le (n : ℕ) : (both n).card ≤ a n := by
  apply card_le_card
  intro k hk
  obtain ⟨hi,hp,hs,_⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hi,hp,hs⟩

theorem both_le_goldbach (n : ℕ) : (both n).card ≤ (gb (2*n-2)).card + 1 := by
  have le : ((both n).erase (n-1)).card ≤ (gb (2*n-2)).card := by
    apply card_le_card_of_injOn (fun k => 2*k-1)
    · intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      obtain ⟨hi,hp,_,h₁,h₂⟩ := mem_filter.mp hk
      rw [mem_Ico] at hi
      have h : 1 < k := by
        by_contra! hk'
        rw [show k=1 by omega] at hp
        exact (by decide : ¬ (intervalCount 1).Prime) hp
      dsimp
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(first_step h h₁).1,?_⟩
      rw [show 2*n-2-(2*k-1)=2*(n-k)-1 by omega]
      exact (first_step (by omega) h₂).1
    · intro j hj k hk h
      dsimp at h
      omega
  by_cases h : n-1 ∈ both n
  · rw [card_erase_of_mem h] at le
    omega
  · rw [erase_eq_of_notMem h] at le
    omega


theorem goldbach_of_records {B : ℕ} (h : ∀ n ≥ B, 2 ≤ (both n).card) :
    ∀ s : ℕ, 2*B ≤ s → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = s := by
  rintro s hs ⟨x,hx⟩
  have hl := h (x+1) (by omega)
  have hr := both_le_goldbach (x+1)
  rw [show 2*(x+1)-2=s by omega] at hr
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (gb s).card by omega)
  obtain ⟨hi,hp,hq⟩ := mem_filter.mp hp
  exact ⟨p,s-p,hp,hq,Nat.add_sub_of_le (mem_Icc.mp hi).2⟩

lemma ge_level (v : ℕ) : ∃ i, v ≤ intervalCount i :=
  (Local.F_grows.eventually (eventually_ge_atTop v)).exists

def visit (v : ℕ) := Nat.find (ge_level v)

lemma visit_le {v i : ℕ} (h : v ≤ intervalCount i) : visit v ≤ i :=
  Nat.find_min' (ge_level v) h

lemma visit_spec (v : ℕ) : intervalCount (visit v) = v ∧ fresh (visit v) := by
  have h : v ≤ intervalCount (visit v) := Nat.find_spec (ge_level v)
  have h' : ∀ i < visit v, intervalCount i < v :=
    fun _ hi => lt_of_not_ge (Nat.find_min (ge_level v) hi)
  refine ⟨?_,fun i hi => (h' i hi).trans_le h⟩
  by_cases hz : visit v = 0
  · rw [hz,show intervalCount 0 = 0 by decide] at h ⊢
    omega
  have hi := h' (visit v-1) (by omega)
  have hs := step_bounds (visit v-1)
  rw [Nat.sub_add_cancel (by omega)] at hs
  omega

lemma visit_space {u v : ℕ} (h : u ≤ v) :
    visit u + (v-u) ≤ visit v := by
  have hi := visit_le (h.trans (visit_spec v).1.ge)
  have hb := (lipschitz hi).1
  rw [(visit_spec v).1,(visit_spec u).1] at hb
  omega

def rs (j : ℕ) := visit (j*j)

lemma rs_space (j : ℕ) : rs j + (2*j+1) ≤ rs (j+1) := by
  have h := visit_space (Nat.mul_le_mul (Nat.le_succ j) (Nat.le_succ j))
  rwa [show (j+1)*(j+1)-j*j=2*j+1 from Nat.sub_eq_of_eq_add (by ring)] at h

lemma rs_mono : StrictMono rs := strictMono_nat_of_lt_succ fun j => by
  have := rs_space j
  omega


lemma rs_level (j : ℕ) : intervalCount (rs j) = j*j := (visit_spec _).1

lemma rs_pos {j : ℕ} (hj : 0 < j) : 0 < rs j :=
  (Nat.zero_le _).trans_lt (rs_mono hj)

lemma rs_prime {j : ℕ} (hj : 1 < j) :
    (2*rs j-1).Prime ∧ ¬(rs j).Prime :=
  first_step (lt_of_le_of_lt (rs_pos Nat.zero_lt_one : 1 ≤ rs 1) (rs_mono hj)) (visit_spec _).2

def probes (n : ℕ) := Ioc 0 (intervalCount (n/2)).sqrt
def hits (n : ℕ) := (probes n).filter fun j => (intervalCount (n-rs j)).Prime

lemma probe_range {n j : ℕ} (hj : j ∈ probes n) : 0 < rs j ∧ rs j ≤ n/2 := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
  exact ⟨rs_pos h1,visit_le (Nat.le_sqrt.mp h2)⟩

theorem hits_le (n : ℕ) : (hits n).card ≤ a n := by
  apply card_le_card_of_injOn (fun j => n-rs j)
  · intro j hj
    obtain ⟨h,hp⟩ := mem_filter.mp hj
    have := probe_range h
    dsimp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp,⟨j,by
      rw [show n-(n-rs j)=rs j by omega,rs_level]⟩⟩
  · intro i hi j hj he
    dsimp at he
    have := probe_range (mem_filter.mp hi).1
    have := probe_range (mem_filter.mp hj).1
    exact rs_mono.injective (by omega)

theorem composite_probes : ∀ᶠ n : ℕ in atTop, a n < 2 →
    ∃ e : ℕ, ∀ j ∈ probes n, j ≠ e →
      ∃ p : ℕ, p.Prime ∧ p*p ≤ intervalCount (n-rs j) ∧ p ∣ intervalCount (n-rs j) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Local.F_grows.eventually (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop (2*B)] with n hn
  intro ha
  have hc := hits_le n
  have he : ∃ e, ∀ j ∈ hits n, j = e := by
    by_cases hh : (hits n).Nonempty
    · obtain ⟨e,he⟩ := hh
      exact ⟨e,fun _ hj => card_le_one.mp (by omega : (hits n).card ≤ 1) _ hj _ he⟩
    · exact ⟨0,fun j hj => (hh ⟨j,hj⟩).elim⟩
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_⟩
  intro j hj hj'
  have hp : ¬ (intervalCount (n-rs j)).Prime :=
    fun h => hj' (he j (mem_filter.mpr ⟨hj,h⟩))
  have hv : 2 ≤ intervalCount (n-rs j) := hB _ (by have := probe_range hj; omega)
  exact ⟨(intervalCount (n-rs j)).minFac,Nat.minFac_prime (by omega),by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hp,Nat.minFac_dvd _⟩




open Nat
lemma growth24 {s : ℕ} (hs : 256 ≤ s) : (s+1)^24 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^24 by decide)
    calc
      64^24 * (s+1+1)^24 = (64*(s+1+1))^24 := (mul_pow _ _ _).symm
      _ ≤ (65*(s+1))^24 := by exact Nat.pow_le_pow_left (by omega) 24
      _ = 65^24 * (s+1)^24 := mul_pow _ _ _
      _ ≤ (64^24*2) * 2^s := Nat.mul_le_mul (by decide) ih
      _ = 64^24 * 2^(s+1) := by ring

lemma central_on_primes (n : ℕ) :
    n.centralBinom = ∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p := by
  rw [Nat.primesLE_eq_filter_range]
  apply n.prod_pow_factorization_centralBinom.symm.trans
  symm
  apply prod_filter_of_ne
  intro p _ h
  by_contra hp
  rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp,pow_zero] at h
  exact h rfl

lemma factor_bound {n p : ℕ} (hn : 2 < n) (hp : p ∈ (2*n).primesLE) :
    p ^ n.centralBinom.factorization p ≤
      (if p ≤ sqrt (2*n) then 2*n else 1) * (if p ≤ 2*n/3 then p else 1) *
      (if n < p then 2*n else 1) := by
  obtain ⟨h,ppr⟩ := Nat.mem_primesLE.mp hp
  have hpos := ppr.pos
  have h2 : 0 < 2*n := by omega
  have hp2 : p ^ n.centralBinom.factorization p ≤ 2*n :=
    Nat.pow_factorization_choose_le h2
  by_cases h1 : p ≤ sqrt (2*n)
  · rw [if_pos h1]
    split_ifs <;> first | omega | nlinarith
  rw [if_neg h1,one_mul]
  by_cases h3 : n < p
  · rwa [if_pos h3, if_neg (by omega : ¬p ≤ 2*n/3),one_mul]
  rw [if_neg h3,mul_one]
  split
  · exact (pow_right_mono₀ ppr.one_lt.le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h1)))).trans (pow_one p).le
  · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) (by omega),
      pow_zero]


lemma central_upper {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(sqrt (2*n) + intervalCount n) * 4^(2*n/3) := by
  have hsmall : ((2*n).primesLE.filter (fun p => p ≤ sqrt (2*n))).card ≤ sqrt (2*n) := by
    apply le_trans _ (show (Icc 1 (sqrt (2*n))).card ≤ sqrt (2*n) by simp)
    apply card_le_card
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp1).2.pos,hp2⟩
  have hmid : (2*n).primesLE.filter (fun p => p ≤ 2*n/3) = (2*n/3).primesLE := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (by omega),h.2⟩,h.1⟩⟩
  have hbig : (2*n).primesLE.filter (fun p => n < p) = (2*n).primesLE \ n.primesLE := by
    ext p
    simp only [Finset.mem_sdiff,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨h,fun hp => hh.not_ge hp.1⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,lt_of_not_ge (fun hp => hh ⟨hp,h.2⟩)⟩
  rw [central_on_primes]
  apply (prod_le_prod' (fun p hp => factor_bound hn hp)).trans
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,← prod_filter,
    hmid,hbig,prod_const,prod_const,card_sdiff_of_subset (Nat.primesLE_mono (by omega)),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,
    pow_add, mul_right_comm]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    exact pow_right_mono₀ (by omega) hsmall
  · exact primorial_le_four_pow _


theorem explicit_lower {n : ℕ} (hn : 32768 ≤ n) :
    2 * sqrt (2*n) < intervalCount n := by
  let s := sqrt (2*n)
  have hlo : 256 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hbase : (2*n)^12 ≤ 2^s := calc
    _ ≤ ((s+1)^2)^12 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _).le _
    _ = (s+1)^24 := by rw [← pow_mul]
    _ ≤ _ := growth24 hlo
  by_contra! hb
  change intervalCount n ≤ 2*s at hb
  have hsub : (n * (2*n)^(s + intervalCount n))^3 ≤ 4^n := calc
    _ ≤ ((2*n)*(2*n)^(s + intervalCount n))^3 := by gcongr; omega
    _ = (2*n)^((s+intervalCount n+1)*3) := by rw [mul_comm (2*n),← pow_succ,← pow_mul]
    _ ≤ (2*n)^(12*s) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((2*n)^12)^s := pow_mul _ _ _
    _ ≤ (2^s)^s := Nat.pow_le_pow_left hbase _
    _ = 2^(s*s) := (pow_mul _ _ _).symm
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)
    _ = 4^n := by rw [pow_mul]; rfl
  have hc := (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
    (Nat.mul_le_mul_left n (central_upper (by omega : 2 < n)))
  rw [← mul_assoc] at hc
  have ht := Nat.pow_lt_pow_left hc (show 3 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul] at ht
  apply ht.not_ge
  apply (Nat.mul_le_mul_right _ hsub).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def passes (x d : ℕ) : Prop := ∀ p ≤ d, 2 ≤ p → p ∣ x → x ≤ p

instance (x d : ℕ) : Decidable (passes x d) := by unfold passes; infer_instance

def stage (n d : ℕ) := (probes n).filter fun j => passes (intervalCount (n-rs j)) d

lemma pass_start (n : ℕ) : stage n 1 = probes n := by
  apply filter_true_of_mem
  intro j _ p hp hp'
  omega

lemma probe_count (n : ℕ) : (probes n).card = (intervalCount (n/2)).sqrt := by
  simp [probes]

lemma start_count {n : ℕ} (hn : 1000000 < n) : 30 ≤ (stage n 1).card := by
  rw [pass_start,probe_count,Nat.le_sqrt]
  have h1 := explicit_lower (by omega : 32768 ≤ n/2)
  have h2 : 450 ≤ (2*(n/2)).sqrt := Nat.le_sqrt.mpr (by omega)
  omega

lemma stage_end {n d : ℕ} (hn : 1000000 < n) (hd : n ≤ d*d) :
    stage n d = hits n := by
  ext j
  simp only [stage,hits,mem_filter]
  have ht : j ∈ probes n → 2 ≤ intervalCount (n-rs j) := by
    intro h
    have h1 := probe_range h
    have h2 := explicit_lower (by omega : 32768 ≤ n-rs j)
    have h3 : 1 ≤ (2*(n-rs j)).sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  constructor
  · rintro ⟨hj,hp⟩
    refine ⟨hj,?_⟩
    have hv := ht hj
    by_contra hx
    let x := intervalCount (n-rs j)
    have hm : x.minFac * x.minFac ≤ d*d := by
      rw [← sq]
      exact (Nat.minFac_sq_le_self (by omega) hx).trans
        ((Local.F_upper _).trans ((Nat.sub_le _ _).trans hd))
    have ht : x.minFac ≤ d := by nlinarith
    have hf : x.minFac.Prime := Nat.minFac_prime (by unfold x; omega)
    have hg : x ≤ x.minFac := hp x.minFac ht hf.two_le (Nat.minFac_dvd _)
    have : x=x.minFac := le_antisymm hg (Nat.minFac_le (by unfold x; omega))
    exact hx (show x.Prime from this.symm ▸ hf)
  · rintro ⟨hj,hp⟩
    refine ⟨hj,?_⟩
    intro p _ hp' hx
    exact le_of_eq ((Nat.dvd_prime hp).mp hx |>.resolve_left (by omega)).symm

def Retention (n : ℕ) : Prop :=
  ∀ b : ℕ, (2^b)*(2^b) < n → (stage n (2^b)).card + 2 ≤ 3 * (stage n (2^(b+1))).card

lemma maintain {n : ℕ} (hn : 1000000 < n) (h : Retention n) (b : ℕ) :
    2 ≤ (stage n (2^b)).card := by
  induction b with
  | zero =>
    rw [pow_zero]
    have := start_count hn
    omega
  | succ b ih =>
    rcases lt_or_ge (2^b*2^b) n with hlt|hle
    · have := h b hlt
      omega
    · have h2 : n ≤ 2^(b+1)*2^(b+1) := by rw [pow_succ]; nlinarith
      rwa [stage_end hn h2, ← stage_end hn hle]

theorem two_of_retention {n : ℕ} (hn : 1000000 < n) (h : Retention n) : 2 ≤ a n := by
  have hh := maintain hn h n
  have hg : n ≤ (2^n)*(2^n) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [stage_end hn hg] at hh
  exact hh.trans (hits_le n)



lemma interval_upper {t k : ℕ} (h : 2^t ≤ k) : t * intervalCount k ≤ 2*k := by
  let D := (2*k).primesLE \ k.primesLE
  have card : D.card = intervalCount k := by
    rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega)),Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    rfl
  have hg (p : ℕ) (hp : p ∈ D) : p.Prime ∧ k < p ∧ p ≤ 2*k := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h1,h3⟩ := Nat.mem_primesLE.mp h1
    exact ⟨h3,lt_of_not_ge (fun h4 => h2 (Nat.mem_primesLE.mpr ⟨h4,h3⟩)),h1⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← card,pow_mul,pow_mul,← prod_const]
  calc
    _ ≤ ∏ p ∈ D, p := prod_le_prod' fun p hp => h.trans (hg p hp).2.1.le
    _ ≤ k.centralBinom := by
      apply Nat.le_of_dvd (Nat.centralBinom_pos k)
      change _ ∣ (2*k).choose k
      rw [two_mul]
      apply prod_primes_dvd _ (fun p hp => (hg p hp).1.prime)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hg p hp
      exact hpr.dvd_choose_add h1 h1 (by omega)
    _ ≤ (2^2)^k := Nat.centralBinom_le_four_pow _

lemma value_bounds {n j : ℕ} (hn : 1000000 < n) (hj : j ∈ probes n) :
    2 ≤ intervalCount (n-rs j) ∧ 9 * intervalCount (n-rs j) ≤ n := by
  have h1 := probe_range hj
  have h2 := explicit_lower (by omega : 32768 ≤ n-rs j)
  have h3 : 1 ≤ (2*(n-rs j)).sqrt := Nat.le_sqrt.mpr (by omega)
  have h4 := interval_upper (by omega : 2^18 ≤ n-rs j)
  omega

lemma passes_iff {x d : ℕ} (hx : 2 ≤ x) :
    passes x d ↔ x.Prime ∨ d < x.minFac := by
  constructor
  · intro h
    by_cases he : d < x.minFac
    · exact .inr he
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hl := h _ (le_of_not_gt he) hp.two_le (Nat.minFac_dvd x)
    have hle := Nat.minFac_le (show 0 < x by omega)
    exact .inl ((show x.minFac=x by omega) ▸ hp)
  · rintro (h|h) p hpd hp hd
    · exact le_of_eq ((Nat.dvd_prime h).mp hd |>.resolve_left (by omega)).symm
    · have := Nat.minFac_le_of_dvd hp hd
      omega

lemma stage_sharp {n d : ℕ} (hn : 1000000 < n) (hd : n ≤ 9*(d*d)) :
    stage n d = hits n := by
  ext j
  simp only [stage,hits,mem_filter]
  by_cases hj : j ∈ probes n
  · obtain ⟨h1,h2⟩ := value_bounds hn hj
    simp only [hj,true_and,passes_iff h1]
    apply or_iff_left_iff_imp.mpr
    intro hh
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  · simp [hj]


def removed (n d : ℕ) := (probes n).filter fun j =>
  ¬ (intervalCount (n-rs j)).Prime ∧ (intervalCount (n-rs j)).minFac ∈ Ioc d (2*d)

lemma decomposition {n : ℕ} (hn : 1000000 < n) (d : ℕ) :
    (stage n d).card = (stage n (2*d)).card + (removed n d).card := by
  have h1 : stage n (2*d) ⊆ stage n d := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,fun p h => hp p (by omega)⟩
  have h2 : removed n d = stage n d \ stage n (2*d) := by
    ext j
    simp only [removed,stage,Finset.mem_sdiff,mem_filter,mem_Ioc]
    by_cases hj : j ∈ probes n
    · simp only [hj,true_and,passes_iff (value_bounds hn hj).1,not_or,not_lt]
      tauto
    · simp [hj]
  rw [h2,card_sdiff_of_subset h1]
  have := card_le_card h1
  omega

def Quarter (n : ℕ) : Prop :=
  ∀ b : ℕ, 9*(2^b*2^b) < n →
    (removed n (2^b)).card + 3 ≤ 3 * (stage n (2^(b+1))).card

lemma retain_quarter {n : ℕ} (hn : 1000000 < n) (h : Quarter n) (b : ℕ) :
    2 ≤ (stage n (2^b)).card := by
  induction b with
  | zero =>
    rw [pow_zero]
    have := start_count hn
    omega
  | succ b ih =>
    rcases lt_or_ge (9*(2^b*2^b)) n with hlt|hle
    · have h1 := h b hlt
      have h2 := decomposition hn (2^b)
      rw [pow_succ' 2 b] at h1 ⊢
      omega
    · have h2 : n ≤ 9*(2^(b+1)*2^(b+1)) := by rw [pow_succ]; nlinarith
      rwa [stage_sharp hn h2, ← stage_sharp hn hle]

theorem two_of_quarter {n : ℕ} (hn : 1000000 < n) (h : Quarter n) : 2 ≤ a n := by
  have hh := retain_quarter hn h n
  have hg : n ≤ (2^n)*(2^n) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [stage_end hn hg] at hh
  exact hh.trans (hits_le n)

theorem band_loss {n : ℕ} (hn : 1000000 < n) (h : a n < 2) :
    ∃ b : ℕ, 9*(2^b*2^b) < n ∧
      3 * (stage n (2^(b+1))).card < (removed n (2^b)).card + 3 := by
  have : ¬Quarter n := fun hq => h.not_ge (two_of_quarter hn hq)
  unfold Quarter at this
  push Not at this
  exact this



def before (n : ℕ) := a n - together n
def after (n : ℕ) := a (n+2) - starts n

lemma together_le (n : ℕ) : together n ≤ a n := by
  rw [a_eq,together]
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

lemma split_counts (n : ℕ) :
    before n + after n + mixed n = 2*a (n+1) := by
  have he := together_le n
  have hs := starts_le n
  have hc := curvature n
  have hr := runs_count (n+1)
  change a (n+2) = _ at hr
  unfold before after
  omega

lemma no_join {n : ℕ} (hf : a (n+1) < 2) : joins n = 0 := by
  have h := runs_count n
  by_contra hc
  have := runs_pos (by omega : 0 < a (n+1))
  omega

theorem first_shape {n : ℕ} (hp : 2 ≤ a n) (hf : a (n+1) < 2) :
    joins n = 0 ∧
    ((a (n+1) = 0 ∧ a n = together n ∧ a (n+2) = starts n ∧ mixed n = 0) ∨
      (a (n+1) = 1 ∧ before n + after n + mixed n = 2 ∧
        (0 < together n ∨
          (a n = 2 ∧ before n = 2 ∧ mixed n = 0 ∧ a (n+2) = starts n ∧
            together (n+1) = 1)))) := by
  have he := together_le n
  have he' := together_le (n+1)
  have hs := starts_le n
  have hr := runs_count (n+1)
  change a (n+2) = _ at hr
  have h := split_counts n
  have hh := failure_at_end hp hf
  refine ⟨no_join hf,?_⟩
  unfold before after at *
  omega

theorem first_constraints {n : ℕ} (hn : 1000000 ≤ n) (hp : 2 ≤ a n) (hf : a (n+1) < 2) :
    (∃ k m, edgePair k m ∧ (k+m = n ∨ k+m = n+1)) ∧
    (∃ b : ℕ, 9*(2^b*2^b) < n+1 ∧
      3 * (stage (n+1) (2^(b+1))).card < (removed (n+1) (2^b)).card + 3) ∧
    before n + after n + mixed n ≤ 2 ∧ persistent (n-1) + starts (n-1) ≤ 1 := by
  have h1 := split_counts n
  have h2 : persistent (n-1) + starts (n-1) ≤ 1 := by
    by_contra! h
    have he := transfer (n-1) h
    rw [show n-1+2=n+1 by omega] at he
    omega
  refine ⟨?_,band_loss (by omega) hf,by omega,h2⟩
  rcases failure_at_end hp hf with h|h
  · obtain ⟨k,m,he,hp⟩ := edge_of_together h
    exact ⟨k,m,hp,Or.inl he⟩
  · obtain ⟨k,m,he,hp⟩ := edge_of_together h
    exact ⟨k,m,hp,Or.inr he⟩


def Sample (n X : ℕ) (K : Finset ℕ) : Prop :=
  (∀ k ∈ K, k ∈ Ico 1 n ∧ IsSquare (intervalCount (n-k)) ∧
      2 ≤ intervalCount k ∧ intervalCount k ≤ X) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (intervalCount i).Coprime (intervalCount j))

def available (K : Finset ℕ) (X : ℕ) :=
  X.sqrt.primesLE.filter fun p => ∃ k ∈ K, p ∣ intervalCount k

lemma small_injective {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    (K.filter fun k => ¬ (intervalCount k).Prime).card ≤ (available K X).card := by
  apply card_le_card_of_injOn (fun k => (intervalCount k).minFac)
  · intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    obtain ⟨_,_,hl,hu⟩ := h.1 k hk
    have hm := Nat.minFac_sq_le_self (by omega) hn
    rw [sq] at hm
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_sqrt.mpr (hm.trans hu),Nat.minFac_prime (by omega)⟩,
      k,hk,Nat.minFac_dvd _⟩
  · intro i hi j hj he
    have h1 := (mem_filter.mp hi).1
    have h2 := (mem_filter.mp hj).1
    have hl := (h.1 i h1).2.2.1
    dsimp at he
    by_contra hn
    have hg : (intervalCount i).minFac ∣ (intervalCount i).gcd (intervalCount j) :=
      Nat.dvd_gcd (Nat.minFac_dvd _) (by rw [he]; exact Nat.minFac_dvd _)
    rw [(h.2 i h1 j h2 hn).gcd_eq_one] at hg
    exact (Nat.minFac_prime (by omega : intervalCount i ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hg)

theorem packing {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    K.card ≤ (available K X).card + a n := by
  have hp : (K.filter fun k => (intervalCount k).Prime).card ≤ a n := by
    apply card_le_card
    intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    obtain ⟨hi,hs,_⟩ := h.1 k hk
    exact mem_filter.mpr ⟨hi,hp,hs⟩
  have := small_injective h
  have := card_filter_add_card_filter_not (s:=K) (fun k => (intervalCount k).Prime)
  omega

theorem packing_bound {n X : ℕ} {K : Finset ℕ} (h : Sample n X K) :
    K.card ≤ Nat.primeCounting X.sqrt + a n := by
  apply (packing h).trans
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _

theorem packing_rough {n X B : ℕ} {K : Finset ℕ} (h : Sample n X K)
    (hr : ∀ k ∈ K, B < (intervalCount k).minFac) :
    K.card ≤ (Nat.primeCounting X.sqrt - Nat.primeCounting B) + a n := by
  have h1 : available K X ⊆ X.sqrt.primesLE \ B.primesLE := by
    intro p hp
    obtain ⟨hp,k,hk,hf⟩ := mem_filter.mp hp
    have := (hr k hk).trans_le (Nat.minFac_le_of_dvd (Nat.mem_primesLE.mp hp).2.two_le hf)
    exact Finset.mem_sdiff.mpr ⟨hp,fun h => this.not_ge (Nat.mem_primesLE.mp h).1⟩
  apply (packing h).trans
  apply Nat.add_le_add_right
  apply (card_le_card h1).trans
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  rcases le_total B X.sqrt with h|h
  · exact (card_sdiff_of_subset (Nat.primesLE_mono h)).le
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h)]
    simp

end A239430.Record
