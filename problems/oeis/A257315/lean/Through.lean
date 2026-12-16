import Trips
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e d r s t : ℕ}

noncomputable def joint (i : ℕ) := (Nat.gcd (a i) (a (i+1))).minFac

lemma joint_spec (hi : 2 ≤ i) : Shared (joint i) i := by
  have hg := (a_step_props hi).2.1
  rw [Nat.gcd_comm] at hg
  unfold joint
  exact ⟨hi,Nat.minFac_prime (by omega),(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩

def JointExit (U i : ℕ) : Prop :=
  2 ≤ i ∧ joint i ≤ U ∧ joint i * U < a (i+1) ∧
    (a i ≤ U ∨ ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ d ≤ U, a i = r*d)

lemma joint_before (hu : 35 ≤ U) (huv : U ≤ V) (hc : Control U V)
    (hj : 2 ≤ j) (hh : V < a j) :
    ∃ i, JointExit U i ∧ i < j ∧ ∀ k, i < k → k ≤ j → U < a k := by
  classical
  have hj' : 2 < j := by
    rcases hj.eq_or_lt with he|hl
    · subst j; exact (hh.not_ge (hu.trans huv)).elim
    exact hl
  obtain ⟨t,ht,htj,hat,hrest⟩ := final_before (P := fun x => a x ≤ U)
    (i := 2) hu hj'
  have claim (u : ℕ) (htu : t ≤ u) (hu' : u ≤ j-1)
      (h : a u ≤ U ∨ ∃ r : ℕ, r.Prime ∧ r ≤ U ∧ ∃ d ≤ U, a u = r*d) :
      ∃ i, t ≤ i ∧ JointExit U i ∧ i < j := by
    induction hu' using Nat.decreasingInduction with
    | self =>
      obtain ⟨s,hsi,hsp,hsd,_⟩ := has_shared _ (by omega : 2 ≤ j-1)
      have hb := hc _ hsi s hsp hsd (factor_limit hu hsi h hsp hsd)
      rw [Nat.sub_add_cancel (by omega)] at hb
      exact (hh.not_ge hb).elim
    | of_succ u hul ih =>
      have hi : 2 ≤ u := by omega
      have hs := joint_spec hi
      have hm := factor_limit hu hi h hs.2.1 hs.2.2.1
      by_cases hb : joint u * U < a (u+1)
      · exact ⟨u,htu,⟨hi,hm,hb,h⟩,hul.trans_le (Nat.sub_le j 1)⟩
      obtain ⟨d,he⟩ := hs.2.2.2
      have hd' : d ≤ U := Nat.le_of_mul_le_mul_left
        (he.ge.trans (le_of_not_gt hb)) hs.2.1.pos
      exact ih (by omega) (Or.inr ⟨_,hs.2.1,hm,d,hd',he⟩)
  obtain ⟨i,hti,h,hij⟩ := claim t le_rfl (by omega) (Or.inl hat)
  refine ⟨i,h,hij,?_⟩
  intro k hik hkj
  rcases hkj.eq_or_lt with rfl|hl
  · exact huv.trans_lt hh
  exact lt_of_not_ge (hrest k (by omega) hl)



lemma joint_gate (hc : Control A U) (h : JointExit U i) :
    A < joint i ∧ joint i ≤ U := by
  have hs := joint_spec h.1
  exact ⟨lt_of_not_ge fun hle => h.2.2.1.not_ge
    ((hc i h.1 _ hs.2.1 hs.2.2.1 hle).trans (Nat.le_mul_of_pos_left _ hs.2.1.pos)),h.2.1⟩

lemma count_joint_positions (h : Scale A U V W) :
    ∃ S : Finset ℕ, Nat.card (Returns U V)+1 ≤ S.card ∧ ∀ i ∈ S, JointExit U i := by
  classical
  have ex (x : Returns U V) := joint_before (h.start.trans h.nu) h.uv h.c2
    x.property.1 x.property.2.1
  choose i hi using ex
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  obtain ⟨j,hj,hjm,hafter⟩ := joint_before (h.start.trans h.nu) h.uv h.c2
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
  have hh (x : Option (Returns U V)) : JointExit U (J x) := by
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


def JointPos (Z l i : ℕ) : Prop :=
  JointExit (Z^l) i ∧ Z < joint i

lemma sample_joints (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hmin : ∀ X ≥ A, m ≤ retCount l X) (k : ℕ) :
    ∃ S : Finset ℕ, k*(m+1) ≤ S.card ∧
      ∀ i ∈ S, ∃ Z ≥ A^(l^3), Z^l ≤ A^(l^(3+k)) ∧ JointPos Z l i ∧ ∃ j : ℕ, Z = A^(l^j) := by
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
    obtain ⟨T,ht,hm⟩ := count_joint_positions sc
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨Z,_,hZ,h,_⟩ := hp i hi
      exact (joint_gate sc.c1 (hm i hi')).1.not_ge (h.1.2.1.trans hZ)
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
    exact ⟨X,hw,le_rfl,⟨hm i hi,(joint_gate sc.c1 (hm i hi)).1⟩,3+k,rfl⟩



def JointBand (A l e i : ℕ) : Prop :=
  ∃ Z ≥ A^(l^3), Z^l ≤ A^e ∧ JointPos Z l i ∧ ∃ j : ℕ, Z = A^(l^j)

lemma JointBand.spec (h : JointBand A l e i) :
    A^(l^3) < joint i ∧ joint i ≤ A^e ∧ Shared (joint i) i ∧ joint i ^ 2 < a (i+1) := by
  obtain ⟨Z,hz,hh,⟨hi,hzq⟩,_⟩ := h
  exact ⟨hz.trans_lt hzq,hi.2.1.trans hh,joint_spec hi.1,
    by rw [pow_two]; exact (Nat.mul_le_mul_left _ hi.2.1).trans_lt hi.2.2.1⟩

lemma joint_increases (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : i < j) (he : joint i = joint j) :
    a (i+1) < a (j+1) := by
  have hs := joint_spec hi
  have hd := (joint_spec hj).2.2.2
  rw [← he] at hd
  exact lt_of_le_of_ne (later_ge hi (by omega : i+1 ≤ j+1) hs.2.1 hs.2.2.1 hd)
    (a_ne_of_lt (by omega : 1 ≤ i+1) (by omega : i+1 < j+1))

lemma JointPos.high_repeat {Z : ℕ} (haz : A ≤ Z)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hi : JointPos Z l i) (hj : JointPos Z l j) (hij : i < j) (he : joint i = joint j) :
    (joint j)^(2*l+2) < a (j+1)^l := by
  obtain ⟨h,_⟩ := hi
  obtain ⟨h',_⟩ := hj
  have hp := (joint_spec h'.1).2.1
  have hhigh : (joint j)^2 < a (j+1) := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ h'.2.1).trans_lt h'.2.2.1
  have hs := joint_spec h.1
  have hd := (joint_spec h'.1).2.2.1
  have hlt : joint j * Z^l < a j := by
    rw [← he]
    exact h.2.2.1.trans_le (later_ge h.1 hij hs.2.1 hs.2.2.1 (he.symm ▸ hd))
  rcases h'.2.2.2 with hlow|⟨r,hr,hrz,v,hv,hrv⟩
  · exact (hlt.not_ge (hlow.trans (Nat.le_mul_of_pos_left _ hp.pos))).elim
  rw [hrv] at hlt hd
  have hne : joint j ≠ r := by
    intro he'
    rw [he'] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_left _ hv)
  have hdiv := (hp.dvd_mul.mp hd).resolve_left (fun hh => hne
    ((Nat.prime_dvd_prime_iff_eq hp hr).mp hh))
  obtain ⟨u,rfl⟩ := hdiv
  have hu : u ≠ 1 := by
    rintro rfl
    rw [mul_one,mul_comm r] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_left _ hrz)
  have hge := (a_odd_and_ge_35 h'.1).2
  have hpos : 0 < u := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero,mul_zero] at hrv; omega)
  have hu' : u.minFac ∣ a j := by
    rw [hrv]
    exact ((Nat.minFac_dvd _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hzu : Z < u.minFac := by
    by_contra! hle
    exact h'.2.2.1.not_ge (((hc Z haz).2 _ h'.1 _ (Nat.minFac_prime hu) hu' hle).trans
      (Nat.le_mul_of_pos_left _ hp.pos))
  have hlu := (hc u (haz.trans (hzu.le.trans (Nat.minFac_le hpos)))).2
    _ h'.1 _ (Nat.minFac_prime hu) hu' (Nat.minFac_le hpos)
  have hle := Nat.mul_le_mul_left (joint j) hv
  rw [← mul_assoc] at hle
  calc
    (joint j)^(2*l+2) = ((joint j)^2)^l * (joint j)^2 := by rw [pow_add,pow_mul]
    _ < ((joint j)^2)^l * u^l :=
      Nat.mul_lt_mul_of_pos_left (hhigh.trans_le hlu) (by have := hp.pos; positivity)
    _ = (joint j * joint j * u)^l := by rw [← mul_pow,pow_two]
    _ ≤ a (j+1)^l := Nat.pow_le_pow_left (hle.trans h'.2.2.1.le) _


lemma JointBand.high_repeat (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hi : JointBand A l e i) (hj : JointBand A l e j) (hij : i < j) (he : joint i = joint j) :
    (joint j)^(2*l+2) < a (j+1)^l := by
  obtain ⟨Z,_,_,⟨h,hzq⟩,hz⟩ := hi
  obtain ⟨Z',hw,_,⟨h',hzq'⟩,hz'⟩ := hj
  have heq := ratio_band_unique hl ha hz hz' (hzq.trans_eq he) (he ▸ h.2.1) hzq' h'.2.1
  subst Z'
  exact JointPos.high_repeat ((Nat.le_self_pow (pow_pos hl 3).ne' _).trans hw) hc
    ⟨h,hzq⟩ ⟨h',hzq'⟩ hij he
