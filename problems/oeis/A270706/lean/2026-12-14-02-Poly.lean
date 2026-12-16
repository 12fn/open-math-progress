import Finite
namespace A270706
namespace Pack

def R : ℕ := 4294967296
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (32*(f (i+2^k)-f i)))
def Qm (i : ℕ) := (i+1)^3*i/2
def Qp (i : ℕ) := (i+1)^3*(i+2)/2
def Ys (i : ℕ) := (i+1)^2
def Zs (i : ℕ) := i*(i+1)/2
def packedAt (l k : ℕ) := (enc Qm 0 l + (enc Qp 0 l <<< 32)) *
  ((enc Ys 0 k <<< 32)*enc Zs 0 k)
abbrev packed := packedAt 5 12
def ones (n : ℕ) := ((1 <<< (32*n))-1)/(R-1)
def checkBits (n : ℕ) :=
  let mask := ones n * (R/2)
  (((packed + ones n * (R/2-2)) ||| ((1 <<< (32*2097152))-1)) &&& mask) == mask


open Finset OMA.S_oeis_a270706

lemma rp (d : ℕ) : 2^(32*d) = R^d := by rw [pow_mul]; rfl

lemma enc_eq {f : ℕ → ℕ} (hf : Monotone f) (k i : ℕ) :
    R^(f i) * enc f i k = ∑ j ∈ range (2^k), R^(f (i+j)) := by
  induction k generalizing i with
  | zero => simp [enc]
  | succ k ih =>
    rw [enc,Nat.shiftLeft_eq,rp,mul_add,ih,mul_comm (enc ..),←mul_assoc,←pow_add,
      Nat.add_sub_of_le (hf (Nat.le_add_right ..)),ih,pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]

lemma enc_base {f : ℕ → ℕ} (hf : Monotone f) (k : ℕ) :
    (enc f 0 k <<< (32*f 0)) = ∑ j ∈ range (2^k), R^(f j) := by
  rw [Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf]
  simp

abbrev Idx := Bool × ℕ × ℕ × ℕ
def gridAt (l k : ℕ) : Finset Idx := univ ×ˢ (range (2^l)) ×ˢ (range (2^k)) ×ˢ range (2^k)
def val (t : Idx) :=
  (if t.1 then Qp t.2.1 else Qm t.2.1)+(Ys t.2.2.1 + Zs t.2.2.2)
def triple (t : Idx) : Triple :=
  (if t.1 then (t.2.1:ℤ)+1 else -((t.2.1:ℤ)+1), (t.2.2.1:ℤ)+1,t.2.2.2)

lemma packed_eq (l k : ℕ) : packedAt l k = ∑ t ∈ gridAt l k, R^val t := by
  have h1 : Monotone Qm := by intro i j h; unfold Qm; gcongr
  have h2 : Monotone Qp := by intro i j h; unfold Qp; gcongr
  have h3 : Monotone Ys := by intro i j h; unfold Ys; gcongr
  have h4 : Monotone Zs := by intro i j h; unfold Zs; gcongr
  have hq := enc_base h1 l
  have hu := enc_base h2 l
  have hv := enc_base h3 k
  have hz := enc_base h4 k
  rw [show 32*Qm 0 = 0 by decide,Nat.shiftLeft_zero] at hq
  rw [show 32*Zs 0 = 0 by decide,Nat.shiftLeft_zero] at hz
  rw [show 32*Qp 0 = 32 by decide] at hu
  rw [show 32*Ys 0 = 32 by decide] at hv
  rw [packedAt,hq,hu,hv,hz]
  unfold gridAt
  rw [sum_product,Fintype.sum_bool,add_mul,add_comm (_ * _)]
  simp only [sum_product,val,if_true,Bool.false_eq_true,if_false,pow_add]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul]

lemma triple_inj : Function.Injective triple := by
  rintro ⟨b,i,j,k⟩ ⟨c,u,v,w⟩ h
  cases b <;> cases c <;> simp [triple] at h ⊢ <;> omega

lemma triple_rep (t : Idx) : Represents (val t) (triple t) := by
  obtain ⟨b,i,j,k⟩ := t
  have he : (Zs k:ℤ) = triangular k := by
    rw [Zs,Int.natCast_ediv,triangular];push_cast;rfl
  have hf : (Ys j:ℤ) = ((j:ℤ)+1)^2 := by simp [Ys]
  cases b <;> simp only [val,triple,Represents,if_true,Bool.false_eq_true,if_false,
    Int.natCast_add,he,hf,quartic_neg,quartic_pos]
  · unfold Qm; exact ⟨by omega,by omega,by omega,by ring⟩
  · unfold Qp; exact ⟨by omega,by omega,by omega,by ring⟩


lemma ones_eq (n : ℕ) : ones n * (R-1) + 1 = R^n := by
  have h : ∃ u : ℕ, u*(R-1)+1 = R^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*R+1,?_⟩
      rw [pow_succ,←hu]
      unfold R; ring
  obtain ⟨u,hu⟩ := h
  rw [ones,Nat.shiftLeft_eq,one_mul,rp,←hu,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < R-1)]

lemma ones_parts {n N : ℕ} (hn : n < N) :
    ∃ c : ℕ, ones N = ones n + R^n + R^(n+1)*c := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ N from hn)
  refine ⟨ones k,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < R-1)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_eq,hk,pow_add,←ones_eq k]
  have := ones_eq n
  rw [pow_succ]
  unfold R at *
  ring_nf at this ⊢
  omega


lemma bit_mod (u n : ℕ) : u.testBit (32*n+31) = true ↔
    R^n*(R/2) ≤ u % R^(n+1) := by
  have h : R^n*(R/2) = 2^(32*n+31) := by rw [pow_add,rp];rfl
  rw [h,←rp,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have hh : 2^(32*(n+1)) = 2^(32*n+31)*2 := by
    rw [show 32*(n+1) = 32*n+31+1 by omega,pow_succ]
  rw [hh,←Nat.mod_mul_right_div_self]
  have he := Nat.mod_lt u (show 0 < 2^(32*n+31)*2 by positivity)
  have h2 : u % (2^(32*n+31)*2) / 2^(32*n+31) < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm 2 (2^_)])
  have hh' : 1 ≤ u % (2^(32*n+31)*2) / 2^(32*n+31) ↔ 1*2^(32*n+31) ≤ u % (2^(32*n+31)*2) := Nat.le_div_iff_mul_le (by positivity)
  omega


lemma ones_small (n : ℕ) : ones n * (R/2) < R^n := by
  have h := ones_eq n
  unfold R at *
  omega

lemma mask_on {n N : ℕ} (hn : n < N) : (ones N*(R/2)).testBit (32*n+31) = true := by
  rw [bit_mod]
  obtain ⟨c,hc⟩ := ones_parts hn
  rw [hc,add_mul,mul_assoc (R^(n+1)),Nat.add_mul_mod_self_left,add_mul]
  have h := ones_small n
  rw [Nat.mod_eq_of_lt]
  · omega
  · rw [pow_succ]
    apply lt_of_lt_of_le (Nat.add_lt_add_right h (R^n*(R/2)))
    rw [add_comm,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by decide)

lemma count_at {S : Finset Idx} {n N : ℕ} (hn : n < N) (hp : 1 ≤ n)
    (hs : S.card ≤ R/4) (hw : ((∑ t ∈ S, R^val t) + ones N*(R/2-2)).testBit (32*n+31) = true) :
    1 < (S.filter fun t => val t = n).card := by
  by_contra! h
  obtain ⟨c,hc⟩ := ones_parts hn
  have he : (∑ t ∈ S, R^val t) % R^(n+1) ≤ R^n + S.card*R^(n-1) := by
    calc
      _ ≤ ∑ t ∈ S, R^val t % R^(n+1) := by
        rw [Finset.sum_nat_mod]
        exact Nat.mod_le _ _
      _ ≤ ∑ t ∈ S, ((if val t = n then R^n else 0)+R^(n-1)) := by
        apply sum_le_sum
        intro t _
        split
        · rename_i he;rw [he];exact (Nat.mod_le ..).trans (Nat.le_add_right ..)
        · rename_i he
          rw [zero_add]
          rcases lt_or_gt_of_ne he with hl|hl
          · exact (Nat.mod_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow R hl)]
            omega
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
        simpa using Nat.add_le_add_right (Nat.mul_le_mul_right (R^n) h) (S.card*R^(n-1))
  rw [bit_mod,hc,add_mul,mul_assoc (R^(n+1)),←add_assoc,Nat.add_mul_mod_self_left,
    ←Nat.mod_add_mod] at hw
  have he' := hw.trans (Nat.mod_le ..)
  rw [add_mul] at he'
  have hl := Nat.mul_le_mul_right (R^(n-1)) hs
  have h1 : R^(n-1)*R = R^n := by rw [←pow_succ,Nat.sub_add_cancel hp]
  have h2 := ones_eq n
  unfold R at *
  omega


lemma bits_sound {S : Finset Idx} {P N n lo : ℕ} (hl : 0 < lo)
    (hs : S.card ≤ R/4) (he : P = ∑ t ∈ S, R^val t)
    (hc : ((((P + ones N * (R/2-2)) ||| ((1 <<< (32*lo))-1)) &&& (ones N*(R/2)))
      == ones N*(R/2)) = true)
    (hlo : lo ≤ n) (hhi : n < N) : DoubleRep n := by
  have h := congrArg (fun x : ℕ => x.testBit (32*n+31)) (eq_of_beq hc)
  have hh : ¬(32*n+31 < 32*lo) := by omega
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_false hh,mask_on hhi,
    Bool.and_true,Bool.or_false] at h
  rw [he] at h
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp (count_at hhi (by omega) hs h)
  exact ⟨triple a,triple b,(mem_filter.mp ha).2 ▸ triple_rep a,
    (mem_filter.mp hb).2 ▸ triple_rep b,triple_inj.ne hn⟩

lemma grid_size (l k : ℕ) : (gridAt l k).card = 2*(2^l*(2^k*2^k)) := by
  simp only [gridAt,card_product,card_range,card_univ,Fintype.card_bool]

lemma grid_bound : (gridAt 5 12).card ≤ R/4 := by
  rw [grid_size]
  decide

lemma extend {N : ℕ} (he : checkBits N = true) {n : ℕ} (hn : 2097152 ≤ n)
    (hh : n < N) : DoubleRep n := bits_sound (by decide : 0 < 2097152) grid_bound (packed_eq 5 12) he hn hh

end Pack
end A270706
#print axioms A270706.Pack.extend
