import SquareBin
open Finset OMA.S_oeis_a268298
namespace A268298

def squareCurve (g j : ℕ) := (3*g-5*j).choose (g+2*j-1)

lemma square_top_step {g n k : ℕ} (hg : 500 ≤ g) (h1 : g-1 ≤ k) (h2 : k ≤ n)
    (h3 : n+1 ≤ 3*g) :
    100*n.choose k ≤ 67*(n+1).choose k := by
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < n+1)).mp
  rw [mul_assoc,← choose_step h2,mul_assoc 67,mul_left_comm 100,mul_comm 67]
  have hu : 100*(n+1-k) ≤ 67*(n+1) := by omega
  nlinarith only [Nat.mul_le_mul_left ((n+1).choose k) hu]

lemma square_bot_step {n k : ℕ} (hk : k<n) (hn : n ≤ 3*k+2) :
    n.choose (k+1) ≤ 2*n.choose k := by
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < k+1)).mp
  rw [Nat.choose_succ_right_eq]
  nlinarith [Nat.mul_le_mul_left (n.choose k) (show n-k ≤ 2*(k+1) by omega)]

lemma square_drop {g j : ℕ} (hg : 500 ≤ g) (hj : 10*(j+1) ≤ g) :
    5*squareCurve g (j+1) ≤ 3*squareCurve g j := by
  let n := 3*g-5*(j+1)
  let k := g+2*j-1
  have hk : g-1 ≤ k := by unfold k;omega
  have h1 : k+1<n := by unfold k n;omega
  have h2 : n+5 ≤ 3*g := by unfold n;omega
  have h3 : n ≤ 3*k+2 := by unfold n k;omega
  have hs (i : ℕ) (hi : i < 5) : 100*(n+i).choose k ≤ 67*(n+i+1).choose k :=
    square_top_step hg hk (by omega) (by omega)
  have h4 := hs 0 (by decide)
  rw [add_zero] at h4
  have h5 := square_bot_step (by omega : k<n) h3
  have h6 := square_bot_step h1 (by omega)
  unfold squareCurve
  rw [show g+2*(j+1)-1=k+1+1 by unfold k;omega,show 3*g-5*j=n+5 by unfold n;omega]
  change 5*n.choose (k+1+1) ≤ 3*(n+5).choose k
  linarith only [h4,h5,h6,hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),
    hs 4 (by decide),Nat.zero_le ((n+5).choose k)]

lemma square_mid_sum {g : ℕ} (hg : 500 ≤ g) :
    3*(∑ j ∈ Ico 5 (g/10+1), squareCurve g j) < (3*g).choose (g-1) := by
  have h (n : ℕ) (hn : 5 ≤ n) (hn' : 10*n ≤ g) :
      2*(∑ j ∈ Ico 5 (n+1), squareCurve g j) + 3*squareCurve g n ≤ 5*squareCurve g 5 := by
    induction n,hn using Nat.le_induction with
    | base => simp;omega
    | succ n hn ih =>
      rw [sum_Ico_succ_top (by omega : 5 ≤ n+1)]
      have := square_drop hg hn'
      specialize ih (by omega)
      omega
  have h' := h (g/10) (by omega) (by omega)
  have hz : 0 < squareCurve g 0 := Nat.choose_pos (by omega)
  change _ < squareCurve g 0
  linarith only [hz,h',Nat.zero_le (squareCurve g (g/10)),
    square_drop (j:=0) hg (by omega),square_drop (j:=1) hg (by omega),
    square_drop (j:=2) hg (by omega),square_drop (j:=3) hg (by omega),
    square_drop (j:=4) hg (by omega)]

lemma square_mid_point {g d : ℕ} (hg : 500 ≤ g) (ho : Odd g)
    (hd : d ∣ g^2) (h1 : g < 3*d) (h2 : 5*d ≤ 2*g) :
    let j := (3*d-g)/2
    5 ≤ j ∧ 10*j ≤ g ∧ 3*d=g+2*j ∧ (g^2/d).choose (3*d-1) ≤ squareCurve g j := by
  let j := (3*d-g)/2
  have hod : Odd d := Odd.of_dvd_nat (ho.pow (n:=2)) hd
  have he : 3*d=g+2*j := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := hod
    dsimp [j];omega
  have h3 : 3*d ∣ 12*j^2 := by
    have h := mul_dvd_mul_left 3 hd
    rw [he] at h ⊢
    have ha : (g+2*j) ∣ 3*g^2+12*j^2+12*g*j :=
      ⟨3*(g+2*j),by ring⟩
    have hb : g+2*j ∣ 12*g*j+24*j^2 := ⟨12*j,by ring⟩
    have hc := (Nat.dvd_add_right h).mp (show g+2*j ∣ 3*g^2+(12*j^2+12*g*j) by rwa [← add_assoc])
    exact (Nat.dvd_add_right hc).mp (show g+2*j ∣ 12*j^2+12*g*j+12*j^2 by
      rw [show 12*j^2+12*g*j+12*j^2=12*g*j+24*j^2 by ring];exact hb)
  have hj : 5 ≤ j := by
    have := Nat.le_of_dvd (by have : 0 < j := (by omega);positivity : 0 < 12*j^2) h3
    by_contra! h
    nlinarith
  have hu : 10*j ≤ g := by omega
  refine ⟨hj,hu,he,?_⟩
  change _ ≤ squareCurve g j
  unfold squareCurve
  rw [he]
  apply Nat.choose_le_choose
  apply Nat.div_le_of_le_mul
  have h4 : 3*g-5*j+5*j=3*g := by omega
  nlinarith [congrArg (fun z => (3*g-5*j)*z) he, Nat.mul_le_mul_left j hu]
