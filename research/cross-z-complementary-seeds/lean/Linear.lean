import Table

open Finset
namespace Seeds
variable {n k i : ℕ} {a b x : Word}

def norm (x : Word) (j : ℕ) := x (j%2) * x j

lemma norm_signs (hx : Signs x) : Signs (norm x) := fun _ => unit_prod (hx _) (hx _)

lemma norm_pair (hx : Signs x) (i j : ℕ) (h : i%2=j%2) :
    norm x i * norm x j = x i * x j := by
  unfold norm
  rw [h, mul_mul_mul_comm, hx, one_mul]

lemma norm_mir (hx : Signs x) (N j : ℕ) (h : N%2=0) (hj : j≤N) :
    mir (norm x) N j = mir x N j := norm_pair hx _ _ (by omega)

lemma norm_ac (hx : Signs x) (L : ℕ) (hk : k%2=0) :
    ac (norm x) L k = ac x L k := by
  unfold ac corr
  apply sum_congr rfl
  intro j _
  exact norm_pair hx _ _ (by omega)

def partialSum (x : Word) (k d : ℕ) := ∑ j ∈ range d, x j * x (j+k)

lemma halves {N d : ℕ} (hx : Signs x) (s : ℤ) (hs : s*s=1)
    (hrev : ∀ i, i<N+1 → mir x N i = (-1:ℤ)^i*s)
    (hk : k%2=0) (h : N=k+2*d) :
    ac x (N+1) k = 2*partialSum x k d + mir x N d := by
  let f := fun i => x i * x (i+k)
  have pair (j : ℕ) (hj : j<d) : f (N-k-j) = f j := by
    unfold f
    rw [show N-k-j+k=N-j by omega,show N-k-j=N-(j+k) by omega,
        back hx N (j+k), back hx N j,hrev _ (by omega),hrev _ (by omega)]
    calc
      _ = ((-1:ℤ)^(j+k) * (-1)^j)*(s*s)*(x j*x (j+k)) := by ring
      _ = _ := by
        rw [← pow_add,neg_one_pow_eq_pow_mod_two,show (j+k+j)%2=0 by omega,
            pow_zero,hs,one_mul,one_mul]
  have eq : (∑ j ∈ range d, f (d+1+j)) = ∑ j ∈ range d, f j := by
    conv_lhs => rw [← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show d+1+(d-1-j)=N-k-j by omega,pair _ this]
  change (∑ j ∈ range (N+1-k), f j) = 2*(∑ j ∈ range d, f j) + mir x N d
  rw [show N+1-k=d+1+d by omega,sum_range_add,eq,sum_range_succ,
      show mir x N d = f d by unfold mir f; rw [show N-d=d+k by omega]]
  ring

-- Variables 0..n are b, n+1..2n-1 are a, 2n is the constant -1.
def stack (a b : Word) (n j : ℕ) :=
  if j≤n then b j else if j<2*n then a (j-(n+1)) else -1

def stripe (offset k count : ℕ) : Row :=
  (List.range count).map (fun j => (offset+j,offset+(j+k)))

def halfRow (n i : ℕ) : Row :=
  let k := n-2*i
  stripe 0 k (i+1) ++ stripe (n+1) k (i-1)
def allRows (n : ℕ) := (List.range (n/2-1)).map (fun j => halfRow n (j+1))

lemma stripe_sum (w x : Word) (u k d : ℕ)
    (he : ∀ j, j<d+k → w (u+j)=x j) :
    ((stripe u k d).map (evaluate w)).sum = partialSum x k d := by
  induction d with
  | zero => simp [stripe,partialSum]
  | succ d ih =>
    have t := ih (fun j hj => he j (by omega))
    unfold stripe at t ⊢
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,t]
    unfold partialSum
    rw [sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,evaluate,
      he d (by omega),he (d+k) (by omega)]

def InBounds (L : ℕ) (row : Row) := ∀ p ∈ row, p.1<L ∧ p.2<L

lemma row_bound (hn : 4≤n) (hi : 1≤i) (hi' : i<n/2) : InBounds (2*n+1) (halfRow n i) := by
  intro p hp
  simp only [halfRow, stripe,List.mem_append,List.mem_map,List.mem_range] at hp
  rcases hp with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;> dsimp <;> omega

lemma row_sum (hn : 4≤n) (even : n%2=0) (H : Seed a b n)
    (hi : 1≤i) (hi' : i<n/2) :
    ((halfRow n i).map (evaluate (stack (norm a) (norm b) n))).sum = 0 := by
  have ha := H.1
  have hb := H.2.1
  obtain ⟨A,B,C⟩ := (even_search ha hb (by omega) even).mp H
  let e := (-1:ℤ)^(n/2)
  let k := n-2*i
  have hk : k%2=0 := by unfold k; omega
  have he : e*e=1 := by unfold e; rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have ra (j : ℕ) (hj : j<n-2+1) : mir (norm a) (n-2) j = (-1:ℤ)^j * -e := by
    rw [norm_mir ha _ _ (by omega) (by omega),A j (by omega)]
  have rb (j : ℕ) (hj : j<n+1) : mir (norm b) n j = (-1:ℤ)^j * e := by
    rw [norm_mir hb _ _ even (by omega),B j hj]
  have sum0 : ac (norm a) (n-2+1) k + ac (norm b) (n+1) k = 0 := by
    rw [norm_ac ha _ hk,norm_ac hb _ hk,show n-2+1=n-1 by omega]
    exact C k (by unfold k; omega) (by unfold k; omega) hk
  rw [halves (norm_signs ha) (-e) (by rw [neg_mul_neg,he]) ra hk
        (show n-2=k+2*(i-1) by unfold k; omega),
      halves (norm_signs hb) e he rb hk (show n=k+2*i by unfold k; omega),
      ra _ (by omega),rb _ (by omega),
      show (-1:ℤ)^i * e = (-1:ℤ)^(i-1) * -e by
        conv_lhs => rw [show i=i-1+1 by omega,pow_succ]
        ring] at sum0
  unfold halfRow
  rw [List.map_append,List.sum_append,
      stripe_sum _ (norm b) _ _ _ (by
        intro j hj; unfold stack; rw [zero_add,if_pos (by omega)]),
      stripe_sum _ (norm a) _ _ _ (by
        intro j hj
        unfold stack
        rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left])]
  have pp : partialSum (norm b) k (i+1) =
      partialSum (norm b) k i + (-1:ℤ)^(i-1) * -e := by
    unfold partialSum
    rw [sum_range_succ,show i+k=n-i by unfold k; omega]
    change _ + mir (norm b) n i = _
    rw [rb i (by omega)]
    conv_lhs => rhs; rw [show i=i-1+1 by omega,pow_succ]
    ring
  rw [pp]
  change partialSum (norm b) k i + (-1:ℤ)^(i-1) * -e + partialSum (norm a) k (i-1) = 0
  omega

def bit (i : ℕ) : ℕ := 1 <<< i
def mask (p : Term) := bit p.1 ^^^ bit p.2
def rhs (n r : ℕ) := if r%2=1 then bit (2*n) else 0

def parity (n : ℕ) (row : Row) :=
  row.foldr (fun p e => mask p ^^^ e) 0 ^^^ rhs n (row.length/2)

def equations (n : ℕ) : List ℕ :=
  [bit 0, bit 1, bit (n+1), bit (n+2)] ++
  (List.range (n+1)).map (fun j => mask (j,n-j) ^^^ rhs n (j+n/2)) ++
  (List.range (n-1)).map (fun j => mask (n+1+j,n+1+(n-2-j)) ^^^ rhs n (j+n/2+1)) ++
  (allRows n).map (parity n)

lemma rhs_val (hx : x (2*n) = -1) (r : ℕ) : chi x (2*n+1) (rhs n r) = (-1:ℤ)^r := by
  rw [neg_one_pow_eq_pow_mod_two]
  unfold rhs bit
  split
  · next h => rw [chi_bit x (by omega),hx,h,pow_one]
  · rw [show r%2=0 by omega]; simp [chi]

lemma mask_val {p : Term} {L : ℕ} (hx : Signs x) (hp : p.1<L ∧ p.2<L) :
    chi x L (mask p) = evaluate x p := by
  unfold mask bit
  rw [chi_xor hx,chi_bit _ hp.1,chi_bit _ hp.2]
  rfl

lemma parity_val {row : Row} (hx : Signs x) (hc : x (2*n) = -1)
    (hh : InBounds (2*n+1) row) (hs : (row.map (evaluate x)).sum=0) :
    chi x (2*n+1) (parity n row) = 1 := by
  have hh' (ls : Row) (hb : InBounds (2*n+1) ls) :
      ∃ r : ℕ, (ls.map (evaluate x)).sum = (ls.length:ℤ) - 2*r ∧
      chi x (2*n+1) (ls.foldr (fun p e => mask p ^^^ e) 0) = (-1:ℤ)^r := by
    induction ls with
    | nil => exact ⟨0,by simp [chi]⟩
    | cons p ps ih =>
      obtain ⟨r,sum,prod⟩ := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.foldr_cons,sum,
        chi_xor hx,mask_val hx (hb p (List.mem_cons_self ..)),prod]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (unit_prod (hx p.1) (hx p.2)) with h|h
      · unfold evaluate at *
        exact ⟨r, by rw [h.1]; omega, by rw [h.1,one_mul]⟩
      · unfold evaluate at *
        exact ⟨r+1,by rw [h.1]; omega, by rw [h.1,pow_succ,mul_comm]⟩
  obtain ⟨r,s,p⟩ := hh' row hh
  unfold parity
  rw [chi_xor hx,p,rhs_val hc,show row.length/2=r by omega,← mul_pow,
    neg_mul_neg,one_mul,one_pow]

theorem finite_check (hn : 4≤n) (even : n%2=0) (basis : List ℕ) (R : Recipes)
    (h : fits (2*n+1) (equations n) basis R = true)
    (hv : veto basis.length R (allRows n) = full basis.length) : ¬ Seed a b n := by
  intro H
  have ha := H.1
  have hb := H.2.1
  let w := stack (norm a) (norm b) n
  have hw : Signs w := by
    intro j
    unfold w stack
    split
    · exact norm_signs hb _
    split
    · exact norm_signs ha _
    · decide
  have hc : w (2*n) = -1 := by simp [w,stack,show ¬2*n≤n by omega]
  have wa (j : ℕ) (hj : j<n-1) : w (n+1+j) = norm a j := by
    unfold w stack
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  have wb (j : ℕ) (hj : j≤n) : w j = norm b j := if_pos hj
  obtain ⟨A,B,_⟩ := (even_search ha hb (by omega) even).mp H
  have rows : ∀ row ∈ allRows n, InBounds (2*n+1) row ∧ (row.map (evaluate w)).sum = 0 := by
    intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hi
    exact ⟨row_bound hn (by omega) (by omega),row_sum hn even H (by omega) (by omega)⟩
  refine refute hw (by omega) hc ?_ rows h hv
  intro e he
  simp only [equations,List.mem_append,List.mem_map,List.mem_range] at he
  rcases he with ((base|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩)|⟨ls,hl,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl|rfl
    · exact (chi_bit w (by omega)).trans (by rw [wb 0 (by omega)]; exact hb 0)
    · exact (chi_bit w (by omega)).trans (by rw [wb 1 (by omega)]; exact hb 1)
    · unfold bit
      rw [chi_bit _ (by omega),show n+1=n+1+0 by omega,wa _ (by omega)]
      exact ha 0
    · unfold bit
      rw [chi_bit _ (by omega),show n+2=n+1+1 by omega,wa _ (by omega)]
      exact ha 1
  · rw [chi_xor hw,rhs_val hc,mask_val hw (by dsimp; omega)]
    change w j * w (n-j) * _ = 1
    rw [wb _ (by omega), wb _ (by omega)]
    change mir (norm b) n j * _ = 1
    rw [norm_mir hb n j even (by omega), B j hj, ← pow_add,← mul_pow,neg_mul_neg,one_mul,one_pow]
  · rw [chi_xor hw,rhs_val hc,mask_val hw (by dsimp; omega)]
    change w (n+1+j) * w (n+1+(n-2-j)) * _ = 1
    rw [wa _ (by omega),wa _ (by omega)]
    change mir (norm a) (n-2) j * _ = 1
    rw [norm_mir ha _ _ (by omega) (by omega), A j hj, mul_neg, ← pow_add, pow_succ,
        neg_mul,← mul_assoc, ← mul_pow,neg_mul_neg,one_mul,one_pow]
    decide
  · exact parity_val hw hc (rows ls hl).1 (rows ls hl).2

end Seeds
