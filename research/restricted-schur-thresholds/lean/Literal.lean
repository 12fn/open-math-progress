import Threshold
namespace Schur
open Finset
variable {l k m i j x y n t : ℕ} {c : ℕ → Bool} {b : Bool}

theorem pairForce (h : ¬ Hit false k 2 n c)
    (hx : c x=b) (hy : c y=b) (hp : 0 < x) (ho : x < y)
    (hk : k=2+i+j) (ht : t=x+y+i*x+j*y) (hu : t ≤ n) :
    c t = !b := by
  apply opposite h _ hu
  have he : x ∉ ({y} : Finset ℕ) := by simp [ho.ne]
  apply twoRep (S:={x,y}) (i:=i) (m:=j) _ (mem_insert_self _ _) (by simp : y ∈ ({x,y} : Finset ℕ)) _ hk
  · unfold total; rw [sum_insert he,sum_singleton]; exact ht
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hp,hx⟩
    · exact ⟨by omega,hy⟩
  · rw [card_insert_of_notMem he,card_singleton]

-- The short forcing argument in Gaiser, section 4.
set_option maxHeartbeats 900000 in
theorem two (hk : 3 ≤ k) : Forces false k 2 (N k 2) := by
  intro c
  by_contra h
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hk
  have eq : N k 2 = k*k+2*k := by
    have e := nEq (show 2 ≤ k by omega)
    unfold A at e
    rw [show C 2 = 1 from rfl] at e
    linarith
  have big : 6*k-3 ≤ N k 2 := by nlinarith [Nat.sub_add_cancel (show 3 ≤ 6*k by omega)]
  let r := c 1
  have one : c 1=r := rfl
  have conflict : ∀ {a : ℕ}, c a=r → c a= !r → False := by
    intro a h1 h2
    rw [h1] at h2
    exact (show ∀ x : Bool, x ≠ !x by decide) r h2
  have flip : ∀ {a : ℕ}, c a= !(!r) → c a=r := by simp
  by_cases h2 : c 2=r
  · have t1 := pairForce (t:=k+1) (i:=p+1) (j:=0) h one h2 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have t2 := pairForce (t:=k+2) (i:=p) (j:=1) h one h2 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have t3 := flip (pairForce (t:=k*k+k+1) (i:=p+1) (j:=0) h t1 t2 (by omega) (by omega)
      (by omega) (by rw [hp]; ring) (by omega))
    have t4 := pairForce (t:=N k 2) (i:=p+1) (j:=0) h one t3 (by omega) (by omega)
      (by omega) (by omega) le_rfl
    have t5 : c (2*k+1)= !r := by
      by_cases h3 : c 3=r
      · exact pairForce (i:=p+1) (j:=0) h h2 h3 (by omega) (by omega)
          (by omega) (by omega) (by omega)
      have h3' : c 3= !r := by cases e : r <;> simp_all
      have t6 := flip (pairForce (t:=4*k-1) (i:=p+1) (j:=0) h h3' t2 (by omega) (by omega)
        (by omega) (by omega) (by omega))
      by_contra bad
      have t7 : c (2*k+1)=r := by cases e : r <;> simp_all
      exact conflict t6 (pairForce (i:=p+1) (j:=0) h h2 t7 (by omega) (by omega)
        (by omega) (by omega) (by omega))
    exact conflict (flip (pairForce (i:=p+1) (j:=0) h t1 t5 (by omega) (by omega)
      (by omega) (by rw [eq,hp]; ring) le_rfl)) t4
  have h2' : c 2= !r := by cases e : r <;> simp_all
  by_cases h3 : c 3=r
  · have t1 := pairForce (t:=k+2) (i:=p+1) (j:=0) h one h3 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have t2 := flip (pairForce (t:=3*k) (i:=p+1) (j:=0) h h2' t1 (by omega) (by omega)
      (by omega) (by omega) (by omega))
    have t3 := pairForce (t:=4*k-1) (i:=p+1) (j:=0) h one t2 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have t4 := flip (pairForce (t:=6*k-3) (i:=p+1) (j:=0) h h2' t3 (by omega) (by omega)
      (by omega) (by omega) big)
    exact conflict t4 (pairForce (i:=p+1) (j:=0) h h3 t2 (by omega) (by omega)
      (by omega) (by omega) big)
  have h3' : c 3= !r := by cases e : r <;> simp_all
  have t1 := flip (pairForce (t:=2*k+1) (i:=p+1) (j:=0) h h2' h3' (by omega) (by omega)
    (by omega) (by omega) (by omega))
  have t2 := flip (pairForce (t:=3*k-1) (i:=0) (j:=p+1) h h2' h3' (by omega) (by omega)
    (by omega) (by omega) (by omega))
  have t3 := pairForce (t:=3*k) (i:=p+1) (j:=0) h one t1 (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have t4 := flip (pairForce (t:=5*k-2) (i:=p+1) (j:=0) h h2' t3 (by omega) (by omega)
    (by omega) (by omega) (by omega))
  have t5 : c (2*k)= !r := by
    by_contra bad
    have t6 : c (2*k)=r := by cases e : r <;> simp_all
    exact conflict t4 (pairForce (i:=p) (j:=1) h one t6 (by omega) (by omega)
      (by omega) (by omega) (by omega))
  have t7 := pairForce (t:=4*k-2) (i:=p+1) (j:=0) h one t2 (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact conflict (flip (pairForce (i:=p+1) (j:=0) h h2' t5 (by omega) (by omega)
    (by omega) (by omega) (by omega))) t7

theorem literal (hl : 3 ≤ l) : ¬ ∃ u, ∀ k ≥ u, At true k (l-1) (N k l) := by
  rintro ⟨u,h⟩
  let k := u+l+K (l-1)
  have hl' : l ≤ k := by unfold k; omega
  have hk : K (l-1) ≤ k := by unfold k; omega
  have h' : Forces true k (l-1) (N k (l-1)) := by
    by_cases he : l=3
    · rw [he]
      exact weaken (two (by omega)) true
    exact (answer (by omega) (by omega) true |>.mpr hk).1
  have lt : N k (l-1) < N k l := by
    have e := Cs (l-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at e
    have g : A k (l-1) ≤ A k l := by unfold A; omega
    have := Nat.mul_le_mul_left k g
    unfold N A at *
    omega
  exact (h k (by unfold k; omega)).2 _ lt h'

theorem formula (hl : 3 ≤ l) (hk : l ≤ k) :
    N k l = k^2 + ((l+1)*(l-2)/2+2)*k + l*(l-2) := by
  have g : (l+1)*(l-2)+2=2*C l := by
    have f := congrArg (fun v => (l+1)*v) (Nat.sub_add_cancel (by omega : 2 ≤ l))
    linarith only [twice l,f]
  have e : (l+1)*(l-2)/2+2=C l+1 := by omega
  have f := congrArg (fun v => l*v) (Nat.sub_add_cancel (by omega : 2 ≤ l))
  have n := nEq hk
  unfold A at n
  rw [e]; linarith only [twice l,n,f]

#print axioms literal
#print axioms formula
end Schur
